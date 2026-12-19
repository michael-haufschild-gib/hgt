import GaloisForLFunctions.HTGeometry.Distinctions.ByteCostOfResidualCoding

/-!
# Exact distortion allocation with a predictive state

Only a tile without errors provides an exact reference for the next one. Discarding dominated labels locally and dominated prefixes within each state preserves every feasible byte and error budget.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Tile

open Finset
open Pool.BinaryRank (two_values)

variable {X I J : Type*} {f g : X → ZMod 2} {c : X → I} {D : X → I → ZMod 2}
  {a : I → ZMod 2} {n t r d b : ℕ}

/-- Error count followed by number of bytes. -/
abbrev Point := ℕ × ℕ
abbrev Menu := Set Point

def trim (cap : ℕ) (A : Menu) : Menu :=
  {p ∈ A | p.1 ≤ cap ∧ ∀ q ∈ A, q.1 ≤ p.1 → q.2 ≤ p.2 → p = q}

variable {cap : ℕ} {A B : Menu} {p q : Point}

theorem survives_trim (h : p ∈ A) (k : p.1 ≤ cap) :
    ∃ q ∈ trim cap A, q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  have m : ∃ n, ∃ q ∈ A, q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 = n :=
    ⟨_,p,h,le_rfl,le_rfl,rfl⟩
  obtain ⟨q,w,a,b,l⟩ := Nat.find_spec m
  refine ⟨q,⟨w,a.trans k,?_⟩,a,b⟩
  intro u s f g
  have z := Nat.find_min' m (m := u.1 + u.2) ⟨u,s,f.trans a,g.trans b,rfl⟩
  exact Prod.ext (by omega) (by omega)

/-- A previous exact tile permits additional choices. Direct choices
remain available in both states. -/
abbrev Table := Bool → Menu

def choices (C : Table) (s : Bool) : Menu :=
  if s then C false ∪ C true else C false

def start : Table := fun s => {p | s = false ∧ p = (0,0)}

/-- Add one column. Only zero current distortion authorizes a
predictive reference for the next column. -/
def combineColumn (W C : Table) : Table := fun t =>
  {p | ∃ s, ∃ u ∈ W s, ∃ v ∈ C s, (t = true ↔ v.1 = 0) ∧
    p = (u.1 + v.1, u.2 + v.2)}

def rawStep (W C : Table) := combineColumn W (choices C)
def step (cap : ℕ) (W C : Table) : Table :=
  fun t => trim cap (combineColumn W (fun s => trim cap (choices C s)) t)

def Refines (cap : ℕ) (V W : Table) :=
  ∀ s p, p ∈ V s → p.1 ≤ cap → ∃ t, (s = true → t = true) ∧
    ∃ q ∈ W t, q.1 ≤ p.1 ∧ q.2 ≤ p.2

def Included (V W : Table) := ∀ s, V s ⊆ W s

variable {V W : Table}

theorem extra_choices (C : Table) {s t : Bool} (e : s = true → t = true) :
    choices C s ⊆ choices C t := by
  cases s with
  | false =>
    cases t
    · exact Set.Subset.rfl
    exact Set.subset_union_left
  | true =>
    rw [e rfl]

theorem Included.step (u : Included V W) (C : Table) (cap : ℕ) :
    Included (Tile.step cap V C) (rawStep W C) := by
  rintro t _ ⟨⟨s,x,h,y,k,z,rfl⟩,_⟩
  exact ⟨s,x,u _ h,y,k.1,z,rfl⟩

theorem Refines.step (w : Refines cap W V) (C : Table) :
    Refines cap (rawStep W C) (Tile.step cap V C) := by
  rintro t _ ⟨s,x,h,y,k,z,rfl⟩ b
  change x.1 + y.1 ≤ cap at b
  obtain ⟨s',e,x',a,i,j⟩ := w s x h (by omega)
  obtain ⟨y',l,u,v⟩ := survives_trim (extra_choices C e k) (by omega : y.1 ≤ cap)
  let t' := decide (y'.1 = 0)
  have g : t' = true ↔ y'.1 = 0 := by simp [t']
  have m : (x'.1 + y'.1,x'.2 + y'.2) ∈
      combineColumn V (fun s => trim cap (choices C s)) t' := ⟨s',x',a,y',l,g,rfl⟩
  obtain ⟨q,r,p₁,p₂⟩ := survives_trim m (by change x'.1 + y'.1 ≤ cap; omega)
  refine ⟨t',fun h => g.mpr ?_,q,r,p₁.trans (Nat.add_le_add i u),p₂.trans (Nat.add_le_add j v)⟩
  have m₀ := z.mp h
  omega

/-- Retaining only non-dominated entries, separately for each last
state, gives an exact attainable cost frontier for any finite frame. -/
theorem allocation (cols : List Table) (cap : ℕ) :
    Included (cols.foldl (step cap) start) (cols.foldl rawStep start) ∧
    Refines cap (cols.foldl rawStep start) (cols.foldl (step cap) start) := by
  suffices ∀ V W, Included V W → Refines cap W V →
      Included (cols.foldl (step cap) V) (cols.foldl rawStep W) ∧
      Refines cap (cols.foldl rawStep W) (cols.foldl (step cap) V) by
    exact this _ _ (fun _ => Set.Subset.rfl) (fun s p h _ => ⟨s,id,p,h,le_rfl,le_rfl⟩)
  induction cols with
  | nil => exact fun _ _ i r => ⟨i,r⟩
  | cons C cols ih => exact fun _ _ i r => ih _ _ (i.step C cap) (r.step C)

def Feasible (cap budget : ℕ) (W : Table) :=
  ∃ s, ∃ p ∈ W s, p.1 ≤ cap ∧ p.2 ≤ budget

theorem exact_allocation (cols : List Table) (cap budget : ℕ) :
    Feasible cap budget (cols.foldl (step cap) start) ↔
    Feasible cap budget (cols.foldl rawStep start) := by
  obtain ⟨a,b⟩ := allocation cols cap
  constructor
  · rintro ⟨s,p,h,l,k⟩
    exact ⟨s,p,a s h,l,k⟩
  rintro ⟨s,p,h,l,k⟩
  obtain ⟨t,_,q,u,i,j⟩ := b s p h l
  exact ⟨t,q,u,i.trans l,j.trans k⟩

#print axioms survives_trim
#print axioms extra_choices
#print axioms Included.step
#print axioms Refines.step
#print axioms allocation
#print axioms exact_allocation

end Tile

end GaloisForLFunctions.HTGeometry.Distinctions
