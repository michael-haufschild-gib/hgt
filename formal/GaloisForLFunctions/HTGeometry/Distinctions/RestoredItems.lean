import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfProfiles

/-!
# Restoring the missing items

Adjoin a greatest label to the ordered set of proper divisible
items. Its maximal proper elements specify the missing atoms
by complementation. The resulting extension is unique.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

def adjoin (b : Ample C) (g : Item B ≃o Item C) (r : Regions B) : Regions C :=
  if h : r.val = ⊤ then ⟨⊤,b.wide_top⟩
  else let x := g ⟨r.val,r.property,h⟩; ⟨x.val,x.property.1⟩

theorem adjoin_le (b : Ample C) (g : Item B ≃o Item C) : Monotone (adjoin b g) := by
  intro r s l
  change (adjoin b g r).val ≤ (adjoin b g s).val
  by_cases h : s.val = ⊤
  · unfold adjoin
    rw [dif_pos h]
    exact le_top
  have n : r.val ≠ ⊤ := fun a => h (top_unique (a.ge.trans l))
  rw [adjoin,dif_neg n,adjoin,dif_neg h]
  exact g.monotone (show (⟨_,r.property,n⟩ : Item B) ≤ ⟨_,s.property,h⟩ from l)

theorem undo (a : Ample B) (b : Ample C) (g : Item B ≃o Item C) (r : Regions B) :
    adjoin a g.symm (adjoin b g r) = r := by
  apply Subtype.ext
  by_cases h : r.val = ⊤
  · unfold adjoin
    rw [dif_pos h,dif_pos (show (⊤ : C) = ⊤ from rfl)]
    exact h.symm
  let x : Item B := ⟨r.val,r.property,h⟩
  have n := (g x).property.2
  unfold adjoin
  rw [dif_neg h,dif_neg n]
  exact congrArg (fun t : Item B => t.val) (g.symm_apply_apply x)

def completed (a : Ample B) (b : Ample C) (g : Item B ≃o Item C) : Regions B ≃o Regions C :=
  let z : Regions B ≃ Regions C := ⟨adjoin b g,adjoin a g.symm,undo a b g,undo b a g.symm⟩
  z.toOrderIso (adjoin_le b g) (adjoin_le a g.symm)

def Extends (e : Item B ≃ Item C) (f : B ≃o C) :=
  ∀ x : Item B, f x.val = (e x).val

theorem unique (h : Ample B) {g : B ≃o C} (t : Extends e f) (u : Extends e g) : f = g := by
  have k (x : B) (w : Wide x) : f x = g x := by
    by_cases n : x = ⊤
    · rw [n,f.map_top,g.map_top]
    exact (t ⟨x,w,n⟩).trans (u ⟨x,w,n⟩).symm
  apply OrderIso.ext
  funext x
  by_cases n : x = ⊥
  · rw [n,f.map_bot,g.map_bot]
  by_cases p : IsAtom x
  · have v := k _ (h.other p)
    rw [map_not,map_not] at v
    exact (compl_compl _).symm.trans ((congrArg compl v).trans (compl_compl _))
  exact k x ⟨n,p⟩

theorem restore (h : Ample B) (ord : ∀ i j, e i ≤ e j ↔ i ≤ j) :
    ∃! f : B ≃o C, Extends e f := by
  let b := inhabited.mp ((inhabited.mpr h).map e)
  let g := e.toOrderIso (fun _ _ t => (ord _ _).mpr t) (fun _ _ t =>
    (ord _ _).mp (by rw [e.apply_symm_apply,e.apply_symm_apply]; exact t))
  have p : Extends e (h.lift (completed h b g)) := by
    intro x
    rw [h.lift_wide _ x.property.1]
    change (adjoin b g ⟨x.val,x.property.1⟩).val = _
    rw [adjoin,dif_neg x.property.2]
    rfl
  exact ⟨_,p,fun _ q => unique h q p⟩

theorem existence (h : Ample B) (a : Faithful S) (b : Faithful F)
    (k : Blocks.Carries e (table S) (table F)) : ∃! f : B ≃o C, Extends e f :=
  restore h (relabelling a b k)

#print axioms adjoin_le
#print axioms undo
#print axioms completed
#print axioms unique
#print axioms restore
#print axioms existence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
