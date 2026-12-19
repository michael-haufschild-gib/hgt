import GaloisForLFunctions.HTGeometry.UniformObservations.CommonBlockers
import GaloisForLFunctions.HTGeometry.UniformObservations.Transport

/-!
# Minimum size and reversibility do not imply route independence

In disjoint columns, match each row to its image under one involution.
Two changes of column cancel the involution. One change need not.
The graph still passes both tests on common blockers. A fixed row
and a whole column display the same wedge as the usual rectangle.
Thus the failure occurs at the very minimum, for all sides at least three.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E : Type*}

/-- The family of all independent subsets for a symmetric conflict test. -/
def independent (r : E → E → Prop) : Set (Set E) :=
  {s | ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → r x y → x = y}

theorem touch_independent {r : E → E → Prop} (refl : ∀ x, r x x)
    (symm : ∀ ⦃x y⦄, r x y → r y x) (x y : E) : Touch (independent r) x y ↔ r x y := by
  constructor
  · rintro (rfl|h)
    · exact refl _
    by_contra n
    apply h
    intro a ha b hb p
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (n p).elim
    · exact (n (symm p)).elim
    · rfl
  · intro t
    by_cases e : x = y
    · exact .inl e
    right
    exact fun h => e (h (Set.mem_insert _ _) (Set.mem_insert_iff.mpr
      (.inr (Set.mem_singleton _))) t)

theorem flag_independent {r : E → E → Prop} (refl : ∀ x, r x x)
    (symm : ∀ ⦃x y⦄, r x y → r y x) : Flag (independent r) := by
  intro s
  exact forall_congr' fun x => forall_congr' fun _ => forall_congr' fun y =>
    forall_congr' fun _ => imp_congr_left (touch_independent refl symm x y).symm

namespace Twist

open LocalTests

variable {X Y : Type*} {σ : X → X}

def relation (σ : X → X) (a b : X × Y) : Prop := a.2 = b.2 ∨ a.1 = σ b.1

def family (σ : X → X) (Y : Type*) : Set (Set (X × Y)) :=
  independent (relation σ)

variable (h : Function.Involutive σ)

include h

theorem symmetric {x y : X × Y} (p : relation σ x y) : relation σ y x :=
  p.elim (fun e => .inl e.symm) (fun e => .inr (h.eq_iff.mp e.symm))

theorem touch (x y : X × Y) :
    Touch (family σ Y) x y ↔ x.2 = y.2 ∨ x.1 = σ y.1 :=
  touch_independent (r := relation σ) (fun _ => .inl rfl) (fun _ _ => symmetric h) _ _

theorem flag (Y : Type*) : Flag (family σ Y) :=
  flag_independent (fun _ => .inl rfl) (fun _ _ => symmetric h)

theorem settings (Y : Type*) : Settings (family σ Y) Prod.snd := by
  refine ⟨fun x y e => (touch h _ _).mpr (.inl e),?_⟩
  intro x j
  by_cases e : x.2 = j
  · refine ⟨x,⟨e,.inl rfl⟩,?_⟩
    rintro z ⟨a,b|b⟩
    · exact b.symm
    · exact (b.1 (e.trans a.symm)).elim
  refine ⟨(σ x.1,j),⟨rfl,.inr ⟨e,(touch h _ _).mpr (.inr (h _).symm)⟩⟩,?_⟩
  rintro z ⟨a,rfl|⟨ne,p⟩⟩
  · exact (e a).elim
  · exact Prod.ext (((touch h _ _).mp p.flip).resolve_left ne.symm) a

theorem moved {x : X × Y} {j : Y} (e : x.2 ≠ j) :
    (settings h Y).send x j = (σ x.1,j) :=
  ((settings h Y).unique (x := x) (y := (σ x.1,j)) rfl
    (.inr ⟨e,(touch h _ _).mpr (.inr (h _).symm)⟩)).symm

theorem connected (Y : Type*) : Connected (family σ Y) := by
  intro x y
  let z : X × Y := (σ y.1,x.2)
  have xz : Touch (family σ Y) x z := (touch h _ _).mpr (.inl rfl)
  have zy : Touch (family σ Y) z y := (touch h _ _).mpr (.inr rfl)
  exact (Relation.ReflTransGen.single xz).tail zy

theorem squares (Y : Type*) : Squares (family σ Y) := by
  intro x p y _ _ n
  have ne := mt (touch h x y).mpr n
  let a : X × Y := (σ y.1,x.2)
  let b : X × Y := (σ x.1,y.2)
  by_cases e : a = p
  · refine ⟨b,?_,(touch h _ _).mpr (.inr (h _).symm),(touch h _ _).mpr (.inl rfl)⟩
    intro g
    have q := congrArg Prod.snd (e.trans g.symm)
    exact ne (.inl q)
  exact ⟨a,e,(touch h _ _).mpr (.inl rfl),(touch h _ _).mpr (.inr rfl)⟩

/-- If two common blockers occupy different columns and match, a third
neighbour different from both forces their rows to agree. -/
private theorem shared {x a b : X × Y} (ab : a.2 ≠ b.2) (r : a.1 = σ b.1)
    (xa : Touch (family σ Y) x a) (xb : Touch (family σ Y) x b) (u : x ≠ a)
    (v : x ≠ b) : x.1 = a.1 ∧ x.1 = σ a.1 := by
  have q := (touch h _ _).mp xa
  have t := (touch h _ _).mp xb
  have i : x.2 ≠ a.2 := by
    intro e
    have g := t.resolve_left (fun f => ab (e.symm.trans f))
    exact u (Prod.ext (g.trans r.symm) e)
  have j : x.2 ≠ b.2 := by
    intro e
    have g := q.resolve_left (fun f => ab (f.symm.trans e))
    exact v (Prod.ext (g.trans (h.eq_iff.mpr r)) e)
  exact ⟨(t.resolve_left j).trans r.symm,q.resolve_left i⟩

theorem noDiamond (Y : Type*) : NoDiamond (family σ Y) := by
  intro x y a b ne xa ay xb by' t
  have n := mt (touch h x y).mpr ne
  by_cases e : a.2 = b.2
  · apply Prod.ext _ e
    by_cases u : x.2 = a.2
    · have v : a.2 ≠ y.2 := fun v => n (.inl (u.trans v))
      have p := ((touch h _ _).mp ay).resolve_left v
      have q := ((touch h _ _).mp by').resolve_left (fun r => v (e.trans r))
      exact p.trans q.symm
    · have p := ((touch h _ _).mp xa.flip).resolve_left (Ne.symm u)
      have q := ((touch h _ _).mp xb.flip).resolve_left (fun r => u (r.symm.trans e.symm))
      exact p.trans q.symm
  · have r := ((touch h _ _).mp t).resolve_left e
    have p := shared h e r xa xb (fun g => ne (g.symm ▸ ay)) (fun g => ne (g.symm ▸ by'))
    have q := shared h e r ay.flip by'.flip (fun g => ne (g.symm ▸ xa)) (fun g => ne (g.symm ▸ xb))
    exact (n (.inr (p.2.trans (congrArg σ q.1.symm)))).elim

theorem detour (x : X) (hx : σ x ≠ x) {i j k : Y} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (settings h Y).send ((settings h Y).send (x,i) j) k ≠ (settings h Y).send (x,i) k := by
  rw [moved h (x := (x,i)) ij,moved h (x := (σ x,j)) jk,moved h (x := (x,i)) ik]
  exact fun e => hx ((congrArg Prod.fst e).symm.trans (h x))

theorem no_rule (x : X) (hx : σ x ≠ x) {i j k : Y} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    ¬ NoClaw (family σ Y) :=
  fun p => detour h x hx ij jk ik (((settings h Y).route_iff.mpr p) _ _ _)

end Twist

#print axioms Twist.settings
#print axioms Twist.detour
#print axioms Twist.squares
#print axioms Twist.noDiamond
#print axioms Twist.no_rule

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
