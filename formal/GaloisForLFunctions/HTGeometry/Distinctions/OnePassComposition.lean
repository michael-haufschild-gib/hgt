import GaloisForLFunctions.HTGeometry.Distinctions.SimultaneousReadings

/-!
# Pointwise comparison and a single pass

A single loss representing the vector must preserve unions.
Consequently the two upper bounds never reverse their order
on a common nonzero part. In that case one application of each
operator yields just the union of the separate reports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

namespace Simultaneous

variable {w : Loss B} {S : Set (Loss B)}

def Nested (u v : Loss B) :=
  ∀ x y, u.may x ⊓ v.may y ≤ v.may x ⊔ u.may y

def OnePass (u v : Loss B) :=
  ∀ x, u.may (v.may x) = u.may x ⊔ v.may x

theorem Nested.symm (h : Nested u v) : Nested v u := by
  intro x y
  rw [inf_comm,sup_comm]
  exact h y x

theorem nested (t : answers w = vector {u,v}) : Nested u v := by
  have a := pair.mp t
  intro x y
  have k : u.may x ⊓ v.may y ≤ w.may (x ⊔ y) := by
    rw [a]
    exact inf_le_inf (u.mono le_sup_left) (v.mono le_sup_right)
  rw [w.alternative,a,a] at k
  exact k.trans (sup_le_sup inf_le_right inf_le_left)

theorem Nested.once (h : Nested u v) : OnePass u v := by
  intro x
  refine le_antisymm ?_ (sup_le (u.mono (v.above x)) (u.above _))
  let z := (u.may x ⊔ v.may x)ᶜ
  have p : Disjoint (u.may z) (u.may x) := by
    rw [slide,u.twice]
    exact Disjoint.mono le_rfl le_sup_left disjoint_compl_left
  have q : Disjoint (v.may z) (v.may x) := by
    rw [slide,v.twice]
    exact Disjoint.mono le_rfl le_sup_right disjoint_compl_left
  have d : Disjoint (u.may z ⊓ v.may x) (v.may z ⊔ u.may x) :=
    disjoint_sup_right.mpr ⟨Disjoint.mono inf_le_right le_rfl q.symm,
      Disjoint.mono inf_le_left le_rfl p⟩
  have l : Disjoint (u.may z) (v.may x) := disjoint_iff.mpr (d.eq_bot_of_le (h z x))
  exact without.mpr ((u.slide _ _).mp l).symm.eq_bot

theorem OnePass.symm (h : OnePass u v) : OnePass v u := by
  intro x
  refine le_antisymm ?_ (sup_le (v.mono (u.above x)) (v.above _))
  let z := (v.may x ⊔ u.may x)ᶜ
  have p : Disjoint (u.may (v.may z)) x := by
    rw [h,disjoint_sup_left,slide,slide]
    exact ⟨Disjoint.mono le_rfl le_sup_right disjoint_compl_left,
      Disjoint.mono le_rfl le_sup_left disjoint_compl_left⟩
  exact without.mpr ((v.slide _ _).mp ((u.slide _ _).mp p)).symm.eq_bot

theorem OnePass.commutes (h : OnePass u v) : Permutes u v := by
  intro x
  rw [h x,h.symm x,sup_comm]

theorem OnePass.stable (h : OnePass u v) (x : B) : u.Keeps (v.may x ⊓ (u.may x)ᶜ) := by
  apply fixed.mpr
  rw [(u.keeps_may x).neg.restrict,h x,inf_sup_right,inf_compl_eq_bot,bot_sup_eq]

#print axioms Nested.symm
#print axioms nested
#print axioms Nested.once
#print axioms OnePass.symm
#print axioms OnePass.commutes
#print axioms OnePass.stable

end Simultaneous

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
