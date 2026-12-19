import GaloisForLFunctions.HTGeometry.Distinctions.DirectedDistance

/-!
# Agreement and the effective radius

The disagreement set is retained by both observers. A bound
on this set can always be tightened to its largest retained
subregion. Both observers give this same tightening.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

theorem local_order :
    excess u v ≤ r ↔ ∀ x, u.may x ⊓ rᶜ ≤ v.may x ⊓ rᶜ := by
  rw [directed]
  refine forall_congr' fun x => ?_
  rw [sup_comm,with_alternative,le_inf_iff,and_iff_left inf_le_right]

theorem agree :
    distance u v ≤ r ↔ ∀ x, u.may x ⊓ rᶜ = v.may x ⊓ rᶜ := by
  rw [distance,sup_le_iff,local_order,local_order]
  exact ⟨fun h x => le_antisymm (h.1 x) (h.2 x),fun h =>
    ⟨fun x => (h x).le,fun x => (h x).ge⟩⟩

theorem bound (u v : Loss B) : u.Keeps (distance u v) := by
  apply fixed.mpr
  rw [distance,alternative,(retained u v).eq]
  apply sup_le le_sup_left
  have l := directed.mp (le_refl (excess u v)) (excess v u)
  rwa [(retained v u).eq,sup_comm] at l

theorem reverse_bound (u v : Loss B) : v.Keeps (distance u v) := by
  rw [symmetric]
  exact bound _ _

theorem tighten : distance u v ≤ u.must r ↔ distance u v ≤ r :=
  (bound _ _).ge

theorem shrink : excess u v ≤ u.must r ↔ excess u v ≤ r :=
  (retained _ _).ge

theorem inner (h : distance u v ≤ r) : u.must r = v.must r := by
  have a := (bound u v).neg.le.mpr (compl_le_compl h)
  have b := (reverse_bound u v).neg.le.mpr (compl_le_compl h)
  have e := agree.mp (le_refl (distance u v)) rᶜ
  rw [inf_eq_left.mpr a,inf_eq_left.mpr b] at e
  rw [must,must,e]

theorem one_direction :
    Nested u v ↔ Disjoint (excess u v) (excess v u) := by
  rw [nesting,from_extra,from_extra,iSup_disjoint_iff]
  exact forall_congr' fun _ => disjoint_iSup_iff.symm

theorem also_retained (h : Nested u v) : v.Keeps (excess u v) := by
  rw [from_extra]
  exact keeps_sup h.once.symm.stable

#print axioms local_order
#print axioms agree
#print axioms bound
#print axioms reverse_bound
#print axioms tighten
#print axioms shrink
#print axioms inner
#print axioms one_direction
#print axioms also_retained

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
