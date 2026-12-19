import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContactGenerator
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ResidueParameter

/-!
# Two complementary tests at a maximal contact

At a maximal first contact the ability to transfer one reading to
both later sites is equivalent to failure of every single generator
at the first precision that sees the product of the contacts.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem least_separated (hc : Separated a c) : least a c = Ideal.span {a} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (dvd_refl _))
  intro v hv
  obtain ⟨q,hq⟩ := (mem_least a c v).mp hv
  exact ((Ideal.span {a}).sub_mem_iff_left (Ideal.mem_span_singleton.mpr (dvd_mul_right a q))).mp
    (hc (v-a*q) (by rw [mul_sub,← mul_assoc,hq,sub_self]))

theorem single_or_transfer (ha : (Ideal.span {a}).IsMaximal) (hc : Separated a c)
    (h : Pairs a c A) : AtContact a c A ↔ triple a c 0 1 0 ∉ A := by
  rw [← test_maximal h]
  obtain ⟨I,r,e,rfl⟩ := classification.mp h
  rw [finite_test e,least_separated hc,law_eq]
  refine ⟨fun hi hf => ha.ne_top (hi.symm.trans hf.1),fun he => ?_⟩
  have hn : I ≠ ⊤ := fun ht => he ⟨ht,by trivial⟩
  exact (ha.eq_of_le hn ((Ideal.span_singleton_le_iff_mem _).mpr e.1)).symm

end
end HTGeometry.ConstraintRelativity.ThreeBranches
