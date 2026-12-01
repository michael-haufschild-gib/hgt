import GaloisForLFunctions.HTGeometry.SmithNormalFormDVR
import Mathlib.RingTheory.Length

/-! The cokernel of a square matrix over a discrete valuation ring has length equal to the valuation of its determinant. -/

namespace UpperTheory.V.PropA

open Matrix Module

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {n : ℕ}

private abbrev MatrixCokernel {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :=
  (Fin n → R) ⧸ LinearMap.range A.mulVecLin

private theorem lengthDet_unit_mul {R : Type*} [CommRing R] (U A V : Matrix (Fin n) (Fin n) R)
    (hU : IsUnit U.det) (hV : IsUnit V.det) :
    Module.length R (MatrixCokernel (U * A * V)) = Module.length R (MatrixCokernel A) := by
  have hU' : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2 hU
  have hV' : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).2 hV
  have hb : Function.Bijective U.mulVecLin :=
    ⟨Matrix.mulVec_injective_of_isUnit hU', Matrix.mulVec_surjective_iff_isUnit.2 hU'⟩
  have hs : LinearMap.range V.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 hV')
  symm
  refine LinearEquiv.length_eq
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective U.mulVecLin hb) ?_)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hs, Matrix.mulVecLin_mul,
    LinearMap.range_comp]
  rfl

private theorem lengthDet_diagonal {R : Type*} [CommRing R] (d : Fin n → R) :
    Module.length R (MatrixCokernel (diagonal d)) = ∑ i, Ring.ord R (d i) := by
  have h : LinearMap.range (diagonal d).mulVecLin =
      Submodule.pi Set.univ (fun i => (Ideal.span {d i} : Submodule R R)) := by
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_pi, Set.mem_univ,
      true_imp_iff, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨y i, by rw [Matrix.mulVec_diagonal, mul_comm]⟩
    · intro hx
      choose y hy using hx
      exact ⟨y, funext fun i => by rw [Matrix.mulVec_diagonal, mul_comm, hy]⟩
  rw [((Submodule.quotEquivOfEq _ _ h).trans (Submodule.quotientPi _)).length_eq,
    Module.length_pi_of_fintype]
  rfl

theorem length_cokernel_eq_addVal_det (A : Matrix (Fin n) (Fin n) O) :
    Module.length O (MatrixCokernel A) = IsDiscreteValuationRing.addVal O A.det := by
  obtain ⟨U, V, d, hU, hV, hd, -⟩ :=
    GaloisForLFunctions.HTGeometry.exists_smithNormalForm A
  have h₁ := lengthDet_unit_mul U A V hU hV
  rw [hd, lengthDet_diagonal] at h₁
  have h₂ := congrArg (fun M : Matrix (Fin n) (Fin n) O =>
    IsDiscreteValuationRing.addVal O M.det) hd
  rw [Matrix.det_mul, Matrix.det_mul, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.2 hU,
    IsDiscreteValuationRing.addVal_eq_zero_iff.2 hV, zero_add, add_zero, Matrix.det_diagonal,
    GaloisForLFunctions.HTGeometry.addVal_prod] at h₂
  rw [← h₁, h₂]
  exact Finset.sum_congr rfl fun i _ => Ring.ord_eq_addVal _


end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.length_cokernel_eq_addVal_det
