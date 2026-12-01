import GaloisForLFunctions.HTGeometry.NormalResolventDistance
import GaloisForLFunctions.RHTower.InverseSquareChainCubicProjectiveFirstReturnLaw
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # Spectral reading of a transferred Pauli signal -/

open Matrix Set
open scoped Matrix.Norms.L2Operator ENNReal Pointwise
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- An input flip reversing B converts a nonzero normalized reading
of XB into a lower bound on the commutator of X with that flip. -/
theorem flipped_trace (X B Q : Mat I) (hB : B∈unitary _) (hQ : Q∈unitary _)
    (hq : Q*Q=1) (hf : Q*B= -(B*Q)) :
    2*((X*B).trace/(Fintype.card I:ℂ)).re≤‖X*Q-Q*X‖ := by
  have ht : (Q*X*Q*B).trace= -(X*B).trace := by
    rw [mul_assoc (Q*X),hf,mul_neg,trace_neg,mul_assoc Q X,Matrix.trace_mul_comm Q,
      mul_assoc X,mul_assoc B,hq,mul_one]
  have h := RHTower.norm_normalizedTrace_sub_le_l2OpNorm (X*B) (Q*X*Q*B)
  rw [ht,mul_neg,sub_neg_eq_add,←two_mul,norm_mul,Complex.norm_ofNat] at h
  have hz : X*B-Q*X*Q*B=(X*Q-Q*X)*Q*B := by
    rw [sub_mul,sub_mul,mul_assoc X,hq,mul_one]
  rw [hz,CStarRing.norm_mul_mem_unitary _ hB,CStarRing.norm_mul_mem_unitary _ hQ] at h
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two).trans h

/-- A unitary attains its entire departure from an involution at one
spectral value. This follows from normality of 1−R² and polynomial
spectral mapping. -/
theorem spectral_involution_defect {R : Mat I} (hR : R∈unitary _) :
    ∃ z∈spectrum ℂ R, ‖z‖=1 ∧ ‖z^2-1‖=‖R-star R‖ := by
  letI : CStarAlgebra (Mat I) := {}
  let A := (1:Mat I)-R^2
  have hu := Unitary.mem_iff.mp (pow_mem hR 2)
  haveI : IsStarNormal (R^2) := ⟨hu.1.trans hu.2.symm⟩
  haveI : IsStarNormal A := by
    simpa only [map_one] using isStarNormal_algebraMap_sub (R^2) (1:ℂ)
  obtain ⟨k,hk,hn⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum.nonempty A)
  rw [IsStarNormal.spectralRadius_eq_nnnorm] at hn
  have he : ‖k‖=‖A‖ := congrArg ENNReal.toReal hn
  have hs : spectrum ℂ A=({1}:Set ℂ)-spectrum ℂ (R^2) := by
    simpa only [A,map_one] using (spectrum.singleton_sub_eq (R^2) (1:ℂ)).symm
  rw [hs,spectrum.map_pow R 2] at hk
  obtain ⟨q,hq,w,⟨z,hz,rfl⟩,heq⟩ := hk
  obtain rfl := Set.mem_singleton_iff.mp hq
  subst k
  refine ⟨z,hz,spectrum.norm_eq_one_of_unitary hR hz,?_⟩
  have hid : (R-star R)*R=R^2-1 := by rw [sub_mul,(Unitary.mem_iff.mp hR).1,sq]
  rw [norm_sub_rev,he,show A=1-R^2 from rfl,norm_sub_rev,←hid,CStarRing.norm_mul_mem_unitary _ hR]

#print axioms flipped_trace
#print axioms spectral_involution_defect
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
