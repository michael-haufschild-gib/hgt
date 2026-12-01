import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.DimerCalibration
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.BlochCoefficients

/-! # Two-spin readings after a product change of basis -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
variable {n : ℕ}

def rotatedSpin (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) (v : Fin (n+2)) :=
  (basisUnitary B).val*spin v 2*star (basisUnitary B).val

theorem rotatedSpin_sum (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) (v : Fin (n+2)) :
    ∃ c : Fin 3 → ℂ, (∀ a, ‖c a‖≤1) ∧ rotatedSpin B v=∑ a, c a • spin v a := by
  have hP a : finiteSingleSiteMatrix v (finiteQubitPauli a)=spin v a := finiteSingleSiteMatrix_pauli v a
  obtain ⟨c,hc,hm⟩ := rotated_z_expansion (B v)
  refine ⟨c,hc,?_⟩
  rw [rotatedSpin,←hP,product_conjugate,hm]
  change finiteSingleSiteMatrixLinear v _=_
  simp only [map_sum,map_smul]
  exact sum_congr rfl fun a _ => congrArg (fun M => c a • M) (hP a)

theorem rotatedSpin_pair (H : selfAdjoint (Reg (n+2))) (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ)
    (v w : Fin (n+2)) (i : Bits (n+2)) {η : ℝ}
    (h : ∀ a b, ‖energyDiagonal H (spin v a*spin w b) i‖≤η) :
    ‖energyDiagonal H (rotatedSpin B v*rotatedSpin B w) i‖≤9*η := by
  obtain ⟨c,hc,hv⟩ := rotatedSpin_sum B v
  obtain ⟨d,hd,hw⟩ := rotatedSpin_sum B w
  have he : energyDiagonal H (rotatedSpin B v*rotatedSpin B w) i=
      ∑ a, ∑ b, d b*(c a*energyDiagonal H (spin v a*spin w b) i) := by
    simp only [hv,hw,energyDiagonal,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [sum_comm]
  rw [he]
  calc
    _ ≤ ∑ a, ∑ b, ‖d b*(c a*energyDiagonal H (spin v a*spin w b) i)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, η := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      rw [norm_mul,norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (hd b)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hc a)).trans (h a b))
    _ = _ := by simp; ring

#print axioms rotatedSpin_pair
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
