import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Variation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis

/-! # Curvature of the physical spectral spread

A doubly stochastic change of weights can only decrease the sum
of absolute gaps. Apply this to each of the trial frames. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def frame (H : selfAdjoint (Mat I)) (B : Mat I) : Mat I :=
  let U := H.2.isHermitian.eigenvectorUnitary
  U.valᴴ*B*U.val

theorem frame_hermitian (H B : selfAdjoint (Mat I)) :
    (frame H B.val).IsHermitian := by
  unfold frame
  dsimp only
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,B.2.isHermitian.eq,
    conjTranspose_conjTranspose,mul_assoc]

theorem frame_self (H : selfAdjoint (Mat I)) :
    frame H H.val = levels H.2.isHermitian.eigenvalues := by
  let U := H.2.isHermitian.eigenvectorUnitary
  let E := H.2.isHermitian.eigenvalues
  have he : H.val = U.val*levels E*U.valᴴ := isHermitian_eq_conj_diagonal H.2.isHermitian
  have hu : U.valᴴ*U.val=1 := U.2.1
  change U.valᴴ*H.val*U.val = levels E
  rw [he]
  simp only [mul_assoc]
  rw [hu,mul_one,←mul_assoc,hu,one_mul]

private theorem can_test (V : unitaryGroup I ℂ) (B : selfAdjoint (Mat I)) :
    spread (diagonalEnergy V B.val) ≤ spectralSpread B := by
  let W := V⁻¹*B.2.isHermitian.eigenvectorUnitary
  have h := normSqMatrix_mem_doublyStochastic_of_unitary W.2
  rw [mem_doublyStochastic_iff_sum] at h
  obtain ⟨hn,hr,hc⟩ := h
  rw [diagonalEnergy_spectral V B.2.isHermitian]
  apply le_trans _ (deviation_le_spread_loss hn hr hc _)
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (hn i j) (abs_nonneg _))

private theorem can_rotate (H Y B : selfAdjoint (Mat I)) {a b : ℝ}
    (hb : B.val=a • H.val+b • Y.val) (W : unitaryGroup I ℂ) :
    spread (trial H.2.isHermitian.eigenvalues (frame H Y.val) a b W) ≤ spectralSpread B := by
  let U := H.2.isHermitian.eigenvectorUnitary
  apply le_trans _ (can_test (U*W⁻¹) B)
  apply le_of_eq
  congr 1
  funext i
  have he : (U*W⁻¹).val=U.val*W.valᴴ := rfl
  rw [trial,diagonalEnergy,he,conjTranspose_mul,conjTranspose_conjTranspose,hb,←frame_self]
  change ((W.val*(a • (U.valᴴ*H.val*U.val)+b • (U.valᴴ*Y.val*U.val))*W.valᴴ) i i).re = _
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]

theorem pair_test (H Y B C : selfAdjoint (Mat I)) {a b : ℝ} (hb : b ≠ 0)
    (hp : B.val=a • H.val+b • Y.val) (hm : C.val=a • H.val+(-b) • Y.val) :
    certificate H.2.isHermitian.eigenvalues (frame H Y.val) a b ≤
      (spectralSpread B+spectralSpread C-2*a*spectralSpread H)/(2*b^2) :=
  certificate_bound _ (frame_hermitian H Y) hb (can_rotate H Y B hp) (can_rotate H Y C hm)

#print axioms pair_test

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
