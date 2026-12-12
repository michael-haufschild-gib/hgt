import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Detector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Diagonal
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm

/-! # Factoring the marked trace through actual first derivatives -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open IsospectralFrames SpectralSorting PathMonodromy
open private point point_product point_trace left_point right_point from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Diagonal
open private conj_mul conj_trace conjugated_energy from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.SectorSlope

variable {n D K : ℕ} {P : Fin n → Matrix (Fin D) (Fin D) ℂ}
    (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ)

def slope (j : Fin D) (a : Fin n) : ℂ :=
  (realMixed [a] (fun y => sortedEnsembleSpectrum hP y j) x:ℂ)

/-- The diagonal expectation in any eigenbasis with the given label. -/
theorem read_in_frame (hi : x ∈ simpleEnsembleLocus hP)
    (U : Matrix (Fin D) (Fin D) ℂ) (E : Fin D → ℝ) (hu : U * Uᴴ = 1)
    (hd : Uᴴ * spectralEnsembleMatrix P x * U = diagonal (fun j => (E j:ℂ)))
    (j l : Fin D) (he : sortedEnsembleSpectrum hP x l = E j) (a : Fin n) :
    slope hP x l a = (Uᴴ * P a * U) j j := by
  let V := spectralEnsembleMatrix P x
  change Uᴴ * V * U = diagonal (fun j => (E j:ℂ)) at hd
  let Q := U * point j * Uᴴ
  have hv : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  have hq : Uᴴ * Q * U = point j := by
    unfold Q
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,hv,mul_one]
  have hin : Function.Injective (fun A : Matrix (Fin D) (Fin D) ℂ => Uᴴ * A * U) := by
    have left (A : Matrix (Fin D) (Fin D) ℂ) : U * (Uᴴ * A * U) * Uᴴ = A := by
      rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
    exact Function.LeftInverse.injective (g := fun B => U*B*Uᴴ) left
  have hl : V * Q = sortedEnsembleSpectrum hP x l • Q := by
    apply hin
    dsimp only
    rw [←conj_mul U V Q hu,hd,hq,Matrix.mul_smul,Matrix.smul_mul,hq,he,left_point]
  have hr : Q * V = sortedEnsembleSpectrum hP x l • Q := by
    apply hin
    dsimp only
    rw [←conj_mul U Q V hu,hd,hq,Matrix.mul_smul,Matrix.smul_mul,hq,he,right_point]
  have h := coordinate_slope hP x hi l a Q hl hr
  rw [←conj_trace U _ hu,←conj_mul U Q (P a) hu,←conj_trace U Q hu,hq,point_trace,
    point_product,mul_one] at h
  exact h.symm

private theorem read_diag (hi : x ∈ simpleEnsembleLocus hP) (j : Fin D) (a : Fin n) :
    let H := isHermitian_spectralEnsembleMatrix hP x
    let U : Matrix (Fin D) (Fin D) ℂ := H.eigenvectorUnitary
    slope hP x ((Tuple.sort H.eigenvalues).symm j) a = (Uᴴ * P a * U) j j := by
  intro H U
  obtain ⟨hu,hd⟩ := conjugated_energy H
  exact read_in_frame hP x hi U H.eigenvalues hu hd j _ (sortedTuple_symm_apply H.eigenvalues j) a

theorem slope_bound [Nonempty (Fin D)] (hi : x ∈ simpleEnsembleLocus hP)
    (j : Fin D) (a : Fin n) : ‖slope hP x j a‖ ≤ ‖P a‖ := by
  let H := isHermitian_spectralEnsembleMatrix hP x
  let U : Matrix (Fin D) (Fin D) ℂ := H.eigenvectorUnitary
  obtain ⟨i,rfl⟩ := (Tuple.sort H.eigenvalues).symm.surjective j
  rw [read_diag hP x hi]
  have hu : Uᴴ ∈ unitary (Matrix (Fin D) (Fin D) ℂ) := Unitary.star_mem H.eigenvectorUnitary.2
  have hn := l2_opNorm_unitary_conj_eq hu (P a)
  rw [star_eq_conjTranspose,conjTranspose_conjTranspose] at hn
  exact (norm_entry_le_l2_opNorm _ i i).trans_eq hn

/-- Taking a trace against a power of H weights each slope by the
same power of its energy. This step involves no inverse gaps. -/
theorem trace_slope (hi : x ∈ simpleEnsembleLocus hP) (m : ℕ) (a : Fin n) :
    trace ((spectralEnsembleMatrix P x)^m * P a) =
      ∑ j, (sortedEnsembleSpectrum hP x j:ℂ)^m * slope hP x j a := by
  let H := isHermitian_spectralEnsembleMatrix hP x
  let U : Matrix (Fin D) (Fin D) ℂ := H.eigenvectorUnitary
  let V := spectralEnsembleMatrix P x
  obtain ⟨hu,hd⟩ := conjugated_energy H
  have hp (k : ℕ) :
      Uᴴ * V^k * U = (Matrix.diagonal fun j => (H.eigenvalues j:ℂ))^k := by
    induction k with
    | zero => rw [pow_zero,pow_zero,mul_one]; exact mul_eq_one_comm.mp hu
    | succ k ih =>
      rw [pow_succ,pow_succ,←conj_mul U _ _ hu,ih,hd]
  rw [←conj_trace U _ hu,←conj_mul U _ _ hu,hp,diagonal_pow,trace]
  apply Fintype.sum_equiv (Tuple.sort H.eigenvalues).symm
  intro j
  rw [diag_apply,diagonal_mul,Pi.pow_apply,read_diag hP x hi,
    show sortedEnsembleSpectrum hP x _ = _ from sortedTuple_symm_apply H.eigenvalues j]

theorem block_factor (hi : x ∈ simpleEnsembleLocus hP) (a : Fin K → Fin n) :
    block (spectralEnsembleMatrix P x) (fun j => P (a j)) =
      (Matrix.of fun (i : Fin K) j => (sortedEnsembleSpectrum hP x j:ℂ)^(2*i.val+1)) *
        (Matrix.of fun j i => slope hP x j (a i)) := by
  ext i j
  exact trace_slope hP x hi (2*i.val+1) (a j)

#print axioms block_factor
#print axioms slope_bound
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
