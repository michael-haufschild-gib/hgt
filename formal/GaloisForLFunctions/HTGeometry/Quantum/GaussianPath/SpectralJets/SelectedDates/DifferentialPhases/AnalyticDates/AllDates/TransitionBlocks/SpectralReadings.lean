import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.RankLoss
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.ProjectorWeights

/-! # Spectral-projector weights on a pair of laboratory subspaces -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
open PhaseBoundary.FiniteCertificates.SpectralCoordinates FirstGate.Boundary
noncomputable section

variable {F I S : Type*} [Field F] [Algebra F ℂ] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S]

/-- Entries of the block of one spectral projector, restricted to the
chosen input and output coordinates. -/
def weights (K : IntermediateField F ℂ) {H : Matrix I I ℂ} (h : H.IsHermitian)
    (hm : EntriesIn K H) (he : ∀ j, (h.eigenvalues j:ℂ)∈K) (hi : Function.Injective h.eigenvalues)
    (a c : S → I) (k : I) : Matrix S S K := fun i j =>
  ⟨_,projector_weight_mem K h hm he hi (a i) (c j) k⟩

theorem weights_rank (K : IntermediateField F ℂ) {H : Matrix I I ℂ} (h : H.IsHermitian)
    (hm : EntriesIn K H) (he : ∀ j, (h.eigenvalues j:ℂ)∈K) (hi : Function.Injective h.eigenvalues)
    (a c : S → I) (k : I) :
    ((algebraMap K ℂ).mapMatrix (weights K h hm he hi a c k)).rank ≤ 1 := by
  let V := hermitianEigenbasisUnitary h
  exact rank_vecMulVec_le (fun i => V.val (a i) k) (fun j => (V⁻¹).val k (c j))

theorem spectral_reading (K : IntermediateField F ℂ) {H : Matrix I I ℂ} (h : H.IsHermitian)
    (hm : EntriesIn K H) (he : ∀ j, (h.eigenvalues j:ℂ)∈K) (hi : Function.Injective h.eigenvalues)
    (a c : S → I) (z : I → ℂ) :
    reading (algebraMap K ℂ) (weights K h hm he hi a c) z =
      (spectralFunction (hermitianEigenbasisUnitary h) z).submatrix a c := by
  let V := hermitianEigenbasisUnitary h
  ext i j
  change (∑ k, (V.val (a i) k*(V⁻¹).val k (c j))*z k) =
    ((V.val*diagonal z)*((V⁻¹).val)) (a i) (c j)
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  ring

/-- Dividing every weight by the anchor just rescales the observed block. -/
theorem normalized_reading (K : IntermediateField F ℂ) (W : I → Matrix S S K) (p : I → ℂ) (b : I) :
    reading (algebraMap K ℂ) W (fun i => p i / p b) =
      (p b)⁻¹ • reading (algebraMap K ℂ) W p := by
  ext i j
  change (∑ k, _ * (p k / p b)) = (p b)⁻¹ * ∑ k, _ * p k
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring

#print axioms spectral_reading
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
