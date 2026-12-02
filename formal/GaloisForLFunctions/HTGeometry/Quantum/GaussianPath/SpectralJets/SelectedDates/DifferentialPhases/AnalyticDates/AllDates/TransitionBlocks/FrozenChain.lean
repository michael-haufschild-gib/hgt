import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.SpectralReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.FieldWitness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliFields.FrozenEntries

/-! # Rank of transition blocks at every date of the frozen Gaussian chain -/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
open AlgebraicTimes DifferentialPhases.AnalyticDates FirstGate.Boundary
noncomputable section

private theorem physical_rank {I : Type} [Fintype I] [DecidableEq I]
    {F : Type} [Field F] [Algebra F ℂ] (K : IntermediateField F ℂ) [Infinite K]
    {H : Matrix I I ℂ} (h : H.IsHermitian) (hm : EntriesIn K H)
    (he : ∀ j, (h.eigenvalues j:ℂ)∈K) (hinj : Function.Injective h.eigenvalues)
    (t : ℝ) (b : I) {r : ℕ} (σ : Fin r → I)
    (hi : AlgebraicIndependent K (fun j => anchorPhase h.eigenvalues (σ j) t /
      anchorPhase h.eigenvalues b t)) {d : ℕ} (a c : Fin d → I)
    (z : I → ℂ) (hz : z b ≠ 0)
    (hw : ((spectralFunction (hermitianEigenbasisUnitary h) z).submatrix a c).det ≠ 0) :
    d ≤ ((unitaryEvolution H t).submatrix a c).rank + (Fintype.card I-1-r) := by
  let p (i : I) := anchorPhase h.eigenvalues i t
  let x (i : I) := p i/p b
  let v : Fin r ↪ I := ⟨σ,fun i j hij => hi.injective (congrArg x hij)⟩
  let W := weights K h hm he hinj a c
  have hb : x b=1 := div_self (Complex.exp_ne_zero _)
  have hmiss : b∉Set.range v := by
    rintro ⟨j,hj⟩
    have htr : Transcendental K (x (v j)) := hi.transcendental j
    rw [hj,hb] at htr
    exact htr isAlgebraic_one
  have hrz : (reading (algebraMap K ℂ) W (fun i => z i/z b)).det≠0 := by
    rw [normalized_reading,Matrix.det_smul,spectral_reading]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz)) hw
  obtain ⟨w,hw₁,hw₂⟩ := base_witness b W _ (div_self hz) hrz
  have hund := anchored_minor_rank v b hmiss W (weights_rank K h hm he hinj a c) w hw₂ x hi
    (by rw [hb,hw₁,map_one])
  have hr : (reading (algebraMap K ℂ) W x).rank ≤ (reading (algebraMap K ℂ) W p).rank := by
    change (reading _ W (fun i => p i/p b)).rank ≤ _
    rw [normalized_reading]
    exact rank_smul_le ..
  rw [show reading (algebraMap K ℂ) W p=(unitaryEvolution H t).submatrix a c from
    (spectral_reading K h hm he hinj a c p).trans (congrArg (fun M => M.submatrix a c)
      (unitaryEvolution_spectral h t).symm)] at hr
  simpa only [Fintype.card_fin] using hund.trans (Nat.add_le_add_right hr _)

/-- At every nonzero time, a square transition block loses at most one
rank from a nonsingular block anywhere on the spectral phase torus. -/
theorem gaussian_all_date_block_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let h := (isSelfAdjoint_pathHamiltonian u).isHermitian
      ∀ t : ℝ, t≠0 → ∀ (d : ℕ) (a c : Fin d → (Fin N → Bool)) (z : (Fin N → Bool) → ℂ),
        (∀ i, z i≠0) → ((spectralFunction (hermitianEigenbasisUnitary h) z).submatrix a c).det≠0 →
        d ≤ ((unitaryEvolution (pathHamiltonian u) t).submatrix a c).rank+1 := by
  filter_upwards [gaussian_all_date_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hω hs k
  intro N u h t ht d a c z hz hw
  obtain ⟨b,σ,hi⟩ := hω k t ht
  let x := fun i => u (pathCoeffEquiv (k+1) i)
  let K := algebraicClosure (sampledField ℚ x) ℂ
  obtain ⟨_,hM,hE⟩ := frozen_matrix_entries k ω
  have hr := physical_rank K h hM hE (hs k).injective t b σ hi.algebraicClosure a c z (hz b) hw
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hr
  change d≤((unitaryEvolution (pathHamiltonian u) t).submatrix a c).rank+(2^N-1-(2^N-2)) at hr
  exact hr.trans (Nat.add_le_add_left (by omega : 2^N-1-(2^N-2)≤1) _)

#print axioms gaussian_all_date_block_rank
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
