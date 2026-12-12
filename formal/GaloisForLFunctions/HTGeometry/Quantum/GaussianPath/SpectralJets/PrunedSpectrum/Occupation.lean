import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Modes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Majorant
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Length
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

/-! # Circuit occupation in every record of length 2^(1100 K³ 2^K) -/

open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open BoundaryField.FieldWindows BoundaryField.NestedPrefixes.SingleObservation SharpOccupation
open private move_phase from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture

variable {K : ℕ}
private abbrev Bits (K : ℕ) := Fin K → Bool

private theorem capture {H : selfAdjoint (SharpOccupation.Register K)}
    (hi : Function.Injective H.2.isHermitian.eigenvalues) (r : Bits K)
    {s j : ℕ} (hs : j ≤ s) {ε : ℝ} (hε : ε ≤ 19/160) (t : ℝ) :
    let E := H.2.isHermitian.eigenvalues
    let y := finiteClockPhasePoint (projectiveFrequency (fun i => -E i) r) t
    (visitSet H j ε).indicator (fun _ => (1:ℝ)) t ≤
      (packetCapture H.val E r s (19/160)).indicator (fun _ => (1:ℝ)) y := by
  intro E y
  by_cases ht : t ∈ visitSet H j ε
  · have hmat : unitaryEvolution H.val t = anchorPhase E r t • physicalPacket H.val E r y :=
      evolution_eq_physicalPacket (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi r t
    have ha : ‖anchorPhase E r t‖ = 1 := by simp [anchorPhase,Complex.norm_exp]
    have hfit : HasProjectiveCircuitApproximation K (19/160) s (unitaryEvolution H.val t) := by
      obtain ⟨z,hz,C,hC,h⟩ := ht
      exact ⟨z,hz,C,hC.trans hs,h.trans hε⟩
    rw [hmat] at hfit
    have hraw := move_phase (a := (anchorPhase E r t)⁻¹) (by rw [norm_inv,ha,inv_one]) hfit
    have hy : y ∈ packetCapture H.val E r s (19/160) := by
      rw [←mul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)),
        one_smul] at hraw
      exact hraw
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem hy]
  rw [Set.indicator_of_notMem ht]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem mode_at_time (E : Bits K → ℝ) (r : Bits K) (m : {i // i ≠ r} → ℤ)
    (c : ℂ) (t : ℝ) :
    (c * UnitAddTorus.mFourier m (finiteClockPhasePoint (projectiveFrequency (fun i => -E i) r) t)).re =
      tone c (frequency E r m) t := by
  rw [mFourier_finiteClockPhasePoint,Complex.ofReal_mul,tone,frequency]
  congr 3
  ring

private theorem visit_measurable (H : selfAdjoint (SharpOccupation.Register K)) (j : ℕ) (ε : ℝ) :
    MeasurableSet (visitSet H j ε) := by
  have hv : visitSet H j ε = {t | orbitCircuitDistance H j t ≤ ε} :=
    Set.ext fun _ => hasProjectiveCircuitApproximation_iff_infDist _ _ _
  rw [hv]
  exact (isClosed_le (orbitCircuitDistance_lipschitz H j).continuous continuous_const).measurableSet

/-- Any strip of slow harmonics admits the same coding by the omitted
levels. Their aggregate contribution is exponentially small, since each
coefficient is bounded by the mean of the positive majorant. -/
theorem occupation {H : selfAdjoint (SharpOccupation.Register K)}
    (hK : 20 ≤ K) (hi : Function.Injective H.2.isHermitian.eigenvalues)
    (hsep : Separated K (2^K) H.2.isHermitian.eigenvalues)
    (r : Bits K) (s : ℕ)
    (hzero : fejerCaptureZeroMode H.val H.2.isHermitian.eigenvalues r s ≤ (1/4:ℝ)^(2^K))
    {j : ℕ} (hs : j ≤ s) {ε : ℝ} (hε : ε ≤ 19/160)
    (u T : ℝ) (ht : window K ≤ T) :
    volume.real (visitSet H j ε ∩ Icc u (u+T)) ≤ (1/2:ℝ)^(2^K)*T := by
  let D : ℕ := 2^K
  let M := 204800*D
  let E := H.2.isHermitian.eigenvalues
  let Λ := fejerNonzeroBox {i : Bits K // i ≠ r} M
  let c := fejerCaptureModeCoeff M H.val E r s
  let c₀ := fejerCaptureZeroMode H.val E r s
  obtain ⟨hμ,_,hcard,hc,hdom⟩ := explicit_fejer_convolution_majorant_packetCapture.1
    (s := s) (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi r
  have hA (m) (hm : m ∈ Λ) (i) : (m i).natAbs ≤ M := by
    have hg := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hm).2 i)
    omega
  have hd : Fintype.card (Bits K) = D := by simp [Bits,D]
  have hnear := near_count hsep hd rfl hK r Λ hA
  have hT : 0 < T := (window_pos K).trans_le ht
  have hD : 3 ≤ D := (by norm_num : 3 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ K))
  have hm (t : ℝ) : (visitSet H j ε).indicator (fun _ => (1:ℝ)) t ≤
      c₀ + ∑ m ∈ Λ, tone (c m) (frequency E r m) t := by
    have h := (capture hi r hs hε t).trans (hdom _)
    simp only [mode_at_time] at h
    exact h
  have hp := pay_fourier hK rfl hcard ht
  have hδ := half_pos (margin_pos K (show 1 ≤ D by omega))
  apply (duration Λ c (frequency E r) (visit_measurable H j ε) hμ hc hm hδ hT hp u).trans
  exact mul_le_mul_of_nonneg_right (density_price hD hnear hzero) hT.le

/-- Uniformly over all moving origins on one frozen draw, every record
of this length has affordable fraction at most 2^(-D). This includes
twice the original crossing budget, with a positive error margin. -/
theorem gaussian_early_occupation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ j ≤ D/(32*(K+1)), ∀ ε ≤ (19/160:ℝ), ∀ u T : ℝ, window K ≤ T →
        volume.real (visitSet H j ε ∩ Icc u (u+T)) ≤ (1/2:ℝ)^D*T := by
  filter_upwards [gaussian_separation,gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually
    explicit_fejer_convolution_majorant_packetCapture.2,eventually_ge_atTop 17] with k hk hcap hK
  intro K D H j hj ε hε u T ht
  have hi := (hs k).injective
  let r : Bits K := fun _ => false
  exact occupation (H := H) (by dsimp only [K]; omega) hi hk r _
    (hcap.2 (isOrthoEigenBasis_hermitian H.val H.2.isHermitian) hi r) hj hε u T ht

#print axioms gaussian_early_occupation
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
