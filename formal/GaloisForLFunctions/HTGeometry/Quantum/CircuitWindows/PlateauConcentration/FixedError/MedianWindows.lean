import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.PhysicalTails
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowProfile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.BufferedAnchors
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.MedianClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.GaussianMedian
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.ConditionalGrid

/-! # Majority-scale hard windows relative to the physical orbit maximum -/

open Set Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open SharpOccupation PrescribedTimes.ResonantDraws
open private dimension_tails from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.PhysicalTails
open private volume_bits_exist from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GaussianProfile
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The near-Hilbert net bounds buffered phase occupation uniformly in the
energy basis. -/
theorem near_hilbert_buffered_bound {K d : ℕ} (hK : 64≤K)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K → Bool) ℂ) :
    (2:ℝ)^(31*(2^K/64))*volume.real (projectiveContinuousCircuitCaptureTarget e V
      (nearHilbertContinuousCircuitBudget K) (3/20)) ≤ 1 := by
  let A := projectiveContinuousCircuitCaptureTarget e V (nearHilbertContinuousCircuitBudget K) (3/20)
  have h := EmptyVisitFlux.Subdivisions.PositiveBudget.conditional_half_grid hK e V
    (fun _ : Unit => (0 : Fin d → UnitAddCircle)) univ MeasurableSet.univ
  have hU : (⋃ _ : Unit, A) = A := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx,fun hx => ⟨(),hx⟩⟩
  change (2:ℝ)^(31*(2^K/64))*volume.real A ≤ 1
  rw [←hU]
  simpa [A] using h

private theorem near_hilbert_half {K d : ℕ} (hK : 64≤K)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K → Bool) ℂ) :
    volume.real (projectiveContinuousCircuitCaptureTarget e V
      (nearHilbertContinuousCircuitBudget K) (3/20)) ≤ 1/2 := by
  let A := projectiveContinuousCircuitCaptureTarget e V (nearHilbertContinuousCircuitBudget K) (3/20)
  have hA := near_hilbert_buffered_bound hK e V
  have hd : 64 ≤ (2:ℕ)^K := (by norm_num : 64 ≤ (2:ℕ)^6).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 1 ≤ 31*(2^K/64) := by omega
  have hp : (2:ℝ) ≤ (2:ℝ)^(31*(2^K/64)) := calc
    _ = (2:ℝ)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he
  linarith only [hA,mul_le_mul_of_nonneg_right hp (measureReal_nonneg (μ:=volume) (s:=A))]

private theorem physical_buffered_price {K d s : ℕ} (hK : 2≤K)
    (e : (Fin K→Bool)≃Fin (d+1)) (H : selfAdjoint (Register K))
    (hp : 1/2 < volume.real (projectiveContinuousCircuitCaptureTarget e
      (hermitianEigenbasisUnitary H.2.isHermitian) s bufferedError)) {g : ℝ} (hg : 0<g)
    {b : ℕ} (hsim : ∀ t : ℝ, |t|≤resolvingWindow g →
        HasProjectiveCircuitApproximation K (1/100000) b (unitaryEvolution H.val t)) (t : ℝ) :
    let B := unresolvedCount H.2.isHermitian.eigenvalues g*(35*2^K)+b
    HasProjectiveCircuitApproximation K (1/10) (localizedBudget K (B+4*s+B)) (unitaryEvolution H.val t) := by
  intro B
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  obtain ⟨S,F,hS,ha,hsep⟩ := retuned_levels H.2.isHermitian.eigenvalues hg
  let J := fromLevels V F
  have hs (u : ℝ) (hu : |u|≤resolvingWindow g) :
      HasProjectiveCircuitApproximation K (1/100000) (S.card*(35*2^K)+b) (unitaryEvolution J.val u) :=
    retuned_date hK H S F ha u _ (hsim u hu)
  obtain ⟨hanc,hcap,hμ⟩ := buffered_errors e V hp
  have h := moment_clock hK e V J F rfl hg hsep hs hanc hcap hμ
  rw [hS,show (s+s)+(s+s)=4*s by omega] at h
  apply (physical_circuit_approximation_iff_spectral_capture e H _ _ t).mpr
  exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr (h _)

/-- A half-mass hard tier puts the mean within one concentration width on
its lower side. Every further discount has a Gaussian left-tail bound. -/
private theorem minority_tail {K d s j : ℕ} (hK : 2 ≤ K) (hd : 0<d)
    (e : (Fin K→Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K→Bool) ℂ)
    {ε u : ℝ} (hε : 0≤ε) (hu : 0≤u)
    (hh : volume.real (projectiveContinuousCircuitCaptureTarget e V j ε) ≤ 1/2)
    (hgap : (s:ℝ)+(1+u)*Real.sqrt d*((35*2^K:ℕ):ℝ) ≤ j) :
    volume.real (projectiveContinuousCircuitCaptureTarget e V s ε) ≤ Real.exp (-(2*u^2)) := by
  let L := ((35*2^K:ℕ):ℝ)
  let A := Real.sqrt d*L
  let m := PhaseFluctuations.meanCost hK e V hε
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hL : 0<L := by dsimp only [L]; positivity
  have hA : 0≤A := mul_nonneg (Real.sqrt_nonneg _) hL.le
  have he (v : ℝ) : -(v*A)^2/(2*((d:ℝ)*(L/2)^2)) = -(2*v^2) := by
    dsimp only [A]
    rw [show (v*(Real.sqrt d*L))^2 = v^2*(Real.sqrt d)^2*L^2 by ring,Real.sq_sqrt hd'.le]
    field_simp [hL.ne',hd'.ne']
  have hmean : (j:ℝ)-A < m := by
    by_contra! hb
    have h := (dimension_tails hK e V hε hA j).2 (by change m+A≤_; linarith only [hb])
    change 1-_ ≤ Real.exp (-A^2/(2*((d:ℝ)*(L/2)^2))) at h
    rw [show -A^2/(2*((d:ℝ)*(L/2)^2)) = -(2*1^2) by simpa only [one_mul] using he 1] at h
    norm_num only [one_pow,mul_one] at h
    have hlo : (2:ℝ)<Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
    rw [Real.exp_neg] at h
    have hsmall : (Real.exp 2)⁻¹ < 1/2 := by
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt two_pos hlo
    linarith only [h,hh,hsmall]
  have hs : (s:ℝ)+u*A ≤ m := by
    change (s:ℝ)+(1+u)*Real.sqrt d*L≤j at hgap
    change (j:ℝ)-Real.sqrt d*L < m at hmean
    dsimp only [A]
    linarith only [hgap,hmean]
  have h := (dimension_tails hK e V hε (mul_nonneg hu hA) s).1 hs
  exact h.trans_eq (congrArg Real.exp (he u))

/-- The actual maximum at one tenth and the measured resolving price force
an absolute hard-window fraction at an explicit radius. The same lower bound
always holds at the discounted near-Hilbert budget. -/
theorem gaussian_maximum_median_windows :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let B (g : ℝ) := unresolvedCount H.2.isHermitian.eigenvalues g * L +
        windowGateBound K (resolvingWindow g)
      let R := 2*(1/100000)/(1+circuitHamiltonianSpectralWidth H)
      ∃ m > P, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ j : ℕ, (j ≤ P ∨ ∃ g > (0:ℝ), localizedBudget K (B g+4*j+B g) < m) →
          (∀ s r : ℕ, r < d → s+r*L ≤ j →
            hardWindowFractionLower H s R ((1/2:ℝ)^(((d-r:ℕ):ℝ)/(d:ℝ)))) ∧
          ∀ s : ℕ, ∀ u ≥ (0:ℝ), (s:ℝ)+(1+u)*Real.sqrt d*(L:ℝ) ≤ j →
            hardWindowFractionLower H s R (1-Real.exp (-(2*u^2))) := by
  filter_upwards [gaussian_pauli_prefix_maximum_and_occupation_quantiles,gaussian_window_tiers,
    LocalPatches.gaussian_binary_precision_compiler] with ω hmax htiers hsim
  filter_upwards [hmax,(tendsto_add_atTop_nat 1).eventually hsim,eventually_ge_atTop 64] with k hk hs h64
  intro K d L H P B R
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  have hK : 2≤K := by dsimp [K]; omega
  obtain ⟨m,hP,hm,_⟩ := hk (1/10) (by constructor <;> norm_num)
  refine ⟨m,hP,hm,?_⟩
  intro j hbudget
  let M := affordablePhaseMass k j bufferedError ω
  have hhalf : M ≤ 1/2 := by
    rcases hbudget with hj | ⟨g,hg,hpr⟩
    · apply le_trans (measureReal_mono (μ:=volume) (s₂:=projectiveContinuousCircuitCaptureTarget e V P (3/20)) ?_)
        (near_hilbert_half (by dsimp [K]; omega) e V)
      intro x hx
      obtain ⟨z,hz,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff e V j bufferedError x).mp hx
      exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
        ⟨z,hz,C,hC.trans hj,hfit.trans (by norm_num [bufferedError])⟩
    · by_contra! hmajor
      let T := resolvingWindow g
      let n := volumeBits K T
      obtain ⟨hn,hvol⟩ := Nat.find_spec (volume_bits_exist K T)
      have hdate (t : ℝ) (ht : |t|≤T) :
          HasProjectiveCircuitApproximation K (1/100000) (windowGateBound K T) (unitaryEvolution H.val t) := by
        have hsize : (K:ℝ)*(1+|t|)≤K*(1+T) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Nat.cast_nonneg K)
        have hv := (mul_le_mul_of_nonneg_left hsize (show 0≤(2:ℝ)^17 by positivity)).trans hvol
        obtain ⟨i,hi,hi'⟩ := hs t 17 n hn hv
        apply LocalPatches.approx_enlarge hi (by norm_num)
        exact Nat.le_floor (hi'.trans (mul_le_mul_of_nonneg_right hsize (by positivity)))
      obtain ⟨_,w,_,hw,hv⟩ := hm.2
      obtain ⟨t,_,ht⟩ := hv 0
      obtain ⟨z,hz,C,hC,hfit⟩ := physical_buffered_price hK e H hmajor hg hdate t
      exact hpr.not_ge ((ht t ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ z hz C hfit).trans hC)
  constructor
  · intro s r hr hj
    have htail : 1/2 ≤ 1-M := by linarith only [hhalf]
    have hwin := (htiers k j).1 (1/100000) (by norm_num) s r hr hj
    intro o γ hγ
    exact hwin o γ (hγ.trans_le (Real.rpow_le_rpow (by norm_num) htail
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  · intro s u hu hgap
    have hd : 0<d := by
      dsimp only [d]
      have hpow := Nat.lt_two_pow_self (n:=K)
      omega
    have hbound := minority_tail hK hd e V (by norm_num [bufferedError]) hu hhalf hgap
    have hwin := (htiers k s).1 (1/100000) (by norm_num) s 0 hd (by simp)
    have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    change hardWindowFractionLower H s R ((1-affordablePhaseMass k s bufferedError ω)^(((d-0:ℕ):ℝ)/(d:ℝ))) at hwin
    rw [Nat.sub_zero,div_self hd',Real.rpow_one] at hwin
    intro o γ hγ
    exact hwin o γ (hγ.trans_le (sub_le_sub_left hbound 1))

#print axioms gaussian_maximum_median_windows
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
