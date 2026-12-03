import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.VaughanEntanglementAndZetaFreeBandwidthPhaseDiagram
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout.Certification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter.Resolution
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SignedPartialSumClassificationAndReflectedSieve
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2HighTransportAndZeroFree
import GaloisForLFunctions.RHTower.ZetaRealStrip
import GaloisForLFunctions.RHTower.RiemannGaussian.RiemannXiSuzukiPositiveCriticalStripEtaDerivative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fixed-Clock Smooth-Wavepacket Ruler Rigidity, Polynomial Excess Phase-Blindness, and the Coherent Affine Energy-Trace Derivative Law

This module establishes five unconditional theorems resolving the structural boundary between
oscillatory smoothing and zero-width rigidity on fixed compact clock intervals, and between
phase-blind polynomial occupation readouts and phase-coherent adjacent-shell differential traces
across all heights:

1. **Unconditional `ζ`-free arbitrary-logarithmic-power cancellation of unshifted fixed-interval
   wavepackets (`wavepacket_prime_phase_ibp_bound`,
   `zetaFree_unshifted_wavepacket_bornCoefficient_all_log_powers`,
   `zetaFree_unshifted_smoothWavepacket_bornCoefficient_log_pow_tendsto_zero`)**:
   - On any fixed compact clock interval `[t₁, t₂]` (`t₁ < t₂`) and nonzero mode `k₀ ∈ ℤ \ {0}`,
     while `‖bornCoefficient σ t k₀ N‖` converges pointwise (`t ≠ 0`) and in unsigned `L¹([t₁, t₂])`
     to a strictly positive Lorentzian limit, signed integration against any `C^m` wavepacket `φ`
     with `tsupport φ ⊆ (t₁, t₂)` cancels every logarithmic power `O((log(N + 2))^{-m})` (`m ≥ 1`)
     **without subtracting any smooth prime model and without invoking `riemannZeta`, `zeroReSup`,
     or PNT**.

2. **Sobolev-`C^r` and purely distributional smooth-wavepacket `IsRuler` rigidity on fixed
   `[t₁, t₂] ⊂ ℝ \ {0}` (`SmoothWavepacketClockWidthReading`, `DistributionalClockWidthReading`,
   `zeroReSup_le_one_sub_of_smoothWavepacket`, `zeroReSup_le_one_sub_of_distributionalClock`,
   `isRuler_smoothWavepacketClockWidthReading`, `isRuler_distributionalClockWidthReading`,
   `distributionalClockWidthReading_zero_iff_riemannHypothesis`,
   `distributionalClockWidthReading_stage2_seed`)**:
   - Even when unsigned norms are replaced by signed pairings `∫_{t₁}^{t₂} φ(t) E_t(N) dt` against
     smooth test functions `φ ∈ C_c^∞((t₁, t₂))` with an individual constant `C_φ > 0` per test
     function and measurable bounded shift `‖c₁(t)‖ ≤ B`, power decay `O_φ((N + 2)^{-α})` across
     `0 < α < 1 / 2 - β` remains an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`.
   - Consequently, at `β = 0` (`∀ 0 < α < 1 / 2`) both wavepacket readings are unconditionally
     equivalent to `RiemannHypothesis`, and unconditionally hold at the Stage-2 seed
     `β = 59987 / 160000` (`∀ 0 < α < 20013 / 160000`).

3. **Vertical phase-blindness, real-axis non-zero indistinguishability, and exact excess-vanishing
   equivalence (`surviving_homogeneous_eq_ofReal_re`, `excess_eq_ofReal_re`,
   `real_strip_zeta_ne_zero_and_strict_excess_floor`,
   `no_occupation_predicate_separates_offLine_zeros`,
   `zeta_zero_forces_excess_zero_iff_zeta_ne_zero_and_strictWitness`,
   `forall_strip_zeta_zero_forces_excess_zero_iff_riemannHypothesis`)**:
   - `OccupationRefinement.EnergyTomography.surviving (homogeneous s) t` and
     `PolynomialReadout.excess b t P s` depend on `s` exclusively through `Re s`.
   - Along every off-line vertical line `Re s = σ ∈ (0, 1) \ {1 / 2}`, the real anchor `s = σ`
     satisfies `riemannZeta σ ≠ 0` unconditionally while sharing the identical surviving occupation
     profile and nonzero energy excess `|excess b t Q (σ + i γ)| ≥ κ min(1, |2σ - 1|) > 0`.
   - Pointwise on `0 < Re s < 1 / 2`, `(riemannZeta s = 0 → excess b t Q s = 0)` is equivalent to
     `riemannZeta s ≠ 0` and to `HasStrictPrimeGasWitness s hs₀ L_hor`; globally on `OpenStrip` it
     is equivalent to `RiemannHypothesis`.

4. **Unconditional Stage-2 + height-`184` strict Prime-Gas witness and excess-discharge upgrade
   (`hasStrictPrimeGasWitness_and_excess_discharge_stage2_and_height184`)**:
   - Strictly extends unconditional `HasStrictPrimeGasWitness` and vacuous excess vanishing from
     `0 < Re s < 20011 / 160000` to the full union domain
     `0 < Re s < 1 / 2 ∧ (Re s < 20013 / 160000 ∨ |Im s| ≤ 184)` (and by functional reflection to
     `1 / 2 < Re s < 1 ∧ (139987 / 160000 < Re s ∨ |Im s| ≤ 184)`).

5. **Coherent affine energy-trace differential decomposition and height-uniform multiple-zero
   nonvanishing law (`oddLogShiftSeries`, `adjacentEnergy_trace_X_eq_zeta_deriv_plus_shift`,
   `adjacentEnergy_trace_affine_eq_at_strip_zero`, `re_oddLogShiftSeries_gt_one_fortieth`,
   `affine_energy_trace_ne_zero_at_multiple_zero`,
   `affine_energy_trace_zero_forces_simple_zero_deriv_floor`)**:
   - Retaining phase coherence in `AdjacentEnergyFilter.trace` gives on `Re s > 0`, `s ≠ 1`:
     `trace X s = -(log 2) ζ(s) - (1 - 2 · 2^{-s}) ζ'(s) + R₁(s)`, where
     `R₁(s) = ∑'_{k=0}^∞ log((2k + 2)/(2k + 1)) (2k + 1)^{-s}` satisfies `Re R₁(s) > 1 / 40`
     uniformly across **all** heights `Im s ∈ ℝ` on `Re s ≥ 1 / 2`.
   - Unlike `perturb_at_zeros` (whose filter `1 + δ Q_T²` depends on a bounded height cutoff `T`),
     for every fixed nonconstant affine filter `c + a X` (`a ≠ 0`), `trace (C c + C a * X)` is
     nonzero at **every** multiple zero of `riemannZeta` in `1 / 2 ≤ Re ρ < 1` at arbitrary height,
     and any zero in `1 / 2 ≤ Re ρ < 1` with `trace (C c + C a * X) ρ = 0` is simple with
     `‖deriv riemannZeta ρ‖ > 1 / 100`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

open Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.HTGeometry
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Section 1: Unconditional `ζ`-Free Arbitrary-Logarithmic-Power Cancellation of Unshifted Fixed-Interval Wavepackets -/

private theorem tsupport_deriv_subset_of_contDiff {φ : ℝ → ℂ} :
    tsupport (deriv φ) ⊆ tsupport φ := by
  intro x hx
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    rw [notMem_tsupport_iff_eventuallyEq] at hnot
    exact hnot
  have hd_zero : deriv φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hzero.deriv] with y hy
    simpa using hy
  exact (notMem_tsupport_iff_eventuallyEq.mpr hd_zero) hx

private theorem apply_eq_zero_of_notMem_tsupport {φ : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport φ) :
    φ x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

private theorem iteratedDeriv_eq_zero_of_notMem_tsupport (j : ℕ) {φ : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ tsupport φ) :
    iteratedDeriv j φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  rw [hzero.iteratedDeriv_eq j]
  induction j with
  | zero => simp
  | succ k _ => simp

private theorem wavepacket_exp_ibp_step {t₁ t₂ ξ : ℝ} (hξ : ξ ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (h1 : f t₁ = 0) (h2 : f t₂ = 0) :
    (∫ t in t₁..t₂, f t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)) =
      (-(1 / ((ξ : ℂ) * Complex.I))) *
        ∫ t in t₁..t₂, deriv f t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
  have hc_ne : (ξ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ) Complex.I_ne_zero
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let E_exp : ℝ → ℂ := fun t => Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)
  have hE_cont : Continuous E_exp := by dsimp only [E_exp]; fun_prop
  have hE_deriv : ∀ t : ℝ, HasDerivAt E_exp (((ξ : ℂ) * Complex.I) * E_exp t) t := by
    intro t
    have hid_c : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => ((x * ξ : ℝ) : ℂ) * Complex.I)
        ((ξ : ℂ) * Complex.I) t := by
      have h1' := (hid_c.mul_const (ξ : ℂ)).mul_const Complex.I
      refine (h1'.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by ring)
      push_cast; ring
    exact hlin.cexp.congr_deriv (by dsimp only [E_exp]; ring)
  let G : ℝ → ℂ := fun t => (f t / ((ξ : ℂ) * Complex.I)) * E_exp t
  have hG_deriv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt G
        ((deriv f t / ((ξ : ℂ) * Complex.I)) * E_exp t + f t * E_exp t) t := by
    intro t _
    have hd1 := ((hf_diff t).hasDerivAt.div_const ((ξ : ℂ) * Complex.I)).mul (hE_deriv t)
    refine hd1.congr_deriv ?_
    field_simp [hc_ne, Complex.ofReal_ne_zero.mpr hξ]
  have hI1 : IntervalIntegrable (fun t : ℝ => (deriv f t / ((ξ : ℂ) * Complex.I)) * E_exp t)
      volume t₁ t₂ :=
    ((hf'_cont.div_const _).mul hE_cont).intervalIntegrable t₁ t₂
  have hI2 : IntervalIntegrable (fun t : ℝ => f t * E_exp t) volume t₁ t₂ :=
    (hf.continuous.mul hE_cont).intervalIntegrable t₁ t₂
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2] at hftc
  have hdiv_int : (∫ t in t₁..t₂, (deriv f t / ((ξ : ℂ) * Complex.I)) * E_exp t) =
      (1 / ((ξ : ℂ) * Complex.I)) * ∫ t in t₁..t₂, deriv f t * E_exp t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hG_sub : G t₂ - G t₁ = 0 := by
    dsimp only [G]; simp only [h1, h2, zero_div, zero_mul, sub_zero]
  rw [hdiv_int, hG_sub] at hftc
  dsimp only [E_exp] at hftc ⊢
  linear_combination hftc

private theorem wavepacket_exp_ibp_iter (m : ℕ) {t₁ t₂ ξ : ℝ} (_ht : t₁ < t₂) (hξ : ξ ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ m φ) (hsupp : tsupport φ ⊆ Set.Ioo t₁ t₂) :
    (∫ t in t₁..t₂, φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)) =
      (-(1 / ((ξ : ℂ) * Complex.I))) ^ m *
        ∫ t in t₁..t₂, iteratedDeriv m φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
  induction m generalizing φ with
  | zero => simp
  | succ k ih =>
    have hφ1_and_k : ContDiff ℝ 1 φ ∧ ContDiff ℝ k (deriv φ) := by
      rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hφ
      exact ⟨contDiff_one_iff_deriv.mpr ⟨hφ.1, hφ.2.2.continuous⟩, hφ.2.2⟩
    have ht1_not : t₁ ∉ tsupport φ := fun h => (Set.mem_Ioo.mp (hsupp h)).1.ne rfl
    have ht2_not : t₂ ∉ tsupport φ := fun h => (Set.mem_Ioo.mp (hsupp h)).2.ne rfl
    have hstep := wavepacket_exp_ibp_step hξ hφ1_and_k.1
      (apply_eq_zero_of_notMem_tsupport ht1_not)
      (apply_eq_zero_of_notMem_tsupport ht2_not)
    have hsupp' : tsupport (deriv φ) ⊆ Set.Ioo t₁ t₂ :=
      tsupport_deriv_subset_of_contDiff.trans hsupp
    rw [hstep, ih hφ1_and_k.2 hsupp', pow_succ']
    have hcongr : (∫ t in t₁..t₂,
        iteratedDeriv k (deriv φ) t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)) =
        ∫ t in t₁..t₂,
          iteratedDeriv (k + 1) φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun t _ => by rw [iteratedDeriv_succ']
    rw [hcongr, mul_assoc]

/-- **`m`-fold oscillatory integration-by-parts bound on a fixed clock interval:**
for every `t₁ < t₂`, nonzero mode `k₀ ∈ ℤ \ {0}`, smoothness order `m : ℕ`, test wavepacket
`φ : ℝ → ℂ` with `ContDiff ℝ m φ` and `tsupport φ ⊆ (t₁, t₂)`, and integer `p ≥ 2`:
`‖∫_{t₁}^{t₂} φ(t) (phase t p)^{-k₀} dt‖ ≤ (∫_{t₁}^{t₂} ‖iteratedDeriv m φ t‖ dt) / (|k₀| log p)^m`. -/
theorem wavepacket_prime_phase_ibp_bound
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (m : ℕ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ m φ) (hsupp : tsupport φ ⊆ Set.Ioo t₁ t₂)
    {p : ℕ} (hp2 : 2 ≤ p) :
    ‖∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀)‖ ≤
      (∫ t in t₁..t₂, ‖iteratedDeriv m φ t‖) / (|(k₀ : ℝ)| * Real.log (p : ℝ)) ^ m := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set ξ : ℝ := (k₀ : ℝ) * Real.log (p : ℝ) with hξ_def
  have hξ_ne : ξ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk₀) hlog_pos.ne'
  have hphase_eq : ∀ t : ℝ,
      (phase t p : ℂ) ^ (-k₀) = Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; dsimp only [ξ]; push_cast; ring
  have hcongr : (∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀)) =
      ∫ t in t₁..t₂, φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun t _ => by rw [hphase_eq t]
  rw [hcongr, wavepacket_exp_ibp_iter m ht hξ_ne hφ hsupp, norm_mul, norm_pow, norm_neg,
    norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have habs_ξ : |ξ| = |(k₀ : ℝ)| * Real.log (p : ℝ) := by
    dsimp only [ξ]; rw [abs_mul, abs_of_pos hlog_pos]
  rw [habs_ξ, one_div_pow]
  have hcont_m : Continuous (iteratedDeriv m φ) := hφ.continuous_iteratedDeriv m le_rfl
  have hI_norm : IntervalIntegrable (fun t : ℝ => ‖iteratedDeriv m φ t‖) volume t₁ t₂ :=
    hcont_m.norm.intervalIntegrable t₁ t₂
  have hI_prod : IntervalIntegrable
      (fun t : ℝ => ‖iteratedDeriv m φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)‖)
      volume t₁ t₂ :=
    (hcont_m.mul (by fun_prop)).norm.intervalIntegrable t₁ t₂
  have hint_le : ‖∫ t in t₁..t₂,
      iteratedDeriv m φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)‖ ≤
      ∫ t in t₁..t₂, ‖iteratedDeriv m φ t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
    refine intervalIntegral.integral_mono_on ht.le hI_prod hI_norm fun t _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc (1 / (|(k₀ : ℝ)| * Real.log (p : ℝ)) ^ m) *
        ‖∫ t in t₁..t₂, iteratedDeriv m φ t * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)‖
      ≤ (1 / (|(k₀ : ℝ)| * Real.log (p : ℝ)) ^ m) * ∫ t in t₁..t₂, ‖iteratedDeriv m φ t‖ :=
        mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr (pow_nonneg (by positivity) m))
    _ = (∫ t in t₁..t₂, ‖iteratedDeriv m φ t‖) / (|(k₀ : ℝ)| * Real.log (p : ℝ)) ^ m :=
        one_div_mul_eq_div _ _

private theorem sum_Icc_one_rpow_neg_two_sigma_le {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {M : ℕ} (hM1 : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(2 * σ)) ≤
      (M : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha_le1 : a ≤ 1 := by linarith only [ha_def, _hσ0]
  rcases eq_or_lt_of_le hM1 with rfl | hM_gt1
  · rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, Real.one_rpow]
    exact (le_div_iff₀ ha0).mpr (by linarith only [ha_le1])
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ico 2 (M + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hstep : ∀ n ∈ Finset.Ico 2 (M + 1),
        (n : ℝ) ^ (-(2 * σ)) ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (a - 1) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hn1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_n
      have hm := intervalIntegral.integral_mono_on hle_n
        (intervalIntegrable_const (c := (n : ℝ) ^ (-(2 * σ)))) hint fun u hu => by
          rw [show a - 1 = -(2 * σ) by linarith only [ha_def]]
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hu.1) hu.2 (by linarith only [_hσ0])
      simpa only [intervalIntegral.integral_const,
        show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
        one_smul] using hm
    have hadj : ∀ K : ℕ, 2 ≤ K →
        (∑ n ∈ Finset.Ico 2 K, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (a - 1)) =
          ∫ u in (1 : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (a - 1) := by
      intro K hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      induction d with
      | zero => simp [intervalIntegral.integral_same]
      | succ d ih =>
        have h2d : 2 ≤ 2 + d := by omega
        rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Finset.sum_Ico_succ_top h2d, ih h2d]
        have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume (1 : ℝ) ((2 + d - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : 1 ≤ 2 + d - 1))
        have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume
            ((2 + d - 1 : ℕ) : ℝ) ((2 + d : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by have : (1 : ℝ) ≤ ((2 + d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + d - 1)
                       linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : 2 + d - 1 ≤ 2 + d))
        rw [show (2 + d + 1 - 1 : ℕ) = 2 + d by omega]
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hle_M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hint_M : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 1 (M : ℝ) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_M
    have hd_M : ∀ u ∈ Set.uIcc 1 (M : ℝ), HasDerivAt (fun y : ℝ => y ^ a / a) (u ^ (a - 1)) u := by
      intro u hu; rw [Set.uIcc_of_le hle_M] at hu
      have hu0 : 0 < u := by linarith only [hu.1]
      exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')).div_const a).congr_deriv
        (mul_div_cancel_left₀ _ ha0.ne')
    have hval_M := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_M hint_M
    rw [Real.one_rpow] at hval_M
    have hsum_le : ∑ n ∈ Finset.Ico 2 (M + 1), (n : ℝ) ^ (-(2 * σ)) ≤
        (M : ℝ) ^ a / a - 1 / a := by
      have h1 := (Finset.sum_le_sum hstep).trans_eq (hadj (M + 1) (by omega))
      rwa [show (M + 1 - 1 : ℕ) = M by omega, hval_M] at h1
    have h1_le_div : 1 ≤ 1 / a := (le_div_iff₀ ha0).mpr (by linarith only [ha_le1])
    linarith only [hsum_le, h1_le_div]

/-- **Unconditional `ζ`-free all-logarithmic-power cancellation of unshifted fixed-interval
wavepackets:**
for every `0 < σ < 1 / 2`, compact clock interval `[t₁, t₂]` (`t₁ < t₂`), nonzero mode `k₀ ≠ 0`,
smoothness order `m : ℕ`, and `φ : ℝ → ℂ` with `ContDiff ℝ m φ` and `tsupport φ ⊆ (t₁, t₂)`,
there exists `C > 0` — proved **without subtracting `smoothBornCoefficient` and without invoking
`riemannZeta`, `zeroReSup`, or PNT** — such that for all `N : ℕ`:
`(log(N + 2))^m · ‖∫_{t₁}^{t₂} φ(t) · bornCoefficient σ t k₀ N dt‖ ≤ C`. -/
theorem zetaFree_unshifted_wavepacket_bornCoefficient_all_log_powers
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (m : ℕ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ m φ) (hsupp : tsupport φ ⊆ Set.Ioo t₁ t₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ,
        (Real.log ((N + 2 : ℕ) : ℝ)) ^ m *
          ‖∫ t in t₁..t₂, φ t * bornCoefficient σ t k₀ N‖ ≤ C := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set I_φ : ℝ := ∫ t in t₁..t₂, ‖iteratedDeriv m φ t‖
  have hI_φ_nn : 0 ≤ I_φ :=
    intervalIntegral.integral_nonneg ht.le fun t _ => norm_nonneg _
  obtain ⟨_, _, hbm_cheb⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hpow_log_lim : Tendsto (fun N : ℕ =>
      (Real.log (xseq N)) ^ (m + 1) / (xseq N) ^ (a / 2)) atTop (𝓝 0) := by
    have h0 := ((isLittleO_log_rpow_atTop (half_pos (div_pos ha0 (by positivity : (0 : ℝ) < m + 1)))).tendsto_div_nhds_zero).comp hx_top
    -- Direct elementary bound `log x ≤ x^δ / δ` with `δ = (a / 2) / (m + 2)`.
    clear h0
    set δ : ℝ := (a / 2) / ((m + 2 : ℕ) : ℝ)
    have hδ_pos : 0 < δ := div_pos (half_pos ha0) (by positivity)
    have hrem_pos : 0 < a / 2 - ((m + 1 : ℕ) : ℝ) * δ := by
      dsimp only [δ]
      have hm_lt : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 < m + 2)
      have hdiv_lt : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr hm_lt
      nlinarith only [ha0, hdiv_lt,
        show ((m + 1 : ℕ) : ℝ) * ((a / 2) / ((m + 2 : ℕ) : ℝ)) =
          (a / 2) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) by ring]
    have hmaj : Tendsto (fun N : ℕ =>
        (1 / δ) ^ (m + 1) * (xseq N) ^ (-(a / 2 - ((m + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop hrem_pos).comp hx_top).const_mul ((1 / δ) ^ (m + 1))
      rwa [mul_zero] at hm
    refine squeeze_zero' (Eventually.of_forall fun N =>
      div_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ N + 2))) _)
        (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _)) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with N _
    have hx1 : 1 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ N + 2)
    have hx_pos : 0 < xseq N := lt_of_lt_of_le zero_lt_one hx1
    have hlg_le : Real.log (xseq N) ≤ (1 / δ) * (xseq N) ^ δ := by
      have hb := Real.log_le_rpow_div hx_pos.le hδ_pos
      linarith only [hb, one_div_mul_eq_div δ ((xseq N) ^ δ)]
    have hpow_le : (Real.log (xseq N)) ^ (m + 1) ≤
        (1 / δ) ^ (m + 1) * (xseq N) ^ (((m + 1 : ℕ) : ℝ) * δ) := by
      calc (Real.log (xseq N)) ^ (m + 1)
          ≤ ((1 / δ) * (xseq N) ^ δ) ^ (m + 1) :=
            pow_le_pow_left₀ (Real.log_nonneg hx1) hlg_le (m + 1)
        _ = (1 / δ) ^ (m + 1) * ((xseq N) ^ δ) ^ (m + 1) := mul_pow _ _ _
        _ = (1 / δ) ^ (m + 1) * (xseq N) ^ (((m + 1 : ℕ) : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((xseq N) ^ δ) (m + 1), ← Real.rpow_mul hx_pos.le,
              mul_comm δ ((m + 1 : ℕ) : ℝ)]
    calc (Real.log (xseq N)) ^ (m + 1) / (xseq N) ^ (a / 2)
        ≤ ((1 / δ) ^ (m + 1) * (xseq N) ^ (((m + 1 : ℕ) : ℝ) * δ)) / (xseq N) ^ (a / 2) :=
          div_le_div_of_nonneg_right hpow_le (Real.rpow_nonneg hx_pos.le _)
      _ = (1 / δ) ^ (m + 1) * ((xseq N) ^ (((m + 1 : ℕ) : ℝ) * δ) * (xseq N) ^ (-(a / 2))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]; ring
      _ = (1 / δ) ^ (m + 1) * (xseq N) ^ (-(a / 2 - ((m + 1 : ℕ) : ℝ) * δ)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hev_N : ∀ᶠ N : ℕ in atTop,
      400000000 ≤ N ∧ (Real.log (xseq N)) ^ (m + 1) / (xseq N) ^ (a / 2) ≤ 1 :=
    (eventually_ge_atTop 400000000).and (hpow_log_lim.eventually (Iic_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hev_N
  obtain ⟨N₀, hN₀⟩ := hev_N
  set C_tail : ℝ := (I_φ / |(k₀ : ℝ)| ^ m) * (8 / (a * (Real.log 2) ^ m) + (2 : ℝ) ^ m) + 1
  set M_φ : ℝ := ∫ t in t₁..t₂, ‖φ t‖
  have hM_φ_nn : 0 ≤ M_φ := intervalIntegral.integral_nonneg ht.le fun t _ => norm_nonneg _
  let head_term : ℕ → ℝ := fun k => (Real.log (xseq k)) ^ m * M_φ
  set C_all : ℝ := C_tail + ∑ k ∈ Finset.range N₀, head_term k
  refine ⟨C_all, by
    dsimp only [C_all, C_tail]
    have h1 : 0 ≤ ∑ k ∈ Finset.range N₀, head_term k := Finset.sum_nonneg fun k _ => by
      dsimp only [head_term]
      exact mul_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ k + 2))) m) hM_φ_nn
    positivity, fun N => ?_⟩
  by_cases hN_ge : N₀ ≤ N
  · obtain ⟨hN_cheb, hlog_ratio_le1⟩ := hN₀ N hN_ge
    have hx_ge : (400000002 : ℝ) ≤ xseq N := by
      dsimp only [xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
    have hx_pos : 0 < xseq N := by linarith only [hx_ge]
    have hx1 : 1 < xseq N := by linarith only [hx_ge]
    have hlogx_pos : 0 < Real.log (xseq N) := Real.log_pos hx1
    have hbm_lo : (1 / 8) * (xseq N) ^ a / Real.log (xseq N) ≤ bornMass σ N :=
      (hbm_cheb N hN_cheb).1
    have hbm_pos : 0 < bornMass σ N :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos a)) hlogx_pos) hbm_lo
    -- Exchange finite sum `primes N` and `∫_{t₁}^{t₂}`.
    have hint_exch : (∫ t in t₁..t₂, φ t * bornCoefficient σ t k₀ N) =
        (1 / (bornMass σ N : ℂ)) *
          ∑ p ∈ primes N, (bornWeight σ p : ℂ) *
            ∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀) := by
      have hcongr : (fun t : ℝ => φ t * bornCoefficient σ t k₀ N) =
          fun t : ℝ => (1 / (bornMass σ N : ℂ)) *
            ∑ p ∈ primes N, (bornWeight σ p : ℂ) * (φ t * (phase t p : ℂ) ^ (-k₀)) := by
        ext t
        have hb_ne : (bornMass σ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm_pos.ne'
        rw [bornCoefficient_eq_sum]
        field_simp [hb_ne]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun p _ => by
          have hp_cont : Continuous (fun t : ℝ => (phase t p : ℂ) ^ (-k₀)) := by
            have hf : (fun t : ℝ => (phase t p : ℂ) ^ (-k₀)) =
                fun t : ℝ => Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
              ext t; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
            rw [hf]; fun_prop
          exact ((hφ.continuous.mul hp_cont).const_mul _).intervalIntegrable t₁ t₂]
      congr 1
      exact Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
    rw [hint_exch, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
    have hsum_ibp : ‖∑ p ∈ primes N, (bornWeight σ p : ℂ) *
        ∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀)‖ ≤
        (I_φ / |(k₀ : ℝ)| ^ m) *
          ∑ p ∈ primes N, bornWeight σ p / (Real.log (p : ℝ)) ^ m := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.mem_primesBelow.mp hp).2.two_le
      have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn]
      have hibp := wavepacket_prime_phase_ibp_bound ht hk₀ m hφ hsupp hp2
      rw [mul_pow] at hibp
      calc bornWeight σ p * ‖∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀)‖
          ≤ bornWeight σ p * (I_φ / (|(k₀ : ℝ)| ^ m * (Real.log (p : ℝ)) ^ m)) :=
            mul_le_mul_of_nonneg_left hibp hbw_nn
        _ = (I_φ / |(k₀ : ℝ)| ^ m) * (bornWeight σ p / (Real.log (p : ℝ)) ^ m) := by ring
    -- Split `primes N` at `⌊√(xseq N)⌋₊`.
    set P_sq : ℕ := ⌊Real.sqrt (xseq N)⌋₊
    have hP_sq_ge1 : 1 ≤ P_sq := Nat.le_floor <| by
      rw [Nat.cast_one, show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt hx1.le
    have hP_sq_le : (P_sq : ℝ) ≤ Real.sqrt (xseq N) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsplit_pr : (∑ p ∈ primes N, bornWeight σ p / (Real.log (p : ℝ)) ^ m) =
        (∑ p ∈ (primes N).filter (fun p => p ≤ P_sq), bornWeight σ p / (Real.log (p : ℝ)) ^ m) +
          ∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)), bornWeight σ p / (Real.log (p : ℝ)) ^ m :=
      (Finset.sum_filter_add_sum_filter_not (primes N) (fun p => p ≤ P_sq) _).symm
    have hlow_pr : (∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
        bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N ≤
        (8 / (a * (Real.log 2) ^ m)) *
          ((Real.log (xseq N)) / (xseq N) ^ (a / 2)) := by
      have hsub_icc : (primes N).filter (fun p => p ≤ P_sq) ⊆ Finset.Icc 1 P_sq := by
        intro p hp
        obtain ⟨hp_pr, hp_le⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesBelow.mp hp_pr).2.one_le, hp_le⟩
      have h1 : ∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
          bornWeight σ p / (Real.log (p : ℝ)) ^ m ≤
          (1 / (Real.log 2) ^ m) * ∑ n ∈ Finset.Icc 1 P_sq, (n : ℝ) ^ (-(2 * σ)) := by
        calc ∑ p ∈ (primes N).filter (fun p => p ≤ P_sq), bornWeight σ p / (Real.log (p : ℝ)) ^ m
            ≤ ∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
                (1 / (Real.log 2) ^ m) * (p : ℝ) ^ (-(2 * σ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.two_le
              have hinv : 1 / (Real.log (p : ℝ)) ^ m ≤ 1 / (Real.log 2) ^ m :=
                one_div_le_one_div_of_le (pow_pos hlog2_pos m)
                  (pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hp2) m)
              rw [bornWeight, div_eq_inv_mul, ← one_div]
              exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          _ ≤ ∑ n ∈ Finset.Icc 1 P_sq, (1 / (Real.log 2) ^ m) * (n : ℝ) ^ (-(2 * σ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun n _ _ => by positivity
          _ = (1 / (Real.log 2) ^ m) * ∑ n ∈ Finset.Icc 1 P_sq, (n : ℝ) ^ (-(2 * σ)) :=
              (Finset.mul_sum _ _ _).symm
      have h2 := sum_Icc_one_rpow_neg_two_sigma_le hσ0 hσ1 hP_sq_ge1
      have hP_pow : (P_sq : ℝ) ^ a ≤ (xseq N) ^ (a / 2) := by
        calc (P_sq : ℝ) ^ a ≤ (Real.sqrt (xseq N)) ^ a :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hP_sq_le ha0.le
          _ = (xseq N) ^ (a / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
      have hnum_le : ∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
          bornWeight σ p / (Real.log (p : ℝ)) ^ m ≤
          (1 / (a * (Real.log 2) ^ m)) * (xseq N) ^ (a / 2) := by
        calc _ ≤ (1 / (Real.log 2) ^ m) * ((P_sq : ℝ) ^ a / a) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ (1 / (Real.log 2) ^ m) * ((xseq N) ^ (a / 2) / a) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP_pow ha0.le) (by positivity)
          _ = (1 / (a * (Real.log 2) ^ m)) * (xseq N) ^ (a / 2) := by ring
      calc (∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
              bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N
          ≤ ((1 / (a * (Real.log 2) ^ m)) * (xseq N) ^ (a / 2)) /
              ((1 / 8) * (xseq N) ^ a / Real.log (xseq N)) :=
            (div_le_div_of_nonneg_right hnum_le hbm_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos a)) hlogx_pos) hbm_lo)
        _ = (8 / (a * (Real.log 2) ^ m)) *
              (Real.log (xseq N) * ((xseq N) ^ (a / 2) / (xseq N) ^ a)) := by
            field_simp [ha0.ne', hlog2_pos.ne', hlogx_pos.ne', (Real.rpow_pos_of_pos hx_pos a).ne']
        _ = (8 / (a * (Real.log 2) ^ m)) *
              (Real.log (xseq N) / (xseq N) ^ (a / 2)) := by
            have hxa_half : (xseq N) ^ (a / 2) / (xseq N) ^ a = 1 / (xseq N) ^ (a / 2) := by
              have hxa_pos : 0 < (xseq N) ^ a := Real.rpow_pos_of_pos hx_pos a
              rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
                eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
            rw [hxa_half, mul_one_div]
    have hhigh_pr : (∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
        bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N ≤
        (2 : ℝ) ^ m / (Real.log (xseq N)) ^ m := by
      have hterm_hi : ∀ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
          bornWeight σ p / (Real.log (p : ℝ)) ^ m ≤
            ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) * bornWeight σ p := by
        intro p hp
        have hp_gt : Real.sqrt (xseq N) < (p : ℝ) :=
          Nat.lt_of_floor_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
        have hsqrt_pos : 0 < Real.sqrt (xseq N) := Real.sqrt_pos.mpr hx_pos
        have hlg_ge : Real.log (xseq N) / 2 ≤ Real.log (p : ℝ) := by
          rw [← Real.log_sqrt hx_pos.le]
          exact Real.log_le_log hsqrt_pos hp_gt.le
        have hinv_le : 1 / (Real.log (p : ℝ)) ^ m ≤ (2 : ℝ) ^ m / (Real.log (xseq N)) ^ m := by
          have h1 := one_div_le_one_div_of_le (pow_pos (half_pos hlogx_pos) m)
            (pow_le_pow_left₀ (half_pos hlogx_pos).le hlg_ge m)
          rwa [div_pow, one_div_div] at h1
        rw [div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      have hsum_hi : ∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
          bornWeight σ p / (Real.log (p : ℝ)) ^ m ≤
          ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) * bornMass σ N := by
        calc _ ≤ ∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
                ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) * bornWeight σ p := Finset.sum_le_sum hterm_hi
          _ = ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) *
                ∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)), bornWeight σ p :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) * bornMass σ N :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
                (by positivity)
      exact (div_le_iff₀ hbm_pos).mpr hsum_hi
    have hscaled : (Real.log (xseq N)) ^ m *
        ((1 / bornMass σ N) *
          ‖∑ p ∈ primes N, (bornWeight σ p : ℂ) *
            ∫ t in t₁..t₂, φ t * (phase t p : ℂ) ^ (-k₀)‖) ≤ C_tail := by
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_ibp (one_div_nonneg.mpr hbm_pos.le))
        (pow_nonneg hlogx_pos.le m)
      have hrw : (Real.log (xseq N)) ^ m *
          ((1 / bornMass σ N) *
            ((I_φ / |(k₀ : ℝ)| ^ m) *
              ∑ p ∈ primes N, bornWeight σ p / (Real.log (p : ℝ)) ^ m)) =
          (I_φ / |(k₀ : ℝ)| ^ m) *
            ((Real.log (xseq N)) ^ m *
              ((∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
                  bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N) +
              (Real.log (xseq N)) ^ m *
                ((∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
                    bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N)) := by
        rw [hsplit_pr]; ring
      rw [hrw] at hm1
      have hp_low : (Real.log (xseq N)) ^ m *
          ((∑ p ∈ (primes N).filter (fun p => p ≤ P_sq),
              bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N) ≤
          8 / (a * (Real.log 2) ^ m) := by
        calc _ ≤ (Real.log (xseq N)) ^ m *
                ((8 / (a * (Real.log 2) ^ m)) * (Real.log (xseq N) / (xseq N) ^ (a / 2))) :=
              mul_le_mul_of_nonneg_left hlow_pr (pow_nonneg hlogx_pos.le m)
          _ = (8 / (a * (Real.log 2) ^ m)) *
                ((Real.log (xseq N)) ^ (m + 1) / (xseq N) ^ (a / 2)) := by
              rw [pow_succ]; ring
          _ ≤ (8 / (a * (Real.log 2) ^ m)) * 1 :=
              mul_le_mul_of_nonneg_left hlog_ratio_le1 (by positivity)
          _ = 8 / (a * (Real.log 2) ^ m) := mul_one _
      have hp_high : (Real.log (xseq N)) ^ m *
          ((∑ p ∈ (primes N).filter (fun p => ¬(p ≤ P_sq)),
              bornWeight σ p / (Real.log (p : ℝ)) ^ m) / bornMass σ N) ≤ (2 : ℝ) ^ m := by
        calc _ ≤ (Real.log (xseq N)) ^ m * ((2 : ℝ) ^ m / (Real.log (xseq N)) ^ m) :=
              mul_le_mul_of_nonneg_left hhigh_pr (pow_nonneg hlogx_pos.le m)
          _ = (2 : ℝ) ^ m := mul_div_cancel₀ _ (pow_ne_zero m hlogx_pos.ne')
      have hcomb := mul_le_mul_of_nonneg_left (add_le_add hp_low hp_high)
        (div_nonneg hI_φ_nn (pow_nonneg hk0_pos.le m))
      dsimp only [C_tail]
      linarith only [hm1, hcomb]
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.range N₀, head_term k := Finset.sum_nonneg fun k _ => by
      dsimp only [head_term]
      exact mul_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ k + 2))) m) hM_φ_nn
    dsimp only [C_all]
    linarith only [hscaled, hnn_sum]
  · -- Finite prefix `N < N₀`: `‖bornCoefficient σ t k₀ N‖ ≤ 1`.
    have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hN_ge)
    have hbc_cont : Continuous (fun t : ℝ => bornCoefficient σ t k₀ N) := by
      have hf : (fun t : ℝ => bornCoefficient σ t k₀ N) =
          fun t : ℝ => (∑ p ∈ primes N, (bornWeight σ p : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
            (bornMass σ N : ℂ) := by
        ext t; rw [bornCoefficient_eq_sum]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hf]; exact (continuous_finsetSum _ fun p _ => by fun_prop).div_const _
    have hbc_le1 : ∀ t : ℝ, ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
      intro t
      rw [bornCoefficient_eq_sum, norm_div]
      have hbm_pos : 0 < bornMass σ N := by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
      refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
      rw [bornMass]
      refine Finset.sum_le_sum fun p _ => ?_
      have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
    have hint_le_M : ‖∫ t in t₁..t₂, φ t * bornCoefficient σ t k₀ N‖ ≤ M_φ := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ?_
      refine intervalIntegral.integral_mono_on ht.le
        ((hφ.continuous.mul hbc_cont).norm.intervalIntegrable t₁ t₂)
        (hφ.continuous.norm.intervalIntegrable t₁ t₂) fun t _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hbc_le1 t)
    have hlog_nn : 0 ≤ (Real.log (xseq N)) ^ m :=
      pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ N + 2))) m
    have hterm_le : (Real.log (xseq N)) ^ m *
        ‖∫ t in t₁..t₂, φ t * bornCoefficient σ t k₀ N‖ ≤ head_term N :=
      mul_le_mul_of_nonneg_left hint_le_M hlog_nn
    have hle_sum : head_term N ≤ ∑ k ∈ Finset.range N₀, head_term k :=
      Finset.single_le_sum (f := head_term) (fun k _ => by
        dsimp only [head_term]
        exact mul_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ k + 2))) m) hM_φ_nn) hmem
    have htail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
    dsimp only [C_all]
    linarith only [hterm_le, hle_sum, htail_pos]

/-- **Smooth fixed-interval wavepackets kill every logarithmic power of the unshifted Born mode:**
for `φ ∈ C_c^∞((t₁, t₂))` (`ContDiff ℝ ∞ φ`, `tsupport φ ⊆ (t₁, t₂)`), `k₀ ≠ 0`, `0 < σ < 1 / 2`,
and **every** `m : ℕ`, `(log(N + 2))^m · ‖∫_{t₁}^{t₂} φ(t) · bornCoefficient σ t k₀ N dt‖ → 0`
completely without smooth subtraction or `ζ`-input. -/
theorem zetaFree_unshifted_smoothWavepacket_bornCoefficient_log_pow_tendsto_zero
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (m : ℕ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ Set.Ioo t₁ t₂) :
    Tendsto (fun N : ℕ =>
      (Real.log ((N + 2 : ℕ) : ℝ)) ^ m *
        ‖∫ t in t₁..t₂, φ t * bornCoefficient σ t k₀ N‖) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := zetaFree_unshifted_wavepacket_bornCoefficient_all_log_powers
    hσ0 hσ1 ht hk₀ (m + 1) (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp
  have hx_top : Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hmaj : Tendsto (fun N : ℕ => C / Real.log ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hx_top)).const_mul C
    rw [mul_zero] at h0
    exact h0.congr fun N => by simp [div_eq_mul_inv]
  refine squeeze_zero' (Eventually.of_forall fun N =>
    mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2))) m) (norm_nonneg _))
    ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with N _
  have hlg_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N + 2))
  refine (le_div_iff₀ hlg_pos).mpr ?_
  have hb := hC N
  rwa [pow_succ, mul_right_comm] at hb

/-! ### Section 2: Sobolev-`C^r` and Distributional Smooth-Wavepacket `IsRuler` Rigidity on Fixed `[t₁, t₂] ⊂ ℝ \ {0}` -/

/-- `C^r([t₁, t₂])` wavepacket seminorm `∑_{j=0}^r sup_{t ∈ [t₁, t₂]} ‖iteratedDeriv j φ t‖`. -/
def wavepacketCrNorm (r : ℕ) (t₁ t₂ : ℝ) (φ : ℝ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), sSup ((fun t : ℝ => ‖iteratedDeriv j φ t‖) '' Set.Icc t₁ t₂)

/-- Finite-order Sobolev smooth-wavepacket width reading on a compact clock interval `[t₁, t₂]`:
for every `0 < α < 1 / 2 - β`, there exist a bounded shift profile `c₁` (`‖c₁ t‖ ≤ B` on `[t₁, t₂]`),
a real shift `c₀`, a constant `C > 0`, and a finite derivative order `r : ℕ` bounding the signed
wavepacket pairing against `(N + 2)^{-α} · wavepacketCrNorm r t₁ t₂ φ` across all `φ ∈ C_c^∞((t₁, t₂))`. -/
def SmoothWavepacketClockWidthReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ (c₁ : ℝ → ℂ) (c₀ B C : ℝ) (r : ℕ), 0 ≤ B ∧ 0 < C ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      (∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
        ∀ N : ℕ, IntervalIntegrable
          (fun t : ℝ => φ t *
            (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N))
          volume t₁ t₂) ∧
      ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
        ∀ N : ℕ,
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖∫ t in t₁..t₂, φ t *
              (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)‖ ≤
            C * wavepacketCrNorm r t₁ t₂ φ

/-- Purely distributional smooth-wavepacket width reading on `[t₁, t₂]`:
for every `0 < α < 1 / 2 - β`, there exist a bounded shift profile `c₁` (`‖c₁ t‖ ≤ B` on `[t₁, t₂]`)
and `c₀ : ℝ` such that for **each individual** smooth compactly supported wavepacket
`φ ∈ C_c^∞((t₁, t₂))`, there exists an arbitrary wavepacket-dependent constant `C_φ > 0` with
`∀ N : ℕ, (N + 2)^α · ‖∫_{t₁}^{t₂} φ(t) (bornCoefficient - renormSmoothBornCoefficient) dt‖ ≤ C_φ`. -/
def DistributionalClockWidthReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ (c₁ : ℝ → ℂ) (c₀ B : ℝ), 0 ≤ B ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      (∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
        ∀ N : ℕ, IntervalIntegrable
          (fun t : ℝ => φ t *
            (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N))
          volume t₁ t₂) ∧
      ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
        ∃ C_φ : ℝ, 0 < C_φ ∧
          ∀ N : ℕ,
            ((N + 2 : ℕ) : ℝ) ^ α *
              ‖∫ t in t₁..t₂, φ t *
                (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)‖ ≤ C_φ

private theorem wavepacketCrNorm_properties (r : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    0 ≤ wavepacketCrNorm r t₁ t₂ φ ∧
      (∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂, ‖iteratedDeriv j φ t‖ ≤ wavepacketCrNorm r t₁ t₂ φ) ∧
      ∀ (M : ℕ → ℝ), (∀ j : ℕ, j ≤ r → 0 ≤ M j ∧ ∀ t ∈ Set.Icc t₁ t₂, ‖iteratedDeriv j φ t‖ ≤ M j) →
        wavepacketCrNorm r t₁ t₂ φ ≤ ∑ j ∈ Finset.range (r + 1), M j := by
  have hne_icc : (Set.Icc t₁ t₂).Nonempty := ⟨t₁, le_rfl, ht⟩
  have hbdd : ∀ j : ℕ, BddAbove ((fun t : ℝ => ‖iteratedDeriv j φ t‖) '' Set.Icc t₁ t₂) :=
    fun j => (isCompact_Icc.image
      (hφ.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).norm).bddAbove
  have hterm_nn : ∀ j : ℕ, 0 ≤ sSup ((fun t : ℝ => ‖iteratedDeriv j φ t‖) '' Set.Icc t₁ t₂) :=
    fun j => le_trans (norm_nonneg (iteratedDeriv j φ t₁))
      (le_csSup (hbdd j) ⟨t₁, ⟨le_rfl, ht⟩, rfl⟩)
  refine ⟨Finset.sum_nonneg fun j _ => hterm_nn j, ?_, ?_⟩
  · intro j hj t ht_mem
    have hmem_r : j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    exact (le_csSup (hbdd j) ⟨t, ht_mem, rfl⟩).trans
      (Finset.single_le_sum (fun k _ => hterm_nn k) hmem_r)
  · intro M hM
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact csSup_le (hne_icc.image _) (by
      rintro _ ⟨t, ht_mem, rfl⟩
      exact (hM j hj_le).2 t ht_mem)

/-- `SmoothWavepacketClockWidthReading` directly implies `DistributionalClockWidthReading`. -/
theorem smoothWavepacket_imp_distributional
    {σ t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (k₀ : ℤ) (β : ℝ)
    (hsw : SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ β) :
    DistributionalClockWidthReading σ t₁ t₂ k₀ β := by
  intro α hα0 hα_lt
  obtain ⟨c₁, c₀, B, C, r, hB, hC, hc₁B, hint, hbnd⟩ := hsw α hα0 hα_lt
  refine ⟨c₁, c₀, B, hB, hc₁B, hint, fun φ hφ hsupp => ?_⟩
  have hnn := (wavepacketCrNorm_properties r ht hφ).1
  refine ⟨C * (wavepacketCrNorm r t₁ t₂ φ + 1), mul_pos hC (by linarith only [hnn]), fun N => ?_⟩
  exact (hbnd φ hφ hsupp N).trans (by nlinarith only [hC])

/-! #### Section 2A: Smoothness and Iterated-Derivative Calculus of the `c₁`-Free Smooth Prime Model -/

private theorem ofReal_smoothBornMass_eq_local {σ : ℝ} (_hσ1 : σ < 1 / 2) {x : ℝ} (hx2 : 2 ≤ x) :
    (smoothBornMass σ x : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x ∧
      smoothBornMass σ x =
        (2 : ℝ) ^ (-(2 * σ)) +
          x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
          ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
          (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
          1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) := by
  set H : ℝ :=
    (2 : ℝ) ^ (-(2 * σ)) +
      x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
      ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
      (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
      1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2)
  have hcpow : ∀ (y r : ℝ), 0 < y → ((y ^ r : ℝ) : ℂ) = (y : ℂ) ^ (r : ℂ) :=
    fun y r hy => Complex.ofReal_cpow hy.le r
  have hx_pos : 0 < x := by linarith only [hx2]
  have hint_eq : ((∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 : ℝ) : ℂ) =
      ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ) ^ 2 := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    rw [Complex.ofReal_div, hcpow u (-(2 * σ)) hu_pos, Complex.ofReal_neg, Complex.ofReal_pow]
  have hc : (H : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x := by
    dsimp only [H]
    unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
      _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
    push_cast
    rw [hint_eq, hcpow 2 (-(2 * σ)) zero_lt_two, hcpow 2 (1 - 2 * σ) zero_lt_two,
      hcpow x (1 - 2 * σ) hx_pos]
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hre : smoothBornMass σ x = H := by
    rw [smoothBornMass, ← hc, Complex.ofReal_re]
  exact ⟨hre ▸ hc, hre⟩

private theorem smoothPrimeSum_sub_eq_integral_local {s : ℂ} (hs1 : s ≠ 1) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothPrimeSum s y - smoothPrimeSum s x =
      ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hI1 : IntervalIntegrable (fun u : ℝ =>
      (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume x y := by
    have hc : ContinuousOn (fun u : ℝ =>
        (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
          (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) (Icc 2 y) :=
      (continuousOn_const.mul _root_.RHTower.continuousOn_cpow_div_log).sub
        _root_.RHTower.continuousOn_cpow_div_log_sq
    exact (hc.mono (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI_main : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x y :=
    (_root_.RHTower.continuousOn_cpow_div_log.mono
      (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI2_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume a b :=
    fun a b ha hab =>
      (_root_.RHTower.continuousOn_cpow_div_log_sq.mono
        (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => _root_.RHTower.hasDerivAt_primeCpowAbelPrimitive hs1
      (by rw [Set.uIcc_of_le hxy] at hu; linarith only [hx2, hu.1])) hI1
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (hI2_all 2 x le_rfl hx2) (hI2_all x y hx2 hxy)
  have hsub_int : (∫ u in x..y,
      ((1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2)) =
      (1 - s) * (∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2 := by
    rw [intervalIntegral.integral_sub (hI_main.const_mul (1 - s)) (hI2_all x y hx2 hxy),
      intervalIntegral.integral_const_mul]
  rw [hsub_int] at hftc
  unfold smoothPrimeSum _root_.RHTower.primeCpowLogSqIntegral
  rw [← hsplit_int]
  have hpy : (y : ℂ) ^ (1 - s) / ((1 - s) * (Real.log y : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s y / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log y : ℂ) (1 - s)]
  have hpx : (x : ℂ) ^ (1 - s) / ((1 - s) * (Real.log x : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s x / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log x : ℂ) (1 - s)]
  rw [hpy, hpx]
  field_simp [h1s]
  linear_combination -hftc

private theorem smoothPrimeSum_eq_two_add_integral_local {s : ℂ} (hs1 : s ≠ 1) {x : ℝ}
    (hx2 : 2 ≤ x) :
    smoothPrimeSum s x =
      (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
        ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have htwo : smoothPrimeSum s 2 = (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) := by
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hth2 : Chebyshev.theta 2 = Real.log 2 := by
      rw [Chebyshev.theta, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      have hf : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [hf, Finset.sum_singleton]; norm_num
    have hlg2_ne : (Real.log 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
    unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
      _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
    rw [intervalIntegral.integral_same, mul_zero, add_zero, hth2,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
    field_simp [h1s, hlg2_ne]
    ring
  have hsub := smoothPrimeSum_sub_eq_integral_local hs1 le_rfl hx2
  rw [htwo] at hsub
  rw [← hsub]; abel

private theorem smoothBornMass_sub_eq_integral_local {σ : ℝ} (hσ1 : σ < 1 / 2) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothBornMass σ y - smoothBornMass σ x =
      ∫ u in x..y, u ^ (-(2 * σ)) / Real.log u := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have hs0_ne1 : ((2 * σ : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hσ1]
  have hc := smoothPrimeSum_sub_eq_integral_local hs0_ne1 hx2 hxy
  rw [← (ofReal_smoothBornMass_eq_local hσ1 hy2).1, ← (ofReal_smoothBornMass_eq_local hσ1 hx2).1,
    ← Complex.ofReal_sub] at hc
  have hint_c : (∫ u in x..y, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ)) =
      ((∫ u in x..y, u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hxy] at hu
    have hu_pos : 0 < u := by linarith only [hx2, hu.1]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_neg]
  rw [hint_c] at hc
  exact Complex.ofReal_inj.mp hc

private theorem smoothBornMass_eq_two_add_integral_local {σ : ℝ} (hσ1 : σ < 1 / 2) {x : ℝ}
    (hx2 : 2 ≤ x) :
    smoothBornMass σ x =
      (2 : ℝ) ^ (1 - 2 * σ) / Real.log 2 +
        ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / Real.log u := by
  have hs0_ne1 : ((2 * σ : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hσ1]
  have hc := smoothPrimeSum_eq_two_add_integral_local hs0_ne1 hx2
  rw [← (ofReal_smoothBornMass_eq_local hσ1 hx2).1] at hc
  have h1 : (2 : ℂ) ^ (1 - ((2 * σ : ℝ) : ℂ)) / (Real.log 2 : ℂ) =
      (((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow zero_le_two]
  have h2 : (∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ)) =
      ((∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_neg]
  rw [h1, h2, ← Complex.ofReal_add] at hc
  exact Complex.ofReal_inj.mp hc

private theorem logSq_rpow_integral_bound_local {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {x : ℝ} (hx16 : 16 ≤ x) :
    (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ ((1 - 2 * σ) / 2) / (1 - 2 * σ)) +
        (4 / (Real.log x) ^ 2) * (x ^ (1 - 2 * σ) / (1 - 2 * σ)) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith only [hx16])
  have hsqrt_le : Real.sqrt x ≤ x := by
    have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx16])
    rwa [Real.sqrt_sq hx_pos.le] at h1
  have hI_int : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / (Real.log u) ^ 2) volume p q :=
    fun p q hp hpq =>
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hp, hu.1] : u ≠ 0))
        ((ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc p q)) fun u hu =>
          (by linarith only [hp, hu.1] : u ≠ 0)).pow 2)
        fun u hu => pow_ne_zero 2 (Real.log_pos
          (by linarith only [hp, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hpq
  have hrpow_bound : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q ∧
        (∫ u in p..q, u ^ (a - 1)) ≤ q ^ a / a := by
    intro p q hp hpq
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
        Or.inl (by linarith only [hp, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hpq
    refine ⟨hint, ?_⟩
    have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun y : ℝ => y ^ a / a) (t ^ (a - 1)) t := by
      intro t ht; rw [Set.uIcc_of_le hpq] at ht
      have ht0 : 0 < t := by linarith only [hp, ht.1]
      exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht0.ne')).div_const a).congr_deriv
        (mul_div_cancel_left₀ _ ha.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp_nn : 0 ≤ p ^ a / a := div_nonneg (Real.rpow_nonneg (by linarith only [hp]) a) ha.le
    linarith only [hp_nn]
  obtain ⟨hr1_int, hr1_le⟩ := hrpow_bound 2 (Real.sqrt x) le_rfl hsqrt_ge2
  obtain ⟨hr2_int, hr2_le⟩ := hrpow_bound (Real.sqrt x) x hsqrt_ge2 hsqrt_le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2) (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le)
  have hJ1 : (∫ u in (2 : ℝ)..(Real.sqrt x), u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_ge2
      (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2) (hr1_int.const_mul (1 / (Real.log 2) ^ 2))
      fun u hu => by
        have hinv : 1 / (Real.log u) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hlog2_pos 2)
            (pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hu.1) 2)
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (by linarith only [hu.1]) _)
    rw [intervalIntegral.integral_const_mul] at hm
    have hsq_pow : (Real.sqrt x) ^ a = x ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
    rw [hsq_pow] at hr1_le
    exact hm.trans (mul_le_mul_of_nonneg_left hr1_le (by positivity))
  have hJ2 : (∫ u in (Real.sqrt x)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_le
      (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le) (hr2_int.const_mul (4 / (Real.log x) ^ 2))
      fun u hu => by
        have hlg_ge : Real.log x / 2 ≤ Real.log u := by
          rw [← Real.log_sqrt hx_pos.le]
          exact Real.log_le_log (by linarith only [hsqrt_ge2]) hu.1
        have hsq_le : (Real.log x / 2) ^ 2 ≤ (Real.log u) ^ 2 :=
          pow_le_pow_left₀ (half_pos hlogx_pos).le hlg_ge 2
        have hinv_le : 1 / (Real.log u) ^ 2 ≤ 4 / (Real.log x) ^ 2 := by
          have h := one_div_le_one_div_of_le (pow_pos (half_pos hlogx_pos) 2) hsq_le
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_div] at h
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (by linarith only [hsqrt_ge2, hu.1]) _)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hr2_le (by positivity))
  linarith only [hsplit, hJ1, hJ2]

private theorem smoothBornMass_add_const_asymptotic_local (c₀ : ℝ) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Tendsto (fun x : ℝ =>
      (smoothBornMass σ x + c₀) * ((1 - 2 * σ) * Real.log x / x ^ (1 - 2 * σ))) atTop (𝓝 1) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  set K₀ : ℝ := (2 : ℝ) ^ (-(2 * σ)) -
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
    (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) + c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaj : Tendsto (fun x : ℝ =>
      |K₀| * a * (Real.log x / x ^ a) +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
        (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
    have h1 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha)).const_mul (|K₀| * a)
    have h2 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha)).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 : Tendsto (fun x : ℝ => (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4 / a)
      rw [mul_zero] at h0
      exact h0.congr fun x => by dsimp only [Function.comp_apply]; rw [one_div]
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16
  have hx2 : 2 ≤ x := by linarith only [hx16]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  set J : ℝ := ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hx2 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _) (sq_nonneg _)
  have hJ_le := logSq_rpow_integral_bound_local hσ0 hσ1 hx16
  have hid : (smoothBornMass σ x + c₀) * (a * Real.log x / x ^ a) - 1 =
      K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by
    have hsm : smoothBornMass σ x + c₀ = x ^ a / (a * Real.log x) + K₀ + (1 / a) * J := by
      rw [(ofReal_smoothBornMass_eq_local hσ1 hx2).2]
      dsimp only [K₀, J, a]; ring
    rw [hsm]; field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne']; ring
  rw [Real.norm_eq_abs, hid]
  have hxa_half : x ^ (a / 2) / x ^ a = 1 / x ^ (a / 2) := by
    rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
      eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
  have hJ_mul : J * (Real.log x / x ^ a) ≤
      (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) + (4 / a) * (1 / Real.log x) := by
    have hm := mul_le_mul_of_nonneg_right hJ_le (div_nonneg hlogx_pos.le hxa_pos.le)
    have hrhs : ((1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) +
        (4 / (Real.log x) ^ 2) * (x ^ a / a)) * (Real.log x / x ^ a) =
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x * (x ^ (a / 2) / x ^ a)) +
          (4 / a) * (1 / Real.log x) := by
      field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne', hlog2_pos.ne']
    rw [hrhs, hxa_half, mul_one_div] at hm
    exact hm
  have hK_abs : |K₀ * (a * Real.log x / x ^ a)| = |K₀| * a * (Real.log x / x ^ a) := by
    rw [abs_mul, abs_of_pos (div_pos (mul_pos ha hlogx_pos) hxa_pos)]; ring
  have hJ_abs : |J * (Real.log x / x ^ a)| = J * (Real.log x / x ^ a) :=
    abs_of_nonneg (mul_nonneg hJ_nn (div_nonneg hlogx_pos.le hxa_pos.le))
  calc |K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a)|
      ≤ |K₀ * (a * Real.log x / x ^ a)| + |J * (Real.log x / x ^ a)| := abs_add_le _ _
    _ = |K₀| * a * (Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by rw [hK_abs, hJ_abs]
    _ ≤ |K₀| * a * (Real.log x / x ^ a) +
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
          (4 / a) * (1 / Real.log x) := by linarith only [hJ_mul]

/-- Explicit `j`-th `t`-derivative representation of `smoothPrimeSum (2σ - i k₀ t) x` (`x ≥ 2`). -/
private def smoothPrimeSumLineJet (σ : ℝ) (k₀ : ℤ) (j : ℕ) (t x : ℝ) : ℂ :=
  ((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j *
      ((2 : ℂ) ^ (1 - (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
        (Real.log 2 : ℂ)) +
    ∫ u in (2 : ℝ)..x,
      ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j *
        ((u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
          (Real.log u : ℂ))

private theorem smoothPrimeSum_line_jet_calculus {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (k₀ : ℤ) {x : ℝ} (hx2 : 2 ≤ x) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => smoothPrimeSum (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) x) ∧
    (∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j
        (fun τ : ℝ => smoothPrimeSum (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * τ : ℝ) : ℂ) * Complex.I) x) t =
        smoothPrimeSumLineJet σ k₀ j t x) ∧
    (∀ (j : ℕ) (t : ℝ),
      ‖smoothPrimeSumLineJet σ k₀ j t x‖ ≤
        (|(k₀ : ℝ)| * Real.log x) ^ j * smoothBornMass σ x) := by
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  have hs_ne1 : ∀ t : ℝ, s_fn t ≠ 1 := fun t h => by
    have hr := congrArg Complex.re h; simp [s_fn] at hr; linarith only [hr, hσ1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjet0 : ∀ t : ℝ, smoothPrimeSum (s_fn t) x = smoothPrimeSumLineJet σ k₀ 0 t x := by
    intro t
    rw [smoothPrimeSum_eq_two_add_integral_local (hs_ne1 t) hx2]
    dsimp only [smoothPrimeSumLineJet, s_fn]
    simp only [pow_zero, one_mul]
  -- Pointwise `HasDerivAt` of `(u : ℂ)^(-s_fn t)` for `u > 0`.
  have hcpow_deriv : ∀ (u : ℝ), 0 < u → ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ => (u : ℂ) ^ (-s_fn τ))
        (((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) * (u : ℂ) ^ (-s_fn t)) t := by
    intro u hu t
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hfun : (fun τ : ℝ => (u : ℂ) ^ (-s_fn τ)) =
        fun τ : ℝ => ((u ^ (-(2 * σ)) : ℝ) : ℂ) *
          Complex.exp (((τ * ((k₀ : ℝ) * Real.log u) : ℝ) : ℂ) * Complex.I) := by
      ext τ
      rw [Real.rpow_def_of_pos hu, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu.le]
      congr 1; dsimp only [s_fn]; push_cast; ring
    rw [hfun]
    have hid_c : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt
        (fun τ : ℝ => ((τ * ((k₀ : ℝ) * Real.log u) : ℝ) : ℂ) * Complex.I)
        ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) t := by
      have h1' := (hid_c.mul_const (((k₀ : ℝ) * Real.log u : ℝ) : ℂ)).mul_const Complex.I
      refine (h1'.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv (by ring)
      push_cast; ring
    have hd := hlin.cexp.const_mul ((u ^ (-(2 * σ)) : ℝ) : ℂ)
    refine hd.congr_deriv ?_
    have hval := congrFun hfun t
    rw [hval]; ring
  -- Step derivative `HasDerivAt (smoothPrimeSumLineJet σ k₀ j · x) (smoothPrimeSumLineJet σ k₀ (j + 1) t x) t`.
  have hjet_hasDeriv : ∀ (j : ℕ) (t : ℝ),
      HasDerivAt (fun τ : ℝ => smoothPrimeSumLineJet σ k₀ j τ x)
        (smoothPrimeSumLineJet σ k₀ (j + 1) t x) t := by
    intro j t
    -- First term (`u = 2`, `2^(1 - s) = 2 * 2^(-s)`).
    have h2_eq : ∀ τ : ℝ, (2 : ℂ) ^ (1 - s_fn τ) = 2 * (2 : ℂ) ^ (-s_fn τ) := by
      intro τ
      rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_def_of_ne_zero two_ne_zero,
        sub_eq_add_neg, mul_add, mul_one, Complex.exp_add, Complex.exp_log two_ne_zero]
    let c_two : ℂ := ((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j * (2 / (Real.log 2 : ℂ))
    have hd_two : HasDerivAt
        (fun τ : ℝ => ((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j *
          ((2 : ℂ) ^ (1 - s_fn τ) / (Real.log 2 : ℂ)))
        (((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ (j + 1) *
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))) t := by
      have hf_eq : (fun τ : ℝ => ((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j *
          ((2 : ℂ) ^ (1 - s_fn τ) / (Real.log 2 : ℂ))) =
          fun τ : ℝ => c_two * (2 : ℂ) ^ (-s_fn τ) := by
        ext τ; dsimp only [c_two]; rw [h2_eq τ]; ring
      rw [hf_eq]
      exact ((hcpow_deriv 2 zero_lt_two t).const_mul c_two).congr_deriv
        (by dsimp only [c_two]; rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h2_eq t, pow_succ]; ring)
    -- Parametric integral term via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
    let F_j : ℕ → ℝ → ℝ → ℂ := fun m τ u =>
      ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ m *
        ((u : ℂ) ^ (-s_fn τ) / (Real.log u : ℂ))
    have hF_cont : ∀ (m : ℕ) (τ : ℝ), ContinuousOn (F_j m τ) (Set.Icc 2 x) := by
      intro m τ
      have h1 : ContinuousOn (fun u : ℝ =>
          ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ m) (Set.Icc 2 x) := by
        refine ContinuousOn.pow (ContinuousOn.mul ?_ continuousOn_const) m
        exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun u hu => by linarith only [hu.1]))
      exact h1.mul (_root_.RHTower.continuousOn_cpow_div_log.mono (Set.Icc_subset_Icc le_rfl le_rfl))
    set B_const : ℝ := (|(k₀ : ℝ)| * Real.log x) ^ (j + 1) / Real.log 2
    have hF_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F_j j τ) (volume.restrict (Set.uIoc 2 x)) :=
      Eventually.of_forall fun τ =>
        ((hF_cont j τ).mono (by rw [Set.uIoc_of_le hx2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc
    have hF_int : IntervalIntegrable (F_j j t) volume 2 x :=
      (hF_cont j t).intervalIntegrable_of_Icc hx2
    have hF'_meas : AEStronglyMeasurable (F_j (j + 1) t) (volume.restrict (Set.uIoc 2 x)) :=
      ((hF_cont (j + 1) t).mono (by rw [Set.uIoc_of_le hx2]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    have h_bound : ∀ᵐ u ∂volume, u ∈ Set.uIoc 2 x → ∀ τ ∈ (Set.univ : Set ℝ),
        ‖F_j (j + 1) τ u‖ ≤ B_const := by
      refine Eventually.of_forall fun u hu τ _ => ?_
      rw [Set.uIoc_of_le hx2] at hu
      have hu_pos : 0 < u := by linarith only [hu.1]
      have hu1 : 1 ≤ u := by linarith only [hu.1]
      have hlg_u_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu.1])
      dsimp only [F_j]
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hlg_u_pos, Complex.norm_I, mul_one, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-s_fn τ).re = -(2 * σ) by simp [s_fn],
        Complex.norm_real, Real.norm_of_nonneg hlg_u_pos.le]
      have hrp_le1 : u ^ (-(2 * σ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith only [hσ0])
      have hlg_le : |(k₀ : ℝ)| * Real.log u ≤ |(k₀ : ℝ)| * Real.log x :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos hu.2) (abs_nonneg _)
      have hpow_le : (|(k₀ : ℝ)| * Real.log u) ^ (j + 1) ≤ (|(k₀ : ℝ)| * Real.log x) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) hlg_le (j + 1)
      have hdiv_le : u ^ (-(2 * σ)) / Real.log u ≤ 1 / Real.log 2 :=
        (div_le_div_of_nonneg_right hrp_le1 hlg_u_pos.le).trans
          (one_div_le_one_div_of_le hlog2_pos (Real.log_le_log zero_lt_two hu.1.le))
      calc (|(k₀ : ℝ)| * Real.log u) ^ (j + 1) * (u ^ (-(2 * σ)) / Real.log u)
          ≤ (|(k₀ : ℝ)| * Real.log x) ^ (j + 1) * (1 / Real.log 2) :=
            mul_le_mul hpow_le hdiv_le (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlg_u_pos.le)
              (pow_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith only [hx2]))) (j + 1))
        _ = B_const := mul_one_div _ _
    have h_diff : ∀ᵐ u ∂volume, u ∈ Set.uIoc 2 x → ∀ τ ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun y : ℝ => F_j j y u) (F_j (j + 1) τ u) τ := by
      refine Eventually.of_forall fun u hu τ _ => ?_
      rw [Set.uIoc_of_le hx2] at hu
      have hu_pos : 0 < u := by linarith only [hu.1]
      dsimp only [F_j]
      have hd := ((hcpow_deriv u hu_pos τ).div_const (Real.log u : ℂ)).const_mul
        (((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j)
      exact hd.congr_deriv (by rw [pow_succ]; ring)
    have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) Filter.univ_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
    exact hd_two.add hd_int
  have hjet_contDiff : ∀ (m j : ℕ), ContDiff ℝ m (fun t : ℝ => smoothPrimeSumLineJet σ k₀ j t x) := by
    intro m
    induction m with
    | zero =>
      intro j
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hjet_hasDeriv j t).continuousAt)
    | succ m ih =>
      intro j
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hderiv_eq : deriv (fun t : ℝ => smoothPrimeSumLineJet σ k₀ j t x) =
          fun t : ℝ => smoothPrimeSumLineJet σ k₀ (j + 1) t x :=
        funext fun t => (hjet_hasDeriv j t).deriv
      exact ⟨fun t => (hjet_hasDeriv j t).differentiableAt, by simp, hderiv_eq ▸ ih (j + 1)⟩
  have hsmooth_top : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => smoothPrimeSum (s_fn t) x) := by
    rw [show (fun t : ℝ => smoothPrimeSum (s_fn t) x) =
        fun t : ℝ => smoothPrimeSumLineJet σ k₀ 0 t x from funext hjet0]
    exact contDiff_infty.mpr fun m => hjet_contDiff m 0
  have hiter_eq : ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (fun τ : ℝ => smoothPrimeSum (s_fn τ) x) t =
        smoothPrimeSumLineJet σ k₀ j t x := by
    have hiter_gen : ∀ (j i : ℕ),
        iteratedDeriv j (fun τ : ℝ => smoothPrimeSumLineJet σ k₀ i τ x) =
          fun τ : ℝ => smoothPrimeSumLineJet σ k₀ (i + j) τ x := by
      intro j
      induction j with
      | zero => intro i; simp
      | succ j ih =>
        intro i
        rw [iteratedDeriv_succ', show deriv (fun τ : ℝ => smoothPrimeSumLineJet σ k₀ i τ x) =
          fun τ : ℝ => smoothPrimeSumLineJet σ k₀ (i + 1) τ x from funext fun τ => (hjet_hasDeriv i τ).deriv,
          ih (i + 1)]
        ext τ; rw [Nat.add_right_comm, Nat.add_assoc]
    intro j t
    rw [show (fun τ : ℝ => smoothPrimeSum (s_fn τ) x) =
        fun τ : ℝ => smoothPrimeSumLineJet σ k₀ 0 τ x from funext hjet0,
      hiter_gen j 0, Nat.zero_add]
  refine ⟨hsmooth_top, hiter_eq, fun j t => ?_⟩
  -- Norm bound via `smoothBornMass_eq_two_add_integral_local`.
  dsimp only [smoothPrimeSumLineJet]
  set M_j : ℝ := (|(k₀ : ℝ)| * Real.log x) ^ j
  have hMj_nn : 0 ≤ M_j := pow_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith only [hx2]))) j
  have ht1_le : ‖((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j *
      ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))‖ ≤
      M_j * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) := by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hlog2_pos, Complex.norm_I, mul_one, norm_div,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
      show (1 - s_fn t).re = 1 - 2 * σ by simp [s_fn],
      Complex.norm_real, Real.norm_of_nonneg hlog2_pos.le]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hx2) (abs_nonneg _)) j)
      (by positivity)
  have hI_c : IntervalIntegrable
      (fun u : ℝ => ‖((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j *
        ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))‖) volume 2 x := by
    have hc : ContinuousOn (fun u : ℝ =>
        ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j *
          ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))) (Set.Icc 2 x) := by
      refine (ContinuousOn.pow (ContinuousOn.mul ?_ continuousOn_const) j).mul
        (_root_.RHTower.continuousOn_cpow_div_log.mono Subset.rfl)
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun u hu => by linarith only [hu.1]))
    exact hc.norm.intervalIntegrable_of_Icc hx2
  have hI_r : IntervalIntegrable (fun u : ℝ => M_j * (u ^ (-(2 * σ)) / Real.log u)) volume 2 x := by
    refine (ContinuousOn.div
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hu.1] : u ≠ 0))
      (ContinuousOn.log continuousOn_id fun u hu => (by linarith only [hu.1] : u ≠ 0))
      fun u hu => (Real.log_pos (by linarith only [hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx2 |>.const_mul M_j
  have ht2_le : ‖∫ u in (2 : ℝ)..x,
      ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j *
        ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))‖ ≤
      M_j * ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / Real.log u := by
    have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
      (intervalIntegral.integral_mono_on hx2 hI_c hI_r fun u hu => by
        have hu_pos : 0 < u := by linarith only [hu.1]
        have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu.1])
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hlg_pos, Complex.norm_I, mul_one, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
          show (-s_fn t).re = -(2 * σ) by simp [s_fn],
          Complex.norm_real, Real.norm_of_nonneg hlg_pos.le]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos hu.2) (abs_nonneg _)) j)
          (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlg_pos.le))
    rwa [intervalIntegral.integral_const_mul] at hm
  have htri := norm_add_le
    (((((k₀ : ℝ) * Real.log 2 : ℝ) : ℂ) * Complex.I) ^ j *
      ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)))
    (∫ u in (2 : ℝ)..x,
      ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ j *
        ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)))
  rw [smoothBornMass_eq_two_add_integral_local hσ1 hx2]
  linarith only [htri, ht1_le, ht2_le]

private theorem pow_sub_pow_le_mul_pow_pred (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ j - a ^ j ≤ (j : ℝ) * b ^ (j - 1) * (b - a) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp
    · have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hk1]
      have hdecomp : b ^ (k + 1) - a ^ (k + 1) =
          b * (b ^ k - a ^ k) + a ^ k * (b - a) := by ring
      have hb_nn : 0 ≤ b := ha.trans hab
      have hm1 : b * (b ^ k - a ^ k) ≤ b * ((k : ℝ) * b ^ (k - 1) * (b - a)) :=
        mul_le_mul_of_nonneg_left ih hb_nn
      have hbk : b * b ^ (k - 1) = b ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hm1' : b * ((k : ℝ) * b ^ (k - 1) * (b - a)) = (k : ℝ) * b ^ k * (b - a) := by
        calc b * ((k : ℝ) * b ^ (k - 1) * (b - a))
            = (k : ℝ) * (b * b ^ (k - 1)) * (b - a) := by ring
          _ = (k : ℝ) * b ^ k * (b - a) := by rw [hbk]
      have hm2 : a ^ k * (b - a) ≤ b ^ k * (b - a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab k) (sub_nonneg.mpr hab)
      rw [hdecomp, Nat.cast_succ]
      linarith only [hm1, hm1', hm2,
        show ((k : ℝ) + 1) * b ^ k * (b - a) =
          (k : ℝ) * b ^ k * (b - a) + b ^ k * (b - a) by ring]

private theorem norm_exp_I_sub_le_local2 (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  wlog hle : θ₂ ≤ θ₁ generalizing θ₁ θ₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this θ₂ θ₁ (le_of_not_ge hle)
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) * Complex.I)
      volume θ₂ θ₁ := (by fun_prop : Continuous _).intervalIntegrable θ₂ θ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => by
      have hid_c : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
      simpa only [one_mul] using (hid_c.mul_const Complex.I).cexp) hint
  rw [← hftc]
  have hnorm1 : ∀ y ∈ Set.uIoc θ₂ θ₁,
      ‖Complex.exp ((y : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun y _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm1
  rwa [one_mul] at hb

private theorem log_sub_log_le_div_local2 {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.log v - Real.log u ≤ (v - u) / u := by
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v :=
    (ContinuousOn.inv₀ (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc u v)) fun t ht =>
      (by linarith only [hu, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_log
      (by rw [Set.uIcc_of_le huv] at ht; exact (by linarith only [hu, ht.1] : t ≠ 0))) hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on huv hint
    (intervalIntegrable_const (c := u⁻¹)) fun t ht => inv_anti₀ hu ht.1
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono

/-- Inductive Leibniz bound for `g = D⁻¹` on a set `S` where `‖D t‖ ≥ δ > 0`:
if `D` is `C^∞` at each `t ∈ S` with `‖iteratedDeriv j D t‖ ≤ A_D * L^j` (`L ≥ 1`), then
`‖iteratedDeriv j D⁻¹ t‖ ≤ invDerivConst δ A_D j * L^j`. -/
private def invDerivConst (δ A_D : ℝ) : ℕ → ℝ
  | 0 => 1 / δ
  | j + 1 =>
      (1 / δ) *
        ∑ m ∈ Finset.range (j + 1),
          ((j + 1).choose (m + 1) : ℝ) * A_D * invDerivConst δ A_D (j - m)

private theorem invDerivConst_pos {δ A_D : ℝ} (hδ : 0 < δ) (hA : 0 < A_D) :
    ∀ j : ℕ, 0 < invDerivConst δ A_D j
  | 0 => by simp only [invDerivConst]; exact div_pos zero_lt_one hδ
  | j + 1 => by
      simp only [invDerivConst]
      refine mul_pos (div_pos zero_lt_one hδ) (sum_pos (fun m hm => ?_) (Finset.nonempty_range_iff.mpr (by omega)))
      have hm_lt : m < j + 1 := Finset.mem_range.mp hm
      have hch_pos : (0 : ℝ) < ((j + 1).choose (m + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ j + 1)
      exact mul_pos (mul_pos hch_pos hA) (invDerivConst_pos hδ hA (j - m))

private theorem norm_iteratedDeriv_inv_le_of_le {D : ℝ → ℂ} {t δ A_D L : ℝ}
    (hδ : 0 < δ) (hA : 0 < A_D) (hL1 : 1 ≤ L)
    (hD_smooth : ContDiffAt ℝ (⊤ : ℕ∞) D t)
    (hD_lo : δ ≤ ‖D t‖)
    (hD_ub : ∀ i : ℕ, ‖iteratedDeriv i D t‖ ≤ A_D * L ^ i) :
    ∀ j : ℕ, ‖iteratedDeriv j D⁻¹ t‖ ≤ invDerivConst δ A_D j * L ^ j := by
  have hDt_ne : D t ≠ 0 := fun h => by rw [h, norm_zero] at hD_lo; linarith only [hδ, hD_lo]
  have hg_smooth : ContDiffAt ℝ (⊤ : ℕ∞) D⁻¹ t := hD_smooth.inv hDt_ne
  -- Note `D * D⁻¹ =ᶠ[𝓝 t] 1` since `D` is continuous at `t` and `D t ≠ 0`.
  have hmul_one : (fun y : ℝ => D y * (D⁻¹) y) =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℂ)) := by
    filter_upwards [hD_smooth.continuousAt.eventually_ne hDt_ne] with y hy
    exact mul_inv_cancel₀ hy
  have hiter_zero : ∀ (m : ℕ) (x : ℝ), iteratedDeriv m (fun _ : ℝ => (0 : ℂ)) x = 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [iteratedDeriv_succ, funext ih, deriv_const]
  intro j
  induction j using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | j
    · simp only [invDerivConst, iteratedDeriv_zero, Pi.inv_apply, norm_inv, pow_zero, mul_one]
      rw [← one_div]
      exact one_div_le_one_div_of_le hδ hD_lo
    · have hD_k : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) D t :=
        hD_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      have hg_k : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) D⁻¹ t :=
        hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      have hzero_lhs : iteratedDeriv (j + 1) (fun y : ℝ => D y * (D⁻¹) y) t = 0 := by
        rw [hmul_one.iteratedDeriv_eq (j + 1), iteratedDeriv_succ',
          show deriv (fun _ : ℝ => (1 : ℂ)) = fun _ : ℝ => (0 : ℂ) from funext fun x => deriv_const x (1 : ℂ)]
        exact hiter_zero j t
      have hleib := iteratedDeriv_fun_mul (x := t) (n := j + 1) hD_k hg_k
      rw [hzero_lhs, Finset.sum_range_succ'] at hleib
      simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul, Nat.sub_zero] at hleib
      have hsolve : D t * iteratedDeriv (j + 1) D⁻¹ t =
          -(∑ m ∈ Finset.range (j + 1),
            ((j + 1).choose (m + 1) : ℂ) * iteratedDeriv (m + 1) D t *
              iteratedDeriv (j + 1 - (m + 1)) D⁻¹ t) :=
        eq_neg_of_add_eq_zero_right hleib.symm
      have hnorm_prod := congrArg norm hsolve
      rw [norm_neg] at hnorm_prod
      have hsum_ub : ‖∑ m ∈ Finset.range (j + 1),
          ((j + 1).choose (m + 1) : ℂ) * iteratedDeriv (m + 1) D t *
            iteratedDeriv (j + 1 - (m + 1)) D⁻¹ t‖ ≤
          (∑ m ∈ Finset.range (j + 1),
            ((j + 1).choose (m + 1) : ℝ) * A_D * invDerivConst δ A_D (j - m)) * L ^ (j + 1) := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        have hm_lt : m < j + 1 := Finset.mem_range.mp hm
        have hsub_eq : j + 1 - (m + 1) = j - m := Nat.succ_sub_succ j m
        rw [hsub_eq, norm_mul, norm_mul, Complex.norm_natCast]
        have h1 := hD_ub (m + 1)
        have h2 := ih (j - m) (by omega)
        have hpow_comb : L ^ (m + 1) * L ^ (j - m) = L ^ (j + 1) := by
          rw [← pow_add, show m + 1 + (j - m) = j + 1 by omega]
        calc ((j + 1).choose (m + 1) : ℝ) * ‖iteratedDeriv (m + 1) D t‖ *
              ‖iteratedDeriv (j - m) D⁻¹ t‖
            ≤ ((j + 1).choose (m + 1) : ℝ) * (A_D * L ^ (m + 1)) *
                (invDerivConst δ A_D (j - m) * L ^ (j - m)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by positivity)
          _ = (((j + 1).choose (m + 1) : ℝ) * A_D * invDerivConst δ A_D (j - m)) *
                (L ^ (m + 1) * L ^ (j - m)) := by ring
          _ = (((j + 1).choose (m + 1) : ℝ) * A_D * invDerivConst δ A_D (j - m)) * L ^ (j + 1) := by
              rw [hpow_comb]
      have hdiv_le : ‖iteratedDeriv (j + 1) D⁻¹ t‖ ≤
          ‖D t * iteratedDeriv (j + 1) D⁻¹ t‖ / δ := by
        rw [norm_mul]
        exact (le_div_iff₀' hδ).mpr
          (mul_le_mul_of_nonneg_right hD_lo (norm_nonneg _))
      rw [hnorm_prod] at hdiv_le
      refine hdiv_le.trans ((div_le_div_of_nonneg_right hsum_ub hδ.le).trans_eq ?_)
      simp only [invDerivConst]; ring

private theorem exists_unit_integral_smooth_bump {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ Set.Ioo t₁ t₂ ∧
      (∀ t : ℝ, 0 ≤ χ t) ∧
      ∫ t in t₁..t₂, χ t = 1 := by
  set c_mid : ℝ := (t₁ + t₂) / 2
  have hc_mem : c_mid ∈ Set.Ioo t₁ t₂ := ⟨by dsimp only [c_mid]; linarith only [ht],
    by dsimp only [c_mid]; linarith only [ht]⟩
  obtain ⟨f, hf_tsupp, _, hf_smooth, hf_range, hf_mid⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (isOpen_Ioo.mem_nhds hc_mem)
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => (hf_range ⟨t, rfl⟩).1
  -- Show `0 < ∫ t in t₁..t₂, f t` from `f c_mid = 1` and continuity.
  have hpos_nhds : ∀ᶠ t in 𝓝 c_mid, (1 / 2 : ℝ) ≤ f t ∧ t ∈ Set.Ioo t₁ t₂ := by
    have h1 := hf_smooth.continuous.continuousAt.eventually
      (Ici_mem_nhds (by rw [hf_mid]; norm_num : (1 / 2 : ℝ) < f c_mid))
    exact h1.and (isOpen_Ioo.mem_nhds hc_mem)
  rw [Metric.eventually_nhds_iff] at hpos_nhds
  obtain ⟨ε, hε_pos, hε⟩ := hpos_nhds
  set a₀ : ℝ := c_mid - ε / 2
  set b₀ : ℝ := c_mid + ε / 2
  have ha0_lt_b0 : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith only [hε_pos]
  have ha0_mem : (1 / 2 : ℝ) ≤ f a₀ ∧ a₀ ∈ Set.Ioo t₁ t₂ :=
    hε (by rw [Real.dist_eq]; dsimp only [a₀]; rw [show c_mid - ε / 2 - c_mid = -(ε / 2) by ring,
      abs_neg, abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos)
  have hb0_mem : (1 / 2 : ℝ) ≤ f b₀ ∧ b₀ ∈ Set.Ioo t₁ t₂ :=
    hε (by rw [Real.dist_eq]; dsimp only [b₀]; rw [show c_mid + ε / 2 - c_mid = ε / 2 by ring,
      abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos)
  have ht1_a0 : t₁ ≤ a₀ := ha0_mem.2.1.le
  have hb0_t2 : b₀ ≤ t₂ := hb0_mem.2.2.le
  have hI_all : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
    fun p q => hf_smooth.continuous.intervalIntegrable p q
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hI_all t₁ a₀) (hI_all a₀ b₀)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hI_all t₁ b₀) (hI_all b₀ t₂)
  have hint1_nn : 0 ≤ ∫ t in t₁..a₀, f t := intervalIntegral.integral_nonneg ht1_a0 fun t _ => hf_nn t
  have hint3_nn : 0 ≤ ∫ t in b₀..t₂, f t := intervalIntegral.integral_nonneg hb0_t2 fun t _ => hf_nn t
  have hint2_ge : ε / 2 ≤ ∫ t in a₀..b₀, f t := by
    have hm := intervalIntegral.integral_mono_on ha0_lt_b0.le
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) (hI_all a₀ b₀) fun t ht_ab => by
        have hdist : dist t c_mid < ε := by
          rw [Real.dist_eq, abs_lt]
          dsimp only [a₀, b₀] at ht_ab
          exact ⟨by linarith only [ht_ab.1, hε_pos], by linarith only [ht_ab.2, hε_pos]⟩
        exact (hε hdist).1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (b₀ - a₀) * (1 / 2) = ε / 2 by dsimp only [a₀, b₀]; ring] at hm
    exact hm
  have hint_pos : 0 < ∫ t in t₁..t₂, f t := by
    linarith only [hsplit1, hsplit2, hint1_nn, hint2_ge, hint3_nn, hε_pos]
  set J : ℝ := ∫ t in t₁..t₂, f t
  refine ⟨fun t => f t / J, hf_smooth.div_const J, ?_, fun t => div_nonneg (hf_nn t) hint_pos.le, ?_⟩
  · refine subset_trans (closure_mono ?_) hf_tsupp
    intro t ht_supp
    rw [Function.mem_support] at ht_supp ⊢
    exact fun h0 => ht_supp (by rw [h0, zero_div])
  · simp only [div_eq_inv_mul, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hint_pos.ne'

/-! #### Section 2B: Octave-to-`zeroReSup` Reduction and Inverse Theorem from `SmoothWavepacketClockWidthReading` -/

private theorem sum_Ico_diff_mul_eq_local2 {α : Type*} [CommRing α]
    (f g : ℕ → α) {m K : ℕ} (hmK : m ≤ K) :
    ∑ n ∈ Finset.Ico m K, (f (n + 1) - f n) * g n =
      f K * g K - f m * g m - ∑ n ∈ Finset.Ico m K, f (n + 1) * (g (n + 1) - g n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : m ≤ m + d := by omega
    rw [show m + (d + 1) = (m + d) + 1 by omega,
      Finset.sum_Ico_succ_top hmd, Finset.sum_Ico_succ_top hmd, ih hmd]
    ring

private theorem neg_log_one_sub_sub_le_sq_local2 {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u| ≤ u ^ 2 := by
  have hint1 : IntervalIntegrable (fun y : ℝ => y / (1 - y)) volume 0 u := by
    refine (ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable_of_Icc hu0
    intro y hy; dsimp only [Pi.sub_apply, id]; linarith only [hy.2, hu_half]
  have hint2 : IntervalIntegrable (fun y : ℝ => 2 * y) volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  have hderiv1 : ∀ y ∈ Set.uIcc 0 u,
      HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x) (y / (1 - y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hu0] at hy
    have h1y : 0 < 1 - y := by linarith only [hy.2, hu_half]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
    exact (((hd_sub.log h1y.ne').neg).sub (hasDerivAt_id' y)).congr_deriv (by field_simp [h1y.ne']; ring)
  have hval1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint1
  simp only [sub_zero, Real.log_one, neg_zero] at hval1
  have hderiv2 : ∀ y ∈ Set.uIcc 0 u, HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y :=
    fun y _ => ((hasDerivAt_id' y).pow 2).congr_deriv (by norm_num)
  have hval2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hval2
  have hnonneg : 0 ≤ -Real.log (1 - u) - u := by
    rw [← hval1]
    exact intervalIntegral.integral_nonneg hu0 fun y hy =>
      div_nonneg hy.1 (by linarith only [hy.2, hu_half])
  have hle : -Real.log (1 - u) - u ≤ u ^ 2 := by
    rw [← hval1, ← hval2]
    refine intervalIntegral.integral_mono_on hu0 hint1 hint2 fun y hy => ?_
    have h1y : 1 / 2 ≤ 1 - y := by linarith only [hy.2, hu_half]
    calc y / (1 - y) ≤ y / (1 / 2) := div_le_div_of_nonneg_left hy.1 (by norm_num) h1y
      _ = 2 * y := by ring
  rw [abs_of_nonneg hnonneg]
  exact hle

private theorem abs_exp_sub_one_le_two_abs_local2 {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  have hexp_half_lt2 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      have := Real.exp_one_lt_d9
      linarith only [this]
    nlinarith only [hsq, Real.exp_pos (1 / 2)]
  rcases le_total 0 r with hr0 | hr0
  · have hr_half : r ≤ 1 / 2 := (le_abs_self r).trans hr
    have hint1 : IntervalIntegrable Real.exp volume 0 r := Real.continuous_exp.intervalIntegrable 0 r
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Real.hasDerivAt_exp y) hint1
    rw [Real.exp_zero] at hval
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr0)), abs_of_nonneg hr0, ← hval]
    have hmono := intervalIntegral.integral_mono_on hr0 hint1
      (intervalIntegrable_const (c := (2 : ℝ))) fun y hy =>
        (Real.exp_le_exp.mpr (hy.2.trans hr_half)).trans hexp_half_lt2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  · set u : ℝ := -r
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hr0]
    have hint1 : IntervalIntegrable (fun y : ℝ => Real.exp (-y)) volume 0 u :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -Real.exp (-x)) (f' := fun x : ℝ => Real.exp (-x))
      (fun y _ => (((hasDerivAt_neg y).exp).neg).congr_deriv (by ring)) hint1
    simp only [neg_zero, Real.exp_zero] at hval
    have h1_sub : 1 - Real.exp r = ∫ y in (0 : ℝ)..u, Real.exp (-y) := by
      dsimp only [u] at hval; rw [neg_neg] at hval; linarith only [hval]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hr0)),
      show |r| = u by dsimp only [u]; rw [abs_of_nonpos hr0], h1_sub]
    have hmono := intervalIntegral.integral_mono_on hu0 hint1
      (intervalIntegrable_const (c := (1 : ℝ))) fun y hy =>
        Real.exp_le_one_iff.mpr (by linarith only [hy.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
    linarith only [hmono, hu0]

private theorem bornCoefficient_step_linear_eq_local (σ t : ℝ) (k₀ : ℤ) (n : ℕ) :
    bornCoefficient σ t k₀ (n + 1) - bornCoefficient σ t k₀ n =
      ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) *
        ((phase t (n + 3) : ℂ) ^ (-k₀) - bornCoefficient σ t k₀ n) := by
  have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
    apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
  have hm0_ne : (bornMass σ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hbm_pos n).ne'
  have hm1_ne : (bornMass σ (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hbm_pos (n + 1)).ne'
  by_cases hp : (n + 3).Prime
  · have hins : primes (n + 1) = insert (n + 3) (primes n) := by
      ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
      exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
        fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
    have hnot : n + 3 ∉ primes n := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
    have hmass_succ : bornMass σ (n + 1) = bornWeight σ (n + 3) + bornMass σ n := by
      rw [bornMass, hins, Finset.sum_insert hnot, bornMass]
    rw [bornCoefficient_eq_sum, bornCoefficient_eq_sum, hins, Finset.sum_insert hnot]
    have h1_sub : ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) =
        (bornWeight σ (n + 3) : ℂ) / (bornMass σ (n + 1) : ℂ) := by
      rw [hmass_succ] at hm1_ne ⊢; push_cast at hm1_ne ⊢; field_simp [hm1_ne]; ring
    rw [h1_sub]; rw [hmass_succ] at hm1_ne ⊢; push_cast at hm1_ne ⊢
    field_simp [hm0_ne, hm1_ne]; ring
  · have heq_pr : primes (n + 1) = primes n := by
      ext p; simp only [primes, Nat.mem_primesBelow]
      exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
        fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
    have hm_eq : bornMass σ (n + 1) = bornMass σ n := by rw [bornMass, bornMass, heq_pr]
    rw [bornCoefficient_eq_sum, bornCoefficient_eq_sum, heq_pr, hm_eq, sub_self,
      div_self (hbm_pos n).ne', sub_self, Complex.ofReal_zero, zero_mul]

private theorem theta_deficit_bound_of_shifted_smoothBornMass_diff_local
    (c₀ : ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {M₂ : ℕ} {C_HM : ℝ} (hC_HM : 0 < C_HM)
    (hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |(smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ)) :
    ∃ (m₀ : ℕ) (C_fin : ℝ), 0 < C_fin ∧
      ∀ N : ℕ, m₀ ≤ N →
        ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
          C_fin * ((N + 2 : ℕ) : ℝ) ^ (1 - β) := by
  set m₀ : ℕ := max M₂ 4
  let G : ℕ → ℝ := fun j => (smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀) - bornMass σ j
  let w : ℕ → ℝ := fun j => ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ)
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  have htheta_step : ∀ j : ℕ, 4 ≤ j →
      w j * (bornMass σ (j + 1) - bornMass σ j) =
        Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) := by
    intro j _
    have hth_eq : Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) =
        if (j + 3).Prime then Real.log ((j + 3 : ℕ) : ℝ) else 0 := by
      rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
        Finset.sum_filter, Finset.sum_filter,
        show j + 3 = (j + 2) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.zero_le _)]; ring
    have hbm_eq : bornMass σ (j + 1) - bornMass σ j =
        if (j + 3).Prime then ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ)) else 0 := by
      by_cases hp : (j + 3).Prime
      · have hins : primes (j + 1) = insert (j + 3) (primes j) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : j + 3 ∉ primes j := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
        rw [if_pos hp, bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]; ring
      · have heq_pr : primes (j + 1) = primes j := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        rw [if_neg hp, bornMass, bornMass, heq_pr, sub_self]
    rw [hth_eq, hbm_eq]; split_ifs with hp
    · dsimp only [w]
      have hpos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      calc ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))
          = (((j + 3 : ℕ) : ℝ) ^ (2 * σ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))) * Real.log ((j + 3 : ℕ) : ℝ) := by ring
        _ = Real.log ((j + 3 : ℕ) : ℝ) := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    · ring
  have hsmooth_step_ge1 : ∀ j : ℕ, 4 ≤ j →
      1 ≤ w j * ((smoothBornMass σ ((j + 3 : ℕ) : ℝ) + c₀) - (smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀)) := by
    intro j _
    set x0 : ℝ := ((j + 2 : ℕ) : ℝ)
    set x1 : ℝ := ((j + 3 : ℕ) : ℝ)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ j + 2)
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hx1_pos : 0 < x1 := by linarith only [hx0_2, hx01]
    have hlog1_pos : 0 < Real.log x1 := Real.log_pos (by linarith only [hx0_2, hx1_eq])
    rw [show (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) =
        smoothBornMass σ x1 - smoothBornMass σ x0 by ring,
      smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    have hcont : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm := intervalIntegral.integral_mono_on hx01
      (intervalIntegrable_const (c := x1 ^ (-(2 * σ)) / Real.log x1)) hcont fun u hu =>
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith only [hx0_2, hu.1]) hu.2 (by linarith only [hσ0]))
          hlog1_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
            (Real.log_pos (by linarith only [hx0_2, hu.1]))
            (Real.log_le_log (by linarith only [hx0_2, hu.1]) hu.2))
    rw [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] at hm
    have hw_pos : 0 < w j := mul_pos (Real.rpow_pos_of_pos hx1_pos _) hlog1_pos
    have hprod := mul_le_mul_of_nonneg_left hm hw_pos.le
    have hlhs : w j * (x1 ^ (-(2 * σ)) / Real.log x1) = 1 := by
      dsimp only [w]
      change (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1) = 1
      have h1 : x1 ^ (2 * σ) * x1 ^ (-(2 * σ)) = 1 := by
        rw [← Real.rpow_add hx1_pos, add_neg_cancel, Real.rpow_zero]
      calc (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1)
          = (x1 ^ (2 * σ) * x1 ^ (-(2 * σ))) * (Real.log x1 / Real.log x1) := by ring
        _ = 1 := by rw [h1, div_self hlog1_pos.ne', one_mul]
    rwa [hlhs] at hprod
  have hw_diff_bound : ∀ j : ℕ, 4 ≤ j →
      |w (j + 1) - w j| ≤ 3 * ((j + 3 : ℕ) : ℝ) ^ (2 * σ - 1) * Real.log ((j + 3 : ℕ) : ℝ) := by
    intro j _
    set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
    set u1 : ℝ := ((j + 4 : ℕ) : ℝ)
    have hu0_ge7 : (7 : ℝ) ≤ u0 := by dsimp only [u0]; exact_mod_cast (by omega : 7 ≤ j + 3)
    have hu0_pos : 0 < u0 := by linarith only [hu0_ge7]
    have hu1_eq : u1 = u0 + 1 := by dsimp only [u0, u1]; push_cast; ring
    have hu01 : u0 ≤ u1 := by linarith only [hu1_eq]
    have hlog_u0_ge1 : 1 ≤ Real.log u0 := by
      have hexp_lt7 : Real.exp 1 ≤ 7 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt7.trans hu0_ge7)
      rwa [Real.log_exp] at h
    have hlog_u1_le : Real.log u1 ≤ 2 * Real.log u0 := by
      have h := log_sub_log_le_div_local2 hu0_pos hu01
      rw [show u1 - u0 = 1 by linarith only [hu1_eq]] at h
      have hinv : 1 / u0 ≤ 1 := div_le_one_of_le₀ (by linarith only [hu0_ge7]) hu0_pos.le
      linarith only [h, hinv, hlog_u0_ge1]
    have hrp_diff : u1 ^ (2 * σ) - u0 ^ (2 * σ) ≤ u0 ^ (2 * σ - 1) := by
      have hint : IntervalIntegrable (fun y : ℝ => (2 * σ) * y ^ (2 * σ - 1)) volume u0 u1 :=
        ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun y hy =>
          Or.inl (by linarith only [hu0_pos, hy.1] : y ≠ 0)).intervalIntegrable_of_Icc hu01).const_mul (2 * σ)
      have hd : ∀ y ∈ Set.uIcc u0 u1, HasDerivAt (fun x : ℝ => x ^ (2 * σ)) ((2 * σ) * y ^ (2 * σ - 1)) y := by
        intro y hy; rw [Set.uIcc_of_le hu01] at hy
        exact (Real.hasDerivAt_rpow_const (p := 2 * σ) (Or.inl (by linarith only [hu0_pos, hy.1]))).congr_deriv (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [← hftc]
      have hm := intervalIntegral.integral_mono_on hu01 hint
        (intervalIntegrable_const (c := u0 ^ (2 * σ - 1))) fun y hy => by
          have h1 : y ^ (2 * σ - 1) ≤ u0 ^ (2 * σ - 1) :=
            Real.rpow_le_rpow_of_nonpos hu0_pos hy.1 (by linarith only [hσ1])
          have h2σ_le1 : 2 * σ ≤ 1 := by linarith only [hσ1]
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
            (mul_le_of_le_one_left (Real.rpow_nonneg hu0_pos.le _) h2σ_le1)
      simpa only [intervalIntegral.integral_const, show u1 - u0 = 1 by linarith only [hu1_eq], one_smul] using hm
    have hw_nn : w j ≤ w (j + 1) :=
      mul_le_mul (Real.rpow_le_rpow hu0_pos.le hu01 (by positivity))
        (Real.log_le_log hu0_pos hu01) (by positivity) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hw_nn)]
    dsimp only [w]
    change u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0 ≤
      3 * u0 ^ (2 * σ - 1) * Real.log u0
    have hsplit_w : u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0 =
        (u1 ^ (2 * σ) - u0 ^ (2 * σ)) * Real.log u1 +
          u0 ^ (2 * σ) * (Real.log u1 - Real.log u0) := by ring
    rw [hsplit_w]
    have hp1 : (u1 ^ (2 * σ) - u0 ^ (2 * σ)) * Real.log u1 ≤
        2 * u0 ^ (2 * σ - 1) * Real.log u0 := by
      have hm := mul_le_mul hrp_diff hlog_u1_le
        (Real.log_nonneg (by linarith only [hu0_ge7, hu01])) (Real.rpow_nonneg hu0_pos.le _)
      linarith only [hm,
        show u0 ^ (2 * σ - 1) * (2 * Real.log u0) = 2 * u0 ^ (2 * σ - 1) * Real.log u0 by ring]
    have hp2 : u0 ^ (2 * σ) * (Real.log u1 - Real.log u0) ≤
        u0 ^ (2 * σ - 1) * Real.log u0 := by
      have hlg := log_sub_log_le_div_local2 hu0_pos hu01
      rw [show u1 - u0 = 1 by linarith only [hu1_eq], one_div] at hlg
      calc u0 ^ (2 * σ) * (Real.log u1 - Real.log u0)
          ≤ u0 ^ (2 * σ) * u0⁻¹ := mul_le_mul_of_nonneg_left hlg (Real.rpow_nonneg hu0_pos.le _)
        _ = u0 ^ (2 * σ - 1) * 1 := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hu0_pos, ← sub_eq_add_neg, mul_one]
        _ ≤ u0 ^ (2 * σ - 1) * Real.log u0 :=
            mul_le_mul_of_nonneg_left hlog_u0_ge1 (Real.rpow_nonneg hu0_pos.le _)
    linarith only [hp1, hp2]
  set C₀ : ℝ := |((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ) - G m₀ * w m₀|
  set C_fin : ℝ := C₀ + 4 * C_HM + 3 * C_HM / (1 - β) + 1
  refine ⟨m₀, C_fin, by dsimp only [C_fin, C₀]; positivity, fun N hN => ?_⟩
  have hm0_M2 : M₂ ≤ m₀ := le_max_left M₂ 4
  have hm0_4 : 4 ≤ m₀ := le_max_right M₂ 4
  have htel_lhs : (((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ)) -
      (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.Ico m₀ N,
        (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction d with
    | zero => simp
    | succ d ih =>
      have hmd : m₀ ≤ m₀ + d := by omega
      rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd]
      have hih := ih hmd
      have hc1 : ((m₀ + d + 1 + 2 : ℕ) : ℝ) = ((m₀ + d + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m₀ + d + 1 + 2 = m₀ + d + 3)
      rw [hc1]; push_cast at hih ⊢; linarith only [hih]
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge6 : (6 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 6 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge6]
  have h1_le_xN_pow : 1 ≤ xN ^ (1 - β) := Real.one_le_rpow (by linarith only [hxN_ge6]) h1_sub_β.le
  have hstep_le : ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
      (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) +
        (G N * w N - G m₀ * w m₀ - ∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) := by
    have hsum_le : ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.Ico m₀ N, (G (j + 1) - G j) * w j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hs1 := hsmooth_step_ge1 j hj4
      have ht1 := htheta_step j hj4
      dsimp only [G]
      rw [show ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) by push_cast; ring]
      linarith only [hs1, ht1,
        show ((smoothBornMass σ ((j + 3 : ℕ) : ℝ) + c₀) - bornMass σ (j + 1) -
            ((smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀) - bornMass σ j)) * w j =
          w j * ((smoothBornMass σ ((j + 3 : ℕ) : ℝ) + c₀) - (smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀)) -
            w j * (bornMass σ (j + 1) - bornMass σ j) by ring]
    rw [sum_Ico_diff_mul_eq_local2 G w hN] at hsum_le
    linarith only [htel_lhs, hsum_le]
  have hGN_wN : |G N * w N| ≤ 4 * C_HM * xN ^ (1 - β) := by
    have hGN := hmass_diff N (le_trans hm0_M2 hN)
    set xN1 : ℝ := ((N + 3 : ℕ) : ℝ)
    have hxN_le1 : xN ≤ xN1 := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 2 ≤ N + 3)
    have hxN1_le2 : xN1 ≤ 2 * xN := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 3 ≤ 2 * (N + 2))
    have hlog_xN_ge1 : 1 ≤ Real.log xN := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxN_ge6)
      rwa [Real.log_exp] at h
    have hlog_xN_pos : 0 < Real.log xN := lt_of_lt_of_le zero_lt_one hlog_xN_ge1
    have hlog_xN1_le : Real.log xN1 ≤ 2 * Real.log xN := by
      have h := log_sub_log_le_div_local2 hxN_pos hxN_le1
      rw [show xN1 - xN = 1 by dsimp only [xN, xN1]; push_cast; ring] at h
      have hinv : 1 / xN ≤ 1 := div_le_one_of_le₀ (by linarith only [hxN_ge6]) hxN_pos.le
      linarith only [h, hinv, hlog_xN_ge1]
    have hrp_2σ : xN1 ^ (2 * σ) ≤ 2 * xN ^ (2 * σ) := by
      calc xN1 ^ (2 * σ) ≤ (2 * xN) ^ (2 * σ) :=
            Real.rpow_le_rpow (hxN_pos.trans_le hxN_le1).le hxN1_le2 (by linarith only [hσ0])
        _ = (2 : ℝ) ^ (2 * σ) * xN ^ (2 * σ) := Real.mul_rpow zero_le_two hxN_pos.le
        _ ≤ 2 * xN ^ (2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hσ1])).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hxN_pos.le _)
    have hwN_le : |w N| ≤ 4 * xN ^ (2 * σ) * Real.log xN := by
      dsimp only [w]
      have hpos : 0 ≤ xN1 ^ (2 * σ) * Real.log xN1 :=
        mul_nonneg (Real.rpow_nonneg (hxN_pos.trans_le hxN_le1).le _)
          (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1]))
      change |xN1 ^ (2 * σ) * Real.log xN1| ≤ 4 * xN ^ (2 * σ) * Real.log xN
      rw [abs_of_nonneg hpos]
      calc xN1 ^ (2 * σ) * Real.log xN1
          ≤ (2 * xN ^ (2 * σ)) * (2 * Real.log xN) :=
            mul_le_mul hrp_2σ hlog_xN1_le
              (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1])) (by positivity)
        _ = 4 * xN ^ (2 * σ) * Real.log xN := by ring
    rw [abs_mul]
    calc |G N| * |w N|
        ≤ (C_HM * xN ^ (1 - 2 * σ - β) / Real.log xN) * (4 * xN ^ (2 * σ) * Real.log xN) :=
          mul_le_mul hGN hwN_le (abs_nonneg _) (by positivity)
      _ = 4 * C_HM * (xN ^ (1 - 2 * σ - β) * xN ^ (2 * σ)) := by field_simp [hlog_xN_pos.ne']
      _ = 4 * C_HM * xN ^ (1 - β) := by
          rw [← Real.rpow_add hxN_pos, show 1 - 2 * σ - β + 2 * σ = 1 - β by ring]
  have hsbp_bound : |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)| ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    have hsum_rpow : ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ xN ^ (1 - β) / (1 - β) := by
      have hstep_int : ∀ j : ℕ, 4 ≤ j →
          ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) := by
        intro j _
        set a0 : ℝ := ((j + 2 : ℕ) : ℝ)
        set a1 : ℝ := ((j + 3 : ℕ) : ℝ)
        have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
        have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; exact_mod_cast (by omega : j + 2 ≤ j + 3)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume a0 a1 :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [ha0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc ha01
        have hm := intervalIntegral.integral_mono_on ha01
          (intervalIntegrable_const (c := a1 ^ (-β))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0_pos hu.1) hu.2 (by linarith only [hβ0])
        simpa only [intervalIntegral.integral_const,
          show a1 - a0 = 1 by dsimp only [a0, a1]; push_cast; ring, one_smul] using hm
      have hadj_int : ∀ k : ℕ, m₀ ≤ k →
          (∑ j ∈ Finset.Ico m₀ k, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β)) =
            ∫ u in ((m₀ + 2 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-β) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ih hmd]
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              ((m₀ + 2 : ℕ) : ℝ) (((m₀ + d) + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + 2 ≤ m₀ + d + 2))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              (((m₀ + d) + 2 : ℕ) : ℝ) (((m₀ + d) + 3 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ (((m₀ + d) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + d + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + d + 2 ≤ m₀ + d + 3))
          rw [show (((m₀ + d) + 1 + 2 : ℕ) : ℝ) = (((m₀ + d) + 3 : ℕ) : ℝ) by push_cast; ring]
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have htot_int : (∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β)) ≤ xN ^ (1 - β) / (1 - β) := by
        have hm2 : 2 ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
        have hmN : ((m₀ + 2 : ℕ) : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : m₀ + 2 ≤ N + 2)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - β) - 1)) volume ((m₀ + 2 : ℕ) : ℝ) xN :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hm2, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hmN
        have hd : ∀ u ∈ Set.uIcc ((m₀ + 2 : ℕ) : ℝ) xN,
            HasDerivAt (fun y : ℝ => y ^ (1 - β) / (1 - β)) (u ^ ((1 - β) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hmN] at hu
          have hu0 : 0 < u := by linarith only [hm2, hu.1]
          exact ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu0.ne')).div_const (1 - β)).congr_deriv
            (mul_div_cancel_left₀ _ h1_sub_β.ne')
        rw [show (-β : ℝ) = (1 - β) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hnn : 0 ≤ (((m₀ + 2 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
          div_nonneg (Real.rpow_nonneg (by positivity) _) h1_sub_β.le
        linarith only [hnn]
      calc ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β)
          ≤ ∑ j ∈ Finset.Ico m₀ N, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) :=
            Finset.sum_le_sum fun j hj => hstep_int j (le_trans hm0_4 (Finset.mem_Ico.mp hj).1)
        _ = ∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β) := hadj_int N hN
        _ ≤ xN ^ (1 - β) / (1 - β) := htot_int
    have hterm : ∀ j ∈ Finset.Ico m₀ N,
        |G (j + 1) * (w (j + 1) - w j)| ≤ 3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β) := by
      intro j hj
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hj_M2 : M₂ ≤ j := le_trans hm0_M2 (Finset.mem_Ico.mp hj).1
      have hGj1 := hmass_diff (j + 1) (by omega)
      have hc3 : ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
      dsimp only [G]
      rw [hc3] at hGj1 ⊢
      set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
      have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
      have hlog_u0_pos : 0 < Real.log u0 :=
        Real.log_pos (by dsimp only [u0]; exact_mod_cast (by omega : 1 < j + 3))
      rw [abs_mul]
      calc |(smoothBornMass σ u0 + c₀) - bornMass σ (j + 1)| * |w (j + 1) - w j|
          ≤ (C_HM * u0 ^ (1 - 2 * σ - β) / Real.log u0) * (3 * u0 ^ (2 * σ - 1) * Real.log u0) :=
            mul_le_mul hGj1 (hw_diff_bound j hj4) (abs_nonneg _) (by positivity)
        _ = 3 * C_HM * (u0 ^ (1 - 2 * σ - β) * u0 ^ (2 * σ - 1)) := by field_simp [hlog_u0_pos.ne']
        _ = 3 * C_HM * u0 ^ (-β) := by
            rw [← Real.rpow_add hu0_pos, show 1 - 2 * σ - β + (2 * σ - 1) = -β by ring]
    calc |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)|
        ≤ ∑ j ∈ Finset.Ico m₀ N, |G (j + 1) * (w (j + 1) - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m₀ N, (3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β)) := Finset.sum_le_sum hterm
      _ = 3 * C_HM * ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) := by rw [← Finset.mul_sum]
      _ ≤ 3 * C_HM * (xN ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by ring
  have hC0_le : (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) - G m₀ * w m₀ ≤
      C₀ * xN ^ (1 - β) :=
    (le_abs_self _).trans ((mul_one C₀).symm.le.trans
      (mul_le_mul_of_nonneg_left h1_le_xN_pow (by dsimp only [C₀]; positivity)))
  have hGN_le : G N * w N ≤ 4 * C_HM * xN ^ (1 - β) := (le_abs_self _).trans hGN_wN
  have hsbp_le : -(∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := (neg_le_abs _).trans hsbp_bound
  have htot : xN - Chebyshev.theta xN ≤ (C₀ + 4 * C_HM + 3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    linarith only [hstep_le, hC0_le, hGN_le, hsbp_le]
  exact htot.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C_fin]; linarith only) (Real.rpow_nonneg hxN_pos.le _))

private theorem dyadic_octave_sum_to_zeroReSup_le_local
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {β' : ℝ} (hβ'0 : 0 < β') (hβ'_half : β' < 1 / 2)
    (c₀ : ℝ) {C_oct : ℝ} (hC_oct_pos : 0 < C_oct) {M₁ : ℕ}
    (hoct : ∀ m : ℕ, M₁ ≤ m →
      |Real.log (bornMass σ (2 * m + 2) / (smoothBornMass σ ((2 * m + 2 + 2 : ℕ) : ℝ) + c₀)) -
          Real.log (bornMass σ m / (smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀))| ≤
        C_oct * ((m + 2 : ℕ) : ℝ) ^ (-β')) :
    _root_.RHTower.zeroReSup ≤ 1 - β' := by
  by_contra h1β'_lt_sup
  replace h1β'_lt_sup : 1 - β' < _root_.RHTower.zeroReSup := not_le.mp h1β'_lt_sup
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let r' : ℕ → ℝ := fun n => Real.log (bornMass σ n / H n)
  have hH_asymp : Tendsto (fun n : ℕ => H n * sc n) atTop (𝓝 1) :=
    (smoothBornMass_add_const_asymptotic_local c₀ hσ0 hσ1).comp hx_top
  have hM_asymp : Tendsto (fun n : ℕ => bornMass σ n * sc n) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq, sc]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    congr 1; exact Finset.sum_congr rfl fun p _ => by
      rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
  have hr'_lim : Tendsto r' atTop (𝓝 0) := by
    have hquot := hM_asymp.div hH_asymp one_ne_zero
    rw [div_one] at hquot
    have hlog_lim := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply, Pi.div_apply, r', sc, xseq]
    have hxn_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hsc_ne : a * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ a ≠ 0 :=
      (div_pos (mul_pos ha0 (Real.log_pos hxn_gt1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hxn_gt1) a)).ne'
    rw [mul_div_mul_right _ _ hsc_ne]
  let τ : ℕ → ℕ := fun k => 2 * k + 2
  have hτ_ge : ∀ (j k : ℕ), k + j ≤ τ^[j] k := by
    intro j; induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k; have h := ih k; rw [Function.iterate_succ_apply']
      change k + (j + 1) ≤ 2 * (τ^[j] k) + 2; omega
  have hτ_x : ∀ (j k : ℕ), xseq (τ^[j] k) = (2 : ℝ) ^ j * xseq k := by
    intro j; induction j with
    | zero => intro k; simp [xseq]
    | succ j ih =>
      intro k; rw [Function.iterate_succ_apply', pow_succ']
      have hk := ih k; dsimp only [xseq, τ] at hk ⊢; push_cast at hk ⊢; linarith only [hk]
  set q_r : ℝ := (2 : ℝ) ^ (-β')
  have hq_pos : 0 < q_r := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q_r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hβ'0])
  have h1q_pos : 0 < 1 - q_r := by linarith only [hq_lt1]
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, q_r ^ j ≤ 1 / (1 - q_r) := by
    intro K
    have hid : (1 - q_r) * ∑ j ∈ Finset.range K, q_r ^ j = 1 - q_r ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    exact (le_div_iff₀' h1q_pos).mpr (by rw [hid]; linarith only [pow_nonneg hq_pos.le K])
  set C_r : ℝ := C_oct / (1 - q_r)
  have hC_r_pos : 0 < C_r := div_pos hC_oct_pos h1q_pos
  have hr'_bound : ∀ m : ℕ, M₁ ≤ m → |r' m| ≤ C_r * (xseq m) ^ (-β') := by
    intro m hm
    have hK_bound : ∀ K : ℕ, |r' m - r' (τ^[K] m)| ≤ C_r * (xseq m) ^ (-β') := by
      intro K
      have htel : r' m - r' (τ^[K] m) = ∑ j ∈ Finset.range K, (r' (τ^[j] m) - r' (τ (τ^[j] m))) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, Function.iterate_succ_apply', ← ih]; ring
      rw [htel]
      have hterm : ∀ j ∈ Finset.range K,
          |r' (τ^[j] m) - r' (τ (τ^[j] m))| ≤ C_oct * (xseq m) ^ (-β') * q_r ^ j := by
        intro j _
        have hkj : M₁ ≤ τ^[j] m := le_trans hm (le_trans (Nat.le_add_right m j) (hτ_ge j m))
        have ho := hoct (τ^[j] m) hkj
        change |r' (τ (τ^[j] m)) - r' (τ^[j] m)| ≤ C_oct * (xseq (τ^[j] m)) ^ (-β') at ho
        rw [abs_sub_comm] at ho
        have hx_pow : (xseq (τ^[j] m)) ^ (-β') = (xseq m) ^ (-β') * q_r ^ j := by
          rw [hτ_x j m, Real.mul_rpow (pow_nonneg zero_le_two j) (by dsimp only [xseq]; positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            mul_comm (j : ℝ) (-β'), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          dsimp only [q_r]; ring
        rwa [hx_pow, ← mul_assoc] at ho
      calc |∑ j ∈ Finset.range K, (r' (τ^[j] m) - r' (τ (τ^[j] m)))|
          ≤ ∑ j ∈ Finset.range K, |r' (τ^[j] m) - r' (τ (τ^[j] m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range K, (C_oct * (xseq m) ^ (-β') * q_r ^ j) := Finset.sum_le_sum hterm
        _ = C_oct * (xseq m) ^ (-β') * ∑ j ∈ Finset.range K, q_r ^ j := by rw [← Finset.mul_sum]
        _ ≤ C_oct * (xseq m) ^ (-β') * (1 / (1 - q_r)) :=
            mul_le_mul_of_nonneg_left (hgeom K)
              (mul_nonneg hC_oct_pos.le (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _))
        _ = C_r * (xseq m) ^ (-β') := by dsimp only [C_r]; ring
    have hτ_top : Tendsto (fun K : ℕ => τ^[K] m) atTop atTop :=
      tendsto_atTop_mono (fun K => le_trans (Nat.le_add_left K m) (hτ_ge K m)) tendsto_id
    have hlim_K : Tendsto (fun K : ℕ => |r' m - r' (τ^[K] m)|) atTop (𝓝 |r' m|) := by
      have hs := ((tendsto_const_nhds (x := r' m)).sub (hr'_lim.comp hτ_top)).abs
      rwa [sub_zero] at hs
    exact le_of_tendsto hlim_K (Eventually.of_forall hK_bound)
  have hev_M2 : ∀ᶠ m : ℕ in atTop,
      (1 / 2 ≤ H m * sc m ∧ H m * sc m ≤ 2) ∧ C_r * (xseq m) ^ (-β') ≤ 1 / 2 := by
    have h0' : Tendsto (fun m : ℕ => C_r * (xseq m) ^ (-β')) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop hβ'0).comp hx_top).const_mul C_r
      rwa [mul_zero] at hm
    exact (hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))).and
      (h0'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [Filter.eventually_atTop] at hev_M2
  obtain ⟨N_m2, hN_m2⟩ := hev_M2
  set M₂ : ℕ := max M₁ N_m2
  set C_HM : ℝ := 4 * C_r / a
  have hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |(smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β') / Real.log ((m + 2 : ℕ) : ℝ) := by
    intro m hm
    have hm_M1 : M₁ ≤ m := le_trans (le_max_left M₁ N_m2) hm
    obtain ⟨⟨hH_lo, hH_hi⟩, hCr_half⟩ := hN_m2 m (le_trans (le_max_right M₁ N_m2) hm)
    set xm : ℝ := xseq m
    have hxm_pos : 0 < xm := by dsimp only [xm, xseq]; positivity
    have hlog_pos : 0 < Real.log xm := Real.log_pos (by dsimp only [xm, xseq]; exact_mod_cast (by omega : 1 < m + 2))
    have hxa_pos : 0 < xm ^ a := Real.rpow_pos_of_pos hxm_pos a
    have hsc_pos : 0 < sc m := div_pos (mul_pos ha0 hlog_pos) hxa_pos
    have hH_pos : 0 < H m :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    have hH_upper : H m ≤ 2 * xm ^ a / (a * Real.log xm) := by
      refine ((le_div_iff₀ hsc_pos).mpr hH_hi).trans (le_of_eq ?_)
      dsimp only [sc, xm]; field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
    have hM_pos : 0 < bornMass σ m := by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hrm_le : |r' m| ≤ C_r * xm ^ (-β') := hr'_bound m hm_M1
    have hrm_half : |r' m| ≤ 1 / 2 := hrm_le.trans hCr_half
    have hexp_rm : Real.exp (r' m) = bornMass σ m / H m := Real.exp_log (div_pos hM_pos hH_pos)
    have hdiff_eq : |H m - bornMass σ m| = H m * |Real.exp (r' m) - 1| := by
      rw [hexp_rm, show H m - bornMass σ m = -(H m * (bornMass σ m / H m - 1)) by
        field_simp [hH_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hH_pos]
    change |H m - bornMass σ m| ≤ C_HM * xm ^ (1 - 2 * σ - β') / Real.log xm
    rw [hdiff_eq]
    calc H m * |Real.exp (r' m) - 1|
        ≤ (2 * xm ^ a / (a * Real.log xm)) * (2 * (C_r * xm ^ (-β'))) :=
          mul_le_mul hH_upper
            ((abs_exp_sub_one_le_two_abs_local2 hrm_half).trans (mul_le_mul_of_nonneg_left hrm_le zero_le_two))
            (abs_nonneg _) (by positivity)
      _ = (4 * C_r / a) * (xm ^ a * xm ^ (-β')) / Real.log xm := by ring
      _ = C_HM * xm ^ (1 - 2 * σ - β') / Real.log xm := by
          rw [← Real.rpow_add hxm_pos, show a + -β' = 1 - 2 * σ - β' by linarith only [ha_def]]
  obtain ⟨m₀, C_fin, _, hth_upper⟩ :=
    theta_deficit_bound_of_shifted_smoothBornMass_diff_local c₀ hσ0 hσ1 hβ'0 hβ'_half
      (by dsimp only [C_HM]; positivity) hmass_diff
  set b : ℝ := ((1 - β') + _root_.RHTower.zeroReSup) / 2 with hb_def
  have hb_lt_sup : b < _root_.RHTower.zeroReSup := by linarith only [hb_def, h1β'_lt_sup]
  have hb_gt_1β : 1 - β' < b := by linarith only [hb_def, h1β'_lt_sup]
  have hb_pos : 0 < b := by linarith only [hb_gt_1β, hβ'_half]
  set η_gap : ℝ := b - (1 - β') with hη_gap
  have hη_pos : 0 < η_gap := by linarith only [hη_gap, hb_gt_1β]
  have hgrow : Tendsto (fun y : ℝ => (y - 1) ^ η_gap) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hlow := _root_.RHTower.frequently_chebyshevPsi_sub_lt_neg_rpow hb_lt_sup
  have hev_y := (eventually_ge_atTop (((m₀ + 6 : ℕ) : ℝ))).and
    (hgrow.eventually_gt_atTop (C_fin + 1))
  obtain ⟨y, hy_lt, hy_ge_m0, hy_gt_C⟩ := (hlow.and_eventually hev_y).exists
  have hy_ge6 : (6 : ℝ) ≤ y := le_trans (by exact_mod_cast (by omega : 6 ≤ m₀ + 6)) hy_ge_m0
  set M : ℕ := ⌊y⌋₊
  have hy_pos : 0 < y := by linarith only [hy_ge6]
  have hM_le_y : (M : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_M1 : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM_ge : m₀ + 6 ≤ M := Nat.le_floor hy_ge_m0
  set N : ℕ := M - 2
  have hN_ge_m0 : m₀ ≤ N := by omega
  have hN2_eq : N + 2 = M := by omega
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 4 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
  have htheta_fl : Chebyshev.theta y = Chebyshev.theta xN := by
    dsimp only [xN]; rw [hN2_eq, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  have hth_le_psi : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hdiff_gt : y ^ b - 1 < xN - Chebyshev.theta xN := by
    rw [← htheta_fl]; dsimp only [xN]; rw [hN2_eq]
    linarith only [hy_lt, hth_le_psi, hy_lt_M1]
  have hxb_le_yb : xN ^ b ≤ y ^ b := by
    dsimp only [xN]; rw [hN2_eq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_y hb_pos.le
  have hxN_up : xN - Chebyshev.theta xN ≤ C_fin * xN ^ (1 - β') := hth_upper N hN_ge_m0
  have h1_le_pow : 1 ≤ xN ^ (1 - β') :=
    Real.one_le_rpow (by linarith only [hxN_ge4]) (by linarith only [hβ'_half])
  have hxb_lt : xN ^ b < (C_fin + 1) * xN ^ (1 - β') := by
    linarith only [hxb_le_yb, hdiff_gt, hxN_up, h1_le_pow]
  have hxb_split : xN ^ b = xN ^ η_gap * xN ^ (1 - β') := by
    rw [← Real.rpow_add hxN_pos]; congr 1; linarith only [hη_gap]
  rw [hxb_split] at hxb_lt
  have hpow_1β_pos : 0 < xN ^ (1 - β') := Real.rpow_pos_of_pos hxN_pos _
  have hxN_η_lt : xN ^ η_gap < C_fin + 1 := by nlinarith only [hxb_lt, hpow_1β_pos]
  have hy1_le_xN : y - 1 ≤ xN := by dsimp only [xN]; rw [hN2_eq]; linarith only [hy_lt_M1]
  have hy1_pow_le : (y - 1) ^ η_gap ≤ xN ^ η_gap :=
    Real.rpow_le_rpow (by linarith only [hy_ge6]) hy1_le_xN hη_pos.le
  linarith only [hy_gt_C, hy1_pow_le, hxN_η_lt]

private theorem dyadic_octave_log_ratio_quad_bound_local
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β' : ℝ} (_hβ'0 : 0 < β') (_hβ'_half : β' < 1 / 2)
    (c₀ : ℝ) {m : ℕ} (hm4 : 4 ≤ m)
    (hHm_lo : ∀ b : ℕ, m ≤ b →
      1 / 2 ≤ (smoothBornMass σ ((b + 2 : ℕ) : ℝ) + c₀) *
        ((1 - 2 * σ) * Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hMm_lo : ∀ b : ℕ, m ≤ b →
      1 / 2 ≤ bornMass σ b *
        ((1 - 2 * σ) * Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hstep_half : ∀ b : ℕ, m ≤ b →
      2 * (1 - 2 * σ) * (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ)) ≤ 1 / 2)
    (hlog2_xm : (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ (1 - β') ≤ 1) :
    (∀ n ∈ Finset.Ico m (2 * m + 2),
      0 ≤ 1 - bornMass σ n / bornMass σ (n + 1) ∧
      1 - bornMass σ n / bornMass σ (n + 1) ≤
        4 * (1 - 2 * σ) * Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ∧
    (∀ n ∈ Finset.Ico m (2 * m + 2),
      0 ≤ 1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
        (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀) ∧
      1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
        (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀) ≤
        4 * (1 - 2 * σ) * Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ∧
    |Real.log (bornMass σ (2 * m + 2) / (smoothBornMass σ ((2 * m + 2 + 2 : ℕ) : ℝ) + c₀)) -
        Real.log (bornMass σ m / (smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀))| ≤
      32 * (1 - 2 * σ) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ (-β') +
        |∑ n ∈ Finset.Ico m (2 * m + 2),
          ((1 - bornMass σ n / bornMass σ (n + 1)) -
            (1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
              (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀)))| := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
  let u_s : ℕ → ℝ := fun n => 1 - H n / H (n + 1)
  let r' : ℕ → ℝ := fun n => Real.log (bornMass σ n / H n)
  set K : ℕ := 2 * m + 2
  have hmK : m ≤ K := by omega
  set xm : ℝ := xseq m
  have hxm_ge6 : (6 : ℝ) ≤ xm := by dsimp only [xm, xseq]; exact_mod_cast (by omega : 6 ≤ m + 2)
  have hxm_pos : 0 < xm := by linarith only [hxm_ge6]
  have hlog_xm_ge1 : 1 ≤ Real.log xm := by
    have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxm_ge6)
    rwa [Real.log_exp] at h
  have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
    rw [Nat.card_Ico]; dsimp only [K, xm, xseq]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
  have hud_info : ∀ n ∈ Finset.Ico m K,
      0 ≤ u_d n ∧ u_d n ≤ 1 / 2 ∧ u_d n ≤ 4 * a * Real.log xm / xm := by
    intro n hn
    have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
    have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hud_nn_le : 0 ≤ u_d n ∧ u_d n ≤ ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
      dsimp only [u_d]
      by_cases hp : (n + 3).Prime
      · have hins : primes (n + 1) = insert (n + 3) (primes n) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : n + 3 ∉ primes n := fun hm' => (Nat.mem_primesBelow.mp hm').1.ne rfl
        have hsucc : bornMass σ (n + 1) = ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) + bornMass σ n := by
          rw [bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]
        have h1 : 1 - bornMass σ n / bornMass σ (n + 1) =
            ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
          have hm1_ne := (hbm_pos (n + 1)).ne'
          rw [hsucc] at hm1_ne ⊢; field_simp [hm1_ne]; ring
        rw [h1]; exact ⟨div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos (n + 1)).le, le_rfl⟩
      · have heq_pr : primes (n + 1) = primes n := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        have h1 : bornMass σ (n + 1) = bornMass σ n := by rw [bornMass, bornMass, heq_pr]
        rw [h1, div_self (hbm_pos n).ne', sub_self]
        exact ⟨le_rfl, div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos n).le⟩
    have hM_n1_lo : 1 / 2 ≤ bornMass σ (n + 1) * sc (n + 1) := hMm_lo (n + 1) (by omega)
    have hud_half_raw : 2 * a * (Real.log (xseq (n + 1)) / xseq (n + 1)) ≤ 1 / 2 :=
      hstep_half (n + 1) (by omega)
    set xn1 : ℝ := xseq (n + 1)
    have hxn1_eq : xn1 = ((n + 3 : ℕ) : ℝ) := rfl
    have hxn1_pos : 0 < xn1 := by rw [hxn1_eq]; positivity
    have hlog_xn1_pos : 0 < Real.log xn1 :=
      Real.log_pos (by rw [hxn1_eq]; exact_mod_cast (by omega : 1 < n + 3))
    have hsc1_pos : 0 < sc (n + 1) :=
      div_pos (mul_pos ha0 hlog_xn1_pos) (Real.rpow_pos_of_pos hxn1_pos a)
    have hM1_bound : xn1 ^ a / (2 * a * Real.log xn1) ≤ bornMass σ (n + 1) := by
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc1_pos).mpr hM_n1_lo)
      dsimp only [sc, xn1]
      field_simp [ha0.ne', hlog_xn1_pos.ne', (Real.rpow_pos_of_pos hxn1_pos a).ne']
    have hud_le_xn1 : u_d n ≤ 2 * a * (Real.log xn1 / xn1) := by
      calc u_d n ≤ xn1 ^ (-(2 * σ)) / bornMass σ (n + 1) := by rw [hxn1_eq]; exact hud_nn_le.2
        _ ≤ xn1 ^ (-(2 * σ)) / (xn1 ^ a / (2 * a * Real.log xn1)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hxn1_pos.le _)
              (div_pos (Real.rpow_pos_of_pos hxn1_pos a) (by positivity)) hM1_bound
        _ = 2 * a * (Real.log xn1 / xn1) := by
            have hxa_split : xn1 ^ a = xn1 ^ (-(2 * σ)) * xn1 := by
              rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hxn1_pos, Real.rpow_one]
            rw [hxa_split]
            have hrp_ne : xn1 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hxn1_pos _).ne'
            field_simp [hrp_ne, hlog_xn1_pos.ne', hxn1_pos.ne', ha0.ne']
    have hxn1_le_2xm : xn1 ≤ 2 * xm := by
      rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : n + 3 ≤ 2 * (m + 2))
    have hlog_xn1_le : Real.log xn1 ≤ 2 * Real.log xm := by
      have h1 := Real.log_le_log hxn1_pos hxn1_le_2xm
      rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      linarith only [h1, hlog2_le1, hlog_xm_ge1]
    have hud_xm : u_d n ≤ 4 * a * Real.log xm / xm := by
      calc u_d n ≤ (2 * a * Real.log xn1) / xn1 := by linarith only [hud_le_xn1,
            show 2 * a * (Real.log xn1 / xn1) = (2 * a * Real.log xn1) / xn1 by ring]
        _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_xn1_le (by positivity)) hxn1_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hxm_pos
                (by rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 3)))
        _ = 4 * a * Real.log xm / xm := by ring
    exact ⟨hud_nn_le.1, hud_le_xn1.trans hud_half_raw, hud_xm⟩
  have hus_info : ∀ n ∈ Finset.Ico m K,
      0 ≤ u_s n ∧ u_s n ≤ 1 / 2 ∧ u_s n ≤ 4 * a * Real.log xm / xm := by
    intro n hn
    have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
    set x0 : ℝ := xseq n
    set x1 : ℝ := xseq (n + 1)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0, xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
    have hx0_pos : 0 < x0 := by linarith only [hx0_2]
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1, xseq]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
    have hsc0_pos : 0 < sc n :=
      div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
    have hH0_lo : 1 / 2 ≤ H n * sc n := hHm_lo n hn_m
    have hH0_bound : x0 ^ a / (2 * a * Real.log x0) ≤ H n := by
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc0_pos).mpr hH0_lo)
      dsimp only [sc, x0]
      field_simp [ha0.ne', hlog0_pos.ne', (Real.rpow_pos_of_pos hx0_pos a).ne']
    have hΔH_eq : H (n + 1) - H n = ∫ u in x0..x1, u ^ (-(2 * σ)) / Real.log u := by
      change (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) = _
      have hsub : (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) =
          smoothBornMass σ x1 - smoothBornMass σ x0 := by ring
      rw [hsub, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    have hΔH_nn : 0 ≤ H (n + 1) - H n := by
      rw [hΔH_eq]
      exact intervalIntegral.integral_nonneg hx01 fun u hu =>
        div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le
    have hΔH_le : H (n + 1) - H n ≤ x0 ^ (-(2 * σ)) / Real.log x0 := by
      rw [hΔH_eq]
      have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
        (ContinuousOn.div
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
          (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
            (by linarith only [hx0_2, hu.1] : u ≠ 0))
          fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
      have hm' := intervalIntegral.integral_mono_on hx01 hI_r
        (intervalIntegrable_const (c := x0 ^ (-(2 * σ)) / Real.log x0)) fun u hu =>
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1 (by linarith only [hσ0]))
            (Real.log_pos (by linarith only [hx0_2, hu.1])).le).trans
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
              (Real.log_le_log hx0_pos hu.1))
      simpa only [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq],
        one_smul] using hm'
    have hH1_ge_x0 : x0 ^ a / (2 * a * Real.log x0) ≤ H (n + 1) := by linarith only [hH0_bound, hΔH_nn]
    have hH1_pos : 0 < H (n + 1) :=
      lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0
    have hus_eq : u_s n = (H (n + 1) - H n) / H (n + 1) := by
      dsimp only [u_s]; field_simp [hH1_pos.ne']
    have hus_nn : 0 ≤ u_s n := by rw [hus_eq]; exact div_nonneg hΔH_nn hH1_pos.le
    have hlog0_ge1 : 1 ≤ Real.log x0 :=
      hlog_xm_ge1.trans (Real.log_le_log hxm_pos
        (by dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
    have hus_le_x0 : u_s n ≤ 2 * a * (Real.log x0 / x0) := by
      rw [hus_eq]
      calc (H (n + 1) - H n) / H (n + 1)
          ≤ (x0 ^ (-(2 * σ)) / Real.log x0) / (x0 ^ a / (2 * a * Real.log x0)) :=
            (div_le_div_of_nonneg_right hΔH_le hH1_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
        _ = 2 * a * (1 / x0) := by
            have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
              rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
            rw [hxa_split]
            have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
            field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne']
        _ ≤ 2 * a * (Real.log x0 / x0) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog0_ge1 hx0_pos.le) (by positivity)
    have hx0_le_2xm : x0 ≤ 2 * xm := by
      dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : n + 2 ≤ 2 * (m + 2))
    have hlog0_le_2 : Real.log x0 ≤ 2 * Real.log xm := by
      have h1 := Real.log_le_log hx0_pos hx0_le_2xm
      rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      linarith only [h1, hlog2_le1, hlog_xm_ge1]
    have hus_xm : u_s n ≤ 4 * a * Real.log xm / xm := by
      calc u_s n ≤ (2 * a * Real.log x0) / x0 := by linarith only [hus_le_x0,
            show 2 * a * (Real.log x0 / x0) = (2 * a * Real.log x0) / x0 by ring]
        _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog0_le_2 (by positivity)) hx0_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hxm_pos
                (by dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
        _ = 4 * a * Real.log xm / xm := by ring
    exact ⟨hus_nn, hus_le_x0.trans (hstep_half n hn_m), hus_xm⟩
  refine ⟨fun n hn => ⟨(hud_info n hn).1, (hud_info n hn).2.2⟩,
    fun n hn => ⟨(hus_info n hn).1, (hus_info n hn).2.2⟩, ?_⟩
  -- Telescoping `r' K - r' m` into `∑_{n=m}^{K-1} (u_d n - u_s n)` plus `O(a² (log xm)² / xm)`.
  have htel_r : r' K - r' m =
      ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - (-Real.log (1 - u_s n))) := by
    have hstep_r : ∀ n ∈ Finset.Ico m K,
        r' (n + 1) - r' n = -Real.log (1 - u_d n) - (-Real.log (1 - u_s n)) := by
      intro n hn
      have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
      have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      have hH_pos : ∀ k : ℕ, m ≤ k → 0 < H k := fun k hk => by
        have hxk_pos : 0 < xseq k := by dsimp only [xseq]; positivity
        have hlg_pos : 0 < Real.log (xseq k) :=
          Real.log_pos (by dsimp only [xseq]; exact_mod_cast (by omega : 1 < k + 2))
        have hsck_pos : 0 < sc k := div_pos (mul_pos ha0 hlg_pos) (Real.rpow_pos_of_pos hxk_pos a)
        exact lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsck_pos)
          ((div_le_iff₀ hsck_pos).mpr (hHm_lo k hk))
      have h1d : 1 - u_d n = bornMass σ n / bornMass σ (n + 1) := by dsimp only [u_d]; ring
      have h1s : 1 - u_s n = H n / H (n + 1) := by dsimp only [u_s]; ring
      dsimp only [r']
      rw [h1d, h1s, Real.log_div (hbm_pos (n + 1)).ne' (hH_pos (n + 1) (by omega)).ne',
        Real.log_div (hbm_pos n).ne' (hH_pos n hn_m).ne',
        Real.log_div (hbm_pos n).ne' (hbm_pos (n + 1)).ne',
        Real.log_div (hH_pos n hn_m).ne' (hH_pos (n + 1) (by omega)).ne']
      ring
    have htel_gen : ∀ j : ℕ, m ≤ j →
        r' j - r' m = ∑ n ∈ Finset.Ico m j, (r' (n + 1) - r' n) := by
      intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      induction d with
      | zero => simp
      | succ d ih =>
        have hmd : m ≤ m + d := by omega
        rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ← ih hmd]; ring
    rw [htel_gen K hmK]
    exact Finset.sum_congr rfl hstep_r
  have hquad_err : |∑ n ∈ Finset.Ico m K,
      ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))| ≤
      32 * a ^ 2 * xm ^ (-β') := by
    have hterm_q : ∀ n ∈ Finset.Ico m K,
        |(-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)| ≤
          32 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 := by
      intro n hn
      obtain ⟨hd0, hd_half, hd_xm⟩ := hud_info n hn
      obtain ⟨hs0, hs_half, hs_xm⟩ := hus_info n hn
      have hqd := (neg_log_one_sub_sub_le_sq_local2 hd0 hd_half).trans
        (pow_le_pow_left₀ hd0 hd_xm 2)
      have hqs := (neg_log_one_sub_sub_le_sq_local2 hs0 hs_half).trans
        (pow_le_pow_left₀ hs0 hs_xm 2)
      have htri := abs_sub (-Real.log (1 - u_d n) - u_d n) (-Real.log (1 - u_s n) - u_s n)
      linarith only [htri, hqd, hqs,
        show (4 * a * Real.log xm / xm) ^ 2 + (4 * a * Real.log xm / xm) ^ 2 =
          32 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 by ring]
    have hsum_q : |∑ n ∈ Finset.Ico m K,
        ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))| ≤
        32 * a ^ 2 * ((Real.log xm) ^ 2 / xm) := by
      calc _ ≤ ∑ n ∈ Finset.Ico m K,
              |(-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, (32 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) :=
            Finset.sum_le_sum hterm_q
        _ = xm * (32 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
        _ = 32 * a ^ 2 * ((Real.log xm) ^ 2 / xm) := by field_simp [hxm_pos.ne']
    have hlog2_le_pow : (Real.log xm) ^ 2 / xm ≤ xm ^ (-β') := by
      have h1 : (Real.log xm) ^ 2 ≤ xm ^ (1 - β') :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog2_xm
      calc (Real.log xm) ^ 2 / xm ≤ xm ^ (1 - β') / xm :=
            div_le_div_of_nonneg_right h1 hxm_pos.le
        _ = xm ^ (1 - β') * xm ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        _ = xm ^ (-β') := by rw [← Real.rpow_add hxm_pos, show 1 - β' + -1 = -β' by ring]
    exact hsum_q.trans (mul_le_mul_of_nonneg_left hlog2_le_pow (by positivity))
  have hsplit_sum : (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - (-Real.log (1 - u_s n)))) =
      (∑ n ∈ Finset.Ico m K,
        ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n))) +
        ∑ n ∈ Finset.Ico m K, (u_d n - u_s n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change |r' K - r' m| ≤ _
  rw [htel_r, hsplit_sum]
  have htri_r := abs_add_le
    (∑ n ∈ Finset.Ico m K, ((-Real.log (1 - u_d n) - u_d n) - (-Real.log (1 - u_s n) - u_s n)))
    (∑ n ∈ Finset.Ico m K, (u_d n - u_s n))
  dsimp only [xm, K, u_d, u_s, H, xseq] at htri_r hquad_err ⊢
  linarith only [htri_r, hquad_err]

private theorem smooth_bump_cutoff_of_contDiffAt_on_open
    {U : Set ℝ} (_hU_open : IsOpen U) {t₁ t₂ : ℝ} (hIcc_U : Set.Icc t₁ t₂ ⊆ U)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : tsupport χ ⊆ Set.Ioo t₁ t₂)
    {h : ℝ → ℂ} (hh : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) h t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (χ t : ℂ) * h t) ∧
      tsupport (fun t : ℝ => (χ t : ℂ) * h t) ⊆ Set.Ioo t₁ t₂ := by
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ_smooth
  refine ⟨contDiff_iff_contDiffAt.mpr fun t => ?_, ?_⟩
  · by_cases htU : t ∈ U
    · exact hχc.contDiffAt.mul (hh t htU)
    · have ht_not : t ∉ tsupport χ := fun hm =>
        htU (hIcc_U (Set.Ioo_subset_Icc_self (hχ_supp hm)))
      have hχ_zero : χ =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) :=
        notMem_tsupport_iff_eventuallyEq.mp ht_not
      have hprod_zero : (fun y : ℝ => (χ y : ℂ) * h y) =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℂ)) := by
        filter_upwards [hχ_zero] with y hy
        rw [hy, Complex.ofReal_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hprod_zero
  · refine subset_trans (closure_mono ?_) hχ_supp
    intro t ht_mem
    rw [Function.mem_support] at ht_mem ⊢
    exact fun h0 => ht_mem (by rw [h0, Complex.ofReal_zero, zero_mul])

private theorem wavepacketCrNorm_bump_mul_le (r : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : tsupport χ ⊆ Set.Ioo t₁ t₂)
    {U : Set ℝ} (hU_open : IsOpen U) (hIcc_U : Set.Icc t₁ t₂ ⊆ U)
    {h : ℝ → ℂ} (hh : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) h t)
    {M_h : ℝ} (hM_nn : 0 ≤ M_h)
    (hh_ub : ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂, ‖iteratedDeriv j h t‖ ≤ M_h) :
    wavepacketCrNorm r t₁ t₂ (fun t : ℝ => (χ t : ℂ) * h t) ≤
      (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r *
        wavepacketCrNorm r t₁ t₂ (fun t : ℝ => (χ t : ℂ))) * M_h := by
  obtain ⟨hψ_smooth, _⟩ := smooth_bump_cutoff_of_contDiffAt_on_open hU_open hIcc_U hχ_smooth hχ_supp hh
  have hχc : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ_smooth
  obtain ⟨hχ_nn, hχ_pt, _⟩ := wavepacketCrNorm_properties r ht hχc
  set N_χ : ℝ := wavepacketCrNorm r t₁ t₂ (fun t : ℝ => (χ t : ℂ))
  have hpt_bound : ∀ j : ℕ, j ≤ r →
      0 ≤ ((2 : ℝ) ^ r * N_χ) * M_h ∧
      ∀ t ∈ Set.Icc t₁ t₂,
        ‖iteratedDeriv j (fun τ : ℝ => (χ τ : ℂ) * h τ) t‖ ≤ ((2 : ℝ) ^ r * N_χ) * M_h := by
    intro j hj
    refine ⟨by positivity, fun t ht_mem => ?_⟩
    have hleib := iteratedDeriv_fun_mul (x := t) (n := j)
      (hχc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((hh t (hIcc_U ht_mem)).of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hleib]
    have hsum_choose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two hj
    calc ‖∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℂ) * iteratedDeriv i (fun τ : ℝ => (χ τ : ℂ)) t *
              iteratedDeriv (j - i) h t‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (N_χ * M_h) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hχ_pt i (hi_le.trans hj) t ht_mem)
              (hh_ub (j - i) ((Nat.sub_le j i).trans hj) t ht_mem)
              (norm_nonneg _) hχ_nn)
            (Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ j) * (N_χ * M_h) := by rw [← Finset.sum_mul, hsum_choose]
      _ ≤ ((2 : ℝ) ^ r * N_χ) * M_h := by
          rw [mul_assoc ((2 : ℝ) ^ r)]
          exact mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hχ_nn hM_nn)
  have htot := (wavepacketCrNorm_properties r ht hψ_smooth).2.2
    (fun _ => ((2 : ℝ) ^ r * N_χ) * M_h) hpt_bound
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  exact htot.trans_eq (by ring)

private theorem contDiff_cexp_linear_I_local (ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Complex.exp (((ξ * t : ℝ) : ℂ) * Complex.I)) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

private theorem contDiff_phase_zpow_local (k₀ : ℤ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (phase t m : ℂ) ^ (-k₀)) := by
  have hf : (fun t : ℝ => (phase t m : ℂ) ^ (-k₀)) =
      fun t : ℝ => Complex.exp (((((k₀ : ℝ) * Real.log (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    ext t; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [hf]
  exact contDiff_cexp_linear_I_local _

private theorem iteratedDeriv_phase_zpow_local (k₀ : ℤ) (m i : ℕ) (t : ℝ) :
    iteratedDeriv i (fun y : ℝ => (phase y m : ℂ) ^ (-k₀)) t =
      ((((k₀ : ℝ) * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ i *
        Complex.exp (((((k₀ : ℝ) * Real.log (m : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
  have hf : (fun y : ℝ => (phase y m : ℂ) ^ (-k₀)) =
      fun y : ℝ => Complex.exp (((((k₀ : ℝ) * Real.log (m : ℝ)) * y : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [hf]
  set ξm : ℝ := (k₀ : ℝ) * Real.log (m : ℝ)
  induction i generalizing t with
  | zero => simp
  | succ m_i ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hid_c : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun y : ℝ => ((ξm * y : ℝ) : ℂ) * Complex.I)
        ((ξm : ℂ) * Complex.I) t := by
      have h1' := (hid_c.const_mul (ξm : ℂ)).mul_const Complex.I
      refine (h1'.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv (by ring)
      push_cast; ring
    rw [(hlin.cexp.const_mul (((ξm : ℂ) * Complex.I) ^ m_i)).deriv, pow_succ]; ring

private theorem norm_iteratedDeriv_phase_step_diff_le_local
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {n r i : ℕ} (hn16 : 16 ≤ n) (hi : i ≤ r)
    {t T_up : ℝ} (ht_up : |t| ≤ T_up) (hT_nn : 0 ≤ T_up) :
    ‖iteratedDeriv i (fun y : ℝ => (phase y (n + 1 + 3) : ℂ) ^ (-k₀)) t -
        iteratedDeriv i (fun y : ℝ => (phase y (n + 3) : ℂ) ^ (-k₀)) t‖ ≤
      ((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up) *
        ((|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)) ^ (r + 1) / ((n + 2 : ℕ) : ℝ) := by
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set K_freq : ℝ := |(k₀ : ℝ)| + 1
  have hK_freq_ge1 : 1 ≤ K_freq := by dsimp only [K_freq]; linarith only [hk0_pos]
  have hK_freq_pos : 0 < K_freq := lt_of_lt_of_le zero_lt_one hK_freq_ge1
  set x0 : ℝ := ((n + 2 : ℕ) : ℝ)
  have hx0_pos : 0 < x0 := by dsimp only [x0]; positivity
  set L3 : ℝ := Real.log ((n + 3 : ℕ) : ℝ)
  set L4 : ℝ := Real.log ((n + 4 : ℕ) : ℝ)
  have hL3_ge1 : 1 ≤ L3 := by
    have hexp_le : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      have h19 : (19 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ n + 3)
      linarith only [this, h19]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
  have hL3_pos : 0 < L3 := lt_of_lt_of_le zero_lt_one hL3_ge1
  have h3_le_4 : ((n + 3 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ n + 4)
  have hL3_le_L4 : L3 ≤ L4 := Real.log_le_log (by positivity) h3_le_4
  have hL4_sub_L3 : L4 - L3 ≤ 1 / x0 := by
    have hl := log_sub_log_le_div_local2 (v := ((n + 4 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)) h3_le_4
    rw [show ((n + 4 : ℕ) : ℝ) - ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring] at hl
    exact hl.trans (one_div_le_one_div_of_le hx0_pos
      (by dsimp only [x0]; exact_mod_cast (by omega : n + 2 ≤ n + 3)))
  have hL4_le_2L3 : L4 ≤ 2 * L3 := by
    have hinv : 1 / x0 ≤ 1 := div_le_one_of_le₀ (by dsimp only [x0]; exact_mod_cast (by omega : 1 ≤ n + 2)) hx0_pos.le
    linarith only [hL4_sub_L3, hinv, hL3_ge1]
  rw [iteratedDeriv_phase_zpow_local k₀ (n + 1 + 3) i t,
    iteratedDeriv_phase_zpow_local k₀ (n + 3) i t, show n + 1 + 3 = n + 4 by omega]
  change ‖((((k₀ : ℝ) * L4 : ℝ) : ℂ) * Complex.I) ^ i *
        Complex.exp (((((k₀ : ℝ) * L4) * t : ℝ) : ℂ) * Complex.I) -
      ((((k₀ : ℝ) * L3 : ℝ) : ℂ) * Complex.I) ^ i *
        Complex.exp (((((k₀ : ℝ) * L3) * t : ℝ) : ℂ) * Complex.I)‖ ≤ _
  set c4 : ℂ := ((((k₀ : ℝ) * L4 : ℝ) : ℂ) * Complex.I) ^ i
  set c3 : ℂ := ((((k₀ : ℝ) * L3 : ℝ) : ℂ) * Complex.I) ^ i
  set e4 : ℂ := Complex.exp (((((k₀ : ℝ) * L4) * t : ℝ) : ℂ) * Complex.I)
  set e3 : ℂ := Complex.exp (((((k₀ : ℝ) * L3) * t : ℝ) : ℂ) * Complex.I)
  rw [show c4 * e4 - c3 * e3 = (c4 - c3) * e4 + c3 * (e4 - e3) by ring]
  have hc_sub : ‖c4 - c3‖ ≤ (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) * (K_freq * L3) ^ (r + 1) / x0 := by
    have hc_eq : c4 - c3 =
        ((((k₀ : ℝ) : ℂ) * Complex.I) ^ i) * (((L4 ^ i - L3 ^ i : ℝ) : ℂ)) := by
      dsimp only [c4, c3]
      rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
      push_cast; ring
    rw [hc_eq, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hL3_pos.le hL3_le_L4 i))]
    have hp_sub := pow_sub_pow_le_mul_pow_pred i hL3_pos.le hL3_le_L4
    have h1 : L4 ^ (i - 1) ≤ (2 * L3) ^ r :=
      (pow_le_pow_left₀ (hL3_pos.le.trans hL3_le_L4) hL4_le_2L3 (i - 1)).trans
        (pow_le_pow_right₀ (by linarith only [hL3_ge1]) (by omega))
    have hk_le : |(k₀ : ℝ)| ^ i ≤ K_freq ^ (r + 1) :=
      (pow_le_pow_left₀ (abs_nonneg _) (by dsimp only [K_freq]; linarith only) i).trans
        (pow_le_pow_right₀ hK_freq_ge1 (by omega))
    have hi_le : (i : ℝ) ≤ (r + 1 : ℝ) := by exact_mod_cast (by omega : i ≤ r + 1)
    have hL3_pow : L3 ^ r ≤ L3 ^ (r + 1) := pow_le_pow_right₀ hL3_ge1 (by omega)
    have h2_pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : |(k₀ : ℝ)| ^ i * ((i : ℝ) * L4 ^ (i - 1) * (L4 - L3)) ≤
        (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) * (K_freq * L3) ^ (r + 1) / x0 := by
      calc |(k₀ : ℝ)| ^ i * ((i : ℝ) * L4 ^ (i - 1) * (L4 - L3))
          ≤ K_freq ^ (r + 1) * ((r + 1 : ℝ) * (2 * L3) ^ r * (1 / x0)) :=
            mul_le_mul hk_le
              (mul_le_mul
                (mul_le_mul hi_le h1 (pow_nonneg (hL3_pos.le.trans hL3_le_L4) _) (by positivity))
                hL4_sub_L3 (sub_nonneg.mpr hL3_le_L4) (by positivity))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg i)
                (pow_nonneg (hL3_pos.le.trans hL3_le_L4) _)) (sub_nonneg.mpr hL3_le_L4))
              (by positivity)
        _ = ((r + 1 : ℝ) * (2 : ℝ) ^ r * K_freq ^ (r + 1) * L3 ^ r) / x0 := by
            rw [mul_pow]; ring
        _ ≤ ((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) * K_freq ^ (r + 1) * L3 ^ (r + 1)) / x0 :=
            div_le_div_of_nonneg_right
              (mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_pow (by positivity)) (by positivity))
                hL3_pow (by positivity) (by positivity))
              hx0_pos.le
        _ = (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) * (K_freq * L3) ^ (r + 1) / x0 := by
            rw [mul_pow]; ring
    exact (mul_le_mul_of_nonneg_left hp_sub (pow_nonneg (abs_nonneg _) i)).trans h2
  have he_sub : ‖c3 * (e4 - e3)‖ ≤ T_up * (K_freq * L3) ^ (r + 1) / x0 := by
    rw [norm_mul]
    have hc3_le : ‖c3‖ ≤ (|(k₀ : ℝ)| * L3) ^ i := by
      dsimp only [c3]
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hL3_pos, Complex.norm_I, mul_one]
    have he_le : ‖e4 - e3‖ ≤ |(k₀ : ℝ)| * T_up / x0 := by
      have hb := norm_exp_I_sub_le_local2 (((k₀ : ℝ) * L4) * t) (((k₀ : ℝ) * L3) * t)
      have h1 : |((k₀ : ℝ) * L4) * t - ((k₀ : ℝ) * L3) * t| = |(k₀ : ℝ)| * |t| * (L4 - L3) := by
        rw [show ((k₀ : ℝ) * L4) * t - ((k₀ : ℝ) * L3) * t = (k₀ : ℝ) * t * (L4 - L3) by ring,
          abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hL3_le_L4)]
      rw [h1] at hb
      exact hb.trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left ht_up (abs_nonneg _)) hL4_sub_L3
        (sub_nonneg.mpr hL3_le_L4) (mul_nonneg (abs_nonneg _) hT_nn)).trans_eq (mul_one_div _ _))
    have hkL_le : (|(k₀ : ℝ)| * L3) ^ i * |(k₀ : ℝ)| ≤ (K_freq * L3) ^ (r + 1) := by
      calc (|(k₀ : ℝ)| * L3) ^ i * |(k₀ : ℝ)|
          ≤ (K_freq * L3) ^ i * (K_freq * L3) :=
            mul_le_mul
              (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right (by dsimp only [K_freq]; linarith only) hL3_pos.le) i)
              (by dsimp only [K_freq]; nlinarith only [hk0_pos, hL3_ge1])
              (abs_nonneg _) (pow_nonneg (by positivity) i)
        _ = (K_freq * L3) ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ (K_freq * L3) ^ (r + 1) :=
            pow_le_pow_right₀ (by nlinarith only [hK_freq_ge1, hL3_ge1]) (by omega)
    calc ‖c3‖ * ‖e4 - e3‖
        ≤ (|(k₀ : ℝ)| * L3) ^ i * (|(k₀ : ℝ)| * T_up / x0) :=
          mul_le_mul hc3_le he_le (norm_nonneg _) (by positivity)
      _ = ((|(k₀ : ℝ)| * L3) ^ i * |(k₀ : ℝ)|) * (T_up / x0) := by ring
      _ ≤ (K_freq * L3) ^ (r + 1) * (T_up / x0) :=
          mul_le_mul_of_nonneg_right hkL_le (div_nonneg hT_nn hx0_pos.le)
      _ = T_up * (K_freq * L3) ^ (r + 1) / x0 := by ring
  have he4_1 : ‖e4‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have htri := norm_add_le ((c4 - c3) * e4) (c3 * (e4 - e3))
  rw [norm_mul, he4_1, mul_one] at htri
  linarith only [htri, hc_sub, he_sub,
    show (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) * (K_freq * L3) ^ (r + 1) / x0 +
        T_up * (K_freq * L3) ^ (r + 1) / x0 =
      ((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up) * (K_freq * L3) ^ (r + 1) / x0 by ring]

private theorem norm_iteratedDeriv_inv_sub_inv_le_local
    {U : Set ℝ} (hU_open : IsOpen U) {t : ℝ} (htU : t ∈ U)
    {D₀ D₁ : ℝ → ℂ} (hD₀_sm : ContDiff ℝ (⊤ : ℕ∞) D₀) (hD₁_sm : ContDiff ℝ (⊤ : ℕ∞) D₁)
    {δ M_inv L B_Δ : ℝ} (hδ : 0 < δ) (hM_inv : 0 < M_inv) (hL_ge1 : 1 ≤ L) (hB_Δ_nn : 0 ≤ B_Δ)
    (hD₀_lo : ∀ τ ∈ U, δ ≤ ‖D₀ τ‖) (hD₁_lo : ∀ τ ∈ U, δ ≤ ‖D₁ τ‖)
    {r : ℕ}
    (hg₀_ub : ∀ m ≤ r, ‖iteratedDeriv m D₀⁻¹ t‖ ≤ M_inv * L ^ m)
    (hg₁_ub : ∀ m ≤ r, ‖iteratedDeriv m D₁⁻¹ t‖ ≤ M_inv * ((2 : ℝ) ^ r * L ^ m))
    (hΔD_ub : ∀ i ≤ r, ‖iteratedDeriv i (fun τ : ℝ => D₁ τ - D₀ τ) t‖ ≤ B_Δ * L ^ (r + 1)) :
    ∀ j ≤ r,
      ‖iteratedDeriv j (fun τ : ℝ => (D₁ τ)⁻¹ - (D₀ τ)⁻¹) t‖ ≤
        (2 : ℝ) ^ (3 * r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1) := by
  intro j hj
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hne0_t : D₀ t ≠ 0 := fun h0 => by have hl := hD₀_lo t htU; rw [h0, norm_zero] at hl; linarith only [hδ, hl]
  have hne1_t : D₁ t ≠ 0 := fun h0 => by have hl := hD₁_lo t htU; rw [h0, norm_zero] at hl; linarith only [hδ, hl]
  have hg₀_sm : ContDiffAt ℝ (⊤ : ℕ∞) D₀⁻¹ t := hD₀_sm.contDiffAt.inv hne0_t
  have hg₁_sm : ContDiffAt ℝ (⊤ : ℕ∞) D₁⁻¹ t := hD₁_sm.contDiffAt.inv hne1_t
  have hg_eq_nhds : (fun τ : ℝ => (D₁ τ)⁻¹ - (D₀ τ)⁻¹) =ᶠ[𝓝 t]
      fun τ : ℝ => -(D₁ τ - D₀ τ) * (D₁⁻¹ τ * D₀⁻¹ τ) := by
    filter_upwards [hU_open.mem_nhds htU] with τ hτU
    have hne0 : D₀ τ ≠ 0 := fun h0 => by have hl := hD₀_lo τ hτU; rw [h0, norm_zero] at hl; linarith only [hδ, hl]
    have hne1 : D₁ τ ≠ 0 := fun h0 => by have hl := hD₁_lo τ hτU; rw [h0, norm_zero] at hl; linarith only [hδ, hl]
    dsimp only [Pi.inv_apply]
    field_simp [hne0, hne1]; ring
  rw [hg_eq_nhds.iteratedDeriv_eq j]
  have hg_prod_ub : ∀ k ≤ r,
      ‖iteratedDeriv k (fun τ : ℝ => D₁⁻¹ τ * D₀⁻¹ τ) t‖ ≤
        (2 : ℝ) ^ (r + r) * M_inv ^ 2 * L ^ k := by
    intro k hk
    rw [iteratedDeriv_fun_mul (x := t) (n := k)
      (hg₁_sm.of_le (WithTop.coe_le_coe.mpr le_top))
      (hg₀_sm.of_le (WithTop.coe_le_coe.mpr le_top))]
    have hsum_ch : ∑ m_k ∈ Finset.range (k + 1), (k.choose m_k : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two hk
    calc ‖∑ m_k ∈ Finset.range (k + 1),
            (k.choose m_k : ℂ) * iteratedDeriv m_k D₁⁻¹ t * iteratedDeriv (k - m_k) D₀⁻¹ t‖
        ≤ ∑ m_k ∈ Finset.range (k + 1),
            (k.choose m_k : ℝ) * ((2 : ℝ) ^ r * M_inv ^ 2 * L ^ k) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m_k hm_k => ?_)
          have hm_le : m_k ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_k)
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hb1 := hg₁_ub m_k (hm_le.trans hk)
          have hb0 := hg₀_ub (k - m_k) ((Nat.sub_le k m_k).trans hk)
          calc ‖iteratedDeriv m_k D₁⁻¹ t‖ * ‖iteratedDeriv (k - m_k) D₀⁻¹ t‖
              ≤ (M_inv * ((2 : ℝ) ^ r * L ^ m_k)) * (M_inv * L ^ (k - m_k)) :=
                mul_le_mul hb1 hb0 (norm_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ r * M_inv ^ 2 * (L ^ m_k * L ^ (k - m_k)) := by ring
            _ = (2 : ℝ) ^ r * M_inv ^ 2 * L ^ k := by
                rw [← pow_add, show m_k + (k - m_k) = k by omega]
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ r * M_inv ^ 2 * L ^ k) := by rw [← Finset.sum_mul, hsum_ch]
      _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * M_inv ^ 2 * L ^ k) :=
          mul_le_mul_of_nonneg_right h2k_le
            (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two r) (sq_nonneg M_inv)) (pow_nonneg hL_pos.le k))
      _ = (2 : ℝ) ^ (r + r) * M_inv ^ 2 * L ^ k := by rw [pow_add]; ring
  rw [iteratedDeriv_fun_mul (x := t) (n := j)
    (((hD₁_sm.contDiffAt.sub hD₀_sm.contDiffAt).neg).of_le (WithTop.coe_le_coe.mpr le_top))
    ((hg₁_sm.mul hg₀_sm).of_le (WithTop.coe_le_coe.mpr le_top))]
  have hsum_ch_j : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two hj
  calc ‖∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℂ) * iteratedDeriv i (fun τ : ℝ => -(D₁ τ - D₀ τ)) t *
            iteratedDeriv (j - i) (fun τ : ℝ => D₁⁻¹ τ * D₀⁻¹ τ) t‖
      ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_fun_neg, norm_neg, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hbD := hΔD_ub i (hi_le.trans hj)
        have hbg := hg_prod_ub (j - i) ((Nat.sub_le j i).trans hj)
        have hp_le : L ^ (r + 1) * L ^ (j - i) ≤ L ^ (2 * r + 1) := by
          rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by omega)
        calc ‖iteratedDeriv i (fun τ : ℝ => D₁ τ - D₀ τ) t‖ *
              ‖iteratedDeriv (j - i) (fun τ : ℝ => D₁⁻¹ τ * D₀⁻¹ τ) t‖
            ≤ (B_Δ * L ^ (r + 1)) * ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * L ^ (j - i)) :=
              mul_le_mul hbD hbg (norm_nonneg _) (by positivity)
          _ = ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ) * (L ^ (r + 1) * L ^ (j - i)) := by ring
          _ ≤ ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ) * L ^ (2 * r + 1) :=
              mul_le_mul_of_nonneg_left hp_le (by positivity)
          _ = (2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1) := by ring
    _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1)) := by
        rw [← Finset.sum_mul, hsum_ch_j]
    _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ (r + r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1)) :=
        mul_le_mul_of_nonneg_right h2j_le (by positivity)
    _ = (2 : ℝ) ^ (3 * r) * M_inv ^ 2 * B_Δ * L ^ (2 * r + 1) := by
        rw [show 3 * r = r + (r + r) by omega, pow_add, pow_add]; ring

private theorem norm_iteratedDeriv_Fpure_step_diff_le_local
    {σ c₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} {n r i : ℕ} (hn16 : 16 ≤ n) (hi : i ≤ r) (t : ℝ)
    (hH0_lo' : 1 / 2 ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hH0_hi : smoothBornMass σ ((n + 2 : ℕ) : ℝ) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ≤ 2) :
    ‖iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) t -
        iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) t‖ ≤
      12 * (1 - 2 * σ) *
        ((|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)) ^ (r + 1) / ((n + 2 : ℕ) : ℝ) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  set x0 : ℝ := ((n + 2 : ℕ) : ℝ)
  set x1 : ℝ := ((n + 1 + 2 : ℕ) : ℝ)
  have hx0_16 : 16 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 16 ≤ n + 2)
  have hx0_2 : 2 ≤ x0 := by linarith only [hx0_16]
  have hx0_pos : 0 < x0 := by linarith only [hx0_16]
  have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
  have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  set sc0 : ℝ := a * Real.log x0 / x0 ^ a
  have hsc0_pos : 0 < sc0 := div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
  set K_freq : ℝ := |(k₀ : ℝ)| + 1
  have hK_freq_ge1 : 1 ≤ K_freq := by dsimp only [K_freq]; have := abs_nonneg (k₀ : ℝ); linarith only [this]
  set L3 : ℝ := Real.log ((n + 3 : ℕ) : ℝ)
  have hL3_ge1 : 1 ≤ L3 := by
    have hexp_le : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      have h19 : (19 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ n + 3)
      linarith only [this, h19]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
  set H0 : ℝ := smoothBornMass σ x0 + c₀
  set H1 : ℝ := smoothBornMass σ x1 + c₀
  have hH0_bound : x0 ^ a / (2 * a * Real.log x0) ≤ H0 := by
    have hdiv : (1 / 2) / sc0 ≤ H0 := (div_le_iff₀ hsc0_pos).mpr hH0_lo'
    have hsc_inv : (1 / 2) / sc0 = x0 ^ a / (2 * a * Real.log x0) := by
      dsimp only [sc0]
      rw [div_div_eq_mul_div]; ring
    rwa [hsc_inv] at hdiv
  have hH0_pos : 0 < H0 :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH0_bound
  have hΔH_eq : H1 - H0 = smoothBornMass σ x1 - smoothBornMass σ x0 :=
    add_sub_add_right_eq_sub _ _ c₀
  have hΔH_nn : 0 ≤ H1 - H0 := by
    rw [hΔH_eq, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    exact intervalIntegral.integral_nonneg hx01 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
        (Real.log_pos (by linarith only [hx0_2, hu.1])).le
  have hΔH_le : H1 - H0 ≤ x0 ^ (-(2 * σ)) / Real.log x0 := by
    rw [hΔH_eq, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log continuousOn_id fun u hu => (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm' := intervalIntegral.integral_mono_on hx01 hI_r
      (intervalIntegrable_const (c := x0 ^ (-(2 * σ)) / Real.log x0)) fun u hu =>
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1 (by linarith only [hσ0]))
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
            (Real.log_le_log hx0_pos hu.1))
    simpa only [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] using hm'
  have hH1_ge_x0 : x0 ^ a / (2 * a * Real.log x0) ≤ H1 := by linarith only [hH0_bound, hΔH_nn]
  have hH1_pos : 0 < H1 :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0
  let s_fn : ℝ → ℂ := fun y => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * y : ℝ) : ℂ) * Complex.I
  obtain ⟨_, hsp0_it, hsp0_ub⟩ := smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx0_2
  obtain ⟨_, hsp1_it, _⟩ := smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ (hx0_2.trans hx01)
  have hFp0_it : iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) t =
      smoothPrimeSumLineJet σ k₀ i t x0 / (H0 : ℂ) := by
    have hf : (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) =
        fun y : ℝ => smoothPrimeSum (s_fn y) x0 / (H0 : ℂ) := by
      ext y; dsimp only [renormSmoothBornCoefficient, H0, x0, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx0_2).1, ← Complex.ofReal_add]
    rw [hf, iteratedDeriv_div_const, hsp0_it i t]
  have hFp1_it : iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) t =
      smoothPrimeSumLineJet σ k₀ i t x1 / (H1 : ℂ) := by
    have hf : (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) =
        fun y : ℝ => smoothPrimeSum (s_fn y) x1 / (H1 : ℂ) := by
      ext y; dsimp only [renormSmoothBornCoefficient, H1, x1, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 (hx0_2.trans hx01)).1, ← Complex.ofReal_add]
    rw [hf, iteratedDeriv_div_const, hsp1_it i t]
  rw [hFp1_it, hFp0_it]
  have hsplit_q : ∀ (J1 J0 : ℂ) (R1 R0 : ℝ), R0 ≠ 0 → R1 ≠ 0 →
      J1 / (R1 : ℂ) - J0 / (R0 : ℂ) =
        (J1 - J0) / (R1 : ℂ) - (((R1 - R0) / R1 : ℝ) : ℂ) * (J0 / (R0 : ℂ)) := by
    intro J1 J0 R1 R0 hR0 hR1
    have h0_ne : (R0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
    have h1_ne : (R1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR1
    push_cast; field_simp [h0_ne, h1_ne]; ring
  rw [hsplit_q _ _ H1 H0 hH0_pos.ne' hH1_pos.ne']
  have hjet_diff : smoothPrimeSumLineJet σ k₀ i t x1 - smoothPrimeSumLineJet σ k₀ i t x0 =
      ∫ u in x0..x1,
        ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ i *
          ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) := by
    dsimp only [smoothPrimeSumLineJet]
    have hc_int : ∀ p q : ℝ, 2 ≤ p → p ≤ q → IntervalIntegrable
        (fun u : ℝ => ((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ i *
          ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))) volume p q := by
      intro p q hp hpq
      refine (ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.mul ?_ continuousOn_const) i)
        (_root_.RHTower.continuousOn_cpow_div_log.mono (Set.Icc_subset_Icc hp le_rfl))).intervalIntegrable_of_Icc hpq
      exact Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun u hu => by linarith only [hp, hu.1]))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc_int 2 x0 le_rfl hx0_2) (hc_int x0 x1 hx0_2 hx01)
    dsimp only [s_fn] at hadj ⊢
    rw [← hadj]; abel
  have hdiv_cancel_x0 : ∀ C_top : ℝ,
      (C_top * (x0 ^ (-(2 * σ)) / Real.log x0)) / (x0 ^ a / (2 * a * Real.log x0)) =
        2 * a * C_top / x0 := by
    intro C_top
    have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
      rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
    rw [hxa_split]
    have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
    field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne']
  have hjet_diff_ub : ‖(smoothPrimeSumLineJet σ k₀ i t x1 - smoothPrimeSumLineJet σ k₀ i t x0) /
      (H1 : ℂ)‖ ≤ 2 * a * (K_freq * L3) ^ (r + 1) / x0 := by
    rw [norm_div, hjet_diff, Complex.norm_real, Real.norm_of_nonneg hH1_pos.le]
    have hpt : ∀ u ∈ Set.uIoc x0 x1,
        ‖((((k₀ : ℝ) * Real.log u : ℝ) : ℂ) * Complex.I) ^ i *
          ((u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))‖ ≤
          (|(k₀ : ℝ)| * L3) ^ i * (x0 ^ (-(2 * σ)) / Real.log x0) := by
      intro u hu; rw [Set.uIoc_of_le hx01] at hu
      have hu_pos : 0 < u := by linarith only [hx0_pos, hu.1]
      have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hx0_2, hu.1])
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hlg_pos, Complex.norm_I, mul_one, norm_div,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos,
        show (-s_fn t).re = -(2 * σ) by simp [s_fn],
        Complex.norm_real, Real.norm_of_nonneg hlg_pos.le]
      have hux1 : u ≤ ((n + 3 : ℕ) : ℝ) := by
        have : x1 = ((n + 3 : ℕ) : ℝ) := rfl
        linarith only [hu.2, this]
      exact mul_le_mul
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.log_le_log hu_pos hux1) (abs_nonneg _)) i)
        ((div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1.le (by linarith only [hσ0])) hlg_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
            (Real.log_le_log hx0_pos hu.1.le)))
        (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlg_pos.le) (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_pos (by linarith only [hx1_eq] : 0 < x1 - x0),
      show x1 - x0 = 1 by linarith only [hx1_eq], mul_one] at hb
    have hpow_le : (|(k₀ : ℝ)| * L3) ^ i ≤ (K_freq * L3) ^ (r + 1) :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by dsimp only [K_freq]; linarith only)
          (by linarith only [hL3_ge1])) i).trans
        (pow_le_pow_right₀ (by nlinarith only [hK_freq_ge1, hL3_ge1]) (by omega))
    calc ‖∫ u in x0..x1, _‖ / H1
        ≤ ((|(k₀ : ℝ)| * L3) ^ i * (x0 ^ (-(2 * σ)) / Real.log x0)) /
            (x0 ^ a / (2 * a * Real.log x0)) :=
          (div_le_div_of_nonneg_right hb hH1_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity)
              (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
      _ = 2 * a * (|(k₀ : ℝ)| * L3) ^ i / x0 := hdiv_cancel_x0 _
      _ ≤ 2 * a * (K_freq * L3) ^ (r + 1) / x0 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hx0_pos.le
  have hsecond_ub : ‖(((H1 - H0) / H1 : ℝ) : ℂ) *
      (smoothPrimeSumLineJet σ k₀ i t x0 / (H0 : ℂ))‖ ≤
      8 * a * (K_freq * L3) ^ (r + 1) / x0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hΔH_nn hH1_pos.le),
      norm_div, Complex.norm_real, Real.norm_of_nonneg hH0_pos.le]
    have hus_le : (H1 - H0) / H1 ≤ 2 * a / x0 := by
      calc (H1 - H0) / H1
          ≤ (1 * (x0 ^ (-(2 * σ)) / Real.log x0)) / (x0 ^ a / (2 * a * Real.log x0)) := by
            rw [one_mul]
            exact (div_le_div_of_nonneg_right hΔH_le hH1_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
        _ = 2 * a * 1 / x0 := hdiv_cancel_x0 1
        _ = 2 * a / x0 := by ring
    have hratio_H0 : smoothBornMass σ x0 / H0 ≤ 4 := by
      have hm := (div_le_div_of_nonneg_right hH0_hi (mul_pos hH0_pos hsc0_pos).le).trans
        (div_le_div_of_nonneg_left zero_le_two (by norm_num) hH0_lo')
      rw [mul_div_mul_right _ _ hsc0_pos.ne'] at hm
      exact hm.trans_eq (by norm_num)
    have hsm_nn : 0 ≤ smoothBornMass σ x0 / H0 := by
      refine div_nonneg ?_ hH0_pos.le
      rw [smoothBornMass_eq_two_add_integral_local hσ1 hx0_2]
      exact add_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hx0_2 fun u hu =>
          div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _)
            (Real.log_pos (by linarith only [hu.1])).le)
    have hlg0_le_L3 : Real.log x0 ≤ L3 :=
      Real.log_le_log hx0_pos (by dsimp only [x0]; exact_mod_cast (by omega : n + 2 ≤ n + 3))
    have hjet0_div : ‖smoothPrimeSumLineJet σ k₀ i t x0‖ / H0 ≤ 4 * (K_freq * L3) ^ (r + 1) := by
      calc ‖smoothPrimeSumLineJet σ k₀ i t x0‖ / H0
          ≤ ((|(k₀ : ℝ)| * Real.log x0) ^ i * smoothBornMass σ x0) / H0 :=
            div_le_div_of_nonneg_right (hsp0_ub i t) hH0_pos.le
        _ = (|(k₀ : ℝ)| * Real.log x0) ^ i * (smoothBornMass σ x0 / H0) := mul_div_assoc _ _ _
        _ ≤ (K_freq * L3) ^ (r + 1) * 4 :=
            mul_le_mul
              ((pow_le_pow_left₀ (by positivity)
                (mul_le_mul (by dsimp only [K_freq]; linarith only) hlg0_le_L3 hlog0_pos.le
                  (by linarith only [hK_freq_ge1])) i).trans
                (pow_le_pow_right₀ (by nlinarith only [hK_freq_ge1, hL3_ge1]) (by omega)))
              hratio_H0 hsm_nn (pow_nonneg (by positivity) _)
        _ = 4 * (K_freq * L3) ^ (r + 1) := by ring
    calc ((H1 - H0) / H1) * (‖smoothPrimeSumLineJet σ k₀ i t x0‖ / H0)
        ≤ (2 * a / x0) * (4 * (K_freq * L3) ^ (r + 1)) :=
          mul_le_mul hus_le hjet0_div (by positivity) (by positivity)
      _ = 8 * a * (K_freq * L3) ^ (r + 1) / x0 := by ring
  have htri_q := norm_sub_le
    ((smoothPrimeSumLineJet σ k₀ i t x1 - smoothPrimeSumLineJet σ k₀ i t x0) / (H1 : ℂ))
    ((((H1 - H0) / H1 : ℝ) : ℂ) * (smoothPrimeSumLineJet σ k₀ i t x0 / (H0 : ℂ)))
  have h10_le_12 : 10 * a * (K_freq * L3) ^ (r + 1) / x0 ≤
      12 * a * (K_freq * L3) ^ (r + 1) / x0 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [ha0]) (pow_nonneg (by positivity) _)) hx0_pos.le
  linarith only [htri_q, hjet_diff_ub, hsecond_ub, h10_le_12,
    show 2 * a * (K_freq * L3) ^ (r + 1) / x0 + 8 * a * (K_freq * L3) ^ (r + 1) / x0 =
      10 * a * (K_freq * L3) ^ (r + 1) / x0 by ring]

private theorem norm_iteratedDeriv_Dpure_step_diff_le_local
    {σ c₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {n r i : ℕ} (hn16 : 16 ≤ n) (hi : i ≤ r)
    {t T_up : ℝ} (ht_up : |t| ≤ T_up) (hT_nn : 0 ≤ T_up)
    (hH0_lo' : 1 / 2 ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hH0_hi : smoothBornMass σ ((n + 2 : ℕ) : ℝ) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ≤ 2) :
    ‖iteratedDeriv i
        (fun τ : ℝ =>
          ((phase τ (n + 1 + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ (n + 1)) -
            ((phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n)) t‖ ≤
      (((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up + 12 * (1 - 2 * σ) + 1) / ((n + 2 : ℕ) : ℝ)) *
        ((|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)) ^ (r + 1) := by
  have hx0_2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx1_2 : (2 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 + 2)
  have hx0_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  let s_fn : ℝ → ℂ := fun y => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * y : ℝ) : ℂ) * Complex.I
  have hph0_sm := contDiff_phase_zpow_local k₀ (n + 3)
  have hph1_sm := contDiff_phase_zpow_local k₀ (n + 1 + 3)
  have hFp0_sm : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) := by
    have hf : (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) =
        fun y : ℝ => smoothPrimeSum (s_fn y) ((n + 2 : ℕ) : ℝ) /
          ((smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀ : ℝ) : ℂ) := by
      ext y; dsimp only [renormSmoothBornCoefficient, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx0_2).1, ← Complex.ofReal_add]
    rw [hf]; exact (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx0_2).1.div_const _
  have hFp1_sm : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) := by
    have hf : (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) =
        fun y : ℝ => smoothPrimeSum (s_fn y) ((n + 1 + 2 : ℕ) : ℝ) /
          ((smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀ : ℝ) : ℂ) := by
      ext y; dsimp only [renormSmoothBornCoefficient, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx1_2).1, ← Complex.ofReal_add]
    rw [hf]; exact (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx1_2).1.div_const _
  have hD0_sm := hph0_sm.sub hFp0_sm
  have hD1_sm := hph1_sm.sub hFp1_sm
  have h1 := iteratedDeriv_fun_sub (x := t) (n := i)
    (hD1_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hD0_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have h2 := iteratedDeriv_fun_sub (x := t) (n := i)
    (hph1_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hFp1_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have h3 := iteratedDeriv_fun_sub (x := t) (n := i)
    (hph0_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hFp0_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hsub_it :
      iteratedDeriv i
        (fun τ : ℝ =>
          ((phase τ (n + 1 + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ (n + 1)) -
            ((phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n)) t =
      (iteratedDeriv i (fun y : ℝ => (phase y (n + 1 + 3) : ℂ) ^ (-k₀)) t -
        iteratedDeriv i (fun y : ℝ => (phase y (n + 3) : ℂ) ^ (-k₀)) t) -
      (iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) t -
        iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) t) := by
    rw [h1, h2, h3]
    exact sub_sub_sub_comm _ _ _ _
  rw [hsub_it]
  have hph_diff := norm_iteratedDeriv_phase_step_diff_le_local hk₀ hn16 hi ht_up hT_nn
  have hFp_diff := norm_iteratedDeriv_Fpure_step_diff_le_local (k₀ := k₀) hσ0 hσ1 hn16 hi t hH0_lo' hH0_hi
  set KL : ℝ := (|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)
  have hKL_nn : 0 ≤ KL :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 3)))
  have hextra : 0 ≤ KL ^ (r + 1) / ((n + 2 : ℕ) : ℝ) :=
    div_nonneg (pow_nonneg hKL_nn (r + 1)) hx0_pos.le
  calc ‖(iteratedDeriv i (fun y : ℝ => (phase y (n + 1 + 3) : ℂ) ^ (-k₀)) t -
            iteratedDeriv i (fun y : ℝ => (phase y (n + 3) : ℂ) ^ (-k₀)) t) -
          (iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) t -
            iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) t)‖
      ≤ (‖iteratedDeriv i (fun y : ℝ => (phase y (n + 1 + 3) : ℂ) ^ (-k₀)) t -
            iteratedDeriv i (fun y : ℝ => (phase y (n + 3) : ℂ) ^ (-k₀)) t‖ +
          ‖iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ (n + 1)) t -
            iteratedDeriv i (fun y : ℝ => renormSmoothBornCoefficient 0 c₀ σ y k₀ n) t‖) + 0 := by
          rw [add_zero]; exact norm_sub_le _ _
    _ ≤ (((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up) * KL ^ (r + 1) / ((n + 2 : ℕ) : ℝ) +
          12 * (1 - 2 * σ) * KL ^ (r + 1) / ((n + 2 : ℕ) : ℝ)) +
          KL ^ (r + 1) / ((n + 2 : ℕ) : ℝ) :=
        add_le_add (add_le_add hph_diff hFp_diff) hextra
    _ = (((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up + 12 * (1 - 2 * σ) + 1) / ((n + 2 : ℕ) : ℝ)) *
          KL ^ (r + 1) := by ring

private theorem shiftedSmoothMass_step_bounds_local
    {σ c₀ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {n : ℕ}
    (hH0_lo_half : 1 / 2 ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ))) :
    let x0 : ℝ := ((n + 2 : ℕ) : ℝ)
    let H0 : ℝ := smoothBornMass σ x0 + c₀
    let H1 : ℝ := smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀
    0 < H0 ∧ 0 < H1 ∧
      x0 ^ (1 - 2 * σ) / (2 * (1 - 2 * σ) * Real.log x0) ≤ H0 ∧
      x0 ^ (1 - 2 * σ) / (2 * (1 - 2 * σ) * Real.log x0) ≤ H1 ∧
      0 ≤ H1 - H0 ∧
      H1 - H0 ≤ x0 ^ (-(2 * σ)) / Real.log x0 ∧
      (H1 - H0) / H1 ≤ 2 * (1 - 2 * σ) / x0 := by
  intro x0 H0 H1
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  set x1 : ℝ := ((n + 1 + 2 : ℕ) : ℝ)
  have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx0_pos : 0 < x0 := by linarith only [hx0_2]
  have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
  have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  set sc0 : ℝ := a * Real.log x0 / x0 ^ a
  have hsc0_pos : 0 < sc0 := div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
  have hH0_bound : x0 ^ a / (2 * a * Real.log x0) ≤ H0 := by
    have hdiv : (1 / 2) / sc0 ≤ H0 := (div_le_iff₀ hsc0_pos).mpr hH0_lo_half
    have hsc_inv : (1 / 2) / sc0 = x0 ^ a / (2 * a * Real.log x0) := by
      dsimp only [sc0]; rw [div_div_eq_mul_div]; ring
    rwa [hsc_inv] at hdiv
  have hH0_pos : 0 < H0 :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH0_bound
  have hΔH_eq : H1 - H0 = smoothBornMass σ x1 - smoothBornMass σ x0 :=
    add_sub_add_right_eq_sub _ _ c₀
  have hΔH_nn : 0 ≤ H1 - H0 := by
    rw [hΔH_eq, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    exact intervalIntegral.integral_nonneg hx01 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
        (Real.log_pos (by linarith only [hx0_2, hu.1])).le
  have hΔH_le : H1 - H0 ≤ x0 ^ (-(2 * σ)) / Real.log x0 := by
    rw [hΔH_eq, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log continuousOn_id fun u hu => (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm' := intervalIntegral.integral_mono_on hx01 hI_r
      (intervalIntegrable_const (c := x0 ^ (-(2 * σ)) / Real.log x0)) fun u hu =>
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1 (by linarith only [hσ0]))
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
            (Real.log_le_log hx0_pos hu.1))
    simpa only [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] using hm'
  have hH1_ge_x0 : x0 ^ a / (2 * a * Real.log x0) ≤ H1 := by linarith only [hH0_bound, hΔH_nn]
  have hH1_pos : 0 < H1 :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0
  have hus_le : (H1 - H0) / H1 ≤ 2 * a / x0 := by
    calc (H1 - H0) / H1
        ≤ (x0 ^ (-(2 * σ)) / Real.log x0) / (x0 ^ a / (2 * a * Real.log x0)) :=
          (div_le_div_of_nonneg_right hΔH_le hH1_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity)
              (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
      _ = 2 * a / x0 := by
          have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
            rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
          rw [hxa_split]
          have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
          field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne']
  exact ⟨hH0_pos, hH1_pos, hH0_bound, hH1_ge_x0, hΔH_nn, hΔH_le, hus_le⟩

private theorem seqStepExtraction_pure_sub_step_le_local
    {σ c₀ δ ω_max : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hδ_pos : 0 < δ) (hω_max_pos : 0 < ω_max)
    (k₀ : ℤ) {n : ℕ} {t : ℝ} (hω_le : |(k₀ : ℝ) * t| ≤ ω_max)
    (hH0_lo_half : 1 / 2 ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hden_lo : δ ≤ ‖(phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n‖) :
    |(seqStepExtraction t k₀ (fun m => renormSmoothBornCoefficient 0 c₀ σ t k₀ m) n).re -
        (1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
          (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀))| ≤
      (2 * (1 - 2 * σ) * ω_max / δ + 1) / (((n + 2 : ℕ) : ℝ)) ^ 2 := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  set x0 : ℝ := ((n + 2 : ℕ) : ℝ)
  set x1 : ℝ := ((n + 1 + 2 : ℕ) : ℝ)
  have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx0_pos : 0 < x0 := by linarith only [hx0_2]
  have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
  have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  obtain ⟨hH0_pos, hH1_pos, _, hH1_ge_x0, _, _, _⟩ :=
    shiftedSmoothMass_step_bounds_local hσ0 hσ1 hH0_lo_half
  set H0 : ℝ := smoothBornMass σ x0 + c₀
  set H1 : ℝ := smoothBornMass σ x1 + c₀
  set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
  set D0 : ℂ := z₃ - renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  have hden_ne : D0 ≠ 0 := fun h0' => by
    rw [h0', norm_zero] at hden_lo; linarith only [hδ_pos, hden_lo]
  let s_fn : ℝ → ℂ := fun y => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * y : ℝ) : ℂ) * Complex.I
  set ΔU : ℂ := smoothPrimeSum (s_fn t) x1 - smoothPrimeSum (s_fn t) x0
  set ΔH : ℝ := H1 - H0
  have hstep_rot_id :
      seqStepExtraction t k₀ (fun m => renormSmoothBornCoefficient 0 c₀ σ t k₀ m) n -
        ((1 - H0 / H1 : ℝ) : ℂ) =
      (ΔU - z₃ * (ΔH : ℂ)) / ((H1 : ℂ) * D0) := by
    have h0_ne : (H0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_pos.ne'
    have h1_ne : (H1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
    have hU0 : renormSmoothBornCoefficient 0 c₀ σ t k₀ n * (H0 : ℂ) = smoothPrimeSum (s_fn t) x0 := by
      dsimp only [renormSmoothBornCoefficient, H0, x0, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx0_2).1, ← Complex.ofReal_add,
        div_mul_cancel₀ _ h0_ne]
    have hU1 : renormSmoothBornCoefficient 0 c₀ σ t k₀ (n + 1) * (H1 : ℂ) = smoothPrimeSum (s_fn t) x1 := by
      dsimp only [renormSmoothBornCoefficient, H1, x1, s_fn]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 (hx0_2.trans hx01)).1, ← Complex.ofReal_add,
        div_mul_cancel₀ _ h1_ne]
    have halg : ∀ (F0 F1 z : ℂ) (R0 R1 : ℝ),
        (R1 : ℂ) ≠ 0 → z - F0 ≠ 0 →
        (F1 - F0) / (z - F0) - ((1 - R0 / R1 : ℝ) : ℂ) =
          ((F1 * (R1 : ℂ) - F0 * (R0 : ℂ)) - z * ((R1 - R0 : ℝ) : ℂ)) / ((R1 : ℂ) * (z - F0)) := by
      intro F0 F1 z R0 R1 h1 hd
      push_cast
      field_simp [h1, hd]
      ring
    dsimp only [seqStepExtraction, ΔU, ΔH, D0, z₃]
    rw [← hU1, ← hU0]
    exact halg _ _ _ H0 H1 h1_ne hden_ne
  have hs_ne1 : s_fn t ≠ 1 := fun h => by
    have hr := congrArg Complex.re h; simp [s_fn] at hr; linarith only [hr, hσ1]
  have hΔU_eq : ΔU = ∫ u in x0..x1, (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ) :=
    smoothPrimeSum_sub_eq_integral_local hs_ne1 hx0_2 hx01
  have hΔH_eq : (ΔH : ℂ) = ∫ u in x0..x1, ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    have h1 : ΔH = smoothBornMass σ x1 - smoothBornMass σ x0 := add_sub_add_right_eq_sub _ _ c₀
    rw [h1, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01, intervalIntegral.integral_ofReal]
  have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) volume x0 x1 :=
    (_root_.RHTower.continuousOn_cpow_div_log.mono (Set.Icc_subset_Icc hx0_2 le_rfl)).intervalIntegrable_of_Icc hx01
  have hI_r : IntervalIntegrable (fun u : ℝ => ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ)) volume x0 x1 :=
    (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log continuousOn_id fun u hu => (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne')).intervalIntegrable_of_Icc hx01
  have hnum_rot : ‖ΔU - z₃ * (ΔH : ℂ)‖ ≤ (ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0) := by
    rw [hΔU_eq, hΔH_eq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hI_c (hI_r.const_mul z₃)]
    have hpt : ∀ u ∈ Set.uIoc x0 x1,
        ‖(u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ) - z₃ * ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ)‖ ≤
          (ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0) := by
      intro u hu; rw [Set.uIoc_of_le hx01] at hu
      have hu_pos : 0 < u := by linarith only [hx0_pos, hu.1]
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hx0_2, hu.1])
      have hcpow_u : (u : ℂ) ^ (-s_fn t) =
          ((u ^ (-(2 * σ)) : ℝ) : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log u : ℝ) : ℂ) * Complex.I) := by
        rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp, ← Complex.exp_add,
          Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le]
        congr 1; dsimp only [s_fn]; push_cast; ring
      have hz3_x1 : z₃ = Complex.exp (((((k₀ : ℝ) * t) * Real.log x1 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z₃, x1]
        rw [phase, Circle.coe_exp, ← Complex.exp_int_mul, show n + 1 + 2 = n + 3 by omega]
        congr 1; push_cast; ring
      have hrew : (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ) - z₃ * ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) =
          ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) *
            (Complex.exp (((((k₀ : ℝ) * t) * Real.log u : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((((k₀ : ℝ) * t) * Real.log x1 : ℝ) : ℂ) * Complex.I)) := by
        rw [hcpow_u, hz3_x1]; push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlg_pos.le)]
      have hexp_u := norm_exp_I_sub_le_local2 (((k₀ : ℝ) * t) * Real.log u) (((k₀ : ℝ) * t) * Real.log x1)
      rw [abs_sub_comm, ← mul_sub, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos hu.2))] at hexp_u
      have hlg_diff : Real.log x1 - Real.log u ≤ 1 / x0 :=
        (log_sub_log_le_div_local2 hu_pos hu.2).trans
          ((div_le_div_of_nonneg_right (by linarith only [hx1_eq, hu.1]) hu_pos.le).trans
            (one_div_le_one_div_of_le hx0_pos hu.1.le))
      have hph_le := hexp_u.trans ((mul_le_mul hω_le hlg_diff
        (sub_nonneg.mpr (Real.log_le_log hu_pos hu.2)) hω_max_pos.le).trans_eq (mul_one_div _ _))
      have hw_le : u ^ (-(2 * σ)) / Real.log u ≤ x0 ^ (-(2 * σ)) / Real.log x0 :=
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1.le (by linarith only [hσ0])) hlg_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
            (Real.log_le_log hx0_pos hu.1.le))
      rw [mul_comm (ω_max / x0)]
      exact mul_le_mul hw_le hph_le (norm_nonneg _) (div_nonneg (Real.rpow_nonneg hx0_pos.le _) hlog0_pos.le)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_pos (by linarith only [hx1_eq] : 0 < x1 - x0),
      show x1 - x0 = 1 by linarith only [hx1_eq], mul_one] at hb
  have hre_le :
      |(seqStepExtraction t k₀ (fun m => renormSmoothBornCoefficient 0 c₀ σ t k₀ m) n).re -
          (1 - H0 / H1)| ≤
        ‖seqStepExtraction t k₀ (fun m => renormSmoothBornCoefficient 0 c₀ σ t k₀ m) n -
          ((1 - H0 / H1 : ℝ) : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm
        (seqStepExtraction t k₀ (fun m => renormSmoothBornCoefficient 0 c₀ σ t k₀ m) n -
          ((1 - H0 / H1 : ℝ) : ℂ))
  refine hre_le.trans ?_
  rw [hstep_rot_id, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH1_pos.le]
  calc ‖ΔU - z₃ * (ΔH : ℂ)‖ / (H1 * ‖D0‖)
      ≤ ((ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0)) /
          ((x0 ^ a / (2 * a * Real.log x0)) * δ) :=
        (div_le_div_of_nonneg_right hnum_rot (mul_nonneg hH1_pos.le (norm_nonneg _))).trans
          (div_le_div_of_nonneg_left (by positivity)
            (mul_pos (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hδ_pos)
            (mul_le_mul hH1_ge_x0 hden_lo hδ_pos.le hH1_pos.le))
    _ = (2 * a * ω_max / δ) / x0 ^ 2 := by
        have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
          rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
        rw [hxa_split]
        have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
        field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne', hδ_pos.ne']
    _ ≤ (2 * a * ω_max / δ + 1) / x0 ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only) (sq_nonneg x0)

private theorem exists_pureSmoothModel_contraction_local
    {σ t₁ t₂ c₀ α β' B : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hβα : β' < α) (hβ'_half : β' < 1 / 2) (r : ℕ) :
    ∃ (t_half T_up δ : ℝ) (M₁ : ℕ),
      0 < t_half ∧ 0 < T_up ∧
      Set.Icc t₁ t₂ ⊆ {t : ℝ | t_half < |t| ∧ |t| < T_up} ∧
      0 < δ ∧ δ ≤ 1 / 4 ∧
      (∀ n : ℕ, M₁ ≤ n →
        16 ≤ n ∧
        (1 - δ ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
            ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ∧
          (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
            ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ≤ 2) ∧
        smoothBornMass σ ((n + 2 : ℕ) : ℝ) *
          ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ≤ 2 ∧
        1 / 2 ≤ bornMass σ n *
          ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ∧
        2 * (1 - 2 * σ) * (Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤ 1 / 2 ∧
        (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 / ((n + 2 : ℕ) : ℝ) ^ (1 - β') ≤ 1 ∧
        (Real.log ((n + 2 : ℕ) : ℝ)) ^ (r + 1) / ((n + 2 : ℕ) : ℝ) ^ (α - β') ≤ 1 ∧
        (B + 1) / δ *
          ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (1 / 2) ≤ 1 / 2) ∧
      (∀ n : ℕ, M₁ ≤ n → ∀ t ∈ {τ : ℝ | t_half < |τ| ∧ |τ| < T_up},
        ‖renormSmoothBornCoefficient 0 c₀ σ t k₀ n‖ ≤ 1 - δ) := by
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun n => (1 - 2 * σ) * Real.log (xseq n) / (xseq n) ^ (1 - 2 * σ)
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  have ht_bounds : 0 < min |t₁| |t₂| ∧ 0 < max |t₁| |t₂| ∧
      ∀ t ∈ Set.Icc t₁ t₂, min |t₁| |t₂| ≤ |t| ∧ |t| ≤ max |t₁| |t₂| := by
    by_cases ht1_pos : 0 < t₁
    · have ht2_pos : 0 < t₂ := lt_trans ht1_pos ht
      refine ⟨lt_min (abs_pos.mpr ht1_pos.ne') (abs_pos.mpr ht2_pos.ne'),
        lt_of_lt_of_le (abs_pos.mpr ht1_pos.ne') (le_max_left _ _), fun t hm => ?_⟩
      have ht_pos : 0 < t := lt_of_lt_of_le ht1_pos hm.1
      rw [abs_of_pos ht1_pos, abs_of_pos ht2_pos, abs_of_pos ht_pos, min_eq_left ht.le, max_eq_right ht.le]
      exact hm
    · have ht1_le : t₁ ≤ 0 := not_lt.mp ht1_pos
      have ht2_neg : t₂ < 0 := by
        by_contra h_nn; exact h0 ⟨ht1_le, not_lt.mp h_nn⟩
      have ht1_neg : t₁ < 0 := lt_trans ht ht2_neg
      refine ⟨lt_min (abs_pos.mpr ht1_neg.ne) (abs_pos.mpr ht2_neg.ne),
        lt_of_lt_of_le (abs_pos.mpr ht1_neg.ne) (le_max_left _ _), fun t hm => ?_⟩
      have ht_neg : t < 0 := lt_of_le_of_lt hm.2 ht2_neg
      rw [abs_of_neg ht1_neg, abs_of_neg ht2_neg, abs_of_neg ht_neg,
        min_eq_right (neg_le_neg ht.le), max_eq_left (neg_le_neg ht.le)]
      exact ⟨neg_le_neg hm.2, neg_le_neg hm.1⟩
  set t_min : ℝ := min |t₁| |t₂|
  set t_max : ℝ := max |t₁| |t₂|
  have ht_min_pos : 0 < t_min := ht_bounds.1
  have ht_max_pos : 0 < t_max := ht_bounds.2.1
  set t_half : ℝ := t_min / 2
  have ht_half_pos : 0 < t_half := half_pos ht_min_pos
  set T_up : ℝ := t_max + 1
  have hT_up_pos : 0 < T_up := by dsimp only [T_up]; positivity
  let U : Set ℝ := {t : ℝ | t_half < |t| ∧ |t| < T_up}
  have hIcc_U : Set.Icc t₁ t₂ ⊆ U := fun t hm => by
    obtain ⟨hlo, hhi⟩ := ht_bounds.2.2 t hm
    exact ⟨lt_of_lt_of_le (half_lt_self ht_min_pos) hlo, by dsimp only [T_up]; linarith only [hhi]⟩
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set ω_min : ℝ := |(k₀ : ℝ)| * t_half
  set ω_max : ℝ := |(k₀ : ℝ)| * T_up
  have hω_min_pos : 0 < ω_min := mul_pos hk0_pos ht_half_pos
  set L_max : ℝ := a / Real.sqrt (a ^ 2 + ω_min ^ 2)
  have hL_lt1 : L_max < 1 := by
    dsimp only [L_max]
    have hsq : a ^ 2 < a ^ 2 + ω_min ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hω_min_pos.ne')
    have hrt : a < Real.sqrt (a ^ 2 + ω_min ^ 2) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg a) hsq; rwa [Real.sqrt_sq ha0.le] at h1
    exact (div_lt_one (lt_trans ha0 hrt)).mpr hrt
  set δ : ℝ := (1 - L_max) / 4 with hδ_def
  have hδ_pos : 0 < δ := by linarith only [hδ_def, hL_lt1]
  have hδ_le_q : δ ≤ 1 / 4 := by
    have hL_nn : 0 ≤ L_max := by dsimp only [L_max]; positivity
    linarith only [hδ_def, hL_nn]
  have hrat_lt : (L_max + δ) / (1 - δ) ≤ 1 - δ := by
    have h1d_pos : 0 < 1 - δ := by linarith only [hδ_le_q]
    rw [div_le_iff₀ h1d_pos]
    have hgap : L_max = 1 - 4 * δ := by linarith only [hδ_def]
    rw [hgap]; nlinarith only [hδ_pos, hδ_le_q]
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  let F_pure : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  set S_up : ℝ := 2 * σ + ω_max
  set C_rem0 : ℝ := (2 : ℝ) ^ (-(2 * σ)) +
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 +
    (S_up / a) * ((2 : ℝ) ^ a / Real.log 2)
  have hH_asymp : Tendsto (fun n : ℕ => H n * sc n) atTop (𝓝 1) :=
    (smoothBornMass_add_const_asymptotic_local c₀ hσ0 hσ1).comp hx_top
  have hH0_asymp : Tendsto (fun n : ℕ => smoothBornMass σ (xseq n) * sc n) atTop (𝓝 1) := by
    have hm := (smoothBornMass_add_const_asymptotic_local 0 hσ0 hσ1).comp hx_top
    exact hm.congr fun n => by dsimp only [Function.comp_apply, sc]; rw [add_zero]
  have hM_asymp : Tendsto (fun n : ℕ => bornMass σ n * sc n) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq, sc]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    congr 1; exact Finset.sum_congr rfl fun p _ => by
      rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
  have hrem_lim : Tendsto (fun n : ℕ =>
      C_rem0 * sc n +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) / (xseq n) ^ (a / 2)) +
        (4 / a) * (1 / Real.log (xseq n))) atTop (𝓝 0) := by
    have h1 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top).const_mul (C_rem0 * a)
    have h2 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha0)).comp hx_top).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 := ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).comp hx_top).const_mul (4 / a)
    have hm := (h1.add h2).add h3
    simp only [mul_zero, add_zero] at hm
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, sc, ha_def]; rw [one_div]; ring
  have hlog_pow_lim : ∀ (p_exp : ℝ) (deg : ℕ), 0 < p_exp →
      Tendsto (fun n : ℕ => (Real.log (xseq n)) ^ deg / (xseq n) ^ p_exp) atTop (𝓝 0) := by
    intro p_exp deg hp_pos
    set η_p : ℝ := p_exp / ((deg + 1 : ℕ) : ℝ)
    have hη_pos : 0 < η_p := div_pos hp_pos (by positivity)
    have hgap_pos : 0 < p_exp - (deg : ℝ) * η_p := by
      dsimp only [η_p]
      have hlt_d : (deg : ℝ) / ((deg + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : deg < deg + 1))
      nlinarith only [hp_pos, hlt_d,
        show (deg : ℝ) * (p_exp / ((deg + 1 : ℕ) : ℝ)) = p_exp * ((deg : ℝ) / ((deg + 1 : ℕ) : ℝ)) by ring]
    have hmaj := ((tendsto_rpow_neg_atTop hgap_pos).comp hx_top).const_mul ((1 / η_p) ^ deg)
    rw [mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ n + 2))) deg)
        (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _)) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with n _
    have hx1 : 1 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ n + 2)
    have hx_pos : 0 < xseq n := lt_of_lt_of_le zero_lt_one hx1
    have hlg : Real.log (xseq n) ≤ (1 / η_p) * (xseq n) ^ η_p := by
      have hb := Real.log_le_rpow_div hx_pos.le hη_pos; linarith only [hb, one_div_mul_eq_div η_p ((xseq n) ^ η_p)]
    calc (Real.log (xseq n)) ^ deg / (xseq n) ^ p_exp
        ≤ ((1 / η_p) * (xseq n) ^ η_p) ^ deg / (xseq n) ^ p_exp :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hx1) hlg deg)
            (Real.rpow_nonneg hx_pos.le _)
      _ = (1 / η_p) ^ deg * ((xseq n) ^ ((deg : ℝ) * η_p) * (xseq n) ^ (-p_exp)) := by
          rw [mul_pow, ← Real.rpow_natCast ((xseq n) ^ η_p) deg, ← Real.rpow_mul hx_pos.le,
            mul_comm η_p (deg : ℝ), div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]; ring
      _ = (1 / η_p) ^ deg * (xseq n) ^ (-(p_exp - (deg : ℝ) * η_p)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hB_invH_lim : Tendsto (fun n : ℕ => (B + 1) / δ * sc n / (1 / 2)) atTop (𝓝 0) := by
    have hm := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top).const_mul
      (2 * (B + 1) * a / δ)
    rw [mul_zero] at hm
    exact hm.congr fun n => by dsimp only [Function.comp_apply, sc]; field_simp [hδ_pos.ne']; rw [ha_def]; ring
  have hev_all : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧
      (1 - δ ≤ H n * sc n ∧ H n * sc n ≤ 2) ∧
      smoothBornMass σ (xseq n) * sc n ≤ 2 ∧
      1 / 2 ≤ bornMass σ n * sc n ∧
      (C_rem0 * sc n +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) / (xseq n) ^ (a / 2)) +
        (4 / a) * (1 / Real.log (xseq n)) ≤ δ) ∧
      2 * a * (Real.log (xseq n) / xseq n) ≤ 1 / 2 ∧
      (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β') ≤ 1 ∧
      (Real.log (xseq n)) ^ (r + 1) / (xseq n) ^ (α - β') ≤ 1 ∧
      (B + 1) / δ * sc n / (1 / 2) ≤ 1 / 2 := by
    filter_upwards [
      eventually_ge_atTop 16,
      hH_asymp.eventually (Icc_mem_nhds (by linarith only [hδ_pos] : 1 - δ < 1) (by norm_num : (1 : ℝ) < 2)),
      hH0_asymp.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hM_asymp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hrem_lim.eventually (Iic_mem_nhds hδ_pos),
      (hlog_pow_lim 1 1 zero_lt_one).eventually (Iic_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos zero_lt_two ha0))),
      (hlog_pow_lim (1 - β') 2 (by linarith only [hβ'_half])).eventually (Iic_mem_nhds zero_lt_one),
      (hlog_pow_lim (α - β') (r + 1) (by linarith only [hβα])).eventually (Iic_mem_nhds zero_lt_one),
      hB_invH_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9⟩
    rw [pow_one, Real.rpow_one] at h6
    have hm := mul_le_mul_of_nonneg_left h6 (mul_pos zero_lt_two ha0).le
    rwa [mul_div_cancel₀ _ (mul_pos zero_lt_two ha0).ne'] at hm
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨M₁, hM₁⟩ := hev_all
  have hF_pure_le : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ U, ‖F_pure t n‖ ≤ 1 - δ := by
    intro n hn t htU
    obtain ⟨hn16, ⟨hH_lo, _⟩, _, _, hrem_le, _, _, _, _⟩ := hM₁ n hn
    have hx16 : 16 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 16 ≤ n + 2)
    have hx2 : 2 ≤ xseq n := by linarith only [hx16]
    have hx1 : 1 < xseq n := by linarith only [hx16]
    have hx_pos : 0 < xseq n := by linarith only [hx16]
    have hlogx_pos : 0 < Real.log (xseq n) := Real.log_pos hx1
    have hxa_pos : 0 < (xseq n) ^ a := Real.rpow_pos_of_pos hx_pos a
    have hsc_pos : 0 < sc n := div_pos (mul_pos ha0 hlogx_pos) hxa_pos
    have h1d_pos : 0 < 1 - δ := by linarith only [hδ_le_q]
    have hHn_pos : 0 < H n :=
      lt_of_lt_of_le (div_pos h1d_pos hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    set s : ℂ := s_fn t
    have hs_re : s.re = 2 * σ := by simp [s, s_fn]
    have hs_im_lo : ω_min ≤ |s.im| := by
      have him : s.im = -((k₀ : ℝ) * t) := by simp [s, s_fn]
      rw [him, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left htU.1.le (abs_nonneg _)
    have hs_norm_le : ‖s‖ ≤ S_up := by
      have htri := norm_sub_le ((2 * σ : ℝ) : ℂ) ((((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, Complex.norm_I, mul_one] at htri
      have hm := mul_le_mul_of_nonneg_left htU.2.le (abs_nonneg (k₀ : ℝ))
      dsimp only [S_up, ω_max]; linarith only [htri, hm]
    have h1s_ge_sq : Real.sqrt (a ^ 2 + ω_min ^ 2) ≤ ‖1 - s‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (1 - s)), ← Complex.normSq_eq_norm_sq]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, hs_re, ← ha_def,
        Complex.sub_im, Complex.one_im, zero_sub, neg_mul_neg]
      have hsq : ω_min ^ 2 ≤ s.im * s.im := by
        calc ω_min ^ 2 ≤ |s.im| ^ 2 := pow_le_pow_left₀ hω_min_pos.le hs_im_lo 2
          _ = s.im ^ 2 := sq_abs s.im
          _ = s.im * s.im := sq s.im
      linarith only [sq a, hsq]
    have h1s_ge_a : a ≤ ‖1 - s‖ := by
      have h1 : a ≤ Real.sqrt (a ^ 2 + ω_min ^ 2) := by
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0.le).symm
          _ ≤ Real.sqrt (a ^ 2 + ω_min ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ω_min))
      exact h1.trans h1s_ge_sq
    have h1s_pos : 0 < ‖1 - s‖ := lt_of_lt_of_le ha0 h1s_ge_a
    have hmain_norm : ‖(xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))‖ * sc n ≤ L_max := by
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        show (1 - s).re = a by linarith only [hs_re, ha_def, show (1 - s).re = 1 - s.re by simp],
        Complex.norm_real, Real.norm_of_nonneg hlogx_pos.le]
      dsimp only [sc, L_max]
      rw [← ha_def]
      have hsimp : (xseq n) ^ a / (‖1 - s‖ * Real.log (xseq n)) *
          (a * Real.log (xseq n) / (xseq n) ^ a) = a / ‖1 - s‖ := by
        field_simp [h1s_pos.ne', hlogx_pos.ne', hxa_pos.ne']
      rw [hsimp]
      exact div_le_div_of_nonneg_left ha0.le (Real.sqrt_pos.mpr (by positivity)) h1s_ge_sq
    have hrem_norm : ‖smoothPrimeSum s (xseq n) -
        (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))‖ * sc n ≤ δ := by
      have hsp_decomp : smoothPrimeSum s (xseq n) -
          (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ)) =
          ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
            s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2) +
            1 / (1 - s) * _root_.RHTower.primeCpowLogSqIntegral s (xseq n) := by
        unfold smoothPrimeSum; ring
      rw [hsp_decomp]
      have hlg2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h2_neg_s : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-(2 * σ)) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re, hs_re]
      have hw2_norm : ‖_root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ)‖ =
          ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 := by
        rw [norm_mul, _root_.RHTower.primeCpowAbelWeight, norm_div,
          show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h2_neg_s, Complex.norm_real,
          Real.norm_of_nonneg hlg2_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Chebyshev.theta_nonneg 2)]
      have hS_nn : 0 ≤ S_up := by dsimp only [S_up]; positivity
      have hp2_norm : ‖s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2‖ ≤
          (S_up / a) * ((2 : ℝ) ^ a / Real.log 2) := by
        rw [norm_mul, norm_div, _root_.RHTower.norm_primeCpowAbelPrimitive one_lt_two,
          show 1 - s.re = a by linarith only [hs_re, ha_def]]
        exact mul_le_mul
          ((div_le_div_of_nonneg_right hs_norm_le (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left hS_nn ha0 h1s_ge_a))
          le_rfl (by positivity) (div_nonneg hS_nn ha0.le)
      have hc0_part : ‖(2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
          s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2‖ ≤ C_rem0 := by
        have ht2 := norm_sub_le
          ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ))
          (s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2)
        have ht3 := norm_sub_le ((2 : ℂ) ^ (-s))
          (_root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ))
        rw [h2_neg_s, hw2_norm] at ht3
        dsimp only [C_rem0]; linarith only [ht2, ht3, hp2_norm]
      have hJ_part : ‖1 / (1 - s) * _root_.RHTower.primeCpowLogSqIntegral s (xseq n)‖ * sc n ≤
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) / (xseq n) ^ (a / 2)) +
            (4 / a) * (1 / Real.log (xseq n)) := by
        rw [norm_mul, norm_div, norm_one]
        have h1_inv : 1 / ‖1 - s‖ ≤ 1 / a := one_div_le_one_div_of_le ha0 h1s_ge_a
        have hJ_int : ‖_root_.RHTower.primeCpowLogSqIntegral s (xseq n)‖ ≤
            ∫ u in (2 : ℝ)..(xseq n), u ^ (-(2 * σ)) / (Real.log u) ^ 2 := by
          have hb := _root_.RHTower.norm_primeCpowLogSqIntegral_le (s := s) hx2
          rw [HTGeometry.logSqRpowIntegral] at hb
          exact hb.trans_eq (intervalIntegral.integral_congr fun u _ => by
            rw [show 1 - s.re - 1 = -(2 * σ) by linarith only [hs_re]])
        have hJ_le := hJ_int.trans (logSq_rpow_integral_bound_local hσ0 hσ1 hx16)
        have hprod_le := mul_le_mul_of_nonneg_right
          (mul_le_mul h1_inv hJ_le (norm_nonneg _) (by positivity)) hsc_pos.le
        have hxa_half : (xseq n) ^ (a / 2) / (xseq n) ^ a = 1 / (xseq n) ^ (a / 2) := by
          rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
            eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
        refine hprod_le.trans (le_of_eq ?_)
        dsimp only [sc]
        rw [← ha_def]
        have hsimp2 : (1 / a) * ((1 / (Real.log 2) ^ 2) * ((xseq n) ^ (a / 2) / a) +
            (4 / (Real.log (xseq n)) ^ 2) * ((xseq n) ^ a / a)) *
            (a * Real.log (xseq n) / (xseq n) ^ a) =
            (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) * ((xseq n) ^ (a / 2) / (xseq n) ^ a)) +
              (4 / a) * (1 / Real.log (xseq n)) := by
          field_simp [ha0.ne', hlogx_pos.ne', hxa_pos.ne', hlg2_pos.ne']
        rw [hsimp2, hxa_half, mul_one_div]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hsc_pos.le).trans ?_
      rw [add_mul]
      have hc0_sc := mul_le_mul_of_nonneg_right hc0_part hsc_pos.le
      linarith only [hc0_sc, hJ_part, hrem_le]
    have hnum_tot : ‖smoothPrimeSum s (xseq n)‖ * sc n ≤ L_max + δ := by
      have hsplit : smoothPrimeSum s (xseq n) =
          (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ)) +
            (smoothPrimeSum s (xseq n) -
              (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))) := by ring
      rw [hsplit]
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hsc_pos.le).trans ?_
      rw [add_mul]
      linarith only [hmain_norm, hrem_norm]
    have hFp_eq : F_pure t n = ((smoothPrimeSum s (xseq n) * (sc n : ℂ)) / ((H n * sc n : ℝ) : ℂ)) := by
      dsimp only [F_pure, renormSmoothBornCoefficient, H, s]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_add,
        Complex.ofReal_mul (smoothBornMass σ (xseq n) + c₀) (sc n),
        mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
    rw [hFp_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos hHn_pos hsc_pos).le]
    exact ((div_le_div_of_nonneg_right hnum_tot (mul_pos hHn_pos hsc_pos).le).trans
      (div_le_div_of_nonneg_left (by positivity) h1d_pos hH_lo)).trans hrat_lt
  refine ⟨t_half, T_up, δ, M₁, ht_half_pos, hT_up_pos, hIcc_U, hδ_pos, hδ_le_q,
    fun n hn => ?_, hF_pure_le⟩
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9⟩ := hM₁ n hn
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9⟩

private theorem purePhaseInv_jet_and_step_bounds_local
    {σ t₁ t₂ c₀ t_half T_up δ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hT_up_pos : 0 < T_up)
    (hIcc_U : Set.Icc t₁ t₂ ⊆ {t : ℝ | t_half < |t| ∧ |t| < T_up})
    (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (r M₁ : ℕ)
    (hM₁_b : ∀ n : ℕ, M₁ ≤ n →
      16 ≤ n ∧
      1 - δ ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
        ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ∧
      smoothBornMass σ ((n + 2 : ℕ) : ℝ) *
        ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ≤ 2)
    (hF_pure_le : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ {τ : ℝ | t_half < |τ| ∧ |τ| < T_up},
      ‖renormSmoothBornCoefficient 0 c₀ σ t k₀ n‖ ≤ 1 - δ) :
    (∀ n : ℕ, M₁ ≤ n →
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ => (phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n) ∧
      (∀ t ∈ {t : ℝ | t_half < |t| ∧ |t| < T_up},
        δ ≤ ‖(phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n‖ ∧
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun τ : ℝ => ((phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n)⁻¹) t) ∧
      (∀ (j : ℕ) (t : ℝ),
        ‖iteratedDeriv j
            (fun τ : ℝ => (phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n) t‖ ≤
          5 * ((|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)) ^ j) ∧
      (∀ (j : ℕ), ∀ t ∈ {t : ℝ | t_half < |t| ∧ |t| < T_up},
        ‖iteratedDeriv j
            (fun τ : ℝ => ((phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n)⁻¹) t‖ ≤
          invDerivConst δ 5 j * ((|(k₀ : ℝ)| + 1) * Real.log ((n + 3 : ℕ) : ℝ)) ^ j)) ∧
    (∀ n : ℕ, M₁ ≤ n → ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂,
      ‖iteratedDeriv j (fun τ : ℝ =>
          ((phase τ (n + 1 + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ (n + 1))⁻¹ -
          ((phase τ (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ τ k₀ n)⁻¹) t‖ ≤
        ((2 : ℝ) ^ (3 * r) * ((r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up + 12 * (1 - 2 * σ) + 1) *
          (∑ k ∈ Finset.range (r + 1), invDerivConst δ 5 k) ^ 2 * (|(k₀ : ℝ)| + 1) ^ (2 * r + 1)) *
          (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) / ((n + 2 : ℕ) : ℝ)) := by
  let U : Set ℝ := {t : ℝ | t_half < |t| ∧ |t| < T_up}
  let D_pure : ℝ → ℕ → ℂ := fun t n =>
    (phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  let g_pure : ℝ → ℕ → ℂ := fun t n => (D_pure t n)⁻¹
  let K_freq : ℝ := |(k₀ : ℝ)| + 1
  let A_D : ℝ := 5
  let M_inv_r : ℝ := ∑ k ∈ Finset.range (r + 1), invDerivConst δ A_D k
  let K_step_D : ℝ := (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up + 12 * (1 - 2 * σ) + 1
  let B_g_diff : ℝ := (2 : ℝ) ^ (3 * r) * K_step_D * M_inv_r ^ 2 * K_freq ^ (2 * r + 1)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have hK_freq_ge1 : 1 ≤ K_freq := by dsimp only [K_freq]; linarith only [hk0_pos]
  have hK_freq_pos : 0 < K_freq := lt_of_lt_of_le zero_lt_one hK_freq_ge1
  have hAD_pos : 0 < A_D := by dsimp only [A_D]; norm_num
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  let F_pure : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  have hD_smooth_and_bounds : ∀ n : ℕ, M₁ ≤ n →
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => D_pure t n) ∧
      (∀ t ∈ U, δ ≤ ‖D_pure t n‖ ∧ ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => g_pure τ n) t) ∧
      (∀ (j : ℕ) (t : ℝ),
        ‖iteratedDeriv j (fun τ : ℝ => D_pure τ n) t‖ ≤
          A_D * (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j) ∧
      (∀ (j : ℕ), ∀ t ∈ U,
        ‖iteratedDeriv j (fun τ : ℝ => g_pure τ n) t‖ ≤
          invDerivConst δ A_D j * (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j) := by
    intro n hn
    obtain ⟨hn16, hH_lo, hH0_hi⟩ := hM₁_b n hn
    have hx2 : 2 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
    have hx_pos : 0 < xseq n := by linarith only [hx2]
    have hlogx_pos : 0 < Real.log (xseq n) := Real.log_pos (by linarith only [hx2])
    have hsc_pos : 0 < sc n := div_pos (mul_pos ha0 hlogx_pos) (Real.rpow_pos_of_pos hx_pos a)
    have hH_lo_half : 1 / 2 ≤ H n * sc n := by linarith only [hH_lo, hδ_le_q]
    have hHn_pos : 0 < H n :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo_half)
    have hratio_H : smoothBornMass σ (xseq n) / H n ≤ 4 := by
      have hm : (smoothBornMass σ (xseq n) * sc n) / (H n * sc n) ≤ 2 / (1 / 2) :=
        (div_le_div_of_nonneg_right hH0_hi (mul_pos hHn_pos hsc_pos).le).trans
          (div_le_div_of_nonneg_left zero_le_two (by norm_num) hH_lo_half)
      rw [mul_div_mul_right _ _ hsc_pos.ne'] at hm
      exact hm.trans_eq (by norm_num)
    obtain ⟨hsp_smooth, hsp_iter, hsp_ub⟩ := smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx2
    have hph_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (phase t (n + 3) : ℂ) ^ (-k₀)) :=
      contDiff_phase_zpow_local k₀ (n + 3)
    have hph_iter_norm : ∀ (j : ℕ) (t : ℝ),
        ‖iteratedDeriv j (fun τ : ℝ => (phase τ (n + 3) : ℂ) ^ (-k₀)) t‖ ≤
          (|(k₀ : ℝ)| * Real.log ((n + 3 : ℕ) : ℝ)) ^ j := by
      intro j t
      rw [iteratedDeriv_phase_zpow_local k₀ (n + 3) j t, norm_mul, norm_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlg3_pos : 0 < Real.log ((n + 3 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 3))
      rw [abs_mul, abs_of_pos hlg3_pos]
    have hFp_eq_div : (fun t : ℝ => F_pure t n) =
        fun t : ℝ => smoothPrimeSum (s_fn t) (xseq n) / (H n : ℂ) := by
      ext t; dsimp only [F_pure, renormSmoothBornCoefficient, H]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_add]
    have hFp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => F_pure t n) := by
      rw [hFp_eq_div]; exact hsp_smooth.div_const _
    have hD_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => D_pure t n) :=
      hph_smooth.sub hFp_smooth
    have hD_lo_U : ∀ t ∈ U, δ ≤ ‖D_pure t n‖ := by
      intro t htU
      have hge := norm_sub_norm_le ((phase t (n + 3) : ℂ) ^ (-k₀)) (F_pure t n)
      have hz1 : ‖(phase t (n + 3) : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
      rw [hz1] at hge
      have hFp := hF_pure_le n hn t htU
      dsimp only [D_pure, F_pure] at hFp ⊢; linarith only [hge, hFp]
    have hlg3_ge1 : 1 ≤ Real.log ((n + 3 : ℕ) : ℝ) := by
      have hexp_le : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) := by
        have := Real.exp_one_lt_d9
        have h19 : (19 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ n + 3)
        linarith only [this, h19]
      have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
    have hL_ge1 : 1 ≤ K_freq * Real.log ((n + 3 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hK_freq_ge1 hlg3_ge1
    have hD_ub : ∀ (j : ℕ) (t : ℝ),
        ‖iteratedDeriv j (fun τ : ℝ => D_pure τ n) t‖ ≤
          A_D * (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j := by
      intro j t
      have hsub_it := iteratedDeriv_fun_sub (x := t) (n := j)
        (hph_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hFp_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      dsimp only [D_pure]
      rw [hsub_it]
      have hFp_it : ‖iteratedDeriv j (fun τ : ℝ => F_pure τ n) t‖ ≤
          4 * (|(k₀ : ℝ)| * Real.log ((n + 3 : ℕ) : ℝ)) ^ j := by
        rw [hFp_eq_div, iteratedDeriv_div_const, norm_div, hsp_iter j t,
          Complex.norm_real, Real.norm_of_nonneg hHn_pos.le]
        have hub := hsp_ub j t
        have hlg_mono : Real.log (xseq n) ≤ Real.log ((n + 3 : ℕ) : ℝ) :=
          Real.log_le_log hx_pos (by dsimp only [xseq]; exact_mod_cast (by omega : n + 2 ≤ n + 3))
        calc ‖smoothPrimeSumLineJet σ k₀ j t (xseq n)‖ / H n
            ≤ ((|(k₀ : ℝ)| * Real.log (xseq n)) ^ j * smoothBornMass σ (xseq n)) / H n :=
              div_le_div_of_nonneg_right hub hHn_pos.le
          _ = (|(k₀ : ℝ)| * Real.log (xseq n)) ^ j * (smoothBornMass σ (xseq n) / H n) :=
              mul_div_assoc _ _ _
          _ ≤ (|(k₀ : ℝ)| * Real.log ((n + 3 : ℕ) : ℝ)) ^ j * 4 := by
              have hsm_nn : 0 ≤ smoothBornMass σ (xseq n) / H n := by
                refine div_nonneg ?_ hHn_pos.le
                rw [smoothBornMass_eq_two_add_integral_local hσ1 hx2]
                exact add_nonneg (by positivity)
                  (intervalIntegral.integral_nonneg hx2 fun u hu =>
                    div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _)
                      (Real.log_pos (by linarith only [hu.1])).le)
              exact mul_le_mul
                (pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hlg_mono (abs_nonneg _)) j)
                hratio_H hsm_nn
                (pow_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans hlg3_ge1)) j)
          _ = 4 * (|(k₀ : ℝ)| * Real.log ((n + 3 : ℕ) : ℝ)) ^ j := by ring
      have hpow_mono : (|(k₀ : ℝ)| * Real.log ((n + 3 : ℕ) : ℝ)) ^ j ≤
          (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j :=
        pow_le_pow_left₀
          (mul_nonneg (abs_nonneg _) (zero_le_one.trans hlg3_ge1))
          (mul_le_mul_of_nonneg_right (by dsimp only [K_freq]; linarith only)
            (zero_le_one.trans hlg3_ge1))
          j
      have htri := norm_sub_le
        (iteratedDeriv j (fun τ : ℝ => (phase τ (n + 3) : ℂ) ^ (-k₀)) t)
        (iteratedDeriv j (fun τ : ℝ => F_pure τ n) t)
      have hp_ph := (hph_iter_norm j t).trans hpow_mono
      dsimp only [A_D]
      linarith only [htri, hp_ph, hFp_it, hpow_mono]
    refine ⟨hD_smooth, fun t htU => ⟨hD_lo_U t htU, ?_⟩, hD_ub, fun j t htU => ?_⟩
    · have hne : D_pure t n ≠ 0 := fun h0' => by
        have hl := hD_lo_U t htU; rw [h0', norm_zero] at hl; linarith only [hδ_pos, hl]
      exact hD_smooth.contDiffAt.inv hne
    · exact norm_iteratedDeriv_inv_le_of_le hδ_pos hAD_pos hL_ge1
        hD_smooth.contDiffAt (hD_lo_U t htU) (fun i => hD_ub i t) j
  have hK_step_D_pos : 0 < K_step_D := by dsimp only [K_step_D]; positivity
  have hM_inv_r_pos : 0 < M_inv_r :=
    sum_pos (fun k _ => invDerivConst_pos hδ_pos hAD_pos k)
      (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨hD_smooth_and_bounds, fun n hn j hj t ht_mem => ?_⟩
  have htU : t ∈ U := hIcc_U ht_mem
  obtain ⟨hD0_sm, hD0_U, _, hg0_ub⟩ := hD_smooth_and_bounds n hn
  obtain ⟨hD1_sm, hD1_U, _, hg1_ub⟩ := hD_smooth_and_bounds (n + 1) (by omega)
  obtain ⟨hn16, hH_lo, hH0_hi⟩ := hM₁_b n hn
  set x0 : ℝ := xseq n
  have hx0_pos : 0 < x0 := by dsimp only [x0, xseq]; positivity
  set L3 : ℝ := Real.log ((n + 3 : ℕ) : ℝ)
  set L4 : ℝ := Real.log ((n + 4 : ℕ) : ℝ)
  have hL3_ge1 : 1 ≤ L3 := by
    have hexp_le : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      have h19 : (19 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 19 ≤ n + 3)
      linarith only [this, h19]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
  have hL4_le_2L3 : L4 ≤ 2 * L3 := by
    have hl := log_sub_log_le_div_local2 (v := ((n + 4 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((n + 3 : ℕ) : ℝ))
      (by exact_mod_cast (by omega : n + 3 ≤ n + 4))
    rw [show ((n + 4 : ℕ) : ℝ) - ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring] at hl
    have hinv : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 3)) (by positivity)
    dsimp only [L3, L4]; linarith only [hl, hinv, hL3_ge1]
  have hKL_ge1 : 1 ≤ K_freq * L3 := one_le_mul_of_one_le_of_one_le hK_freq_ge1 hL3_ge1
  have hKL_nn : 0 ≤ K_freq * L3 := zero_le_one.trans hKL_ge1
  have hH0_lo' : 1 / 2 ≤ H n * sc n := by linarith only [hH_lo, hδ_le_q]
  have hD_diff_ub : ∀ i : ℕ, i ≤ r →
      ‖iteratedDeriv i (fun τ : ℝ => D_pure τ (n + 1) - D_pure τ n) t‖ ≤
        (K_step_D / x0) * (K_freq * L3) ^ (r + 1) :=
    fun i hi =>
      norm_iteratedDeriv_Dpure_step_diff_le_local hσ0 hσ1 hk₀ hn16 hi htU.2.le hT_up_pos.le
        hH0_lo' hH0_hi
  have hg0_m : ∀ m ≤ r, ‖iteratedDeriv m (fun τ : ℝ => D_pure τ n)⁻¹ t‖ ≤
      M_inv_r * (K_freq * L3) ^ m := by
    intro m hm_le
    have hc : invDerivConst δ A_D m ≤ M_inv_r :=
      Finset.single_le_sum (f := invDerivConst δ A_D)
        (fun idx _ => (invDerivConst_pos hδ_pos hAD_pos idx).le)
        (Finset.mem_range.mpr (by omega : m < r + 1))
    exact (hg0_ub m t htU).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hKL_nn m))
  have hg1_m : ∀ m ≤ r, ‖iteratedDeriv m (fun τ : ℝ => D_pure τ (n + 1))⁻¹ t‖ ≤
      M_inv_r * ((2 : ℝ) ^ r * (K_freq * L3) ^ m) := by
    intro m hm_le
    have hc : invDerivConst δ A_D m ≤ M_inv_r :=
      Finset.single_le_sum (f := invDerivConst δ A_D)
        (fun idx _ => (invDerivConst_pos hδ_pos hAD_pos idx).le)
        (Finset.mem_range.mpr (by omega : m < r + 1))
    have hb1 := hg1_ub m t htU
    have hL4_nn : 0 ≤ L4 := le_trans (zero_le_one.trans hL3_ge1)
      (Real.log_le_log (by positivity : (0 : ℝ) < ((n + 3 : ℕ) : ℝ))
        (by exact_mod_cast (by omega : n + 3 ≤ n + 4)))
    have hL4_pow : (K_freq * L4) ^ m ≤ (2 : ℝ) ^ r * (K_freq * L3) ^ m := by
      calc (K_freq * L4) ^ m
          ≤ (K_freq * (2 * L3)) ^ m :=
            pow_le_pow_left₀ (mul_nonneg hK_freq_pos.le hL4_nn)
              (mul_le_mul_of_nonneg_left hL4_le_2L3 hK_freq_pos.le) m
        _ = (2 : ℝ) ^ m * (K_freq * L3) ^ m := by rw [show K_freq * (2 * L3) = 2 * (K_freq * L3) by ring, mul_pow]
        _ ≤ (2 : ℝ) ^ r * (K_freq * L3) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm_le) (pow_nonneg hKL_nn m)
    exact hb1.trans (mul_le_mul hc hL4_pow (pow_nonneg (mul_nonneg hK_freq_pos.le hL4_nn) m) hM_inv_r_pos.le)
  have hinv_diff := norm_iteratedDeriv_inv_sub_inv_le_local hU_open htU hD0_sm hD1_sm
    hδ_pos hM_inv_r_pos hKL_ge1
    (div_nonneg hK_step_D_pos.le hx0_pos.le)
    (fun τ hτU => (hD0_U τ hτU).1) (fun τ hτU => (hD1_U τ hτU).1)
    hg0_m hg1_m hD_diff_ub j hj
  refine hinv_diff.trans_eq ?_
  dsimp only [M_inv_r, K_step_D, K_freq, A_D, x0, xseq, L3]; rw [mul_pow]; ring

private theorem riccati_step_decoupled_eq_local
    {B₀ B₁ F₀ F₁ z₃ c₁_t : ℂ} {H₀ H₁ u_d χ_t : ℝ}
    (hH0 : (H₀ : ℂ) ≠ 0) (hH1 : (H₁ : ℂ) ≠ 0)
    (hD : z₃ - F₀ ≠ 0)
    (hB_step : B₁ - B₀ = (u_d : ℂ) * (z₃ - B₀)) :
    (χ_t : ℂ) * ((u_d : ℂ) - (F₁ - F₀) / (z₃ - F₀)) -
        ((u_d - (1 - H₀ / H₁) : ℝ) : ℂ) * ((χ_t : ℂ) * (c₁_t / (H₀ : ℂ)) * (z₃ - F₀)⁻¹) =
      ((χ_t : ℂ) * (z₃ - F₀)⁻¹) * (B₁ - (F₁ + c₁_t / (H₁ : ℂ))) -
        ((χ_t : ℂ) * (z₃ - F₀)⁻¹) * (B₀ - (F₀ + c₁_t / (H₀ : ℂ))) +
        (u_d : ℂ) * (((χ_t : ℂ) * (z₃ - F₀)⁻¹) * (B₀ - (F₀ + c₁_t / (H₀ : ℂ)))) := by
  rw [eq_add_of_sub_eq hB_step]
  push_cast
  field_simp [hH0, hH1, hD]
  ring

private theorem c1_weight_and_step_bounds_local
    {σ t₁ t₂ c₀ B δ B_g_diff : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (hB : 0 ≤ B) (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4)
    {U : Set ℝ} (hU_open : IsOpen U) (hIcc_U : Set.Icc t₁ t₂ ⊆ U)
    {k₀ : ℤ} {r M₁ M₂ : ℕ} (hM₁₂ : M₁ ≤ M₂)
    {c₁ : ℝ → ℂ} (hc₁B : ∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B)
    (hint_E : ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
      ∀ N : ℕ, IntervalIntegrable
        (fun t : ℝ => φ t * (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N))
        volume t₁ t₂)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : tsupport χ ⊆ Set.Ioo t₁ t₂)
    (hχ_nn : ∀ t : ℝ, 0 ≤ χ t) (hχ_int : ∫ t in t₁..t₂, χ t = 1)
    {g_pure : ℝ → ℕ → ℂ}
    (hg_U : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => g_pure τ n) t)
    (hg_0 : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ U, ‖g_pure t n‖ ≤ 1 / δ)
    (hg_diff_0 : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ Set.Icc t₁ t₂,
      ‖g_pure t (n + 1) - g_pure t n‖ ≤
        B_g_diff * (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) / ((n + 2 : ℕ) : ℝ))
    (hM₁_c1 : ∀ n : ℕ, M₁ ≤ n →
      16 ≤ n ∧
      1 - δ ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
        ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) ∧
      (B + 1) / δ *
        ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)) / (1 / 2) ≤ 1 / 2)
    (hsc_q_M₂ : ∀ n : ℕ, M₂ ≤ n →
      (1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ) ≤ 1 / 4)
    {ψ_g c1_integrand : ℕ → ℝ → ℂ} {w_seq : ℕ → ℝ}
    (hψ_def : ∀ n t, ψ_g n t = (χ t : ℂ) * g_pure t n)
    (hc1_def : ∀ n t, c1_integrand n t =
      (χ t : ℂ) * (c₁ t / ((smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀ : ℝ) : ℂ)) * g_pure t n)
    (hw_def : ∀ n, w_seq n = 1 - (∫ t in t₁..t₂, c1_integrand n t).re) :
    (∀ n : ℕ, M₂ ≤ n → ContDiff ℝ (⊤ : ℕ∞) (ψ_g n) ∧ tsupport (ψ_g n) ⊆ Set.Ioo t₁ t₂) ∧
    (∀ n : ℕ, M₂ ≤ n →
      IntervalIntegrable (c1_integrand n) volume t₁ t₂ ∧
      ‖∫ t in t₁..t₂, c1_integrand n t‖ ≤ 1 / 2) ∧
    (∀ n : ℕ, M₂ ≤ n → 1 / 2 ≤ w_seq n ∧ 0 < w_seq n ∧ |(w_seq n)⁻¹| ≤ 2) ∧
    (∀ n : ℕ, M₂ ≤ n →
      |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| ≤
        (4 * B * (2 * (1 - 2 * σ) / δ + B_g_diff) + 1) *
          (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) / ((n + 2 : ℕ) : ℝ)) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  let F_pure : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  let E_err : ℝ → ℕ → ℂ := fun t n =>
    bornCoefficient σ t k₀ n - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n
  have hψ_g_reg : ∀ n : ℕ, M₂ ≤ n →
      ContDiff ℝ (⊤ : ℕ∞) (ψ_g n) ∧ tsupport (ψ_g n) ⊆ Set.Ioo t₁ t₂ := by
    intro n hn
    rw [show ψ_g n = fun t : ℝ => (χ t : ℂ) * g_pure t n from funext (hψ_def n)]
    exact smooth_bump_cutoff_of_contDiffAt_on_open hU_open hIcc_U hχ_smooth hχ_supp
      fun t htU => hg_U n (le_trans hM₁₂ hn) t htU
  have hc1_int_and_bounds : ∀ n : ℕ, M₂ ≤ n →
      IntervalIntegrable (c1_integrand n) volume t₁ t₂ ∧
      ‖∫ t in t₁..t₂, c1_integrand n t‖ ≤ 1 / 2 := by
    intro n hn
    have hn_M1 : M₁ ≤ n := le_trans hM₁₂ hn
    obtain ⟨_, hH_lo, hB_sc⟩ := hM₁_c1 n hn_M1
    have hx2 : 2 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
    have hx_pos : 0 < xseq n := by linarith only [hx2]
    have hlogx_pos : 0 < Real.log (xseq n) := Real.log_pos (by linarith only [hx2])
    have hsc_pos : 0 < sc n := div_pos (mul_pos ha0 hlogx_pos) (Real.rpow_pos_of_pos hx_pos a)
    have hH_lo_half : 1 / 2 ≤ H n * sc n := by linarith only [hH_lo, hδ_le_q]
    have hHn_pos : 0 < H n :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo_half)
    obtain ⟨hψ_sm, hψ_sp⟩ := hψ_g_reg n hn
    have hid_c1 : ∀ t : ℝ, c1_integrand n t =
        ψ_g n t * (bornCoefficient σ t k₀ n - F_pure t n) - ψ_g n t * E_err t n := by
      intro t
      have hF_split : renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n =
          F_pure t n + c₁ t / (H n : ℂ) := by
        dsimp only [F_pure, renormSmoothBornCoefficient, H, xseq]
        rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_add, add_div]
      rw [hc1_def n t, hψ_def n t]
      dsimp only [E_err]
      rw [hF_split]
      dsimp only [H, xseq]
      ring
    have hbc_cont : Continuous (fun t : ℝ => bornCoefficient σ t k₀ n) := by
      have hf : (fun t : ℝ => bornCoefficient σ t k₀ n) =
          fun t : ℝ => (∑ p ∈ primes n, (bornWeight σ p : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
            (bornMass σ n : ℂ) := by
        ext t; rw [bornCoefficient_eq_sum]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hf]; exact (continuous_finsetSum _ fun p _ => by fun_prop).div_const _
    have hFp_cont : Continuous (fun t : ℝ => F_pure t n) := by
      have hf : (fun t : ℝ => F_pure t n) = fun t : ℝ => smoothPrimeSum (s_fn t) (xseq n) / (H n : ℂ) := by
        ext t; dsimp only [F_pure, renormSmoothBornCoefficient, H]
        rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_add]
      rw [hf]; exact (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx2).1.continuous.div_const _
    have hI1 : IntervalIntegrable (fun t : ℝ => ψ_g n t * (bornCoefficient σ t k₀ n - F_pure t n))
        volume t₁ t₂ :=
      (hψ_sm.continuous.mul (hbc_cont.sub hFp_cont)).intervalIntegrable t₁ t₂
    have hI2 : IntervalIntegrable (fun t : ℝ => ψ_g n t * E_err t n) volume t₁ t₂ :=
      hint_E (ψ_g n) hψ_sm hψ_sp n
    have hI_c1 : IntervalIntegrable (c1_integrand n) volume t₁ t₂ := by
      rw [show c1_integrand n = fun t => ψ_g n t * (bornCoefficient σ t k₀ n - F_pure t n) - ψ_g n t * E_err t n
        from funext hid_c1]
      exact hI1.sub hI2
    refine ⟨hI_c1, ?_⟩
    have hpt_c1 : ∀ t ∈ Set.Icc t₁ t₂, ‖c1_integrand n t‖ ≤ (B / (δ * H n)) * χ t := by
      intro t ht_mem
      rw [hc1_def n t]
      change ‖(χ t : ℂ) * (c₁ t / (H n : ℂ)) * g_pure t n‖ ≤ (B / (δ * H n)) * χ t
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn t),
        norm_div, Complex.norm_real, Real.norm_of_nonneg hHn_pos.le]
      have hg_le : ‖g_pure t n‖ ≤ 1 / δ := hg_0 n hn_M1 t (hIcc_U ht_mem)
      calc χ t * (‖c₁ t‖ / H n) * ‖g_pure t n‖
          ≤ χ t * (B / H n) * (1 / δ) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc₁B t ht_mem) hHn_pos.le) (hχ_nn t))
              hg_le (norm_nonneg _) (mul_nonneg (hχ_nn t) (div_nonneg hB hHn_pos.le))
        _ = (B / (δ * H n)) * χ t := by ring
    have hmaj_int : (∫ t in t₁..t₂, ‖c1_integrand n t‖) ≤ B / (δ * H n) := by
      have hm := intervalIntegral.integral_mono_on ht.le hI_c1.norm
        ((hχ_smooth.continuous.intervalIntegrable t₁ t₂).const_mul (B / (δ * H n))) hpt_c1
      rwa [intervalIntegral.integral_const_mul, hχ_int, mul_one] at hm
    have hB_div_le : B / (δ * H n) ≤ 1 / 2 := by
      have hH_ge : (1 / 2) / sc n ≤ H n := (div_le_iff₀ hsc_pos).mpr hH_lo_half
      calc B / (δ * H n)
          ≤ (B + 1) / (δ * ((1 / 2) / sc n)) :=
            (div_le_div_of_nonneg_right (by linarith only) (mul_pos hδ_pos hHn_pos).le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (mul_pos hδ_pos (div_pos (by norm_num) hsc_pos))
                (mul_le_mul_of_nonneg_left hH_ge hδ_pos.le))
        _ = (B + 1) / δ * sc n / (1 / 2) := by field_simp [hδ_pos.ne', hsc_pos.ne']
        _ ≤ 1 / 2 := hB_sc
    exact (intervalIntegral.norm_integral_le_integral_norm ht.le).trans (hmaj_int.trans hB_div_le)
  let γ_seq : ℕ → ℂ := fun n => ∫ t in t₁..t₂, c1_integrand n t
  have hw_eq : ∀ n, w_seq n = 1 - (γ_seq n).re := hw_def
  have hw_bounds : ∀ n : ℕ, M₂ ≤ n →
      1 / 2 ≤ w_seq n ∧ 0 < w_seq n ∧ |(w_seq n)⁻¹| ≤ 2 := by
    intro n hn
    have hγ_le : ‖γ_seq n‖ ≤ 1 / 2 := (hc1_int_and_bounds n hn).2
    have hre_le : |(γ_seq n).re| ≤ 1 / 2 := (Complex.abs_re_le_norm (γ_seq n)).trans hγ_le
    have hlo : 1 / 2 ≤ w_seq n := by
      rw [hw_eq n]; linarith only [(abs_le.mp hre_le).2]
    have hpos : 0 < w_seq n := lt_of_lt_of_le (by norm_num) hlo
    have hinv_le : |(w_seq n)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr hpos)]
      calc (w_seq n)⁻¹ = 1 / w_seq n := (one_div _).symm
        _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hlo
        _ = 2 := by norm_num
    exact ⟨hlo, hpos, hinv_le⟩
  refine ⟨hψ_g_reg, hc1_int_and_bounds, hw_bounds, fun n hn => ?_⟩
  have hn_M1 : M₁ ≤ n := le_trans hM₁₂ hn
  obtain ⟨hw0_lo, hw0_pos, _⟩ := hw_bounds n hn
  obtain ⟨hw1_lo, hw1_pos, _⟩ := hw_bounds (n + 1) (by omega)
  have hinv_sub : |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| ≤ 4 * ‖γ_seq (n + 1) - γ_seq n‖ := by
    have hid : (w_seq (n + 1))⁻¹ - (w_seq n)⁻¹ =
        ((γ_seq (n + 1) - γ_seq n).re) / (w_seq (n + 1) * w_seq n) := by
      have halg_w : ∀ x y : ℝ, 1 - x ≠ 0 → 1 - y ≠ 0 →
          (1 - x)⁻¹ - (1 - y)⁻¹ = (x - y) / ((1 - x) * (1 - y)) := by
        intro x y hx hy; field_simp [hx, hy]; ring
      have hx_ne : 1 - (γ_seq (n + 1)).re ≠ 0 := by rw [← hw_eq (n + 1)]; exact hw1_pos.ne'
      have hy_ne : 1 - (γ_seq n).re ≠ 0 := by rw [← hw_eq n]; exact hw0_pos.ne'
      rw [hw_eq (n + 1), hw_eq n, Complex.sub_re]
      exact halg_w (γ_seq (n + 1)).re (γ_seq n).re hx_ne hy_ne
    rw [hid, abs_div, abs_of_pos (mul_pos hw1_pos hw0_pos)]
    have hden_ge : 1 / 4 ≤ w_seq (n + 1) * w_seq n := by nlinarith only [hw0_lo, hw1_lo]
    calc |(γ_seq (n + 1) - γ_seq n).re| / (w_seq (n + 1) * w_seq n)
        ≤ ‖γ_seq (n + 1) - γ_seq n‖ / (1 / 4) :=
          (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (mul_pos hw1_pos hw0_pos).le).trans
            (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden_ge)
      _ = 4 * ‖γ_seq (n + 1) - γ_seq n‖ := by ring
  obtain ⟨hn16, hH0_lo, _⟩ := hM₁_c1 n hn_M1
  have hsc_q : sc n ≤ 1 / 4 := hsc_q_M₂ n hn
  set x0 : ℝ := xseq n
  have hx0_2 : 2 ≤ x0 := by dsimp only [x0, xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx0_pos : 0 < x0 := by linarith only [hx0_2]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  have hsc0_pos : 0 < sc n := div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
  have hH0_lo_half : 1 / 2 ≤ H n * sc n := by linarith only [hH0_lo, hδ_le_q]
  have hH0_ge1 : 1 ≤ H n := by
    have h1 : 2 ≤ 1 / sc n := by
      rw [le_one_div (by norm_num) hsc0_pos]; linarith only [hsc_q]
    have h2 : (1 / 2) * (1 / sc n) ≤ H n := by
      rw [mul_one_div]; exact (div_le_iff₀ hsc0_pos).mpr hH0_lo_half
    linarith only [h1, h2]
  obtain ⟨hH0_pos, hH1_pos, _, _, hΔH_nn, _, hus_le_step⟩ :=
    shiftedSmoothMass_step_bounds_local hσ0 hσ1 hH0_lo_half
  have hL3_ge1 : 1 ≤ Real.log ((n + 3 : ℕ) : ℝ) := by
    have hexp_le : Real.exp 1 ≤ ((n + 3 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      have h5 : (5 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ n + 3)
      linarith only [this, h5]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
  set L3 : ℝ := Real.log ((n + 3 : ℕ) : ℝ)
  have hI_sub : γ_seq (n + 1) - γ_seq n =
      ∫ t in t₁..t₂, (c1_integrand (n + 1) t - c1_integrand n t) :=
    (intervalIntegral.integral_sub
      (hc1_int_and_bounds (n + 1) (by omega)).1 (hc1_int_and_bounds n hn).1).symm
  have hpt_diff : ∀ t ∈ Set.Icc t₁ t₂,
      ‖c1_integrand (n + 1) t - c1_integrand n t‖ ≤
        (B * (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0) * χ t := by
    intro t ht_mem
    have hid_t : c1_integrand (n + 1) t - c1_integrand n t =
        (χ t : ℂ) * c₁ t *
          ((((-(H (n + 1) - H n)) / (H (n + 1) * H n) : ℝ) : ℂ) * g_pure t (n + 1) +
            (1 / (H n : ℂ)) * (g_pure t (n + 1) - g_pure t n)) := by
      have h0_ne : (H n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_pos.ne'
      have h1_ne : (H (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
      have halg_c : ∀ (χc c1_c g0 g1 : ℂ) (R0 R1 : ℝ),
          (R0 : ℂ) ≠ 0 → (R1 : ℂ) ≠ 0 →
          χc * (c1_c / (R1 : ℂ)) * g1 - χc * (c1_c / (R0 : ℂ)) * g0 =
            χc * c1_c * ((((-(R1 - R0)) / (R1 * R0) : ℝ) : ℂ) * g1 +
              (1 / (R0 : ℂ)) * (g1 - g0)) := by
        intro χc c1_c g0 g1 R0 R1 h0 h1
        push_cast; field_simp [h0, h1]; ring
      rw [hc1_def (n + 1) t, hc1_def n t]
      exact halg_c (χ t : ℂ) (c₁ t) (g_pure t n) (g_pure t (n + 1)) (H n) (H (n + 1)) h0_ne h1_ne
    rw [hid_t, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_nn t)]
    have hg1_le : ‖g_pure t (n + 1)‖ ≤ 1 / δ := hg_0 (n + 1) (by omega) t (hIcc_U ht_mem)
    have hg_d0 : ‖g_pure t (n + 1) - g_pure t n‖ ≤ B_g_diff * L3 ^ (2 * r + 1) / x0 :=
      hg_diff_0 n hn_M1 t ht_mem
    have hH_step_ub : (H (n + 1) - H n) / (H (n + 1) * H n) ≤ 2 * a / x0 := by
      calc (H (n + 1) - H n) / (H (n + 1) * H n)
          = ((H (n + 1) - H n) / H (n + 1)) / H n := div_mul_eq_div_div _ _ _
        _ ≤ ((H (n + 1) - H n) / H (n + 1)) / 1 :=
            div_le_div_of_nonneg_left (div_nonneg hΔH_nn hH1_pos.le) zero_lt_one hH0_ge1
        _ ≤ 2 * a / x0 := by rw [div_one]; exact hus_le_step
    have hbrack : ‖(((-(H (n + 1) - H n)) / (H (n + 1) * H n) : ℝ) : ℂ) * g_pure t (n + 1) +
        (1 / (H n : ℂ)) * (g_pure t (n + 1) - g_pure t n)‖ ≤
        (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0 := by
      have hp1 : ‖(((-(H (n + 1) - H n)) / (H (n + 1) * H n) : ℝ) : ℂ) * g_pure t (n + 1)‖ ≤
          (2 * a / δ) * L3 ^ (2 * r + 1) / x0 := by
        have h1L : 1 ≤ L3 ^ (2 * r + 1) := one_le_pow₀ hL3_ge1
        have hn1 : ‖(((-(H (n + 1) - H n)) / (H (n + 1) * H n) : ℝ) : ℂ)‖ =
            (H (n + 1) - H n) / (H (n + 1) * H n) := by
          rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
            abs_of_nonneg (div_nonneg hΔH_nn (mul_pos hH1_pos hH0_pos).le)]
        rw [norm_mul, hn1]
        calc ((H (n + 1) - H n) / (H (n + 1) * H n)) * ‖g_pure t (n + 1)‖
            ≤ (2 * a / x0) * (1 / δ) := mul_le_mul hH_step_ub hg1_le (norm_nonneg _) (by positivity)
          _ = (2 * a / δ) * 1 / x0 := by ring
          _ ≤ (2 * a / δ) * L3 ^ (2 * r + 1) / x0 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1L (by positivity)) hx0_pos.le
      have hp2 : ‖(1 / (H n : ℂ)) * (g_pure t (n + 1) - g_pure t n)‖ ≤
          B_g_diff * L3 ^ (2 * r + 1) / x0 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hH0_pos.le]
        have h1H : 1 / H n ≤ 1 := div_le_one_of_le₀ hH0_ge1 hH0_pos.le
        exact (mul_le_of_le_one_left (norm_nonneg _) h1H).trans hg_d0
      exact (norm_add_le _ _).trans (by
        linarith only [hp1, hp2,
          show (2 * a / δ) * L3 ^ (2 * r + 1) / x0 + B_g_diff * L3 ^ (2 * r + 1) / x0 =
            (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0 by ring])
    calc χ t * ‖c₁ t‖ * ‖_‖
        ≤ χ t * B * ((2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc₁B t ht_mem) (hχ_nn t)) hbrack
            (norm_nonneg _) (mul_nonneg (hχ_nn t) hB)
      _ = (B * (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0) * χ t := by ring
  have hmaj_diff : ‖γ_seq (n + 1) - γ_seq n‖ ≤
      B * (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0 := by
    rw [hI_sub]
    have hm := (intervalIntegral.norm_integral_le_integral_norm ht.le).trans
      (intervalIntegral.integral_mono_on ht.le
        ((hc1_int_and_bounds (n + 1) (by omega)).1.sub (hc1_int_and_bounds n hn).1).norm
        ((hχ_smooth.continuous.intervalIntegrable t₁ t₂).const_mul _) hpt_diff)
    rwa [intervalIntegral.integral_const_mul, hχ_int, mul_one] at hm
  have hextra_nn : 0 ≤ L3 ^ (2 * r + 1) / x0 :=
    div_nonneg (pow_nonneg (by linarith only [hL3_ge1]) _) hx0_pos.le
  linarith only [hinv_sub, hmaj_diff, hextra_nn,
    show 4 * (B * (2 * a / δ + B_g_diff) * L3 ^ (2 * r + 1) / x0) + L3 ^ (2 * r + 1) / x0 =
      (4 * B * (2 * a / δ + B_g_diff) + 1) * L3 ^ (2 * r + 1) / x0 by ring]

private theorem wavepacket_w_psi_Cr_bounds_local
    {t₁ t₂ δ K_freq C_w B_g_diff K_bump M_inv_r C_bdry_wave C_step_wave : ℝ} (ht : t₁ < t₂)
    (hδ_pos : 0 < δ) (hK_freq_ge1 : 1 ≤ K_freq) (hCw_pos : 0 < C_w) (hBg_diff_pos : 0 < B_g_diff)
    {U : Set ℝ} (hU_open : IsOpen U) (hIcc_U : Set.Icc t₁ t₂ ⊆ U)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : tsupport χ ⊆ Set.Ioo t₁ t₂)
    {r M₁ M₂ m : ℕ} (hM₁₂ : M₁ ≤ M₂) (hm : M₂ ≤ m) (hm16 : 16 ≤ m)
    (hKb : K_bump = ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * wavepacketCrNorm r t₁ t₂ (fun t : ℝ => (χ t : ℂ)))
    (hMi : M_inv_r = ∑ k ∈ Finset.range (r + 1), invDerivConst δ 5 k)
    (hCbdry : C_bdry_wave = 2 * K_bump * M_inv_r * (2 * K_freq) ^ r)
    (hCstep : C_step_wave = K_bump * (C_w * M_inv_r * (2 * K_freq) ^ r + 2 * B_g_diff) * (2 : ℝ) ^ (3 * r + 1))
    {g_pure : ℝ → ℕ → ℂ}
    (hg_U : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => g_pure τ n) t)
    (hg_iter : ∀ n : ℕ, M₁ ≤ n → ∀ (j : ℕ), ∀ t ∈ U,
      ‖iteratedDeriv j (fun τ : ℝ => g_pure τ n) t‖ ≤
        invDerivConst δ 5 j * (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j)
    (hg_diff_iter : ∀ n : ℕ, M₁ ≤ n → ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂,
      ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1) - g_pure τ n) t‖ ≤
        B_g_diff * (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) / ((n + 2 : ℕ) : ℝ))
    {w_seq : ℕ → ℝ}
    (hw_inv_le_all : ∀ n : ℕ, M₂ ≤ n → |(w_seq n)⁻¹| ≤ 2)
    (hw_inv_diff : ∀ n : ℕ, M₂ ≤ n →
      |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| ≤
        C_w * (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) / ((n + 2 : ℕ) : ℝ))
    {w_psi : ℕ → ℝ → ℂ}
    (hw_psi_def : ∀ n t, w_psi n t = ((w_seq n)⁻¹ : ℂ) * ((χ t : ℂ) * g_pure t n)) :
    (∀ n : ℕ, M₂ ≤ n → ContDiff ℝ (⊤ : ℕ∞) (w_psi n) ∧ tsupport (w_psi n) ⊆ Set.Ioo t₁ t₂) ∧
    (∀ n : ℕ, m ≤ n → n ≤ 2 * m + 2 →
      wavepacketCrNorm r t₁ t₂ (w_psi n) ≤
        C_bdry_wave * (Real.log ((m + 2 : ℕ) : ℝ)) ^ r) ∧
    (∀ n ∈ Finset.Ico m (2 * m + 2),
      wavepacketCrNorm r t₁ t₂ (fun t : ℝ => w_psi (n + 1) t - w_psi n t) ≤
        C_step_wave * (Real.log ((m + 2 : ℕ) : ℝ)) ^ (3 * r + 1) / ((m + 2 : ℕ) : ℝ)) := by
  have hm_M1 : M₁ ≤ m := le_trans hM₁₂ hm
  have hAD_pos : (0 : ℝ) < 5 := by norm_num
  have hM_inv_r_pos : 0 < M_inv_r := by
    rw [hMi]
    exact sum_pos (fun k _ => invDerivConst_pos hδ_pos hAD_pos k)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hK_freq_pos : 0 < K_freq := lt_of_lt_of_le zero_lt_one hK_freq_ge1
  have h2K_ge1 : 1 ≤ 2 * K_freq := by linarith only [hK_freq_ge1]
  set K : ℕ := 2 * m + 2
  set xm : ℝ := ((m + 2 : ℕ) : ℝ)
  have hxm_18 : (18 : ℝ) ≤ xm := by dsimp only [xm]; exact_mod_cast (by omega : 18 ≤ m + 2)
  have hxm_pos : 0 < xm := by linarith only [hxm_18]
  have hlog_xm_ge1 : 1 ≤ Real.log xm := by
    have hexp_le : Real.exp 1 ≤ xm := by have := Real.exp_one_lt_d9; linarith only [this, hxm_18]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
  have h2K_lg_ge1 : 1 ≤ 2 * K_freq * Real.log xm :=
    one_le_mul_of_one_le_of_one_le h2K_ge1 hlog_xm_ge1
  have hK_2lg_ge1 : 1 ≤ K_freq * (2 * Real.log xm) :=
    one_le_mul_of_one_le_of_one_le hK_freq_ge1 (by linarith only [hlog_xm_ge1])
  have hψ_g_reg : ∀ n : ℕ, M₂ ≤ n →
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (χ t : ℂ) * g_pure t n) ∧
        tsupport (fun t : ℝ => (χ t : ℂ) * g_pure t n) ⊆ Set.Ioo t₁ t₂ :=
    fun n hn => smooth_bump_cutoff_of_contDiffAt_on_open hU_open hIcc_U hχ_smooth hχ_supp
      fun t htU => hg_U n (le_trans hM₁₂ hn) t htU
  have hw_psi_reg : ∀ n : ℕ, M₂ ≤ n →
      ContDiff ℝ (⊤ : ℕ∞) (w_psi n) ∧ tsupport (w_psi n) ⊆ Set.Ioo t₁ t₂ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hψ_g_reg n hn
    rw [show w_psi n = fun t : ℝ => ((w_seq n)⁻¹ : ℂ) * ((χ t : ℂ) * g_pure t n)
      from funext (hw_psi_def n)]
    refine ⟨contDiff_const.mul h1, subset_trans (closure_mono ?_) h2⟩
    intro t ht_s; rw [Function.mem_support] at ht_s ⊢
    exact fun h0' => ht_s (by rw [h0', mul_zero])
  have hlog3_le_2xm : ∀ n : ℕ, n ≤ K → Real.log ((n + 3 : ℕ) : ℝ) ≤ 2 * Real.log xm := by
    intro n hn_le
    have hn3_le : ((n + 3 : ℕ) : ℝ) ≤ Real.exp 1 * xm := by
      have he_gt : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith only [this]
      have hn_lin : ((n + 3 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * xm := by
        dsimp only [K, xm] at hn_le ⊢
        have hnat : 2 * (n + 3) ≤ 5 * (m + 2) := by omega
        have hr : (2 : ℝ) * ((n + 3 : ℕ) : ℝ) ≤ 5 * ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hr]
      exact hn_lin.trans (mul_le_mul_of_nonneg_right he_gt hxm_pos.le)
    have h1 := Real.log_le_log (by positivity) hn3_le
    rw [Real.log_mul (Real.exp_pos 1).ne' hxm_pos.ne', Real.log_exp] at h1
    linarith only [h1, hlog_xm_ge1]
  have hw_psi_Cr : ∀ n : ℕ, m ≤ n → n ≤ K →
      wavepacketCrNorm r t₁ t₂ (w_psi n) ≤ C_bdry_wave * (Real.log xm) ^ r := by
    intro n hn_lo hn_hi
    have hn_M2 : M₂ ≤ n := le_trans hm hn_lo
    have hn_M1 : M₁ ≤ n := le_trans hm_M1 hn_lo
    have hw_inv_le := hw_inv_le_all n hn_M2
    have hh_U : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ => ((w_seq n)⁻¹ : ℂ) * g_pure τ n) t :=
      fun t htU => contDiffAt_const.mul (hg_U n hn_M1 t htU)
    have hfun_eq : w_psi n = fun t : ℝ => (χ t : ℂ) * (((w_seq n)⁻¹ : ℂ) * g_pure t n) := by
      ext t; rw [hw_psi_def n t]; ring
    rw [hfun_eq]
    have hub_h : ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂,
        ‖iteratedDeriv j (fun τ : ℝ => ((w_seq n)⁻¹ : ℂ) * g_pure τ n) t‖ ≤
          2 * M_inv_r * (2 * K_freq * Real.log xm) ^ r := by
      intro j hj t ht_mem
      rw [_root_.iteratedDeriv_const_mul_field, norm_mul, ← Complex.ofReal_inv,
        Complex.norm_real, Real.norm_eq_abs]
      have hg_j := hg_iter n hn_M1 j t (hIcc_U ht_mem)
      have hc_le : invDerivConst δ 5 j ≤ M_inv_r := by
        rw [hMi]
        exact Finset.single_le_sum (f := invDerivConst δ 5)
          (fun idx _ => (invDerivConst_pos hδ_pos hAD_pos idx).le)
          (Finset.mem_range.mpr (by omega))
      have hlg_le := hlog3_le_2xm n hn_hi
      have hln3_nn : 0 ≤ Real.log ((n + 3 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 3))
      have hpow_le : (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j ≤
          (2 * K_freq * Real.log xm) ^ r := by
        calc (K_freq * Real.log ((n + 3 : ℕ) : ℝ)) ^ j
            ≤ (K_freq * (2 * Real.log xm)) ^ j :=
              pow_le_pow_left₀ (mul_nonneg hK_freq_pos.le hln3_nn)
                (mul_le_mul_of_nonneg_left hlg_le hK_freq_pos.le) j
          _ = (2 * K_freq * Real.log xm) ^ j := by
              rw [show K_freq * (2 * Real.log xm) = 2 * K_freq * Real.log xm by ring]
          _ ≤ (2 * K_freq * Real.log xm) ^ r :=
              pow_le_pow_right₀ h2K_lg_ge1 hj
      calc |(w_seq n)⁻¹| * ‖iteratedDeriv j (fun τ : ℝ => g_pure τ n) t‖
          ≤ 2 * (M_inv_r * (2 * K_freq * Real.log xm) ^ r) :=
            mul_le_mul hw_inv_le
              (hg_j.trans (mul_le_mul hc_le hpow_le
                (pow_nonneg (mul_nonneg hK_freq_pos.le hln3_nn) j) hM_inv_r_pos.le))
              (norm_nonneg _) zero_le_two
        _ = 2 * M_inv_r * (2 * K_freq * Real.log xm) ^ r := by ring
    have hb := wavepacketCrNorm_bump_mul_le r ht.le hχ_smooth hχ_supp hU_open hIcc_U hh_U
      (mul_nonneg (mul_nonneg zero_le_two hM_inv_r_pos.le)
        (pow_nonneg (zero_le_one.trans h2K_lg_ge1) r)) hub_h
    refine hb.trans_eq ?_
    rw [hCbdry, hKb, mul_pow]; ring
  refine ⟨hw_psi_reg, hw_psi_Cr, fun n hn => ?_⟩
  obtain ⟨hn_lo, hn_lt⟩ := Finset.mem_Ico.mp hn
  have hn_M2 : M₂ ≤ n := le_trans hm hn_lo
  have hn_M1 : M₁ ≤ n := le_trans hm_M1 hn_lo
  let h_diff : ℝ → ℂ := fun τ =>
    ((w_seq (n + 1))⁻¹ : ℂ) * g_pure τ (n + 1) - ((w_seq n)⁻¹ : ℂ) * g_pure τ n
  have hfun_eq : (fun t : ℝ => w_psi (n + 1) t - w_psi n t) =
      fun t : ℝ => (χ t : ℂ) * h_diff t := by
    ext t; rw [hw_psi_def (n + 1) t, hw_psi_def n t]; dsimp only [h_diff]; ring
  rw [hfun_eq]
  have hh_U : ∀ t ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) h_diff t := fun t htU =>
    (contDiffAt_const.mul (hg_U (n + 1) (by omega) t htU)).sub
      (contDiffAt_const.mul (hg_U n hn_M1 t htU))
  have hub_diff : ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc t₁ t₂,
      ‖iteratedDeriv j h_diff t‖ ≤
        (C_w * M_inv_r * (2 * K_freq) ^ r + 2 * B_g_diff) *
          (2 * Real.log xm) ^ (3 * r + 1) / xm := by
    intro j hj t ht_mem
    have htU : t ∈ U := hIcc_U ht_mem
    have hsplit_h : h_diff = fun τ : ℝ =>
        (((w_seq (n + 1))⁻¹ - (w_seq n)⁻¹ : ℝ) : ℂ) * g_pure τ (n + 1) +
          ((w_seq n)⁻¹ : ℂ) * (g_pure τ (n + 1) - g_pure τ n) := by
      ext τ; dsimp only [h_diff]; push_cast; ring
    rw [hsplit_h]
    have h1_c : ContDiffAt ℝ (j : WithTop ℕ∞)
        (fun τ : ℝ => (((w_seq (n + 1))⁻¹ - (w_seq n)⁻¹ : ℝ) : ℂ) * g_pure τ (n + 1)) t :=
      (contDiffAt_const.mul (hg_U (n + 1) (by omega) t htU)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have h2_c : ContDiffAt ℝ (j : WithTop ℕ∞)
        (fun τ : ℝ => ((w_seq n)⁻¹ : ℂ) * (g_pure τ (n + 1) - g_pure τ n)) t :=
      (contDiffAt_const.mul
        ((hg_U (n + 1) (by omega) t htU).sub (hg_U n hn_M1 t htU))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [iteratedDeriv_fun_add h1_c h2_c,
      _root_.iteratedDeriv_const_mul_field, _root_.iteratedDeriv_const_mul_field]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    have hw_step := hw_inv_diff n hn_M2
    have hg1_j := hg_iter (n + 1) (by omega) j t htU
    have hg_sub_j := hg_diff_iter n hn_M1 j hj t ht_mem
    have hw0_inv := hw_inv_le_all n hn_M2
    have hL3_le : Real.log ((n + 3 : ℕ) : ℝ) ≤ 2 * Real.log xm := hlog3_le_2xm n hn_lt.le
    have hL4_le : Real.log ((n + 1 + 3 : ℕ) : ℝ) ≤ 2 * Real.log xm := hlog3_le_2xm (n + 1) hn_lt
    have hx_mono : xm ≤ ((n + 2 : ℕ) : ℝ) := by dsimp only [xm]; exact_mod_cast (by omega : m + 2 ≤ n + 2)
    have hc_le : invDerivConst δ 5 j ≤ M_inv_r := by
      rw [hMi]
      exact Finset.single_le_sum (f := invDerivConst δ 5)
        (fun idx _ => (invDerivConst_pos hδ_pos hAD_pos idx).le)
        (Finset.mem_range.mpr (by omega))
    have hln4_nn : 0 ≤ Real.log ((n + 1 + 3 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1 + 3))
    have hg1_ub_xm : ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1)) t‖ ≤
        M_inv_r * (2 * K_freq) ^ r * (2 * Real.log xm) ^ r := by
      have hp_le : (K_freq * Real.log ((n + 1 + 3 : ℕ) : ℝ)) ^ j ≤
          (K_freq * (2 * Real.log xm)) ^ r :=
        (pow_le_pow_left₀ (mul_nonneg hK_freq_pos.le hln4_nn)
          (mul_le_mul_of_nonneg_left hL4_le hK_freq_pos.le) j).trans
          (pow_le_pow_right₀ hK_2lg_ge1 hj)
      have h1 : (K_freq * (2 * Real.log xm)) ^ r ≤ (2 * K_freq) ^ r * (2 * Real.log xm) ^ r := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (zero_le_one.trans hK_2lg_ge1)
          (mul_le_mul_of_nonneg_right (by linarith only [hK_freq_ge1]) (by linarith only [hlog_xm_ge1])) r
      have hstep_mul : invDerivConst δ 5 j * (K_freq * Real.log ((n + 1 + 3 : ℕ) : ℝ)) ^ j ≤
          M_inv_r * (2 * K_freq) ^ r * (2 * Real.log xm) ^ r := by
        calc invDerivConst δ 5 j * (K_freq * Real.log ((n + 1 + 3 : ℕ) : ℝ)) ^ j
            ≤ M_inv_r * ((2 * K_freq) ^ r * (2 * Real.log xm) ^ r) :=
              mul_le_mul hc_le (hp_le.trans h1)
                (pow_nonneg (mul_nonneg hK_freq_pos.le hln4_nn) _) hM_inv_r_pos.le
          _ = M_inv_r * (2 * K_freq) ^ r * (2 * Real.log xm) ^ r := by ring
      exact hg1_j.trans hstep_mul
    have h1_le_2lg : 1 ≤ (2 * Real.log xm) ^ r :=
      one_le_pow₀ (by linarith only [hlog_xm_ge1])
    have hL3_pow_le : (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) ≤ (2 * Real.log xm) ^ (2 * r + 1) :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 3))) hL3_le (2 * r + 1)
    have h2lg_nn : 0 ≤ 2 * Real.log xm := by linarith only [hlog_xm_ge1]
    have hp_term1 : |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| *
        ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1)) t‖ ≤
        (C_w * M_inv_r * (2 * K_freq) ^ r) * (2 * Real.log xm) ^ (3 * r + 1) / xm := by
      have hw_xm : |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| ≤
          C_w * (2 * Real.log xm) ^ (2 * r + 1) / xm :=
        hw_step.trans
          ((div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL3_pow_le hCw_pos.le) (lt_of_lt_of_le hxm_pos hx_mono).le).trans
            (div_le_div_of_nonneg_left
              (mul_nonneg hCw_pos.le (pow_nonneg h2lg_nn _)) hxm_pos hx_mono))
      calc |(w_seq (n + 1))⁻¹ - (w_seq n)⁻¹| *
            ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1)) t‖
          ≤ (C_w * (2 * Real.log xm) ^ (2 * r + 1) / xm) *
              (M_inv_r * (2 * K_freq) ^ r * (2 * Real.log xm) ^ r) :=
            mul_le_mul hw_xm hg1_ub_xm (norm_nonneg _)
              (div_nonneg (mul_nonneg hCw_pos.le (pow_nonneg h2lg_nn _)) hxm_pos.le)
        _ = (C_w * M_inv_r * (2 * K_freq) ^ r) *
              ((2 * Real.log xm) ^ (2 * r + 1) * (2 * Real.log xm) ^ r) / xm := by ring
        _ = (C_w * M_inv_r * (2 * K_freq) ^ r) * (2 * Real.log xm) ^ (3 * r + 1) / xm := by
            rw [← pow_add, show 2 * r + 1 + r = 3 * r + 1 by omega]
    have hp_term2 : |(w_seq n)⁻¹| *
        ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1) - g_pure τ n) t‖ ≤
        (2 * B_g_diff) * (2 * Real.log xm) ^ (3 * r + 1) / xm := by
      have hg_xm : ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1) - g_pure τ n) t‖ ≤
          B_g_diff * (2 * Real.log xm) ^ (3 * r + 1) / xm := by
        have hpow_3r : (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1) ≤ (2 * Real.log xm) ^ (3 * r + 1) := by
          calc (Real.log ((n + 3 : ℕ) : ℝ)) ^ (2 * r + 1)
              ≤ (2 * Real.log xm) ^ (2 * r + 1) * 1 := by linarith only [hL3_pow_le]
            _ ≤ (2 * Real.log xm) ^ (2 * r + 1) * (2 * Real.log xm) ^ r :=
                mul_le_mul_of_nonneg_left h1_le_2lg (pow_nonneg h2lg_nn _)
            _ = (2 * Real.log xm) ^ (3 * r + 1) := by
                rw [← pow_add, show 2 * r + 1 + r = 3 * r + 1 by omega]
        exact hg_sub_j.trans
          ((div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_3r hBg_diff_pos.le)
            (lt_of_lt_of_le hxm_pos hx_mono).le).trans
            (div_le_div_of_nonneg_left
              (mul_nonneg hBg_diff_pos.le (pow_nonneg h2lg_nn _)) hxm_pos hx_mono))
      calc |(w_seq n)⁻¹| * ‖iteratedDeriv j (fun τ : ℝ => g_pure τ (n + 1) - g_pure τ n) t‖
          ≤ 2 * (B_g_diff * (2 * Real.log xm) ^ (3 * r + 1) / xm) :=
            mul_le_mul hw0_inv hg_xm (norm_nonneg _) zero_le_two
        _ = (2 * B_g_diff) * (2 * Real.log xm) ^ (3 * r + 1) / xm := by ring
    linarith only [hp_term1, hp_term2,
      show (C_w * M_inv_r * (2 * K_freq) ^ r) * (2 * Real.log xm) ^ (3 * r + 1) / xm +
          (2 * B_g_diff) * (2 * Real.log xm) ^ (3 * r + 1) / xm =
        (C_w * M_inv_r * (2 * K_freq) ^ r + 2 * B_g_diff) *
          (2 * Real.log xm) ^ (3 * r + 1) / xm by ring]
  have hb := wavepacketCrNorm_bump_mul_le r ht.le hχ_smooth hχ_supp hU_open hIcc_U hh_U
    (div_nonneg
      (mul_nonneg
        (add_nonneg
          (mul_nonneg (mul_nonneg hCw_pos.le hM_inv_r_pos.le)
            (pow_nonneg (zero_le_one.trans h2K_ge1) r))
          (mul_nonneg zero_le_two hBg_diff_pos.le))
        (pow_nonneg (by linarith only [hlog_xm_ge1]) _))
      hxm_pos.le) hub_diff
  refine hb.trans (le_of_eq ?_)
  rw [hCstep, hKb, mul_pow]; ring

private theorem exists_log_pow_and_sc_cutoff_local
    {σ α β' : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hβα : β' < α) (r : ℕ) :
    ∃ N_l2r : ℕ, ∀ m : ℕ, N_l2r ≤ m →
      (Real.log ((m + 2 : ℕ) : ℝ)) ^ (3 * r + 2) / ((m + 2 : ℕ) : ℝ) ^ (α - β') ≤ 1 ∧
      (1 - 2 * σ) * Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ) ≤ 1 / 4 := by
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have ha0 : 0 < 1 - 2 * σ := by linarith only [hσ1]
  have hlog_3r : Tendsto (fun n : ℕ => (Real.log (xseq n)) ^ (3 * r + 2) / (xseq n) ^ (α - β'))
      atTop (𝓝 0) := by
    set p_exp : ℝ := α - β'
    have hp_pos : 0 < p_exp := by linarith only [hβα]
    set η_p : ℝ := p_exp / ((3 * r + 2 + 1 : ℕ) : ℝ)
    have hη_pos : 0 < η_p := div_pos hp_pos (by positivity)
    have hgap_pos : 0 < p_exp - ((3 * r + 2 : ℕ) : ℝ) * η_p := by
      dsimp only [η_p]
      have hlt_d : ((3 * r + 2 : ℕ) : ℝ) / ((3 * r + 2 + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 3 * r + 2 < 3 * r + 2 + 1))
      nlinarith only [hp_pos, hlt_d,
        show ((3 * r + 2 : ℕ) : ℝ) * (p_exp / ((3 * r + 2 + 1 : ℕ) : ℝ)) =
          p_exp * (((3 * r + 2 : ℕ) : ℝ) / ((3 * r + 2 + 1 : ℕ) : ℝ)) by ring]
    have hmaj := ((tendsto_rpow_neg_atTop hgap_pos).comp hx_top).const_mul ((1 / η_p) ^ (3 * r + 2))
    rw [mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (pow_nonneg (Real.log_nonneg (by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ n + 2))) _)
        (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _)) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with n _
    have hx1 : 1 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 1 ≤ n + 2)
    have hx_pos : 0 < xseq n := lt_of_lt_of_le zero_lt_one hx1
    have hlg : Real.log (xseq n) ≤ (1 / η_p) * (xseq n) ^ η_p := by
      have hb := Real.log_le_rpow_div hx_pos.le hη_pos; linarith only [hb, one_div_mul_eq_div η_p ((xseq n) ^ η_p)]
    calc (Real.log (xseq n)) ^ (3 * r + 2) / (xseq n) ^ p_exp
        ≤ ((1 / η_p) * (xseq n) ^ η_p) ^ (3 * r + 2) / (xseq n) ^ p_exp :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hx1) hlg _)
            (Real.rpow_nonneg hx_pos.le _)
      _ = (1 / η_p) ^ (3 * r + 2) * ((xseq n) ^ (((3 * r + 2 : ℕ) : ℝ) * η_p) * (xseq n) ^ (-p_exp)) := by
          rw [mul_pow, ← Real.rpow_natCast ((xseq n) ^ η_p) (3 * r + 2), ← Real.rpow_mul hx_pos.le,
            mul_comm η_p ((3 * r + 2 : ℕ) : ℝ), div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]; ring
      _ = (1 / η_p) ^ (3 * r + 2) * (xseq n) ^ (-(p_exp - ((3 * r + 2 : ℕ) : ℝ) * η_p)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hsc_0 : Tendsto (fun n : ℕ => (1 - 2 * σ) * Real.log (xseq n) / (xseq n) ^ (1 - 2 * σ))
      atTop (𝓝 0) := by
    have hm := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top).const_mul (1 - 2 * σ)
    rw [mul_zero] at hm
    exact hm.congr fun n => by dsimp only [Function.comp_apply]; ring
  have hev := (hlog_3r.eventually (Iic_mem_nhds zero_lt_one)).and
    (hsc_0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  rwa [Filter.eventually_atTop] at hev

private theorem riccati_integrated_step_eq_local
    {σ t₁ t₂ c₀ δ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4)
    {k₀ : ℤ} {c₁ : ℝ → ℂ} {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_int : ∫ t in t₁..t₂, χ t = 1)
    (hint_E : ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
      ∀ N : ℕ, IntervalIntegrable
        (fun t : ℝ => φ t * (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N))
        volume t₁ t₂)
    {n : ℕ}
    (hH0_lo : 1 - δ ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hden_Icc : ∀ t ∈ Set.Icc t₁ t₂,
      δ ≤ ‖(phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n‖)
    {F_pure E_err : ℝ → ℕ → ℂ} {ψ_g c1_integrand w_psi : ℕ → ℝ → ℂ} {w_seq u_d u_s : ℕ → ℝ}
    (hFp_def : ∀ t m_idx, F_pure t m_idx = renormSmoothBornCoefficient 0 c₀ σ t k₀ m_idx)
    (hE_def : ∀ t m_idx, E_err t m_idx =
      bornCoefficient σ t k₀ m_idx - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ m_idx)
    (hψ_def : ∀ t, ψ_g n t =
      (χ t : ℂ) * ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n)⁻¹)
    (hc1_def : ∀ t, c1_integrand n t =
      (χ t : ℂ) * (c₁ t / ((smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀ : ℝ) : ℂ)) *
        ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient 0 c₀ σ t k₀ n)⁻¹)
    (hw_def : w_seq n = 1 - (∫ t in t₁..t₂, c1_integrand n t).re)
    (hw_psi_def : ∀ t, w_psi n t = ((w_seq n)⁻¹ : ℂ) * ψ_g n t)
    (hud_def : u_d n = 1 - bornMass σ n / bornMass σ (n + 1))
    (hus_def : u_s n = 1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
      (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀))
    (hseq_cont : ContinuousOn (fun t : ℝ => seqStepExtraction t k₀ (F_pure t) n) (Set.Icc t₁ t₂))
    (hψ_reg : ContDiff ℝ (⊤ : ℕ∞) (ψ_g n) ∧ tsupport (ψ_g n) ⊆ Set.Ioo t₁ t₂)
    (hI_c1_n : IntervalIntegrable (c1_integrand n) volume t₁ t₂)
    (hw_pos : 0 < w_seq n) :
    u_d n - u_s n =
      ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
        (∫ t in t₁..t₂, w_psi n t * E_err t n) +
        (u_d n : ℂ) * (∫ t in t₁..t₂, w_psi n t * E_err t n)).re +
      (w_seq n)⁻¹ * ∫ t in t₁..t₂,
        χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
  have ha0 : 0 < 1 - 2 * σ := by linarith only [hσ1]
  let H : ℕ → ℝ := fun b => smoothBornMass σ ((b + 2 : ℕ) : ℝ) + c₀
  set x0 : ℝ := ((n + 2 : ℕ) : ℝ)
  set x1 : ℝ := ((n + 1 + 2 : ℕ) : ℝ)
  have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx0_pos : 0 < x0 := by linarith only [hx0_2]
  have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
  have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  have hsc0_pos : 0 < (1 - 2 * σ) * Real.log x0 / x0 ^ (1 - 2 * σ) :=
    div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos _)
  have hH0_lo_half : 1 / 2 ≤ H n * ((1 - 2 * σ) * Real.log x0 / x0 ^ (1 - 2 * σ)) := by
    linarith only [hH0_lo, hδ_le_q]
  have hH0_pos : 0 < H n :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc0_pos)
      ((div_le_iff₀ hsc0_pos).mpr hH0_lo_half)
  have hΔH_nn : 0 ≤ H (n + 1) - H n := by
    dsimp only [H]
    rw [add_sub_add_right_eq_sub, smoothBornMass_sub_eq_integral_local hσ1 hx0_2 hx01]
    exact intervalIntegral.integral_nonneg hx01 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
        (Real.log_pos (by linarith only [hx0_2, hu.1])).le
  have hH1_pos : 0 < H (n + 1) := by linarith only [hH0_pos, hΔH_nn]
  have hpt_riccati : ∀ t ∈ Set.uIcc t₁ t₂,
      (χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n) -
        ((u_d n - u_s n : ℝ) : ℂ) * c1_integrand n t =
      ψ_g n t * E_err t (n + 1) - ψ_g n t * E_err t n +
        (u_d n : ℂ) * (ψ_g n t * E_err t n) := by
    intro t ht_u
    rw [Set.uIcc_of_le ht.le] at ht_u
    have hden_lo : δ ≤ ‖(phase t (n + 3) : ℂ) ^ (-k₀) - F_pure t n‖ := by
      rw [hFp_def t n]; exact hden_Icc t ht_u
    have hden_ne : (phase t (n + 3) : ℂ) ^ (-k₀) - F_pure t n ≠ 0 := fun h0' => by
      rw [h0', norm_zero] at hden_lo; linarith only [hδ_pos, hden_lo]
    have h0_ne : (H n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_pos.ne'
    have h1_ne : (H (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
    have hB_step := bornCoefficient_step_linear_eq_local σ t k₀ n
    rw [← hud_def] at hB_step
    have hF0_eq : renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n =
        F_pure t n + c₁ t / (H n : ℂ) := by
      rw [hFp_def t n]
      dsimp only [renormSmoothBornCoefficient, H]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx0_2).1, ← Complex.ofReal_add, add_div]
    have hF1_eq : renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ (n + 1) =
        F_pure t (n + 1) + c₁ t / (H (n + 1) : ℂ) := by
      rw [hFp_def t (n + 1)]
      dsimp only [renormSmoothBornCoefficient, H]
      rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 (hx0_2.trans hx01)).1, ← Complex.ofReal_add, add_div]
    dsimp only [seqStepExtraction]
    rw [hus_def, hc1_def t, hψ_def t, hE_def t (n + 1), hE_def t n, ← hFp_def t n, hF0_eq, hF1_eq]
    exact riccati_step_decoupled_eq_local h0_ne h1_ne hden_ne hB_step
  obtain ⟨hψ_sm, hψ_sp⟩ := hψ_reg
  have hI_E1 : IntervalIntegrable (fun t : ℝ => ψ_g n t * E_err t (n + 1)) volume t₁ t₂ :=
    (hint_E (ψ_g n) hψ_sm hψ_sp (n + 1)).congr fun t _ => by rw [← hE_def t (n + 1)]
  have hI_E0 : IntervalIntegrable (fun t : ℝ => ψ_g n t * E_err t n) volume t₁ t₂ :=
    (hint_E (ψ_g n) hψ_sm hψ_sp n).congr fun t _ => by rw [← hE_def t n]
  have hI_lhs1 : IntervalIntegrable
      (fun t : ℝ => (χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)) volume t₁ t₂ :=
    ((Complex.continuous_ofReal.comp hχ_smooth.continuous).continuousOn.mul
      (continuousOn_const.sub hseq_cont)).intervalIntegrable_of_Icc ht.le
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt_riccati
  rw [intervalIntegral.integral_sub hI_lhs1 (hI_c1_n.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hI_E1.sub hI_E0) (hI_E0.const_mul _),
    intervalIntegral.integral_sub hI_E1 hI_E0,
    intervalIntegral.integral_const_mul] at hint_eq
  have hlhs1_re : (∫ t in t₁..t₂,
      (χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re =
      (u_d n - u_s n) -
        ∫ t in t₁..t₂, χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
    have hI_re_sub : IntervalIntegrable
        (fun t : ℝ => χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)) volume t₁ t₂ :=
      (hχ_smooth.continuous.continuousOn.mul
        ((Complex.continuous_re.comp_continuousOn hseq_cont).sub continuousOn_const)).intervalIntegrable_of_Icc ht.le
    have hre_comm : (∫ t in t₁..t₂,
        (χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re =
        ∫ t in t₁..t₂, ((χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hI_lhs1).symm
    rw [hre_comm]
    have hpt_re : ∀ t : ℝ,
        ((χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re =
          (u_d n - u_s n) * χ t - χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
      intro t
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        zero_mul, sub_zero]
      ring
    rw [show (fun t : ℝ => ((χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re) =
        fun t : ℝ => (u_d n - u_s n) * χ t - χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)
        from funext hpt_re,
      intervalIntegral.integral_sub
        ((hχ_smooth.continuous.intervalIntegrable t₁ t₂).const_mul _) hI_re_sub,
      intervalIntegral.integral_const_mul, hχ_int, mul_one]
  have hre_eq : (∫ t in t₁..t₂,
      (χ t : ℂ) * ((u_d n : ℂ) - seqStepExtraction t k₀ (F_pure t) n)).re -
      (((u_d n - u_s n : ℝ) : ℂ) * (∫ t in t₁..t₂, c1_integrand n t)).re =
      ((∫ t in t₁..t₂, ψ_g n t * E_err t (n + 1)) -
        (∫ t in t₁..t₂, ψ_g n t * E_err t n) +
        (u_d n : ℂ) * ∫ t in t₁..t₂, ψ_g n t * E_err t n).re := by
    simpa only [Complex.sub_re] using congrArg Complex.re hint_eq
  rw [hlhs1_re, Complex.re_ofReal_mul] at hre_eq
  have hw_comb : (u_d n - u_s n) - (u_d n - u_s n) * (∫ t in t₁..t₂, c1_integrand n t).re =
      w_seq n * (u_d n - u_s n) := by rw [hw_def]; ring
  have hw_int : ∀ m_idx : ℕ,
      (∫ t in t₁..t₂, w_psi n t * E_err t m_idx) =
        ((w_seq n)⁻¹ : ℂ) * ∫ t in t₁..t₂, ψ_g n t * E_err t m_idx := by
    intro m_idx
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (μ := volume) fun t _ => by rw [hw_psi_def t]; ring
  rw [hw_int (n + 1), hw_int n]
  set IE1 : ℂ := ∫ t in t₁..t₂, ψ_g n t * E_err t (n + 1)
  set IE0 : ℂ := ∫ t in t₁..t₂, ψ_g n t * E_err t n
  have hrhs_re : (((w_seq n)⁻¹ : ℂ) * IE1 - ((w_seq n)⁻¹ : ℂ) * IE0 +
      (u_d n : ℂ) * (((w_seq n)⁻¹ : ℂ) * IE0)).re =
      (w_seq n)⁻¹ * (IE1 - IE0 + (u_d n : ℂ) * IE0).re := by
    have h1 : ((w_seq n)⁻¹ : ℂ) * IE1 - ((w_seq n)⁻¹ : ℂ) * IE0 +
        (u_d n : ℂ) * (((w_seq n)⁻¹ : ℂ) * IE0) =
        ((w_seq n)⁻¹ : ℂ) * (IE1 - IE0 + (u_d n : ℂ) * IE0) := by
      ring
    rw [h1, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hrhs_re]
  have hmul_w : w_seq n * (u_d n - u_s n) =
      (IE1 - IE0 + (u_d n : ℂ) * IE0).re +
        ∫ t in t₁..t₂, χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
    linarith only [hre_eq, hw_comb]
  have hdiv_w := congrArg (fun z : ℝ => (w_seq n)⁻¹ * z) hmul_w
  rw [inv_mul_cancel_left₀ hw_pos.ne', mul_add] at hdiv_w
  exact hdiv_w

/-- **Inverse zero-abscissa theorem from finite-order smooth-wavepacket decay on fixed
`[t₁, t₂] ⊂ ℝ \ {0}`:**
if `SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ β` holds (`0 < σ < 1 / 2`, `t₁ < t₂`,
`0 ∉ [t₁, t₂]`, `k₀ ≠ 0`, `0 ≤ β < 1 / 2`), then `_root_.RHTower.zeroReSup ≤ 1 / 2 + β`. -/
theorem zeroReSup_le_one_sub_of_smoothWavepacket
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {β : ℝ} (_hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hsw : SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ β) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
  by_contra h_gt
  replace h_gt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp h_gt
  have hsup_le1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
  set α : ℝ := ((1 / 2 - β) + (1 - _root_.RHTower.zeroReSup)) / 2 with hα_def
  have hα0 : 0 < α := by linarith only [hα_def, hβ_half, hsup_le1]
  have hα_lt : α < 1 / 2 - β := by linarith only [hα_def, h_gt]
  set β' : ℝ := (α + (1 - _root_.RHTower.zeroReSup)) / 2 with hβ'_def
  have hβ'0 : 0 < β' := by linarith only [hβ'_def, hα0, hsup_le1]
  have hβα : β' < α := by linarith only [hβ'_def, hα_def, h_gt]
  have hβ'_half : β' < 1 / 2 := by linarith only [hβα, hα_lt, _hβ0]
  have h1β'_lt_sup : 1 - β' < _root_.RHTower.zeroReSup := by linarith only [hβ'_def, hα_def, h_gt]
  obtain ⟨c₁, c₀, B, C, r, hB, hC, hc₁B, hint_E, hbnd_E⟩ := hsw α hα0 hα_lt
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_nn, hχ_int⟩ := exists_unit_integral_smooth_bump ht
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  let F_pure : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient 0 c₀ σ t k₀ n
  let D_pure : ℝ → ℕ → ℂ := fun t n => (phase t (n + 3) : ℂ) ^ (-k₀) - F_pure t n
  let g_pure : ℝ → ℕ → ℂ := fun t n => (D_pure t n)⁻¹
  let E_err : ℝ → ℕ → ℂ := fun t n =>
    bornCoefficient σ t k₀ n - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n
  let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
  let u_s : ℕ → ℝ := fun n => 1 - H n / H (n + 1)
  obtain ⟨t_half, T_up, δ, M₁, _ht_half_pos, hT_up_pos, hIcc_U, hδ_pos, hδ_le_q, hM₁, hF_pure_le⟩ :=
    exists_pureSmoothModel_contraction_local (c₀ := c₀) (α := α) (β' := β') (B := B)
      hσ0 hσ1 ht h0 hk₀ hβα hβ'_half r
  let U : Set ℝ := {t : ℝ | t_half < |t| ∧ |t| < T_up}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  set ω_max : ℝ := |(k₀ : ℝ)| * T_up
  have hω_max_pos : 0 < ω_max := mul_pos hk0_pos hT_up_pos
  set K_freq : ℝ := |(k₀ : ℝ)| + 1
  have hK_freq_ge1 : 1 ≤ K_freq := by dsimp only [K_freq]; linarith only [hk0_pos]
  set A_D : ℝ := 5
  have hAD_pos : 0 < A_D := by dsimp only [A_D]; norm_num
  set M_inv_r : ℝ := ∑ k ∈ Finset.range (r + 1), invDerivConst δ A_D k
  have hM_inv_r_pos : 0 < M_inv_r :=
    sum_pos (fun k _ => invDerivConst_pos hδ_pos hAD_pos k)
      (Finset.nonempty_range_iff.mpr (by omega))
  set K_step_D : ℝ := (r + 1 : ℝ) * (2 : ℝ) ^ (r + 1) + T_up + 12 * a + 1
  have hK_step_D_pos : 0 < K_step_D := by dsimp only [K_step_D]; positivity
  set B_g_diff : ℝ := (2 : ℝ) ^ (3 * r) * K_step_D * M_inv_r ^ 2 * K_freq ^ (2 * r + 1)
  have hBg_diff_pos : 0 < B_g_diff := by dsimp only [B_g_diff]; positivity
  obtain ⟨hD_smooth_and_bounds, hg_diff_iter⟩ :=
    purePhaseInv_jet_and_step_bounds_local (c₀ := c₀) hσ0 hσ1 hT_up_pos hIcc_U hδ_pos hδ_le_q hk₀ r M₁
      (fun n hn => ⟨(hM₁ n hn).1, (hM₁ n hn).2.1.1, (hM₁ n hn).2.2.1⟩) hF_pure_le
  obtain ⟨N_l2r, hN_l2r⟩ := exists_log_pow_and_sc_cutoff_local hσ0 hσ1 hβα r
  set M₂ : ℕ := max M₁ N_l2r
  have hM₁₂ : M₁ ≤ M₂ := le_max_left M₁ N_l2r
  let ψ_g : ℕ → ℝ → ℂ := fun n t => (χ t : ℂ) * g_pure t n
  let c1_integrand : ℕ → ℝ → ℂ := fun n t => (χ t : ℂ) * (c₁ t / (H n : ℂ)) * g_pure t n
  let γ_seq : ℕ → ℂ := fun n => ∫ t in t₁..t₂, c1_integrand n t
  let w_seq : ℕ → ℝ := fun n => 1 - (γ_seq n).re
  set C_w : ℝ := 4 * B * (2 * a / δ + B_g_diff) + 1
  have hCw_pos : 0 < C_w := by dsimp only [C_w]; positivity
  obtain ⟨hψ_g_reg, hc1_int_and_bounds, hw_bounds, hw_inv_diff⟩ :=
    c1_weight_and_step_bounds_local (B_g_diff := B_g_diff) (r := r)
      (ψ_g := ψ_g) (c1_integrand := c1_integrand) (w_seq := w_seq)
      hσ0 hσ1 ht hB hδ_pos hδ_le_q hU_open hIcc_U hM₁₂ hc₁B hint_E
      hχ_smooth hχ_supp hχ_nn hχ_int
      (g_pure := g_pure)
      (fun n hn t htU => ((hD_smooth_and_bounds n hn).2.1 t htU).2)
      (fun n hn t htU => by
        have hg0 := (hD_smooth_and_bounds n hn).2.2.2 0 t htU
        simpa only [invDerivConst, iteratedDeriv_zero, pow_zero, mul_one] using hg0)
      (fun n hn t ht_mem => by
        simpa only [iteratedDeriv_zero] using hg_diff_iter n hn 0 (Nat.zero_le r) t ht_mem)
      (fun n hn => ⟨(hM₁ n hn).1, (hM₁ n hn).2.1.1, (hM₁ n hn).2.2.2.2.2.2.2⟩)
      (fun n hn => (hN_l2r n (le_trans (le_max_right M₁ N_l2r) hn)).2)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  have hseq_cont_all : ∀ n : ℕ, M₁ ≤ n →
      ContinuousOn (fun t : ℝ => seqStepExtraction t k₀ (F_pure t) n) (Set.Icc t₁ t₂) := by
    intro n hn_M1
    have hx0_2 : 2 ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
    have hx1_2 : 2 ≤ xseq (n + 1) := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ n + 1 + 2)
    have hFp0_c : Continuous (fun t : ℝ => F_pure t n) := by
      have hf : (fun t : ℝ => F_pure t n) = fun t : ℝ => smoothPrimeSum (s_fn t) (xseq n) / (H n : ℂ) := by
        ext t; dsimp only [F_pure, renormSmoothBornCoefficient, H]
        rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx0_2).1, ← Complex.ofReal_add]
      rw [hf]; exact (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx0_2).1.continuous.div_const _
    have hFp1_c : Continuous (fun t : ℝ => F_pure t (n + 1)) := by
      have hf : (fun t : ℝ => F_pure t (n + 1)) = fun t : ℝ => smoothPrimeSum (s_fn t) (xseq (n + 1)) / (H (n + 1) : ℂ) := by
        ext t; dsimp only [F_pure, renormSmoothBornCoefficient, H]
        rw [add_zero, ← (ofReal_smoothBornMass_eq_local hσ1 hx1_2).1, ← Complex.ofReal_add]
      rw [hf]; exact (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx1_2).1.continuous.div_const _
    exact (hFp1_c.sub hFp0_c).continuousOn.div
      (hD_smooth_and_bounds n hn_M1).1.continuous.continuousOn
      fun t ht_m h0' => by
        have hl : δ ≤ ‖(phase t (n + 3) : ℂ) ^ (-k₀) - F_pure t n‖ :=
          ((hD_smooth_and_bounds n hn_M1).2.1 t (hIcc_U ht_m)).1
        rw [h0', norm_zero] at hl; linarith only [hδ_pos, hl]
  -- Rotation remainder `|(seqStepExtraction t k₀ (F_pure t) n).re - u_s n| ≤ C_rot / (xseq n)^2`.
  set C_rot : ℝ := 2 * a * ω_max / δ + 1
  have hC_rot_pos : 0 < C_rot := by dsimp only [C_rot]; positivity
  have hFp_rot : ∀ n : ℕ, M₂ ≤ n → ∀ t ∈ Set.Icc t₁ t₂,
      |(seqStepExtraction t k₀ (F_pure t) n).re - u_s n| ≤ C_rot / (xseq n) ^ 2 := by
    intro n hn t ht_mem
    have hn_M1 : M₁ ≤ n := le_trans hM₁₂ hn
    have hH0_lo_half : 1 / 2 ≤ H n * sc n := by
      have hH0_lo := (hM₁ n hn_M1).2.1.1; linarith only [hH0_lo, hδ_le_q]
    have hω_le : |(k₀ : ℝ) * t| ≤ ω_max := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hIcc_U ht_mem).2.le (abs_nonneg _)
    exact seqStepExtraction_pure_sub_step_le_local hσ0 hσ1 hδ_pos hω_max_pos k₀ hω_le hH0_lo_half
      ((hD_smooth_and_bounds n hn_M1).2.1 t (hIcc_U ht_mem)).1
  -- Octave bound across `m ≥ M₂` via one-shot scalar division by `w_seq n` and summation by parts.
  set N_χ : ℝ := wavepacketCrNorm r t₁ t₂ (fun t : ℝ => (χ t : ℂ))
  have hN_χ_nn : 0 ≤ N_χ :=
    (wavepacketCrNorm_properties r ht.le (Complex.ofRealCLM.contDiff.comp hχ_smooth)).1
  set K_bump : ℝ := ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * N_χ
  have hK_bump_nn : 0 ≤ K_bump := by dsimp only [K_bump]; positivity
  set C_bdry_wave : ℝ := 2 * K_bump * M_inv_r * (2 * K_freq) ^ r
  have hC_bdry_nn : 0 ≤ C_bdry_wave := by dsimp only [C_bdry_wave]; positivity
  set C_step_wave : ℝ := K_bump * (C_w * M_inv_r * (2 * K_freq) ^ r + 2 * B_g_diff) * (2 : ℝ) ^ (3 * r + 1)
  have hC_step_nn : 0 ≤ C_step_wave := by dsimp only [C_step_wave]; positivity
  set C_ud_wave : ℝ := 8 * a * K_bump * M_inv_r * (2 * K_freq) ^ r
  have hC_ud_nn : 0 ≤ C_ud_wave := by dsimp only [C_ud_wave]; positivity
  set C_oct : ℝ := 32 * a ^ 2 + 2 * C_rot + C * (2 * C_bdry_wave + C_step_wave + C_ud_wave) + 1
  have hC_oct_pos : 0 < C_oct := by
    dsimp only [C_oct]; positivity
  have hoct_all : ∀ m : ℕ, M₂ ≤ m →
      |Real.log (bornMass σ (2 * m + 2) / H (2 * m + 2)) -
          Real.log (bornMass σ m / H m)| ≤ C_oct * (xseq m) ^ (-β') := by
    intro m hm
    have hm_M1 : M₁ ≤ m := le_trans hM₁₂ hm
    have hm_Nl : N_l2r ≤ m := le_trans (le_max_right M₁ N_l2r) hm
    obtain ⟨hm16, _, _, _, _, hlog2_xm, _, _⟩ := hM₁ m hm_M1
    obtain ⟨hlog2r_xm, _⟩ := hN_l2r m hm_Nl
    set K : ℕ := 2 * m + 2
    have hmK : m ≤ K := by omega
    set xm : ℝ := xseq m
    have hxm_18 : (18 : ℝ) ≤ xm := by dsimp only [xm, xseq]; exact_mod_cast (by omega : 18 ≤ m + 2)
    have hxm_pos : 0 < xm := by linarith only [hxm_18]
    have hlog_xm_ge1 : 1 ≤ Real.log xm := by
      have hexp_le : Real.exp 1 ≤ xm := by have := Real.exp_one_lt_d9; linarith only [this, hxm_18]
      have h := Real.log_le_log (Real.exp_pos 1) hexp_le; rwa [Real.log_exp] at h
    have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
      rw [Nat.card_Ico]; dsimp only [K, xm, xseq]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
    obtain ⟨hud_xm, hus_xm, hr'_quad⟩ := dyadic_octave_log_ratio_quad_bound_local hσ0 hσ1 hβ'0 hβ'_half c₀
      (by omega : 4 ≤ m)
      (fun b hb => by have h := (hM₁ b (le_trans hm_M1 hb)).2.1.1; linarith only [h, hδ_le_q])
      (fun b hb => (hM₁ b (le_trans hm_M1 hb)).2.2.2.1)
      (fun b hb => (hM₁ b (le_trans hm_M1 hb)).2.2.2.2.1)
      hlog2_xm
    let w_psi : ℕ → ℝ → ℂ := fun n t => ((w_seq n)⁻¹ : ℂ) * ψ_g n t
    obtain ⟨hw_psi_reg, hw_psi_Cr, hw_psi_diff_Cr⟩ :=
      wavepacket_w_psi_Cr_bounds_local
        (K_bump := K_bump) (M_inv_r := M_inv_r) (C_bdry_wave := C_bdry_wave) (C_step_wave := C_step_wave)
        (w_seq := w_seq) (w_psi := w_psi)
        ht hδ_pos hK_freq_ge1 hCw_pos hBg_diff_pos hU_open hIcc_U hχ_smooth hχ_supp
        hM₁₂ hm hm16 rfl rfl rfl rfl
        (g_pure := g_pure)
        (fun n hn t htU => ((hD_smooth_and_bounds n hn).2.1 t htU).2)
        (fun n hn j t htU => (hD_smooth_and_bounds n hn).2.2.2 j t htU)
        hg_diff_iter
        (fun n hn => (hw_bounds n hn).2.2)
        hw_inv_diff
        (fun _ _ => rfl)
    have hstep_int_eq : ∀ n ∈ Finset.Ico m K,
        u_d n - u_s n =
          ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
            (∫ t in t₁..t₂, w_psi n t * E_err t n) +
            u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n)).re +
          (w_seq n)⁻¹ * ∫ t in t₁..t₂,
            χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
      intro n hn
      have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_M2 : M₂ ≤ n := le_trans hm hn_m
      have hn_M1 : M₁ ≤ n := le_trans hm_M1 hn_m
      exact riccati_integrated_step_eq_local
        (F_pure := F_pure) (E_err := E_err) (ψ_g := ψ_g) (c1_integrand := c1_integrand)
        (w_psi := w_psi) (w_seq := w_seq) (u_d := u_d) (u_s := u_s)
        hσ0 hσ1 ht hδ_pos hδ_le_q hχ_smooth hχ_int hint_E
        (hM₁ n hn_M1).2.1.1
        (fun t ht_m => ((hD_smooth_and_bounds n hn_M1).2.1 t (hIcc_U ht_m)).1)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rfl (fun _ => rfl) rfl rfl
        (hseq_cont_all n hn_M1) (hψ_g_reg n hn_M2) (hc1_int_and_bounds n hn_M2).1
        (hw_bounds n hn_M2).2.1
    have hsum_oct : ∑ n ∈ Finset.Ico m K, (u_d n - u_s n) =
        (∑ n ∈ Finset.Ico m K,
          ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
            (∫ t in t₁..t₂, w_psi n t * E_err t n))).re +
        (∑ n ∈ Finset.Ico m K, u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re) +
        ∑ n ∈ Finset.Ico m K,
          (w_seq n)⁻¹ * ∫ t in t₁..t₂,
            χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n) := by
      rw [Finset.sum_congr rfl hstep_int_eq, Finset.sum_add_distrib]
      congr 1
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Complex.add_re, Complex.re_ofReal_mul]
    have hsbp_wave : ∑ n ∈ Finset.Ico m K,
        ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
          (∫ t in t₁..t₂, w_psi n t * E_err t n)) =
        (∫ t in t₁..t₂, w_psi K t * E_err t K) -
          (∫ t in t₁..t₂, w_psi m t * E_err t m) -
          ∑ n ∈ Finset.Ico m K,
            ∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1) := by
      have hsbp_gen : ∀ K' : ℕ, m ≤ K' →
          ∑ n ∈ Finset.Ico m K',
            ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
              (∫ t in t₁..t₂, w_psi n t * E_err t n)) =
          (∫ t in t₁..t₂, w_psi K' t * E_err t K') -
            (∫ t in t₁..t₂, w_psi m t * E_err t m) -
            ∑ n ∈ Finset.Ico m K',
              ∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1) := by
        intro K' hmK'
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK'
        clear hmK'
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m ≤ m + d := by omega
          have hmd_M2 : M₂ ≤ m + d := le_trans hm hmd
          obtain ⟨hw1_sm, hw1_sp⟩ := hw_psi_reg (m + d + 1) (by omega)
          obtain ⟨hw0_sm, hw0_sp⟩ := hw_psi_reg (m + d) hmd_M2
          have hI1 := hint_E (w_psi (m + d + 1)) hw1_sm hw1_sp (m + d + 1)
          have hI0 := hint_E (w_psi (m + d)) hw0_sm hw0_sp (m + d + 1)
          have hsub_int : (∫ t in t₁..t₂, (w_psi (m + d + 1) t - w_psi (m + d) t) * E_err t (m + d + 1)) =
              (∫ t in t₁..t₂, w_psi (m + d + 1) t * E_err t (m + d + 1)) -
                ∫ t in t₁..t₂, w_psi (m + d) t * E_err t (m + d + 1) := by
            rw [← intervalIntegral.integral_sub hI1 hI0]
            exact intervalIntegral.integral_congr fun t _ => sub_mul _ _ _
          rw [show m + (d + 1) = (m + d) + 1 by omega,
            Finset.sum_Ico_succ_top hmd, Finset.sum_Ico_succ_top hmd, ih, hsub_int]
          abel
      exact hsbp_gen K hmK
    have hlog_abs_xm : (Real.log xm) ^ (3 * r + 2) * xm ^ (-α) ≤ xm ^ (-β') := by
      have h1 : (Real.log xm) ^ (3 * r + 2) ≤ xm ^ (α - β') :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog2r_xm
      calc (Real.log xm) ^ (3 * r + 2) * xm ^ (-α)
          ≤ xm ^ (α - β') * xm ^ (-α) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hxm_pos.le _)
        _ = xm ^ (-β') := by
            rw [← Real.rpow_add hxm_pos, show α - β' + -α = -β' by ring]
    have hwave_single : ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo t₁ t₂ →
        ∀ n : ℕ, m ≤ n →
          ‖∫ t in t₁..t₂, φ t * E_err t n‖ ≤
            C * wavepacketCrNorm r t₁ t₂ φ * xm ^ (-α) := by
      intro φ hφ_sm hφ_sp n hn_m
      have hb := hbnd_E φ hφ_sm hφ_sp n
      have hxn_pos : 0 < xseq n := by dsimp only [xseq]; positivity
      have hx_le : xm ≤ xseq n := by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)
      have hm_pow := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hxn_pos.le (-α))
      have hlhs : (((n + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, φ t * E_err t n‖) * (xseq n) ^ (-α) =
          ‖∫ t in t₁..t₂, φ t * E_err t n‖ := by
        change ((xseq n) ^ α * ‖∫ t in t₁..t₂, φ t * E_err t n‖) * (xseq n) ^ (-α) = _
        rw [mul_right_comm, ← Real.rpow_add hxn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hlhs] at hm_pow
      exact hm_pow.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hxm_pos hx_le (by linarith only [hα0]))
        (mul_nonneg hC.le (wavepacketCrNorm_properties r ht.le hφ_sm).1))
    have hpiece1 : |(∑ n ∈ Finset.Ico m K,
        ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
          (∫ t in t₁..t₂, w_psi n t * E_err t n))).re| ≤
        C * (2 * C_bdry_wave + C_step_wave) * xm ^ (-β') := by
      refine (Complex.abs_re_le_norm (∑ n ∈ Finset.Ico m K,
        ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
          (∫ t in t₁..t₂, w_psi n t * E_err t n)))).trans ?_
      rw [hsbp_wave]
      obtain ⟨hwK_sm, hwK_sp⟩ := hw_psi_reg K (le_trans hm hmK)
      obtain ⟨hwm_sm, hwm_sp⟩ := hw_psi_reg m hm
      have hbK : ‖∫ t in t₁..t₂, w_psi K t * E_err t K‖ ≤ C * C_bdry_wave * xm ^ (-β') := by
        have h1 := hwave_single (w_psi K) hwK_sm hwK_sp K hmK
        have h2 := hw_psi_Cr K hmK le_rfl
        have hlg_pow : (Real.log xm) ^ r ≤ (Real.log xm) ^ (3 * r + 2) :=
          pow_le_pow_right₀ hlog_xm_ge1 (by omega)
        calc ‖∫ t in t₁..t₂, w_psi K t * E_err t K‖
            ≤ C * (C_bdry_wave * (Real.log xm) ^ r) * xm ^ (-α) :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le)
                (Real.rpow_nonneg hxm_pos.le _))
          _ ≤ C * (C_bdry_wave * (Real.log xm) ^ (3 * r + 2)) * xm ^ (-α) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlg_pow hC_bdry_nn) hC.le)
                (Real.rpow_nonneg hxm_pos.le _)
          _ = C * C_bdry_wave * ((Real.log xm) ^ (3 * r + 2) * xm ^ (-α)) := by ring
          _ ≤ C * C_bdry_wave * xm ^ (-β') :=
              mul_le_mul_of_nonneg_left hlog_abs_xm (mul_nonneg hC.le hC_bdry_nn)
      have hbm : ‖∫ t in t₁..t₂, w_psi m t * E_err t m‖ ≤ C * C_bdry_wave * xm ^ (-β') := by
        have h1 := hwave_single (w_psi m) hwm_sm hwm_sp m le_rfl
        have h2 := hw_psi_Cr m le_rfl hmK
        have hlg_pow : (Real.log xm) ^ r ≤ (Real.log xm) ^ (3 * r + 2) :=
          pow_le_pow_right₀ hlog_xm_ge1 (by omega)
        calc ‖∫ t in t₁..t₂, w_psi m t * E_err t m‖
            ≤ C * (C_bdry_wave * (Real.log xm) ^ r) * xm ^ (-α) :=
              h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le)
                (Real.rpow_nonneg hxm_pos.le _))
          _ ≤ C * (C_bdry_wave * (Real.log xm) ^ (3 * r + 2)) * xm ^ (-α) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlg_pow hC_bdry_nn) hC.le)
                (Real.rpow_nonneg hxm_pos.le _)
          _ = C * C_bdry_wave * ((Real.log xm) ^ (3 * r + 2) * xm ^ (-α)) := by ring
          _ ≤ C * C_bdry_wave * xm ^ (-β') :=
              mul_le_mul_of_nonneg_left hlog_abs_xm (mul_nonneg hC.le hC_bdry_nn)
      have hbsum : ‖∑ n ∈ Finset.Ico m K,
          ∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1)‖ ≤
          C * C_step_wave * xm ^ (-β') := by
        have hterm : ∀ n ∈ Finset.Ico m K,
            ‖∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1)‖ ≤
              (C * C_step_wave * (Real.log xm) ^ (3 * r + 1) / xm) * xm ^ (-α) := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          obtain ⟨h1_sm, h1_sp⟩ := hw_psi_reg (n + 1) (by omega)
          obtain ⟨h0_sm, h0_sp⟩ := hw_psi_reg n (le_trans hm hn_m)
          have hdiff_sp : tsupport (fun t : ℝ => w_psi (n + 1) t - w_psi n t) ⊆ Set.Ioo t₁ t₂ := by
            have hsub_supp : Function.support (fun t : ℝ => w_psi (n + 1) t - w_psi n t) ⊆
                Function.support (w_psi (n + 1)) ∪ Function.support (w_psi n) := by
              intro t ht_s
              rw [Function.mem_support] at ht_s
              by_contra hnot
              rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or, not_not, not_not] at hnot
              exact ht_s (by rw [hnot.1, hnot.2, sub_zero])
            calc tsupport (fun t : ℝ => w_psi (n + 1) t - w_psi n t)
                ⊆ closure (Function.support (w_psi (n + 1)) ∪ Function.support (w_psi n)) :=
                  closure_mono hsub_supp
              _ = tsupport (w_psi (n + 1)) ∪ tsupport (w_psi n) := closure_union
              _ ⊆ Set.Ioo t₁ t₂ := Set.union_subset h1_sp h0_sp
          have hw1 := hwave_single (fun t => w_psi (n + 1) t - w_psi n t) (h1_sm.sub h0_sm) hdiff_sp (n + 1) (by omega)
          have hw2 := hw_psi_diff_Cr n hn
          calc ‖∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1)‖
              ≤ C * (C_step_wave * (Real.log xm) ^ (3 * r + 1) / xm) * xm ^ (-α) :=
                hw1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hC.le)
                  (Real.rpow_nonneg hxm_pos.le _))
            _ = (C * C_step_wave * (Real.log xm) ^ (3 * r + 1) / xm) * xm ^ (-α) := by ring
        have hlg_pow : (Real.log xm) ^ (3 * r + 1) ≤ (Real.log xm) ^ (3 * r + 2) :=
          pow_le_pow_right₀ hlog_xm_ge1 (by omega)
        calc ‖∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1)‖
            ≤ ∑ n ∈ Finset.Ico m K, ‖∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico m K, ((C * C_step_wave * (Real.log xm) ^ (3 * r + 1) / xm) * xm ^ (-α)) :=
              Finset.sum_le_sum hterm
          _ = C * C_step_wave * (Real.log xm) ^ (3 * r + 1) * xm ^ (-α) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, ← mul_assoc,
                mul_div_cancel₀ _ hxm_pos.ne']
          _ ≤ C * C_step_wave * ((Real.log xm) ^ (3 * r + 2) * xm ^ (-α)) := by
              rw [mul_assoc (C * C_step_wave) ((Real.log xm) ^ (3 * r + 1)) (xm ^ (-α))]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlg_pow (Real.rpow_nonneg hxm_pos.le _))
                (mul_nonneg hC.le hC_step_nn)
          _ ≤ C * C_step_wave * xm ^ (-β') :=
              mul_le_mul_of_nonneg_left hlog_abs_xm (mul_nonneg hC.le hC_step_nn)
      have htri1 := norm_sub_le
        ((∫ t in t₁..t₂, w_psi K t * E_err t K) - ∫ t in t₁..t₂, w_psi m t * E_err t m)
        (∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (w_psi (n + 1) t - w_psi n t) * E_err t (n + 1))
      have htri2 := norm_sub_le
        (∫ t in t₁..t₂, w_psi K t * E_err t K) (∫ t in t₁..t₂, w_psi m t * E_err t m)
      linarith only [htri1, htri2, hbK, hbm, hbsum,
        show C * C_bdry_wave * xm ^ (-β') + C * C_bdry_wave * xm ^ (-β') + C * C_step_wave * xm ^ (-β') =
          C * (2 * C_bdry_wave + C_step_wave) * xm ^ (-β') by ring]
    have hpiece2 : |∑ n ∈ Finset.Ico m K, u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re| ≤
        C * C_ud_wave * xm ^ (-β') := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          |u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re| ≤
            (C * C_ud_wave * (Real.log xm) ^ (r + 1) / xm) * xm ^ (-α) := by
        intro n hn
        obtain ⟨hn_m, hn_lt⟩ := Finset.mem_Ico.mp hn
        obtain ⟨hd0, hd_ub⟩ := hud_xm n hn
        obtain ⟨hw_sm, hw_sp⟩ := hw_psi_reg n (le_trans hm hn_m)
        have hw1 := (Complex.abs_re_le_norm _).trans (hwave_single (w_psi n) hw_sm hw_sp n hn_m)
        have hw2 := hw_psi_Cr n hn_m hn_lt.le
        rw [abs_mul, abs_of_nonneg hd0]
        calc u_d n * |(∫ t in t₁..t₂, w_psi n t * E_err t n).re|
            ≤ (4 * a * Real.log xm / xm) * (C * (C_bdry_wave * (Real.log xm) ^ r) * xm ^ (-α)) :=
              mul_le_mul hd_ub
                (hw1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hC.le)
                  (Real.rpow_nonneg hxm_pos.le _)))
                (abs_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0.le) (zero_le_one.trans hlog_xm_ge1)) hxm_pos.le)
          _ = (C * C_ud_wave * (Real.log xm) ^ (r + 1) / xm) * xm ^ (-α) := by
              dsimp only [C_ud_wave, C_bdry_wave]; rw [pow_succ]; ring
      have hlg_pow : (Real.log xm) ^ (r + 1) ≤ (Real.log xm) ^ (3 * r + 2) :=
        pow_le_pow_right₀ hlog_xm_ge1 (by omega)
      calc |∑ n ∈ Finset.Ico m K, u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re|
          ≤ ∑ n ∈ Finset.Ico m K, |u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, ((C * C_ud_wave * (Real.log xm) ^ (r + 1) / xm) * xm ^ (-α)) :=
            Finset.sum_le_sum hterm
        _ = C * C_ud_wave * (Real.log xm) ^ (r + 1) * xm ^ (-α) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, ← mul_assoc,
              mul_div_cancel₀ _ hxm_pos.ne']
        _ ≤ C * C_ud_wave * ((Real.log xm) ^ (3 * r + 2) * xm ^ (-α)) := by
            rw [mul_assoc (C * C_ud_wave) ((Real.log xm) ^ (r + 1)) (xm ^ (-α))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlg_pow (Real.rpow_nonneg hxm_pos.le _))
              (mul_nonneg hC.le hC_ud_nn)
        _ ≤ C * C_ud_wave * xm ^ (-β') :=
            mul_le_mul_of_nonneg_left hlog_abs_xm (mul_nonneg hC.le hC_ud_nn)
    have hpiece3 : |∑ n ∈ Finset.Ico m K,
        (w_seq n)⁻¹ * ∫ t in t₁..t₂,
          χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| ≤
        2 * C_rot * xm ^ (-β') := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          |(w_seq n)⁻¹ * ∫ t in t₁..t₂,
            χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| ≤
            2 * C_rot / xm ^ 2 := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_M2 : M₂ ≤ n := le_trans hm hn_m
        have hn_M1 : M₁ ≤ n := le_trans hm_M1 hn_m
        obtain ⟨_, _, hw_inv_le⟩ := hw_bounds n hn_M2
        have hx_le : xm ≤ xseq n := by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)
        have hseq_cont := hseq_cont_all n hn_M1
        have hI_rot : IntervalIntegrable
            (fun t : ℝ => |χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)|) volume t₁ t₂ :=
          (hχ_smooth.continuous.continuousOn.mul
            ((Complex.continuous_re.comp_continuousOn hseq_cont).sub continuousOn_const)).abs.intervalIntegrable_of_Icc ht.le
        have hint_le : |∫ t in t₁..t₂, χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| ≤
            C_rot / xm ^ 2 := by
          have hm1 : |∫ t in t₁..t₂, χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| ≤
              ∫ t in t₁..t₂, |χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| := by
            simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
              (f := fun t : ℝ => χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)) ht.le
          have hm2 := intervalIntegral.integral_mono_on ht.le hI_rot
            ((hχ_smooth.continuous.intervalIntegrable t₁ t₂).const_mul (C_rot / xm ^ 2)) fun t ht_mem => by
              rw [abs_mul, abs_of_nonneg (hχ_nn t)]
              have hb := (hFp_rot n hn_M2 t ht_mem).trans
                (div_le_div_of_nonneg_left hC_rot_pos.le (pow_pos hxm_pos 2)
                  (pow_le_pow_left₀ hxm_pos.le hx_le 2))
              exact (mul_le_mul_of_nonneg_left hb (hχ_nn t)).trans_eq (mul_comm _ _)
          rw [intervalIntegral.integral_const_mul, hχ_int, mul_one] at hm2
          exact hm1.trans hm2
        rw [abs_mul]
        calc |(w_seq n)⁻¹| * |∫ t in t₁..t₂, χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)|
            ≤ 2 * (C_rot / xm ^ 2) := mul_le_mul hw_inv_le hint_le (abs_nonneg _) zero_le_two
          _ = 2 * C_rot / xm ^ 2 := by ring
      have hxm_inv_le : 1 / xm ≤ xm ^ (-β') := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_18]) (by linarith only [hβ'_half])
      calc |∑ n ∈ Finset.Ico m K, (w_seq n)⁻¹ * ∫ t in t₁..t₂,
              χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)|
          ≤ ∑ n ∈ Finset.Ico m K, |(w_seq n)⁻¹ * ∫ t in t₁..t₂,
              χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, (2 * C_rot / xm ^ 2) := Finset.sum_le_sum hterm
        _ = 2 * C_rot * (1 / xm) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, sq, ← div_div,
              mul_div_cancel₀ _ hxm_pos.ne', ← mul_one_div]
        _ ≤ 2 * C_rot * xm ^ (-β') :=
            mul_le_mul_of_nonneg_left hxm_inv_le (mul_nonneg zero_le_two hC_rot_pos.le)
    have hsum_abs : |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)| ≤
        (C * (2 * C_bdry_wave + C_step_wave + C_ud_wave) + 2 * C_rot) * xm ^ (-β') := by
      rw [hsum_oct]
      have ht1 := abs_add_le
        ((∑ n ∈ Finset.Ico m K, ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
            (∫ t in t₁..t₂, w_psi n t * E_err t n))).re +
          ∑ n ∈ Finset.Ico m K, u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re)
        (∑ n ∈ Finset.Ico m K, (w_seq n)⁻¹ * ∫ t in t₁..t₂,
          χ t * ((seqStepExtraction t k₀ (F_pure t) n).re - u_s n))
      have ht2 := abs_add_le
        ((∑ n ∈ Finset.Ico m K, ((∫ t in t₁..t₂, w_psi n t * E_err t (n + 1)) -
          (∫ t in t₁..t₂, w_psi n t * E_err t n))).re)
        (∑ n ∈ Finset.Ico m K, u_d n * (∫ t in t₁..t₂, w_psi n t * E_err t n).re)
      linarith only [ht1, ht2, hpiece1, hpiece2, hpiece3,
        show C * (2 * C_bdry_wave + C_step_wave) * xm ^ (-β') +
            C * C_ud_wave * xm ^ (-β') + 2 * C_rot * xm ^ (-β') =
          (C * (2 * C_bdry_wave + C_step_wave + C_ud_wave) + 2 * C_rot) * xm ^ (-β') by ring]
    have hextra : 0 ≤ xm ^ (-β') := Real.rpow_nonneg hxm_pos.le _
    dsimp only [C_oct]
    linarith only [hr'_quad, hsum_abs, hextra,
      show 32 * a ^ 2 * xm ^ (-β') +
          (C * (2 * C_bdry_wave + C_step_wave + C_ud_wave) + 2 * C_rot) * xm ^ (-β') + xm ^ (-β') =
        (32 * a ^ 2 + 2 * C_rot + C * (2 * C_bdry_wave + C_step_wave + C_ud_wave) + 1) * xm ^ (-β') by ring]
  have hsup_le := dyadic_octave_sum_to_zeroReSup_le_local hσ0 hσ1 hβ'0 hβ'_half c₀ hC_oct_pos hoct_all
  linarith only [hsup_le, h1β'_lt_sup]


/-! #### Section 2C: Distributional Gliding-Hump Reduction, Forward Reading, and `IsRuler` Equivalence -/

/-- **Inverse zero-abscissa theorem from purely distributional smooth-wavepacket decay on fixed
`[t₁, t₂] ⊂ ℝ \ {0}`:**
even when the multiplicative constant `C_φ > 0` is allowed to depend arbitrarily on each individual
smooth wavepacket `φ ∈ C_c^∞((t₁, t₂))`, `DistributionalClockWidthReading σ t₁ t₂ k₀ β` forces
`_root_.RHTower.zeroReSup ≤ 1 / 2 + β`. -/
theorem zeroReSup_le_one_sub_of_distributionalClock
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hdist : DistributionalClockWidthReading σ t₁ t₂ k₀ β) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
  set a' : ℝ := (3 * t₁ + t₂) / 4
  set b' : ℝ := (t₁ + 3 * t₂) / 4
  have ht1_a' : t₁ < a' := by dsimp only [a']; linarith only [ht]
  have ha'_b' : a' < b' := by dsimp only [a', b']; linarith only [ht]
  have hb'_t2 : b' < t₂ := by dsimp only [b']; linarith only [ht]
  have hIcc_sub_Ioo : Set.Icc a' b' ⊆ Set.Ioo t₁ t₂ :=
    fun t hm => ⟨lt_of_lt_of_le ht1_a' hm.1, lt_of_le_of_lt hm.2 hb'_t2⟩
  have hIoo_sub_Ioo : Set.Ioo a' b' ⊆ Set.Ioo t₁ t₂ :=
    Set.Ioo_subset_Icc_self.trans hIcc_sub_Ioo
  have h0' : (0 : ℝ) ∉ Set.Icc a' b' :=
    fun hm => h0 (Set.Ioo_subset_Icc_self (hIcc_sub_Ioo hm))
  -- Reduce to `SmoothWavepacketClockWidthReading σ a' b' k₀ β` via gliding-hump synthesis on `(a', b')`.
  suffices hsw_ab : SmoothWavepacketClockWidthReading σ a' b' k₀ β from
    zeroReSup_le_one_sub_of_smoothWavepacket hσ0 hσ1 ha'_b' h0' hk₀ hβ0 hβ_half hsw_ab
  intro α hα0 hα_lt
  obtain ⟨c₁, c₀, B, hB, hc₁B, hint_E, hdist_α⟩ := hdist α hα0 hα_lt
  let E_err : ℝ → ℕ → ℂ := fun t N =>
    bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N
  have hc₁B_ab : ∀ t ∈ Set.Icc a' b', ‖c₁ t‖ ≤ B :=
    fun t hm => hc₁B t (Set.Ioo_subset_Icc_self (hIcc_sub_Ioo hm))
  -- Any `ψ ∈ C_c^∞((a', b'))` extends by `0` to `(t₁, t₂)` with identical interval integral.
  have hint_and_eq_ab : ∀ (ψ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) ψ → tsupport ψ ⊆ Set.Ioo a' b' →
      ∀ N : ℕ,
        IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume a' b' ∧
        (∫ t in t₁..t₂, ψ t * E_err t N) = ∫ t in a'..b', ψ t * E_err t N := by
    intro ψ hψ hsupp N
    have hI_tot : IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume t₁ t₂ :=
      hint_E ψ hψ (hsupp.trans hIoo_sub_Ioo) N
    have hI1 : IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume t₁ a' :=
      hI_tot.mono_set (by
        rw [Set.uIcc_of_le ht1_a'.le, Set.uIcc_of_le ht.le]
        exact Set.Icc_subset_Icc le_rfl (ha'_b'.le.trans hb'_t2.le))
    have hI2 : IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume a' b' :=
      hI_tot.mono_set (by
        rw [Set.uIcc_of_le ha'_b'.le, Set.uIcc_of_le ht.le]
        exact Set.Icc_subset_Icc ht1_a'.le hb'_t2.le)
    have hI3 : IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume b' t₂ :=
      hI_tot.mono_set (by
        rw [Set.uIcc_of_le hb'_t2.le, Set.uIcc_of_le ht.le]
        exact Set.Icc_subset_Icc (ht1_a'.le.trans ha'_b'.le) le_rfl)
    have hI12 : IntervalIntegrable (fun t : ℝ => ψ t * E_err t N) volume t₁ b' :=
      hI1.trans hI2
    have hz1 : (∫ t in t₁..a', ψ t * E_err t N) = 0 := by
      have hcongr : ∀ t ∈ Set.uIcc t₁ a', ψ t * E_err t N = 0 := by
        intro t ht_m
        rw [Set.uIcc_of_le ht1_a'.le] at ht_m
        have hnot : t ∉ tsupport ψ := fun hm =>
          not_lt_of_ge ht_m.2 (hsupp hm).1
        have hψ0 : ψ t = 0 := Function.notMem_support.mp fun hm => hnot (subset_tsupport ψ hm)
        rw [hψ0, zero_mul]
      exact (intervalIntegral.integral_congr hcongr).trans intervalIntegral.integral_zero
    have hz3 : (∫ t in b'..t₂, ψ t * E_err t N) = 0 := by
      have hcongr : ∀ t ∈ Set.uIcc b' t₂, ψ t * E_err t N = 0 := by
        intro t ht_m
        rw [Set.uIcc_of_le hb'_t2.le] at ht_m
        have hnot : t ∉ tsupport ψ := fun hm =>
          not_lt_of_ge ht_m.1 (hsupp hm).2
        have hψ0 : ψ t = 0 := Function.notMem_support.mp fun hm => hnot (subset_tsupport ψ hm)
        rw [hψ0, zero_mul]
      exact (intervalIntegral.integral_congr hcongr).trans intervalIntegral.integral_zero
    refine ⟨hI2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hI12 hI3,
      ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hz1, hz3, zero_add, add_zero]
  -- Pointwise raw bound `‖E_err t N‖ ≤ M_raw N` for every `N : ℕ` and `t ∈ Set.Icc t₁ t₂`.
  set a_exp : ℝ := 1 - 2 * σ with ha_exp_def
  have ha_exp_pos : 0 < a_exp := by linarith only [ha_exp_def, hσ1]
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
  let M_raw : ℕ → ℝ := fun N =>
    1 + ((2 : ℝ) ^ a_exp / Real.log 2 +
      ((N + 2 : ℕ) : ℝ) ^ a_exp / (a_exp * Real.log 2) + B) /
      ‖smoothPrimeSum s₀ ((N + 2 : ℕ) : ℝ) + (c₀ : ℂ)‖
  have hM_raw_pos : ∀ N : ℕ, 0 < M_raw N := fun N => by
    dsimp only [M_raw]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum_nn : 0 ≤ (2 : ℝ) ^ a_exp / Real.log 2 +
        ((N + 2 : ℕ) : ℝ) ^ a_exp / (a_exp * Real.log 2) + B := by positivity
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum_nn (norm_nonneg _))
  have hE_raw_ub : ∀ (N : ℕ), ∀ t ∈ Set.Icc t₁ t₂, ‖E_err t N‖ ≤ M_raw N := by
    intro N t ht_mem
    set xN : ℝ := ((N + 2 : ℕ) : ℝ)
    have hx2 : 2 ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hbc_le1 : ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
      rw [bornCoefficient_eq_sum, norm_div]
      have hbm_pos : 0 < bornMass σ N := by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
      refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
      rw [bornMass]
      refine Finset.sum_le_sum fun p _ => ?_
      have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
    have hs_ne1 : s_fn t ≠ 1 := fun h => by
      have hr := congrArg Complex.re h; simp [s_fn] at hr; linarith only [hr, hσ1]
    have hsp_le : ‖smoothPrimeSum (s_fn t) xN + c₁ t‖ ≤
        (2 : ℝ) ^ a_exp / Real.log 2 + xN ^ a_exp / (a_exp * Real.log 2) + B := by
      rw [smoothPrimeSum_eq_two_add_integral_local hs_ne1 hx2]
      have h1s_re : (1 - s_fn t).re = a_exp := by simp [s_fn, ha_exp_def]
      have ht1_eq : ‖(2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a_exp / Real.log 2 := by
        rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_pos one_lt_two).le]
      have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
          volume 2 xN := _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
      have hI_r : IntervalIntegrable (fun u : ℝ => (1 / Real.log 2) * u ^ (a_exp - 1)) volume 2 xN :=
        ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
      have ht2_le : ‖∫ u in (2 : ℝ)..xN, (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)‖ ≤
          xN ^ a_exp / (a_exp * Real.log 2) := by
        have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
          (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => by
            have hu_pos : 0 < u := by linarith only [hu.1]
            have hs_re : (-s_fn t).re = a_exp - 1 := by
              linarith only [h1s_re, show (-s_fn t).re = (1 - s_fn t).re - 1 by simp]
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_pos (by linarith only [hu.1])).le, one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
              (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu.1))
        rw [intervalIntegral.integral_const_mul] at hm
        have hrp_int : (∫ u in (2 : ℝ)..xN, u ^ (a_exp - 1)) ≤ xN ^ a_exp / a_exp := by
          have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (a_exp - 1)) volume 2 xN :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
          have hd : ∀ u ∈ Set.uIcc 2 xN,
              HasDerivAt (fun y : ℝ => y ^ a_exp / a_exp) (u ^ (a_exp - 1)) u := by
            intro u hu; rw [Set.uIcc_of_le hx2] at hu
            have hu0 : 0 < u := by linarith only [hu.1]
            exact ((Real.hasDerivAt_rpow_const (p := a_exp) (Or.inl hu0.ne')).div_const a_exp).congr_deriv
              (mul_div_cancel_left₀ _ ha_exp_pos.ne')
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
          have h2_nn : 0 ≤ (2 : ℝ) ^ a_exp / a_exp :=
            div_nonneg (Real.rpow_nonneg zero_le_two a_exp) ha_exp_pos.le
          linarith only [h2_nn]
        exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int
          (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)).trans_eq (by ring))
      have hc_tri := norm_add_le
        ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ) +
          ∫ u in (2 : ℝ)..xN, (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) (c₁ t)
      have hc_tri2 := norm_add_le
        ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))
        (∫ u in (2 : ℝ)..xN, (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
      rw [ht1_eq] at hc_tri2
      have hc1_le := hc₁B t ht_mem
      linarith only [hc_tri, hc_tri2, ht2_le, hc1_le]
    have hrn_le : ‖renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤
        ((2 : ℝ) ^ a_exp / Real.log 2 + xN ^ a_exp / (a_exp * Real.log 2) + B) /
          ‖smoothPrimeSum s₀ xN + (c₀ : ℂ)‖ := by
      rw [renormSmoothBornCoefficient, norm_div]
      exact div_le_div_of_nonneg_right hsp_le (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add hbc_le1 hrn_le)
  -- Show by contradiction that some finite order `r : ℕ` and `C > 0` work on `(a', b')` for `(c₁, c₀, B)`.
  suffices hex_Cr : ∃ (C : ℝ) (r : ℕ), 0 < C ∧
      ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a' b' →
        ∀ N : ℕ,
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖∫ t in a'..b', φ t * E_err t N‖ ≤ C * wavepacketCrNorm r a' b' φ by
    obtain ⟨C, r, hC, hbnd_ab⟩ := hex_Cr
    exact ⟨c₁, c₀, B, C, r, hB, hC, hc₁B_ab,
      fun φ hφ hsp N => (hint_and_eq_ab φ hφ hsp N).1, hbnd_ab⟩
  by_contra h_no_Cr
  -- Extract unit-`C^k` smooth bumps on `(a', b')` with arbitrarily large `T_N(ψ)`.
  have hex_unit : ∀ (k : ℕ) (M : ℝ), 0 < M →
      ∃ (ψ : ℝ → ℂ) (N : ℕ),
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        tsupport ψ ⊆ Set.Ioo a' b' ∧
        (∀ j : ℕ, j ≤ k → ∀ x : ℝ, ‖iteratedDeriv j ψ x‖ ≤ 1) ∧
        M < ((N + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, ψ t * E_err t N‖ := by
    intro k M hM
    set M_pad : ℝ := ((k + 1 : ℕ) : ℝ) * M
    have hM_pad_pos : 0 < M_pad := mul_pos (by positivity) hM
    have hfail : ¬ ∀ (φ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo a' b' →
        ∀ N : ℕ,
          ((N + 2 : ℕ) : ℝ) ^ α * ‖∫ t in a'..b', φ t * E_err t N‖ ≤
            M_pad * wavepacketCrNorm k a' b' φ :=
      fun hall => h_no_Cr ⟨M_pad, k, hM_pad_pos, hall⟩
    push Not at hfail
    obtain ⟨φ₀, hφ₀_sm, hφ₀_sp, N₀, hgt₀⟩ := hfail
    rw [← (hint_and_eq_ab φ₀ hφ₀_sm hφ₀_sp N₀).2] at hgt₀
    set S : ℝ := wavepacketCrNorm k a' b' φ₀
    obtain ⟨hS_nn, hS_pt, _⟩ := wavepacketCrNorm_properties k ha'_b'.le hφ₀_sm
    have hS_pos : 0 < S := by
      by_contra hle0
      have hS0 : S = 0 := le_antisymm (not_lt.mp hle0) hS_nn
      have hint0 : (∫ t in t₁..t₂, φ₀ t * E_err t N₀) = 0 := by
        rw [(hint_and_eq_ab φ₀ hφ₀_sm hφ₀_sp N₀).2]
        have hpt0 : ∀ t ∈ Set.uIcc a' b', φ₀ t * E_err t N₀ = 0 := by
          intro t ht_m
          rw [Set.uIcc_of_le ha'_b'.le] at ht_m
          have h0_le : ‖φ₀ t‖ ≤ 0 := by
            have h := hS_pt 0 (Nat.zero_le k) t ht_m
            rw [iteratedDeriv_zero] at h
            exact h.trans_eq hS0
          have hφt0 : φ₀ t = 0 := norm_le_zero_iff.mp h0_le
          rw [hφt0, zero_mul]
        exact (intervalIntegral.integral_congr hpt0).trans intervalIntegral.integral_zero
      rw [hS0, mul_zero, hint0, norm_zero, mul_zero] at hgt₀
      exact lt_irrefl 0 hgt₀
    set S_pad : ℝ := ((k + 1 : ℕ) : ℝ) * S
    have hS_pad_pos : 0 < S_pad := mul_pos (by positivity) hS_pos
    let ψ : ℝ → ℂ := fun x => ((S_pad)⁻¹ : ℂ) * φ₀ x
    have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_const.mul hφ₀_sm
    have hψ_sp : tsupport ψ ⊆ Set.Ioo a' b' := by
      refine subset_trans (closure_mono ?_) hφ₀_sp
      intro x hx_s; rw [Function.mem_support] at hx_s ⊢
      exact fun h0' => hx_s (by dsimp only [ψ]; rw [h0', mul_zero])
    have hiter_zero_const : ∀ (j : ℕ) (x : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) x = 0 := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ m ih => intro x; rw [iteratedDeriv_succ, funext ih, deriv_const]
    refine ⟨ψ, N₀, hψ_sm, hψ_sp, fun j hj x => ?_, ?_⟩
    · by_cases hx : x ∈ Set.Icc a' b'
      · dsimp only [ψ]
        rw [_root_.iteratedDeriv_const_mul_field, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hS_pad_pos.le)]
        have hb := hS_pt j hj x hx
        have h1 : (S_pad)⁻¹ * S ≤ 1 := by
          dsimp only [S_pad]
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 1))
        exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hS_pad_pos.le)).trans h1
      · have hx_not : x ∉ tsupport ψ :=
          fun hm => hx (Set.Ioo_subset_Icc_self (hψ_sp hm))
        have hev : ψ =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hx_not
        rw [hev.iteratedDeriv_eq j, hiter_zero_const j x, norm_zero]
        exact zero_le_one
    · have hint_mul : (∫ t in t₁..t₂, ψ t * E_err t N₀) =
          ((S_pad)⁻¹ : ℂ) * ∫ t in t₁..t₂, φ₀ t * E_err t N₀ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by dsimp only [ψ]; ring
      rw [hint_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hS_pad_pos.le), ← mul_left_comm]
      have hmul_gt := mul_lt_mul_of_pos_left hgt₀ (inv_pos.mpr hS_pad_pos)
      have hlhs_eq : (S_pad)⁻¹ * (M_pad * S) = M := by
        dsimp only [S_pad, M_pad]; field_simp [hS_pos.ne']
      rwa [hlhs_eq] at hmul_gt
  -- Operator norm bound `T_N(ψ) ≤ L_cap N * A` whenever `∀ x, ‖ψ x‖ ≤ A`.
  let L_cap : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ) ^ α * (t₂ - t₁) * M_raw N + 1
  have hL_cap_ge1 : ∀ N : ℕ, 1 ≤ L_cap N := fun N => by
    dsimp only [L_cap]
    have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
    have hM := hM_raw_pos N
    have hx : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
    linarith only [mul_nonneg (mul_nonneg hx hdt.le) hM.le]
  have hT_ub_sup : ∀ (ψ : ℝ → ℂ) (A : ℝ), 0 ≤ A → (∀ x : ℝ, ‖ψ x‖ ≤ A) → ∀ N : ℕ,
      ((N + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, ψ t * E_err t N‖ ≤ L_cap N * A := by
    intro ψ A hA hψ_A N
    have hpt : ∀ t ∈ Set.uIoc t₁ t₂, ‖ψ t * E_err t N‖ ≤ A * M_raw N := by
      intro t ht_m
      rw [Set.uIoc_of_le ht.le] at ht_m
      rw [norm_mul]
      exact mul_le_mul (hψ_A t) (hE_raw_ub N t ⟨ht_m.1.le, ht_m.2⟩) (norm_nonneg _) hA
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_pos (sub_pos.mpr ht)] at hint_le
    have h1 := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ)) α)
    dsimp only [L_cap]
    nlinarith only [h1, hA]
  -- Recursive gliding-hump construction on `Set.Icc a' b' ⊆ Set.Ioo t₁ t₂`.
  let SubPkg := { Φ : ℝ → ℂ // ContDiff ℝ (⊤ : ℕ∞) Φ ∧ tsupport Φ ⊆ Set.Icc a' b' }
  let C_of_pkg : SubPkg → ℝ := fun p =>
    Classical.choose (hdist_α p.val p.2.1 (p.2.2.trans hIcc_sub_Ioo))
  have hC_of_pkg : ∀ p : SubPkg, 0 < C_of_pkg p ∧
      ∀ N : ℕ, ((N + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, p.val t * E_err t N‖ ≤ C_of_pkg p :=
    fun p => Classical.choose_spec (hdist_α p.val p.2.1 (p.2.2.trans hIcc_sub_Ioo))
  let eps_fn : ℝ → ℕ → ℝ := fun L k => (1 / 2 : ℝ) ^ (k + 2) / max L 1
  have heps_pos : ∀ (L : ℝ) (k : ℕ), 0 < eps_fn L k := fun L k =>
    div_pos (pow_pos (by norm_num) _) (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
  have heps_le : ∀ (L : ℝ) (k : ℕ), eps_fn L k ≤ (1 / 2 : ℝ) ^ (k + 2) := fun L k =>
    div_le_self (pow_nonneg (by norm_num) _) (le_max_right L 1)
  let raw_choice : ∀ (k : ℕ) (p : SubPkg) (L : ℝ),
      { q : (ℝ → ℂ) × ℕ //
        ContDiff ℝ (⊤ : ℕ∞) q.1 ∧
        tsupport q.1 ⊆ Set.Ioo a' b' ∧
        (∀ j : ℕ, j ≤ k → ∀ x : ℝ, ‖iteratedDeriv j q.1 x‖ ≤ 1) ∧
        ((k + 1 : ℝ) + C_of_pkg p) / eps_fn L k <
          ((q.2 + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, q.1 t * E_err t q.2‖ } :=
    fun k p L => by
      have hM : 0 < ((k + 1 : ℝ) + C_of_pkg p) / eps_fn L k :=
        div_pos (by have := (hC_of_pkg p).1; positivity) (heps_pos L k)
      let ex := hex_unit k (((k + 1 : ℝ) + C_of_pkg p) / eps_fn L k) hM
      let ψ₀ := Classical.choose ex
      let N₀ := Classical.choose (Classical.choose_spec ex)
      exact ⟨(ψ₀, N₀), Classical.choose_spec (Classical.choose_spec ex)⟩
  let next_psi : ∀ (k : ℕ) (p : SubPkg) (L : ℝ), ℝ → ℂ :=
    fun k p L x => (eps_fn L k : ℂ) * (raw_choice k p L).val.1 x
  let next_N : ∀ (k : ℕ) (p : SubPkg) (L : ℝ), ℕ :=
    fun k p L => (raw_choice k p L).val.2
  have hnext_supp : ∀ (k : ℕ) (p : SubPkg) (L : ℝ),
      tsupport (next_psi k p L) ⊆ Set.Ioo a' b' := by
    intro k p L
    refine subset_trans (closure_mono ?_) (raw_choice k p L).2.2.1
    intro x hx_s; rw [Function.mem_support] at hx_s ⊢
    exact fun h0'' => hx_s (by dsimp only [next_psi]; rw [h0'', mul_zero])
  have hadd_supp_icc : ∀ {f g : ℝ → ℂ}, tsupport f ⊆ Set.Icc a' b' → tsupport g ⊆ Set.Icc a' b' →
      tsupport (fun x : ℝ => f x + g x) ⊆ Set.Icc a' b' := by
    intro f g hf hg
    refine closure_minimal ?_ isClosed_Icc
    intro x hx_s; rw [Function.mem_support] at hx_s
    by_contra hnot
    have hf0 : f x = 0 := Function.notMem_support.mp fun hm => hnot (hf (subset_tsupport f hm))
    have hg0 : g x = 0 := Function.notMem_support.mp fun hm => hnot (hg (subset_tsupport g hm))
    exact hx_s (by rw [hf0, hg0, add_zero])
  let glidingRec : ℕ → SubPkg × ℝ := fun k =>
    Nat.rec
      (⟨fun _ => 0, contDiff_const,
        closure_minimal (fun _ hx => absurd rfl hx) isClosed_Icc⟩, (1 : ℝ))
      (fun m st =>
        (⟨fun x => st.1.val x + next_psi m st.1 st.2 x,
          st.1.2.1.add (contDiff_const.mul (raw_choice m st.1 st.2).2.1),
          hadd_supp_icc st.1.2.2 ((hnext_supp m st.1 st.2).trans Set.Ioo_subset_Icc_self)⟩,
         max (max st.2 1) (L_cap (next_N m st.1 st.2))))
      k
  let ψ_seq : ℕ → ℝ → ℂ := fun k => next_psi k (glidingRec k).1 (glidingRec k).2
  let N_seq : ℕ → ℕ := fun k => next_N k (glidingRec k).1 (glidingRec k).2
  let ε_seq : ℕ → ℝ := fun k => eps_fn (glidingRec k).2 k
  have hψ_seq_sm : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ_seq k) :=
    fun k => contDiff_const.mul (raw_choice k (glidingRec k).1 (glidingRec k).2).2.1
  have hψ_seq_sp : ∀ k : ℕ, tsupport (ψ_seq k) ⊆ Set.Ioo a' b' :=
    fun k => hnext_supp k (glidingRec k).1 (glidingRec k).2
  have hψ_seq_deriv : ∀ (k j : ℕ), j ≤ k → ∀ x : ℝ,
      ‖iteratedDeriv j (ψ_seq k) x‖ ≤ ε_seq k := by
    intro k j hj x
    dsimp only [ψ_seq, next_psi, ε_seq]
    rw [_root_.iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (heps_pos _ k).le]
    exact mul_le_of_le_one_right (heps_pos _ k).le
      ((raw_choice k (glidingRec k).1 (glidingRec k).2).2.2.2.1 j hj x)
  have hψ_seq_peak : ∀ k : ℕ,
      (k + 1 : ℝ) + C_of_pkg (glidingRec k).1 <
        ((N_seq k + 2 : ℕ) : ℝ) ^ α * ‖∫ t in t₁..t₂, ψ_seq k t * E_err t (N_seq k)‖ := by
    intro k
    have hraw := (raw_choice k (glidingRec k).1 (glidingRec k).2).2.2.2.2
    have heps_p : 0 < ε_seq k := heps_pos _ k
    have hint_c : (∫ t in t₁..t₂, ψ_seq k t * E_err t (N_seq k)) =
        (ε_seq k : ℂ) *
          ∫ t in t₁..t₂, (raw_choice k (glidingRec k).1 (glidingRec k).2).val.1 t * E_err t (N_seq k) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by dsimp only [ψ_seq, next_psi, ε_seq]; ring
    rw [hint_c, norm_mul, Complex.norm_real, Real.norm_of_nonneg heps_p.le, ← mul_left_comm]
    exact (div_lt_iff₀' heps_p).mp hraw
  have hrec_sum : ∀ (k : ℕ) (x : ℝ),
      (glidingRec k).1.val x = ∑ i ∈ Finset.range k, ψ_seq i x := by
    intro k; induction k with
    | zero => intro _; simp [glidingRec]
    | succ k ih =>
      intro x
      change (glidingRec k).1.val x + ψ_seq k x = ∑ i ∈ Finset.range (k + 1), ψ_seq i x
      rw [Finset.sum_range_succ, ih x]
  have hL_tail : ∀ (k j : ℕ), k + 1 ≤ j →
      L_cap (N_seq k) * ε_seq j ≤ (1 / 2 : ℝ) ^ (j + 2) := by
    intro k j hkj
    have hL_mono : L_cap (N_seq k) ≤ max (glidingRec j).2 1 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      clear hkj
      have hbase : L_cap (N_seq k) ≤ (glidingRec (k + 1)).2 :=
        le_max_right (max (glidingRec k).2 1) (L_cap (N_seq k))
      have hstep_mono : ∀ m : ℕ, (glidingRec m).2 ≤ (glidingRec (m + 1)).2 :=
        fun m => (le_max_left (glidingRec m).2 1).trans (le_max_left _ _)
      have hind : (glidingRec (k + 1)).2 ≤ (glidingRec (k + 1 + d)).2 := by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact ih.trans (hstep_mono (k + 1 + d))
      exact (hbase.trans hind).trans (le_max_left _ 1)
    calc L_cap (N_seq k) * ε_seq j
        ≤ max (glidingRec j).2 1 * ((1 / 2 : ℝ) ^ (j + 2) / max (glidingRec j).2 1) :=
          mul_le_mul_of_nonneg_right hL_mono (heps_pos _ j).le
      _ = (1 / 2 : ℝ) ^ (j + 2) :=
          mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)).ne'
  -- Assemble the smooth compactly supported limit wavepacket `Φ(x) = ∑' k, ψ_seq k x`.
  have hsum_geom2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) := by
    refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 2)).congr fun k => ?_
    rw [pow_add, mul_comm]
  let Φ : ℝ → ℂ := fun x => ∑' k : ℕ, ψ_seq k x
  have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞))
      (v := fun _m k => (1 / 2 : ℝ) ^ (k + 2))
      hψ_seq_sm (fun _ _ => hsum_geom2) ?_
    intro m _
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop m] with k hk x
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hψ_seq_deriv k m hk x).trans (heps_le _ k)
  have hΦ_sp : tsupport Φ ⊆ Set.Ioo t₁ t₂ := by
    refine subset_trans (closure_minimal ?_ isClosed_Icc) hIcc_sub_Ioo
    intro x hx_s; rw [Function.mem_support] at hx_s
    by_contra hnot
    have hall0 : ∀ k : ℕ, ψ_seq k x = 0 := fun k => by
      have hk_not : x ∉ tsupport (ψ_seq k) :=
        fun hm => hnot (Set.Ioo_subset_Icc_self (hψ_seq_sp k hm))
      exact Function.notMem_support.mp fun hm => hk_not (subset_tsupport _ hm)
    exact hx_s (by dsimp only [Φ]; simp [hall0])
  -- Obtain the claimed wavepacket constant `C_Φ` for `Φ`, then contradict it at large `k`.
  obtain ⟨C_Φ, _hC_Φ_pos, hΦ_bnd⟩ := hdist_α Φ hΦ_sm hΦ_sp
  obtain ⟨k, hk_ge⟩ := exists_nat_ge C_Φ
  set N := N_seq k
  -- Dominated convergence for `∫_{t₁}^{t₂} Φ t * E_err t N = ∑' m, ∫_{t₁}^{t₂} ψ_seq m t * E_err t N`.
  have hhasSum_int : HasSum
      (fun m : ℕ => ∫ t in t₁..t₂, ψ_seq m t * E_err t N)
      (∫ t in t₁..t₂, Φ t * E_err t N) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m (_t : ℝ) => (1 / 2 : ℝ) ^ (m + 2) * M_raw N)
      (fun m => (intervalIntegrable_iff.mp
        (hint_E (ψ_seq m) (hψ_seq_sm m) ((hψ_seq_sp m).trans hIoo_sub_Ioo) N)).aestronglyMeasurable)
      (fun m => Eventually.of_forall fun t ht_m => by
        rw [Set.uIoc_of_le ht.le] at ht_m
        rw [norm_mul]
        have hψ_le : ‖ψ_seq m t‖ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
          have h0 := hψ_seq_deriv m 0 (Nat.zero_le m) t
          rw [iteratedDeriv_zero] at h0
          exact h0.trans (heps_le _ m)
        exact mul_le_mul hψ_le (hE_raw_ub N t ⟨ht_m.1.le, ht_m.2⟩) (norm_nonneg _) (by positivity))
      (Eventually.of_forall fun _ _ => hsum_geom2.mul_right (M_raw N))
      intervalIntegrable_const
      (Eventually.of_forall fun t _ => by
        have hs_pt : Summable (fun m : ℕ => ψ_seq m t) :=
          Summable.of_norm_bounded hsum_geom2 fun m => by
            have h0 := hψ_seq_deriv m 0 (Nat.zero_le m) t
            rw [iteratedDeriv_zero] at h0
            exact h0.trans (heps_le _ m)
        exact hs_pt.hasSum.mul_right (E_err t N))
  set sc_N : ℝ := ((N + 2 : ℕ) : ℝ) ^ α
  have hsc_N_nn : 0 ≤ sc_N := Real.rpow_nonneg (by positivity) α
  let a_term : ℕ → ℂ := fun m => (sc_N : ℂ) * ∫ t in t₁..t₂, ψ_seq m t * E_err t N
  have hhasSum_a : HasSum a_term ((sc_N : ℂ) * ∫ t in t₁..t₂, Φ t * E_err t N) :=
    hhasSum_int.mul_left (sc_N : ℂ)
  have hsplit_a := hhasSum_a.summable.sum_add_tsum_nat_add (k + 1)
  rw [hhasSum_a.tsum_eq, Finset.sum_range_succ] at hsplit_a
  -- 1. Prefix `∑_{m < k} a_term m` has norm `≤ C_of_pkg (glidingRec k).1`.
  have hpref_ub : ‖∑ m ∈ Finset.range k, a_term m‖ ≤ C_of_pkg (glidingRec k).1 := by
    have hsum_eq : (∑ m ∈ Finset.range k, a_term m) =
        (sc_N : ℂ) * ∫ t in t₁..t₂, (glidingRec k).1.val t * E_err t N := by
      dsimp only [a_term]
      rw [← Finset.mul_sum]
      congr 1
      have hI_each : ∀ m ∈ Finset.range k,
          IntervalIntegrable (fun t : ℝ => ψ_seq m t * E_err t N) volume t₁ t₂ :=
        fun m _ => hint_E (ψ_seq m) (hψ_seq_sm m) ((hψ_seq_sp m).trans hIoo_sub_Ioo) N
      rw [← intervalIntegral.integral_finsetSum hI_each]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.sum_mul, ← hrec_sum k t]
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_N_nn]
    exact (hC_of_pkg (glidingRec k).1).2 N
  -- 2. Peak term `‖a_term k‖ > k + 1 + C_of_pkg (glidingRec k).1`.
  have hpeak_lb : (k + 1 : ℝ) + C_of_pkg (glidingRec k).1 < ‖a_term k‖ := by
    dsimp only [a_term]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_N_nn]
    exact hψ_seq_peak k
  -- 3. Tail `‖∑' d, a_term (d + (k + 1))‖ ≤ 1 / 2`.
  have htail_ub : ‖∑' d : ℕ, a_term (d + (k + 1))‖ ≤ 1 / 2 := by
    have hdom_d : ∀ d : ℕ, ‖a_term (d + (k + 1))‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d := by
      intro d
      set j : ℕ := d + (k + 1)
      have hj_ge : k + 1 ≤ j := by omega
      have h1 : ‖a_term j‖ ≤ L_cap N * ε_seq j := by
        dsimp only [a_term]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_N_nn]
        exact hT_ub_sup (ψ_seq j) (ε_seq j) (heps_pos _ j).le
          (fun x => by simpa only [iteratedDeriv_zero] using hψ_seq_deriv j 0 (Nat.zero_le j) x) N
      have h2 := hL_tail k j hj_ge
      have hpow_le : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d := by
        have hle_exp : d + 2 ≤ j + 2 := by omega
        have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hle_exp
        exact hp.trans_eq (by rw [pow_add]; ring)
      exact (h1.trans h2).trans hpow_le
    have hsum_maj : Summable (fun d : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d) :=
      summable_geometric_two.mul_left (1 / 4 : ℝ)
    have hsum_anorm : Summable (fun d : ℕ => ‖a_term (d + (k + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom_d hsum_maj
    calc ‖∑' d : ℕ, a_term (d + (k + 1))‖
        ≤ ∑' d : ℕ, ‖a_term (d + (k + 1))‖ := norm_tsum_le_tsum_norm hsum_anorm
      _ ≤ ∑' d : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d := hsum_anorm.tsum_le_tsum hdom_d hsum_maj
      _ = (1 / 4 : ℝ) * ∑' d : ℕ, (1 / 2 : ℝ) ^ d := tsum_mul_left
      _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num
  -- Reverse triangle inequality contradicts `‖(sc_N : ℂ) * ∫ Φ * E_err N‖ ≤ C_Φ ≤ k`.
  have hΦ_N_ub : ‖(sc_N : ℂ) * ∫ t in t₁..t₂, Φ t * E_err t N‖ ≤ C_Φ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_N_nn]
    exact hΦ_bnd N
  have hrev : a_term k =
      ((sc_N : ℂ) * ∫ t in t₁..t₂, Φ t * E_err t N) -
        (∑ m ∈ Finset.range k, a_term m) -
        (∑' d : ℕ, a_term (d + (k + 1))) := by
    rw [← hsplit_a, sub_right_comm, add_sub_cancel_right, add_sub_cancel_left]
  have htri1 := norm_sub_le
    (((sc_N : ℂ) * ∫ t in t₁..t₂, Φ t * E_err t N) - ∑ m ∈ Finset.range k, a_term m)
    (∑' d : ℕ, a_term (d + (k + 1)))
  have htri2 := norm_sub_le
    ((sc_N : ℂ) * ∫ t in t₁..t₂, Φ t * E_err t N)
    (∑ m ∈ Finset.range k, a_term m)
  rw [← hrev] at htri1
  linarith only [hpeak_lb, htri1, htri2, hΦ_N_ub, hpref_ub, htail_ub, hk_ge]

private theorem exists_thetaError_rpow_bound_local {θ : ℝ}
    (hθ : _root_.RHTower.zeroReSup < θ) :
    ∃ K_e : ℝ, 0 < K_e ∧ ∀ u : ℝ, 2 ≤ u → |_root_.RHTower.thetaError u| ≤ K_e * u ^ (θ - 1) := by
  have hθ_gt_half : 1 / 2 < θ := lt_of_le_of_lt _root_.RHTower.half_le_zeroReSup hθ
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ
  obtain ⟨C_pt, hC_pt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set K_e : ℝ := C_psi + max C_pt 0 + 1
  have hK_pos : 0 < K_e := by
    have : 0 ≤ max C_pt 0 := le_max_right _ _
    linarith only [hC_psi0, this]
  refine ⟨K_e, hK_pos, fun u hu2 => ?_⟩
  have hu1 : 1 ≤ u := by linarith only [hu2]
  have hu_pos : 0 < u := by linarith only [hu2]
  have hpt_b : |Chebyshev.psi u - Chebyshev.theta u| ≤ max C_pt 0 * u ^ θ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi u))]
    calc Chebyshev.psi u - Chebyshev.theta u
        ≤ C_pt * Real.sqrt u := hC_pt u
      _ ≤ max C_pt 0 * u ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
      _ ≤ max C_pt 0 * u ^ θ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hu1 hθ_gt_half.le) (le_max_right _ _)
  have hth_b : |Chebyshev.theta u - u| ≤ K_e * u ^ θ := by
    have htri : |Chebyshev.theta u - u| ≤
        |Chebyshev.psi u - u| + |Chebyshev.psi u - Chebyshev.theta u| := by
      rw [show Chebyshev.theta u - u =
          (Chebyshev.psi u - u) - (Chebyshev.psi u - Chebyshev.theta u) by ring]
      exact abs_sub _ _
    have huθ_nn : 0 ≤ u ^ θ := Real.rpow_nonneg hu_pos.le θ
    have hpsi_b := hC_psi u hu1
    dsimp only [K_e]
    linarith only [htri, hpsi_b, hpt_b, huθ_nn,
      show (C_psi + max C_pt 0 + 1) * u ^ θ = C_psi * u ^ θ + max C_pt 0 * u ^ θ + u ^ θ by ring]
  have herr_eq : _root_.RHTower.thetaError u = (Chebyshev.theta u - u) / u := by
    have ht := _root_.RHTower.theta_eq_mul_thetaError hu_pos
    field_simp [hu_pos.ne']
    linarith only [ht]
  rw [herr_eq, abs_div, abs_of_pos hu_pos]
  calc |Chebyshev.theta u - u| / u
      ≤ (K_e * u ^ θ) / u := div_le_div_of_nonneg_right hth_b hu_pos.le
    _ = K_e * (u ^ θ * u ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = K_e * u ^ (θ - 1) := by rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]

private theorem primeSum_sub_smoothPrimeSum_eq_abel_local {σ t : ℝ} (k : ℤ) {N : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    let xN : ℝ := ((N + 2 : ℕ) : ℝ)
    let s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
    ((∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) - smoothPrimeSum s xN =
      _root_.RHTower.primeCpowAbelPrimitive s xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s u) ∧
    ((bornMass σ N : ℂ) - smoothPrimeSum s₀ xN =
      _root_.RHTower.primeCpowAbelPrimitive s₀ xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s₀ u) := by
  intro xN s s₀
  have hx2 : 2 ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 2 ≤ N + 2)
  have hs_re : s.re = 2 * σ := by
    simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; ring
  have hs0_re : s₀.re = 2 * σ := by simp [s₀]
  have hs_ne0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs0_ne0 : s₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hs0_ne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hpr : primes N = insert 2 ((Finset.Ioc 2 (N + 2)).filter Nat.Prime) := by
    ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩; by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hp⟩
  constructor
  · have hsum_cpow : ∀ p : ℕ, 0 < p →
        (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k) = (p : ℂ) ^ (-s) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, phase, Circle.coe_exp,
        ← Complex.exp_int_mul, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s]; push_cast; ring
    have hps_eq : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) =
        (2 : ℂ) ^ (-s) + _root_.RHTower.primeCpowSumIoc s xN := by
      rw [hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs_ne0 hs_ne1 hx2
    linear_combination hm
  · have hsum_cpow0 : ∀ p : ℕ, 0 < p → (bornWeight σ p : ℂ) = (p : ℂ) ^ (-s₀) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s₀]; push_cast; ring
    have hps0_eq : (bornMass σ N : ℂ) =
        (2 : ℂ) ^ (-s₀) + _root_.RHTower.primeCpowSumIoc s₀ xN := by
      rw [bornMass, Complex.ofReal_sum, hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow0 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow0 p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps0_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs0_ne0 hs0_ne1 hx2
    linear_combination hm

private theorem abelError_tail_bound_with_Ke_local {z : ℂ} {θ K_e : ℝ}
    (_hK : 0 < K_e)
    (htheta_err : ∀ u : ℝ, 2 ≤ u → |_root_.RHTower.thetaError u| ≤ K_e * u ^ (θ - 1))
    (hzθ : θ < z.re) :
    IntegrableOn (fun u : ℝ =>
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume ∧
    ∀ x : ℝ, 2 ≤ x →
      ‖abelErrorIntegral z -
          ∫ u in (2 : ℝ)..x,
            (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        (K_e * (‖z‖ + 1 / Real.log 2) / (Real.log 2 * (z.re - θ))) * x ^ (θ - z.re) := by
  set q : ℝ := z.re - θ with hq_def
  have hq_pos : 0 < q := by linarith only [hq_def, hzθ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cz : ℝ := ‖z‖ + 1 / Real.log 2
  have hCz_pos : 0 < Cz := add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos zero_lt_one hlog2_pos)
  set C_maj : ℝ := K_e * Cz / Real.log 2
  have hCmaj_pos : 0 < C_maj := by dsimp only [C_maj]; positivity
  have hmeas_2 : AEStronglyMeasurable
      (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (volume.restrict (Ioi (2 : ℝ))) := by
    have hth_m : Measurable (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp _root_.RHTower.measurable_thetaError
    have hK_cont : ContinuousOn (_root_.RHTower.primeCpowAbelKernel z) (Ioi (2 : ℝ)) := by
      intro u hu
      have hu2 : 2 < u := hu
      have hu0 : u ≠ 0 := by linarith only [hu2]
      have hlg_ne : (Real.log u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith only [hu2])).ne'
      have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-z)) u :=
        Complex.continuousAt_ofReal_cpow_const u (-z) (Or.inr hu0)
      have hc2 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) u :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0)
      exact (((continuousAt_const.mul (hc1.div hc2 hlg_ne)).sub
        (hc1.div (hc2.pow 2) (pow_ne_zero 2 hlg_ne)))).continuousWithinAt
    exact (hth_m.aestronglyMeasurable.restrict).mul
      (hK_cont.aestronglyMeasurable measurableSet_Ioi)
  have hpt_bound : ∀ u : ℝ, 2 < u →
      ‖(_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        C_maj * u ^ (-q - 1) := by
    intro u hu
    have hu2 : 2 ≤ u := hu.le
    have hu_pos : 0 < u := by linarith only [hu2]
    have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he := htheta_err u hu2
    have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu2
    have hlog_div : u ^ (-z.re) / Real.log u ≤ u ^ (-z.re) / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos hlog_ge
    calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
        ≤ (K_e * u ^ (θ - 1)) * (Cz * (u ^ (-z.re) / Real.log 2)) :=
          mul_le_mul he (hK.trans (mul_le_mul_of_nonneg_left hlog_div hCz_pos.le))
            (norm_nonneg _) (by positivity)
      _ = C_maj * (u ^ (θ - 1) * u ^ (-z.re)) := by dsimp only [C_maj]; ring
      _ = C_maj * u ^ (-q - 1) := by
          rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hq_def]
  have hint_2 : IntegrableOn (fun u : ℝ =>
      (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume := by
    have hmaj : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) zero_lt_two).const_mul C_maj
    refine Integrable.mono' hmaj hmeas_2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u hu
  refine ⟨hint_2, fun x hx2 => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx2]
  have hsub_ioi : abelErrorIntegral z -
      (∫ u in (2 : ℝ)..x,
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u) =
      ∫ u in Ioi x,
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u := by
    rw [abelErrorIntegral, intervalIntegral.integral_of_le hx2]
    have hadd := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_2.mono_set Ioc_subset_Ioi_self) (hint_2.mono_set (Ioi_subset_Ioi hx2))
    rw [Ioc_union_Ioi_eq_Ioi hx2] at hadd
    rw [hadd, add_sub_cancel_left]
  rw [hsub_ioi]
  have hmaj_x : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi x) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos).const_mul C_maj
  have hb := norm_integral_le_of_norm_le hmaj_x (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u (lt_of_le_of_lt hx2 hu))
  have hval : (∫ u in Ioi x, C_maj * u ^ (-q - 1)) =
      (K_e * (‖z‖ + 1 / Real.log 2) / (Real.log 2 * (z.re - θ))) * x ^ (θ - z.re) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos,
      show -q - 1 + 1 = -q by ring, neg_div_neg_eq,
      show (-q : ℝ) = θ - z.re by linarith only [hq_def]]
    dsimp only [C_maj, Cz, q]
    field_simp [hlog2_pos.ne', hq_pos.ne']
  exact hb.trans_eq hval

/-- **Forward bound (`r = 0`) from `_root_.RHTower.zeroReSup ≤ 1 / 2 + β` to
`SmoothWavepacketClockWidthReading`:**
on any compact clock interval `[t₁, t₂]` (`t₁ < t₂`), `_root_.RHTower.zeroReSup ≤ 1 / 2 + β`
yields a continuous bounded shift `c₁` with uniform `C^0`-wavepacket control. -/
theorem smoothWavepacketClockWidthReading_of_zeroReSup_le
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (k₀ : ℤ) {β : ℝ} (hβ : _root_.RHTower.zeroReSup ≤ 1 / 2 + β) :
    SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ β := by
  intro α hα0 hα_lt
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hα_lt_sup : α < 1 - _root_.RHTower.zeroReSup := by linarith only [hα_lt, hβ]
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  set T_abs : ℝ := max |t₁| |t₂|
  have hT_abs_nn : 0 ≤ T_abs := le_trans (abs_nonneg t₁) (le_max_left _ _)
  set S_max : ℝ := 2 * σ + |(k₀ : ℝ)| * T_abs
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun N => a * Real.log (xseq N) / (xseq N) ^ a
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
  have hs_norm_le : ∀ t ∈ Set.Icc t₁ t₂, ‖s_fn t‖ ≤ S_max := by
    intro t ht_mem
    have ht_abs : |t| ≤ T_abs := abs_le.mpr
      ⟨by have := neg_le_abs t₁; linarith only [ht_mem.1, this, le_max_left |t₁| |t₂|],
       by have := le_abs_self t₂; linarith only [ht_mem.2, this, le_max_right |t₁| |t₂|]⟩
    have htri := norm_sub_le ((2 * σ : ℝ) : ℂ) ((((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_I, mul_one] at htri
    have hm := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg (k₀ : ℝ))
    dsimp only [S_max]; linarith only [htri, hm]
  suffices h_unif : ∃ (c₁ : ℝ → ℂ) (c₀ B C : ℝ), 0 ≤ B ∧ 0 < C ∧
      ContinuousOn c₁ (Set.Icc t₁ t₂) ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      ∀ N : ℕ, ∀ t ∈ Set.Icc t₁ t₂,
        (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤ C by
    obtain ⟨c₁, c₀, B, C, hB, hC, hc₁_cont, hc₁B, hunif⟩ := h_unif
    have hcont_diff : ∀ N : ℕ, ContinuousOn
        (fun t : ℝ => bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)
        (Set.Icc t₁ t₂) := by
      intro N
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have h1 : ContinuousOn (fun t : ℝ => bornCoefficient σ t k₀ N) (Set.Icc t₁ t₂) := by
        have hf : (fun t : ℝ => bornCoefficient σ t k₀ N) =
            fun t : ℝ => (∑ p ∈ primes N, (bornWeight σ p : ℂ) *
              Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
              (bornMass σ N : ℂ) := by
          ext t; rw [bornCoefficient_eq_sum]; congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
        rw [hf]; exact ((continuous_finsetSum _ fun p _ => by fun_prop).div_const _).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N) (Set.Icc t₁ t₂) := by
        have hsp : ContinuousOn (fun t : ℝ => smoothPrimeSum (s_fn t) (xseq N)) (Set.Icc t₁ t₂) :=
          (smoothPrimeSum_line_jet_calculus hσ0 hσ1 k₀ hx2).1.continuous.continuousOn
        have hfun : (fun t : ℝ => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N) =
            fun t : ℝ => (smoothPrimeSum (s_fn t) (xseq N) + c₁ t) / (smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)) := rfl
        rw [hfun]; exact (hsp.add hc₁_cont).div_const _
      exact h1.sub h2
    refine ⟨c₁, c₀, B, (t₂ - t₁) * C, 0, hB, mul_pos hdt_pos hC, hc₁B,
      fun φ hφ _ N => (hφ.continuous.continuousOn.mul (hcont_diff N)).intervalIntegrable_of_Icc ht.le,
      fun φ hφ _ N => ?_⟩
    obtain ⟨hN_nn, hN_pt, _⟩ := wavepacketCrNorm_properties 0 ht.le hφ
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    have hpt_prod : ∀ t ∈ Set.uIoc t₁ t₂,
        ‖φ t * (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)‖ ≤
          wavepacketCrNorm 0 t₁ t₂ φ * (C * (xseq N) ^ (-α)) := by
      intro t ht_m
      rw [Set.uIoc_of_le ht.le] at ht_m
      have ht_icc : t ∈ Set.Icc t₁ t₂ := ⟨ht_m.1.le, ht_m.2⟩
      have hb := mul_le_mul_of_nonneg_left (hunif N t ht_icc) (Real.rpow_nonneg hx_pos.le (-α))
      have hlhs : (xseq N) ^ (-α) * ((xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖) =
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ := by
        rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hlhs, mul_comm] at hb
      have hφ_t : ‖φ t‖ ≤ wavepacketCrNorm 0 t₁ t₂ φ := by
        simpa only [iteratedDeriv_zero] using hN_pt 0 le_rfl t ht_icc
      rw [norm_mul]
      exact mul_le_mul hφ_t hb (norm_nonneg _) hN_nn
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_prod
    rw [abs_of_pos hdt_pos] at hint_le
    calc (xseq N) ^ α *
          ‖∫ t in t₁..t₂, φ t * (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)‖
        ≤ (xseq N) ^ α * (wavepacketCrNorm 0 t₁ t₂ φ * (C * (xseq N) ^ (-α)) * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hx_pos.le α)
      _ = ((t₂ - t₁) * C * wavepacketCrNorm 0 t₁ t₂ φ) * ((xseq N) ^ α * (xseq N) ^ (-α)) := by ring
      _ = ((t₂ - t₁) * C) * wavepacketCrNorm 0 t₁ t₂ φ := by
          rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, mul_one, mul_assoc]
  -- Split into `2σ ≤ zeroReSup` (`c₁ = 0, c₀ = 0`) and `zeroReSup < 2σ` (`c₁ = -abelErrorIntegral ∘ s_fn`).
  by_cases h2σ : 2 * σ ≤ _root_.RHTower.zeroReSup
  · set θ : ℝ := (_root_.RHTower.zeroReSup + (1 - α)) / 2 with hθ_def
    have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hα_lt_sup]
    have hθ_lt : θ < 1 - α := by linarith only [hθ_def, hα_lt_sup]
    have hp_pos : 0 < θ - 2 * σ := by linarith only [h2σ, hθ_gt]
    set p : ℝ := θ - 2 * σ with hp_def
    set ε' : ℝ := ((1 - θ) - α) / 2 with hε'_def
    have hε'_pos : 0 < ε' := by linarith only [hε'_def, hθ_lt]
    obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_local hθ_gt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set C_ker : ℝ := K_e * (S_max + 1 / Real.log 2) / (Real.log 2 * p)
    set K_tot : ℝ := a * (K_e + C_ker)
    have hmaj_lim : Tendsto (fun N : ℕ =>
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε')) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
      have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
      have hm := h1.mul h2; rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    have hV_lim : Tendsto (fun N : ℕ => bornMass σ N * sc N) atTop (𝓝 1) := by
      have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
      refine hm.congr fun N => ?_
      dsimp only [Function.comp_apply, xseq, sc]
      have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
      rw [powerMass, hcut, bornMass, mul_div_assoc]
      congr 1; exact Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    have hV_sm_lim : Tendsto (fun N : ℕ => smoothBornMass σ (xseq N) * sc N) atTop (𝓝 1) := by
      have hm := (smoothBornMass_add_const_asymptotic_local 0 hσ0 hσ1).comp hx_top
      exact hm.congr fun N => by dsimp only [Function.comp_apply, sc]; rw [add_zero]
    have hev_N : ∀ᶠ N : ℕ in atTop,
        2 ≤ N ∧
        1 / 2 ≤ bornMass σ N * sc N ∧
        bornMass σ N * sc N ≤ 2 ∧
        1 / 2 ≤ smoothBornMass σ (xseq N) * sc N ∧
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') ≤ 1 := by
      filter_upwards [
        eventually_ge_atTop 2,
        hV_lim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
        hV_sm_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hmaj_lim.eventually (Iic_mem_nhds zero_lt_one)] with N h1 h2 h3 h4
      exact ⟨h1, h2.1, h2.2, h3, h4⟩
    rw [Filter.eventually_atTop] at hev_N
    obtain ⟨N_den, hN_den⟩ := hev_N
    let head_cap : ℕ → ℝ := fun N =>
      (xseq N) ^ α * (1 + ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2)) /
        ‖smoothPrimeSum s₀ (xseq N)‖)
    set C_all : ℝ := 25 + ∑ k ∈ Finset.range N_den, head_cap k
    refine ⟨fun _ => 0, 0, 0, C_all, le_rfl,
      by dsimp only [C_all]
         have hnn : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
           dsimp only [head_cap]
           have hx_nn : 0 ≤ xseq k := by dsimp only [xseq]; positivity
           positivity
         linarith only [hnn],
      continuousOn_const, fun _ _ => by simp, fun N t ht_mem => ?_⟩
    by_cases hN_ge : N_den ≤ N
    · obtain ⟨_, hV_lo, hV_hi, hVsm_lo, hmaj_le1⟩ := hN_den N hN_ge
      have hx4 : 4 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
      have hx2 : 2 ≤ xseq N := by linarith only [hx4]
      have hx1 : 1 < xseq N := by linarith only [hx4]
      have hx_pos : 0 < xseq N := by linarith only [hx4]
      have hlogx_ge1 : 1 ≤ Real.log (xseq N) := by
        have hexp4 : Real.exp 1 ≤ xseq N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4; rwa [Real.log_exp] at h
      have hsc_pos : 0 < sc N :=
        div_pos (mul_pos ha0 (lt_of_lt_of_le zero_lt_one hlogx_ge1)) (Real.rpow_pos_of_pos hx_pos a)
      have hrem_z : ∀ z : ℂ, z.re = 2 * σ → ‖z‖ ≤ S_max →
          (xseq N) ^ α *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) * (_root_.RHTower.thetaError (xseq N) : ℂ) -
              ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel z u‖ * sc N ≤ 1 := by
        intro z hz_re hz_norm
        have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ)‖ ≤ K_e * (xseq N) ^ p := by
          rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
            Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
          have h1 : (xseq N) ^ a / Real.log (xseq N) * |_root_.RHTower.thetaError (xseq N)| ≤
              (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left (htheta_err (xseq N) hx2) (by positivity)
          have h2 : (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
              K_e * (xseq N) ^ p / Real.log (xseq N) := by
            rw [show (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
                K_e * ((xseq N) ^ a * (xseq N) ^ (θ - 1)) / Real.log (xseq N) by ring,
              ← Real.rpow_add hx_pos, show a + (θ - 1) = p by linarith only [ha_def, hp_def]]
          exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
        have hS_nn : 0 ≤ S_max := add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hT_abs_nn)
        have hbnd2 : ‖∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
            _root_.RHTower.primeCpowAbelKernel z u‖ ≤ C_ker * (xseq N) ^ p := by
          have hI_int := _root_.RHTower.intervalIntegrable_thetaError_mul_primeCpowAbelKernel z hx2
          have hI_maj : IntervalIntegrable
              (fun u : ℝ => (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * u ^ (p - 1))
              volume 2 (xseq N) :=
            ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_int.norm hI_maj fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have he := htheta_err u hu.1
              have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu.1
              have hlg : u ^ (-z.re) / Real.log u ≤ u ^ (-z.re) / Real.log 2 :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos
                  (Real.log_le_log zero_lt_two hu.1)
              have hCz : ‖z‖ + 1 / Real.log 2 ≤ S_max + 1 / Real.log 2 := by linarith only [hz_norm]
              calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
                  ≤ (K_e * u ^ (θ - 1)) * ((S_max + 1 / Real.log 2) * (u ^ (-z.re) / Real.log 2)) :=
                    mul_le_mul he
                      (hK.trans (mul_le_mul hCz hlg
                        (div_nonneg (Real.rpow_nonneg hu_pos.le _)
                          (Real.log_pos (by linarith only [hu.1])).le)
                        (add_nonneg hS_nn (div_nonneg zero_le_one hlog2_pos.le))))
                      (norm_nonneg _)
                      (mul_nonneg hK_pos.le (Real.rpow_nonneg hu_pos.le _))
                _ = (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * (u ^ (θ - 1) * u ^ (-z.re)) := by ring
                _ = (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * u ^ (p - 1) := by
                    rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hz_re, hp_def])
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (p - 1)) ≤ (xseq N) ^ p / p := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ p / p) (u ^ (p - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')).div_const p).congr_deriv
                (mul_div_cancel_left₀ _ hp_pos.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ p / p := div_nonneg (Real.rpow_nonneg zero_le_two p) hp_pos.le
            linarith only [h2_nn]
          exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int (by positivity)).trans_eq (by
            dsimp only [C_ker]; ring))
        have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ) -
            ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ ≤ (K_e + C_ker) * (xseq N) ^ p :=
          (norm_sub_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
        have hpow_id : (xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a =
            (1 / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
          rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
            ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; linarith only [hp_def, ha_def, hε'_def]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) hsc_pos.le).trans ?_
        refine (le_of_eq ?_).trans hmaj_le1
        dsimp only [sc, K_tot]
        calc (xseq N) ^ α * ((K_e + C_ker) * (xseq N) ^ p) * (a * Real.log (xseq N) / (xseq N) ^ a)
            = a * (K_e + C_ker) * Real.log (xseq N) * ((xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a) := by ring
          _ = a * (K_e + C_ker) * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
              rw [hpow_id]; ring
      obtain ⟨hid_U, hid_V⟩ := primeSum_sub_smoothPrimeSum_eq_abel_local (σ := σ) (t := t) k₀ (N := N) hσ0 hσ1
      set U_N : ℂ := (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) * (sc N : ℂ)
      set U_sm : ℂ := smoothPrimeSum (s_fn t) (xseq N) * (sc N : ℂ)
      set V_N : ℂ := (bornMass σ N : ℂ) * (sc N : ℂ)
      set V_sm : ℂ := smoothPrimeSum s₀ (xseq N) * (sc N : ℂ)
      have hs_re : (s_fn t).re = 2 * σ := by
        simp only [s_fn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero]; ring
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      have hs0_norm : ‖s₀‖ ≤ S_max := by
        dsimp only [s₀, S_max]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ |(k₀ : ℝ)| * T_abs := mul_nonneg (abs_nonneg _) hT_abs_nn
        linarith only [this]
      have hU_b : (xseq N) ^ α * ‖U_N - U_sm‖ ≤ 1 := by
        dsimp only [U_N, U_sm]
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        rw [show xseq N = ((N + 2 : ℕ) : ℝ) from rfl, hid_U]
        exact hrem_z (s_fn t) hs_re (hs_norm_le t ht_mem)
      have hV_b : (xseq N) ^ α * ‖V_N - V_sm‖ ≤ 1 := by
        dsimp only [V_N, V_sm]
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        rw [show xseq N = ((N + 2 : ℕ) : ℝ) from rfl, hid_V]
        exact hrem_z s₀ hs0_re hs0_norm
      have hVN_norm : 1 / 2 ≤ ‖V_N‖ ∧ ‖V_N‖ ≤ 2 := by
        have hbm_nn : 0 ≤ bornMass σ N := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        dsimp only [V_N]
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hbm_nn hsc_pos.le)]
        exact ⟨hV_lo, hV_hi⟩
      have hVsm_norm : 1 / 2 ≤ ‖V_sm‖ := by
        dsimp only [V_sm, s₀]
        rw [← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hVsm_lo])]
        exact hVsm_lo
      have hUN_le_VN : ‖U_N‖ ≤ ‖V_N‖ := by
        dsimp only [U_N, V_N]; rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [bornMass, Complex.ofReal_sum]
        refine (norm_sum_le _ _).trans ?_
        have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
          Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hVN_ne : V_N ≠ 0 := fun h => by rw [h, norm_zero] at hVN_norm; linarith only [hVN_norm.1]
      have hVsm_ne : V_sm ≠ 0 := fun h => by rw [h, norm_zero] at hVsm_norm; linarith only [hVsm_norm]
      have hbc_q : bornCoefficient σ t k₀ N = U_N / V_N := by
        rw [bornCoefficient_eq_sum]; dsimp only [U_N, V_N]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hrn_q : renormSmoothBornCoefficient 0 0 σ t k₀ N = U_sm / V_sm := by
        rw [renormSmoothBornCoefficient, add_zero, Complex.ofReal_zero, add_zero]
        dsimp only [U_sm, V_sm, s_fn, s₀, xseq]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hquot : U_N / V_N - U_sm / V_sm =
          ((U_N - U_sm) * V_N - U_N * (V_N - V_sm)) / (V_N * V_sm) := by
        field_simp [hVN_ne, hVsm_ne]; ring
      rw [hbc_q, hrn_q, hquot, norm_div, norm_mul, mul_div_assoc']
      have hnum_le : (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤ 4 := by
        have ht1' : ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤
            ‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖ := by
          have h := norm_sub_le ((U_N - U_sm) * V_N) (U_N * (V_N - V_sm))
          rwa [norm_mul (U_N - U_sm) V_N, norm_mul U_N (V_N - V_sm)] at h
        have hp1 : ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ ≤ 1 * 2 :=
          mul_le_mul hU_b hVN_norm.2 (norm_nonneg _) zero_le_one
        have hp2 : ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) ≤ 2 * 1 :=
          mul_le_mul (hUN_le_VN.trans hVN_norm.2) hV_b (by positivity) zero_le_two
        calc (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖
            ≤ (xseq N) ^ α * (‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖) :=
              mul_le_mul_of_nonneg_left ht1' (Real.rpow_nonneg hx_pos.le α)
          _ = ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ + ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) := by ring
          _ ≤ 4 := by linarith only [hp1, hp2]
      have hden_ge : 1 / 4 ≤ ‖V_N‖ * ‖V_sm‖ := by nlinarith only [hVN_norm.1, hVsm_norm]
      have h16 : ((xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖) / (‖V_N‖ * ‖V_sm‖) ≤ 16 := by
        calc _ ≤ 4 / (1 / 4) :=
              (div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
                (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
          _ = 16 := by norm_num
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
        dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
        positivity
      dsimp only [C_all]
      linarith only [h16, hnn_sum]
    · have hmem : N ∈ Finset.range N_den := Finset.mem_range.mpr (Nat.lt_of_not_ge hN_ge)
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hx_pos : 0 < xseq N := by linarith only [hx2]
      have hbc_le1 : ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
        rw [bornCoefficient_eq_sum, norm_div]
        have hbm_pos : 0 < bornMass σ N := by
          apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
        rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
        refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
        rw [bornMass]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h; simp [s_fn] at hr; linarith only [hr, hσ1]
      have hsp_le : ‖smoothPrimeSum (s_fn t) (xseq N)‖ ≤
          (2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) := by
        rw [smoothPrimeSum_eq_two_add_integral_local hs_ne1 hx2]
        have h1s_re : (1 - s_fn t).re = a := by simp [s_fn, ha_def]
        have ht1' : ‖(2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a / Real.log 2 := by
          rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_pos one_lt_two).le]
        have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
            volume 2 (xseq N) := _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
        have hI_r : IntervalIntegrable (fun u : ℝ => (1 / Real.log 2) * u ^ (a - 1)) volume 2 (xseq N) :=
          ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
        have ht2' : ‖∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)‖ ≤
            (xseq N) ^ a / (a * Real.log 2) := by
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              have hs_re : (-s_fn t).re = a - 1 := by
                linarith only [h1s_re, show (-s_fn t).re = (1 - s_fn t).re - 1 by simp]
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_pos (by linarith only [hu.1])).le, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
                (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu.1))
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (a - 1)) ≤ (xseq N) ^ a / a := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ a / a) (u ^ (a - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')).div_const a).congr_deriv
                (mul_div_cancel_left₀ _ ha0.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ a / a := div_nonneg (Real.rpow_nonneg zero_le_two a) ha0.le
            linarith only [h2_nn]
          exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int
            (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)).trans_eq (by ring))
        have hc_tri := norm_add_le
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))
          (∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
        rw [ht1'] at hc_tri
        linarith only [hc_tri, ht2']
      have hrn_le : ‖renormSmoothBornCoefficient 0 0 σ t k₀ N‖ ≤
          ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2)) / ‖smoothPrimeSum s₀ (xseq N)‖ := by
        rw [renormSmoothBornCoefficient, add_zero, Complex.ofReal_zero, add_zero, norm_div]
        exact div_le_div_of_nonneg_right hsp_le (norm_nonneg _)
      have htot_N : (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient 0 0 σ t k₀ N‖ ≤ head_cap N := by
        dsimp only [head_cap]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hbc_le1 hrn_le))
          (Real.rpow_nonneg hx_pos.le α)
      have hle_sum : head_cap N ≤ ∑ k ∈ Finset.range N_den, head_cap k :=
        Finset.single_le_sum (f := head_cap) (fun k _ => by
          dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
          positivity) hmem
      dsimp only [C_all]
      linarith only [htot_N, hle_sum]
  · replace h2σ : _root_.RHTower.zeroReSup < 2 * σ := not_le.mp h2σ
    let c₁ : ℝ → ℂ := fun t => -abelErrorIntegral (s_fn t)
    set c₀ : ℝ := -(abelErrorIntegral s₀).re
    have hc₁_cont : ContinuousOn c₁ (Set.Icc t₁ t₂) := by
      have hs_cont : Continuous s_fn := by fun_prop
      have hmaps : Set.MapsTo s_fn (Set.Icc t₁ t₂) {z : ℂ | _root_.RHTower.zeroReSup < z.re} := by
        intro t _
        change _root_.RHTower.zeroReSup < (s_fn t).re
        rw [show (s_fn t).re = 2 * σ by simp [s_fn]]
        exact h2σ
      exact (differentiableOn_abelErrorIntegral.continuousOn.comp hs_cont.continuousOn hmaps).neg
    set m₁ : ℝ := min (2 * σ) (1 - α) with hm₁_def
    have hm1_gt : _root_.RHTower.zeroReSup < m₁ :=
      lt_min h2σ (by linarith only [hα_lt_sup])
    set θ : ℝ := (_root_.RHTower.zeroReSup + m₁) / 2 with hθ_def
    have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hm1_gt]
    have hθ_lt_2σ : θ < 2 * σ := by
      have hm_le : m₁ ≤ 2 * σ := min_le_left _ _
      linarith only [hθ_def, hm1_gt, hm_le]
    have hα_lt_1θ : α < 1 - θ := by
      have hm_le : m₁ ≤ 1 - α := min_le_right _ _
      linarith only [hθ_def, hm1_gt, hm_le]
    set ε' : ℝ := ((1 - θ) - α) / 2 with hε'_def
    have hε'_pos : 0 < ε' := by linarith only [hε'_def, hα_lt_1θ]
    obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_local hθ_gt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set M_unif : ℝ := K_e * (S_max + 1 / Real.log 2) / (Real.log 2 * (2 * σ - θ))
    have hS_nn : 0 ≤ S_max := add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hT_abs_nn)
    have hM_unif_pos : 0 < M_unif := by
      dsimp only [M_unif]
      have : 0 < 2 * σ - θ := sub_pos.mpr hθ_lt_2σ
      positivity
    set B : ℝ := M_unif * (2 : ℝ) ^ (θ - 2 * σ)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hc₁B : ∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B := by
      intro t ht_mem
      have hs_re : (s_fn t).re = 2 * σ := by simp [s_fn]
      obtain ⟨_, htail⟩ := abelError_tail_bound_with_Ke_local hK_pos htheta_err
        (by rw [hs_re]; exact hθ_lt_2σ : θ < (s_fn t).re)
      have hb2 := htail 2 le_rfl
      rw [intervalIntegral.integral_same, sub_zero, hs_re] at hb2
      dsimp only [c₁, B, M_unif]
      rw [norm_neg]
      refine hb2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hs_norm_le t ht_mem]) hK_pos.le)
        (mul_pos hlog2_pos (sub_pos.mpr hθ_lt_2σ)).le
    have hc0_eq : (c₀ : ℂ) = -abelErrorIntegral s₀ := by
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      obtain ⟨hint_s0, _⟩ := abelError_tail_bound_with_Ke_local hK_pos htheta_err
        (by rw [hs0_re]; exact hθ_lt_2σ : θ < s₀.re)
      have him_eq : (abelErrorIntegral s₀).im =
          ∫ u in Ioi (2 : ℝ),
            ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im :=
        (Complex.imCLM.integral_comp_comm hint_s0).symm
      have him_ae : (fun u : ℝ =>
          ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im) =ᶠ[ae (volume.restrict (Ioi (2 : ℝ)))]
          fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := by have hu2 : 2 < u := hu; linarith only [hu2]
        have hc : (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u =
            ((_root_.RHTower.thetaError u *
              (-2 * σ * (u ^ (-(2 * σ)) / Real.log u) - u ^ (-(2 * σ)) / (Real.log u) ^ 2) : ℝ) : ℂ) := by
          dsimp only [s₀, _root_.RHTower.primeCpowAbelKernel]
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu_pos.le]
          push_cast; ring
        rw [hc, Complex.ofReal_im]
      have hc0_im : (abelErrorIntegral s₀).im = 0 := by
        rw [him_eq, integral_congr_ae him_ae, integral_zero]
      dsimp only [c₀]
      apply Complex.ext
      · simp
      · simp [hc0_im]
    set p : ℝ := θ - 2 * σ with hp_def
    set K_tot : ℝ := a * (K_e + M_unif)
    have hmaj_lim : Tendsto (fun N : ℕ =>
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε')) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
      have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
      have hm := h1.mul h2; rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    have hV_lim : Tendsto (fun N : ℕ => bornMass σ N * sc N) atTop (𝓝 1) := by
      have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
      refine hm.congr fun N => ?_
      dsimp only [Function.comp_apply, xseq, sc]
      have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
      rw [powerMass, hcut, bornMass, mul_div_assoc]
      congr 1; exact Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    have hV_sm_lim : Tendsto (fun N : ℕ => (smoothBornMass σ (xseq N) + c₀) * sc N) atTop (𝓝 1) :=
      (smoothBornMass_add_const_asymptotic_local c₀ hσ0 hσ1).comp hx_top
    have hev_N : ∀ᶠ N : ℕ in atTop,
        2 ≤ N ∧
        1 / 2 ≤ bornMass σ N * sc N ∧
        bornMass σ N * sc N ≤ 2 ∧
        1 / 2 ≤ (smoothBornMass σ (xseq N) + c₀) * sc N ∧
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') ≤ 1 := by
      filter_upwards [
        eventually_ge_atTop 2,
        hV_lim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
        hV_sm_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hmaj_lim.eventually (Iic_mem_nhds zero_lt_one)] with N h1 h2 h3 h4
      exact ⟨h1, h2.1, h2.2, h3, h4⟩
    rw [Filter.eventually_atTop] at hev_N
    obtain ⟨N_den, hN_den⟩ := hev_N
    let head_cap : ℕ → ℝ := fun N =>
      (xseq N) ^ α * (1 + ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B) /
        ‖smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)‖)
    set C_all : ℝ := 25 + ∑ k ∈ Finset.range N_den, head_cap k
    refine ⟨c₁, c₀, B, C_all, hB_nn,
      by dsimp only [C_all]
         have hnn : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
           dsimp only [head_cap]
           have hx_nn : 0 ≤ xseq k := by dsimp only [xseq]; positivity
           positivity
         linarith only [hnn],
      hc₁_cont, hc₁B, fun N t ht_mem => ?_⟩
    by_cases hN_ge : N_den ≤ N
    · obtain ⟨_, hV_lo, hV_hi, hVsm_lo, hmaj_le1⟩ := hN_den N hN_ge
      have hx4 : 4 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
      have hx2 : 2 ≤ xseq N := by linarith only [hx4]
      have hx1 : 1 < xseq N := by linarith only [hx4]
      have hx_pos : 0 < xseq N := by linarith only [hx4]
      have hlogx_ge1 : 1 ≤ Real.log (xseq N) := by
        have hexp4 : Real.exp 1 ≤ xseq N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4; rwa [Real.log_exp] at h
      have hsc_pos : 0 < sc N :=
        div_pos (mul_pos ha0 (lt_of_lt_of_le zero_lt_one hlogx_ge1)) (Real.rpow_pos_of_pos hx_pos a)
      have hrem_z : ∀ z : ℂ, z.re = 2 * σ → ‖z‖ ≤ S_max →
          (xseq N) ^ α *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) * (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral z -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel z u)‖ * sc N ≤ 1 := by
        intro z hz_re hz_norm
        have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ)‖ ≤ K_e * (xseq N) ^ p := by
          rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
            Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
          have h1 : (xseq N) ^ a / Real.log (xseq N) * |_root_.RHTower.thetaError (xseq N)| ≤
              (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left (htheta_err (xseq N) hx2) (by positivity)
          have h2 : (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
              K_e * (xseq N) ^ p / Real.log (xseq N) := by
            rw [show (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
                K_e * ((xseq N) ^ a * (xseq N) ^ (θ - 1)) / Real.log (xseq N) by ring,
              ← Real.rpow_add hx_pos, show a + (θ - 1) = p by linarith only [ha_def, hp_def]]
          exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
        obtain ⟨_, htail⟩ := abelError_tail_bound_with_Ke_local hK_pos htheta_err
          (by rw [hz_re]; exact hθ_lt_2σ : θ < z.re)
        have hbnd2 : ‖abelErrorIntegral z -
            ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ ≤ M_unif * (xseq N) ^ p := by
          have hb := htail (xseq N) hx2
          rw [hz_re, ← hp_def] at hb
          refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le p))
          dsimp only [M_unif]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hz_norm]) hK_pos.le)
            (mul_pos hlog2_pos (sub_pos.mpr hθ_lt_2σ)).le
        have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ) +
            (abelErrorIntegral z -
              ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel z u)‖ ≤ (K_e + M_unif) * (xseq N) ^ p :=
          (norm_add_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
        have hpow_id : (xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a =
            (1 / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
          rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
            ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; linarith only [hp_def, ha_def, hε'_def]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) hsc_pos.le).trans ?_
        refine (le_of_eq ?_).trans hmaj_le1
        dsimp only [sc, K_tot]
        calc (xseq N) ^ α * ((K_e + M_unif) * (xseq N) ^ p) * (a * Real.log (xseq N) / (xseq N) ^ a)
            = a * (K_e + M_unif) * Real.log (xseq N) * ((xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a) := by ring
          _ = a * (K_e + M_unif) * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
              rw [hpow_id]; ring
      obtain ⟨hid_U, hid_V⟩ := primeSum_sub_smoothPrimeSum_eq_abel_local (σ := σ) (t := t) k₀ (N := N) hσ0 hσ1
      set U_N : ℂ := (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) * (sc N : ℂ)
      set U_sm : ℂ := (smoothPrimeSum (s_fn t) (xseq N) + c₁ t) * (sc N : ℂ)
      set V_N : ℂ := (bornMass σ N : ℂ) * (sc N : ℂ)
      set V_sm : ℂ := (smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)) * (sc N : ℂ)
      have hs_re : (s_fn t).re = 2 * σ := by
        simp only [s_fn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero]; ring
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      have hs0_norm : ‖s₀‖ ≤ S_max := by
        dsimp only [s₀, S_max]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ |(k₀ : ℝ)| * T_abs := mul_nonneg (abs_nonneg _) hT_abs_nn
        linarith only [this]
      have hU_b : (xseq N) ^ α * ‖U_N - U_sm‖ ≤ 1 := by
        dsimp only [U_N, U_sm, c₁]
        have hid' : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) -
            (smoothPrimeSum (s_fn t) (xseq N) + -abelErrorIntegral (s_fn t)) =
            _root_.RHTower.primeCpowAbelPrimitive (s_fn t) (xseq N) *
              (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral (s_fn t) -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel (s_fn t) u) := by
          have hsub_add : ∀ A B C : ℂ, A - (B + -C) = (A - B) + C := fun _ _ _ => by abel
          rw [hsub_add]
          dsimp only [s_fn, xseq]
          rw [hid_U]; abel
        rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        exact hrem_z (s_fn t) hs_re (hs_norm_le t ht_mem)
      have hV_b : (xseq N) ^ α * ‖V_N - V_sm‖ ≤ 1 := by
        dsimp only [V_N, V_sm]
        rw [hc0_eq]
        have hid' : (bornMass σ N : ℂ) - (smoothPrimeSum s₀ (xseq N) + -abelErrorIntegral s₀) =
            _root_.RHTower.primeCpowAbelPrimitive s₀ (xseq N) *
              (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral s₀ -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel s₀ u) := by
          have hsub_add : ∀ A B C : ℂ, A - (B + -C) = (A - B) + C := fun _ _ _ => by abel
          rw [hsub_add]
          dsimp only [xseq]
          rw [hid_V]; abel
        rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        exact hrem_z s₀ hs0_re hs0_norm
      have hVN_norm : 1 / 2 ≤ ‖V_N‖ ∧ ‖V_N‖ ≤ 2 := by
        have hbm_nn : 0 ≤ bornMass σ N := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        dsimp only [V_N]
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hbm_nn hsc_pos.le)]
        exact ⟨hV_lo, hV_hi⟩
      have hVsm_norm : 1 / 2 ≤ ‖V_sm‖ := by
        dsimp only [V_sm, s₀]
        rw [← (ofReal_smoothBornMass_eq_local hσ1 hx2).1, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith only [hVsm_lo])]
        exact hVsm_lo
      have hUN_le_VN : ‖U_N‖ ≤ ‖V_N‖ := by
        dsimp only [U_N, V_N]; rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [bornMass, Complex.ofReal_sum]
        refine (norm_sum_le _ _).trans ?_
        have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
          Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hVN_ne : V_N ≠ 0 := fun h => by rw [h, norm_zero] at hVN_norm; linarith only [hVN_norm.1]
      have hVsm_ne : V_sm ≠ 0 := fun h => by rw [h, norm_zero] at hVsm_norm; linarith only [hVsm_norm]
      have hbc_q : bornCoefficient σ t k₀ N = U_N / V_N := by
        rw [bornCoefficient_eq_sum]; dsimp only [U_N, V_N]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hrn_q : renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N = U_sm / V_sm := by
        rw [renormSmoothBornCoefficient]
        dsimp only [U_sm, V_sm, s_fn, s₀, xseq]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hquot : U_N / V_N - U_sm / V_sm =
          ((U_N - U_sm) * V_N - U_N * (V_N - V_sm)) / (V_N * V_sm) := by
        field_simp [hVN_ne, hVsm_ne]; ring
      rw [hbc_q, hrn_q, hquot, norm_div, norm_mul, mul_div_assoc']
      have hnum_le : (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤ 4 := by
        have ht1' : ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤
            ‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖ := by
          have h := norm_sub_le ((U_N - U_sm) * V_N) (U_N * (V_N - V_sm))
          rwa [norm_mul (U_N - U_sm) V_N, norm_mul U_N (V_N - V_sm)] at h
        have hp1 : ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ ≤ 1 * 2 :=
          mul_le_mul hU_b hVN_norm.2 (norm_nonneg _) zero_le_one
        have hp2 : ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) ≤ 2 * 1 :=
          mul_le_mul (hUN_le_VN.trans hVN_norm.2) hV_b (by positivity) zero_le_two
        calc (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖
            ≤ (xseq N) ^ α * (‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖) :=
              mul_le_mul_of_nonneg_left ht1' (Real.rpow_nonneg hx_pos.le α)
          _ = ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ + ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) := by ring
          _ ≤ 4 := by linarith only [hp1, hp2]
      have hden_ge : 1 / 4 ≤ ‖V_N‖ * ‖V_sm‖ := by nlinarith only [hVN_norm.1, hVsm_norm]
      have h16 : ((xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖) / (‖V_N‖ * ‖V_sm‖) ≤ 16 := by
        calc _ ≤ 4 / (1 / 4) :=
              (div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
                (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
          _ = 16 := by norm_num
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
        dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
        positivity
      dsimp only [C_all]
      linarith only [h16, hnn_sum]
    · have hmem : N ∈ Finset.range N_den := Finset.mem_range.mpr (Nat.lt_of_not_ge hN_ge)
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hx_pos : 0 < xseq N := by linarith only [hx2]
      have hbc_le1 : ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
        rw [bornCoefficient_eq_sum, norm_div]
        have hbm_pos : 0 < bornMass σ N := by
          apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
        rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
        refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
        rw [bornMass]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h; simp [s_fn] at hr; linarith only [hr, hσ1]
      have hsp_le : ‖smoothPrimeSum (s_fn t) (xseq N) + c₁ t‖ ≤
          (2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B := by
        rw [smoothPrimeSum_eq_two_add_integral_local hs_ne1 hx2]
        have h1s_re : (1 - s_fn t).re = a := by simp [s_fn, ha_def]
        have ht1' : ‖(2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a / Real.log 2 := by
          rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_pos one_lt_two).le]
        have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
            volume 2 (xseq N) := _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
        have hI_r : IntervalIntegrable (fun u : ℝ => (1 / Real.log 2) * u ^ (a - 1)) volume 2 (xseq N) :=
          ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
        have ht2' : ‖∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)‖ ≤
            (xseq N) ^ a / (a * Real.log 2) := by
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              have hs_re : (-s_fn t).re = a - 1 := by
                linarith only [h1s_re, show (-s_fn t).re = (1 - s_fn t).re - 1 by simp]
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_pos (by linarith only [hu.1])).le, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
                (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu.1))
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (a - 1)) ≤ (xseq N) ^ a / a := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ a / a) (u ^ (a - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')).div_const a).congr_deriv
                (mul_div_cancel_left₀ _ ha0.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ a / a := div_nonneg (Real.rpow_nonneg zero_le_two a) ha0.le
            linarith only [h2_nn]
          exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int
            (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)).trans_eq (by ring))
        have hc_tri := norm_add_le
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ) +
            ∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) (c₁ t)
        have hc_tri2 := norm_add_le
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))
          (∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
        rw [ht1'] at hc_tri2
        have hc1_le := hc₁B t ht_mem
        linarith only [hc_tri, hc_tri2, ht2', hc1_le]
      have hrn_le : ‖renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤
          ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B) /
            ‖smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)‖ := by
        rw [renormSmoothBornCoefficient, norm_div]
        exact div_le_div_of_nonneg_right hsp_le (norm_nonneg _)
      have htot_N : (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤ head_cap N := by
        dsimp only [head_cap]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hbc_le1 hrn_le))
          (Real.rpow_nonneg hx_pos.le α)
      have hle_sum : head_cap N ≤ ∑ k ∈ Finset.range N_den, head_cap k :=
        Finset.single_le_sum (f := head_cap) (fun k _ => by
          dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
          positivity) hmem
      dsimp only [C_all]
      linarith only [htot_N, hle_sum]

/-- **`SmoothWavepacketClockWidthReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth` on
`[0, 1 / 2)` (`t₁ < t₂`, `0 ∉ [t₁, t₂]`, `k₀ ≠ 0`):**
finite-order `C^r` smooth-wavepacket power decay on any fixed compact clock window avoiding `0`
reads the exact global zero width `zetaZeroWidth`. -/
theorem isRuler_smoothWavepacketClockWidthReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth
      (Ico 0 (1 / 2)) (SmoothWavepacketClockWidthReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hc_ge : 1 / 2 ≤ 1 / 2 + β := by linarith only [hβ0]
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hc_ge]
  exact ⟨smoothWavepacketClockWidthReading_of_zeroReSup_le hσ0 hσ1 ht k₀,
    zeroReSup_le_one_sub_of_smoothWavepacket hσ0 hσ1 ht h0 hk₀ hβ0 hβ_half⟩

/-- **`DistributionalClockWidthReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth` on
`[0, 1 / 2)` (`t₁ < t₂`, `0 ∉ [t₁, t₂]`, `k₀ ≠ 0`):**
even purely distributional `O_φ((N + 2)^{-α})` smooth-wavepacket decay on `[t₁, t₂] ⊂ ℝ \ {0}`
measures the exact global zero width `zetaZeroWidth`. -/
theorem isRuler_distributionalClockWidthReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth
      (Ico 0 (1 / 2)) (DistributionalClockWidthReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hc_ge : 1 / 2 ≤ 1 / 2 + β := by linarith only [hβ0]
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hc_ge]
  exact ⟨fun hsup => smoothWavepacket_imp_distributional ht.le k₀ β
      (smoothWavepacketClockWidthReading_of_zeroReSup_le hσ0 hσ1 ht k₀ hsup),
    zeroReSup_le_one_sub_of_distributionalClock hσ0 hσ1 ht h0 hk₀ hβ0 hβ_half⟩

/-- **`SmoothWavepacketClockWidthReading` at `β = 0` (`∀ 0 < α < 1 / 2`) is unconditionally
equivalent to `RiemannHypothesis`.** -/
theorem smoothWavepacketClockWidthReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  rw [← boundedClockL1WidthReading_zero_iff_riemannHypothesis hσ0 hσ1 ht h0 hk₀]
  exact (isRuler_smoothWavepacketClockWidthReading hσ0 hσ1 ht h0 hk₀).congr
    (isRuler_boundedClockL1WidthReading hσ0 hσ1 ht h0 hk₀) ⟨le_rfl, by norm_num⟩

/-- **`DistributionalClockWidthReading` at `β = 0` (`∀ 0 < α < 1 / 2`) is unconditionally
equivalent to `RiemannHypothesis`.** -/
theorem distributionalClockWidthReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    DistributionalClockWidthReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  rw [← boundedClockL1WidthReading_zero_iff_riemannHypothesis hσ0 hσ1 ht h0 hk₀]
  exact (isRuler_distributionalClockWidthReading hσ0 hσ1 ht h0 hk₀).congr
    (isRuler_boundedClockL1WidthReading hσ0 hσ1 ht h0 hk₀) ⟨le_rfl, by norm_num⟩

/-- **Unconditional Stage-2 seed (`β = 59987 / 160000`, i.e. `∀ 0 < α < 20013 / 160000`) on
`SmoothWavepacketClockWidthReading`.** -/
theorem smoothWavepacketClockWidthReading_stage2_seed
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ (59987 / 160000) :=
  (isRuler_smoothWavepacketClockWidthReading hσ0 hσ1 ht h0 hk₀
    (59987 / 160000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_stage2_vertex

/-- **Unconditional Stage-2 seed (`β = 59987 / 160000`, i.e. `∀ 0 < α < 20013 / 160000`) on
`DistributionalClockWidthReading`.** -/
theorem distributionalClockWidthReading_stage2_seed
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    DistributionalClockWidthReading σ t₁ t₂ k₀ (59987 / 160000) :=
  (isRuler_distributionalClockWidthReading hσ0 hσ1 ht h0 hk₀
    (59987 / 160000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_stage2_vertex

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn


/-! ### Section 3: Vertical Phase-Blindness, Real-Axis Non-Zero Indistinguishability, and Excess-Vanishing Equivalence -/

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

section OccupationExcessDichotomy

open OccupationRefinement
open OccupationRefinement.ModeCapacities
open OccupationRefinement.PacketReadout
open OccupationRefinement.PacketCalibration
open OccupationRefinement.NormalizedTrace

/-- **Exact vertical phase-blindness of surviving homogeneous occupations:**
for every complex exponent `s : ℂ` and duration `t : Duration`, the surviving occupation profile
`EnergyTomography.surviving (homogeneous s) t` depends on `s` exclusively through `s.re`, and is
identically equal to `EnergyTomography.surviving (homogeneous (s.re : ℂ)) t`. -/
theorem surviving_homogeneous_eq_ofReal_re (s : ℂ) (t : Duration) :
    EnergyTomography.surviving (homogeneous s) t =
      EnergyTomography.surviving (homogeneous (s.re : ℂ)) t := by
  funext n
  apply Subtype.ext
  let u := emit t.val
  let v := survive t.val
  have hu : positive u := emit_pos t.property
  have hv : positive v := survive_pos t.val
  have hw_eq : ∀ a b : ℕ+,
      W (homogeneous s) (branch u v a.val b.val) =
        W (homogeneous (s.re : ℂ)) (branch u v a.val b.val) := by
    intro a b
    have hb_pos := branch_pos hu hv a b
    rw [weight_from_action _ hb_pos, weight_from_action _ hb_pos,
      ScheduledOdds.power_action, ScheduledOdds.power_action, Complex.ofReal_re]
  have hm_eq : LossChannel.mass (UniversalResponse.routing (homogeneous s).val u v) (1 * n) =
      LossChannel.mass (UniversalResponse.routing (homogeneous (s.re : ℂ)).val u v) (1 * n) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [raw_weight _ hu hv, raw_weight _ hu hv, hw_eq]
  change ‖device (homogeneous s) u v 1 n‖ ^ 2 =
    ‖device (homogeneous (s.re : ℂ)) u v 1 n‖ ^ 2
  rw [device_probability _ hu hv 1 n, device_probability _ hu hv 1 n, hw_eq, hm_eq]

/-- **Exact vertical invariance of `PolynomialReadout.excess`:**
every square-polynomial thermal energy excess `PolynomialReadout.excess b t Q s` is constant along
vertical lines `s = σ + i γ` (`excess b t Q s = excess b t Q (s.re : ℂ)`). -/
theorem excess_eq_ofReal_re (b : TraceTemperature) (t : Duration) (Q : Polynomial ℝ) (s : ℂ) :
    PolynomialReadout.excess b t Q s = PolynomialReadout.excess b t Q (s.re : ℂ) := by
  unfold PolynomialReadout.excess
  rw [surviving_homogeneous_eq_ofReal_re s t]

/-- **Real-axis non-zero obstruction for polynomial occupation excess:**
at every fixed temperature `b` and duration `t`, the universal polynomial readout `(Q, κ)` of
`PolynomialReadout.single_readout b t` satisfies for every off-line vertical line `σ ∈ (0, 1) \ {1 / 2}`
and every height `γ ∈ ℝ`:
1. the real anchor `σ ∈ ℝ` is unconditionally a **non-zero** of `riemannZeta` (`riemannZeta (σ : ℂ) ≠ 0`),
2. `σ + i γ` and `σ` have identical surviving occupation profiles and identical polynomial energy excess,
3. `|excess b t Q (σ + i γ)| = |excess b t Q σ| ≥ κ · min(1, |2σ - 1|) > 0`. -/
theorem real_strip_zeta_ne_zero_and_strict_excess_floor
    (b : TraceTemperature) (t : Duration) :
    ∃ (Q : Polynomial ℝ) (κ : ℝ), 0 < κ ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 1 → σ ≠ 1 / 2 → ∀ γ : ℝ,
        let s : ℂ := (σ : ℂ) + (γ : ℂ) * Complex.I
        riemannZeta (σ : ℂ) ≠ 0 ∧
        EnergyTomography.surviving (homogeneous s) t =
          EnergyTomography.surviving (homogeneous (σ : ℂ)) t ∧
        PolynomialReadout.excess b t Q s =
          PolynomialReadout.excess b t Q (σ : ℂ) ∧
        0 < κ * min 1 |2 * σ - 1| ∧
        κ * min 1 |2 * σ - 1| ≤ |PolynomialReadout.excess b t Q s| := by
  obtain ⟨Q, κ, hκ, _, hsr⟩ := PolynomialReadout.single_readout b t
  refine ⟨Q, κ, hκ, fun {σ} hσ0 hσ1 hne γ => ?_⟩
  intro s
  have hs_re : s.re = σ := by simp [s]
  have h2σ_pos : 0 < |2 * σ - 1| := abs_pos.mpr (by intro h0; apply hne; linarith only [h0])
  have hmin_pos : 0 < min 1 |2 * σ - 1| := lt_min zero_lt_one h2σ_pos
  have hlow := (hsr s).1
  have habs_rhs : |PolynomialReadout.side (2 * s.re) * PolynomialReadout.orientation t *
      PolynomialReadout.excess b t Q s| = |PolynomialReadout.excess b t Q s| := by
    rw [abs_mul, abs_mul, PolynomialReadout.abs_side, PolynomialReadout.abs_orientation,
      one_mul, one_mul]
  have hex_lb : κ * min 1 |2 * σ - 1| ≤ |PolynomialReadout.excess b t Q s| := by
    have h1 := hlow.trans (le_abs_self _)
    rwa [habs_rhs, hs_re] at h1
  refine ⟨_root_.RHTower.riemannZeta_real_strip_ne_zero hσ0 hσ1, ?_, ?_,
    mul_pos hκ hmin_pos, hex_lb⟩
  · simpa only [hs_re] using surviving_homogeneous_eq_ofReal_re s t
  · simpa only [hs_re] using excess_eq_ofReal_re b t Q s

/-- **No-go theorem for occupation-only zero detection (`no_occupation_predicate_separates_offLine_zeros`):**
no predicate `Pred` on time-indexed surviving occupation profiles `Duration → Population` can
distinguish a putative off-line zero `ρ` (`0 < Re ρ < 1`, `Re ρ ≠ 1 / 2`) from the unconditional
real-axis non-zero `Re ρ` (`riemannZeta (ρ.re : ℂ) ≠ 0`). -/
theorem no_occupation_predicate_separates_offLine_zeros
    (Pred : (Duration → EnergyTomography.Population) → Prop)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (ρ.re : ℂ) ≠ 0 ∧
      (Pred (EnergyTomography.surviving (homogeneous ρ)) ↔
        Pred (EnergyTomography.surviving (homogeneous (ρ.re : ℂ)))) := by
  refine ⟨_root_.RHTower.riemannZeta_real_strip_ne_zero h0 h1, ?_⟩
  have hfun : EnergyTomography.surviving (homogeneous ρ) =
      EnergyTomography.surviving (homogeneous (ρ.re : ℂ)) :=
    funext (surviving_homogeneous_eq_ofReal_re ρ)
  rw [hfun]

/-- **Pointwise equivalence on off-line strip points (`0 < Re s < 1`, `Re s ≠ 1 / 2`):**
for the universal polynomial readout `Q` of `PolynomialReadout.single_readout b t`, the implication
`riemannZeta s = 0 → excess b t Q s = 0` is unconditionally equivalent both to `riemannZeta s ≠ 0`
and (for every UV horizon `Λ > 0`) to `HasStrictPrimeGasWitness s hs0 Λ`. -/
theorem zeta_zero_forces_excess_zero_iff_zeta_ne_zero_and_strictWitness
    (b : TraceTemperature) (t : Duration) :
    ∃ Q : Polynomial ℝ,
      Q.eval (energy (ExactMomentTest.primeState t)) = 1 ∧
      ∀ {s : ℂ} (hs0 : 0 < s.re), s.re < 1 → s.re ≠ 1 / 2 →
        ((riemannZeta s = 0 → PolynomialReadout.excess b t Q s = 0) ↔ riemannZeta s ≠ 0) ∧
        ∀ {Λ : ℝ}, 0 < Λ →
          ((riemannZeta s = 0 → PolynomialReadout.excess b t Q s = 0) ↔
            HasStrictPrimeGasWitness s hs0 Λ) := by
  obtain ⟨Q, _, _, hQ1, hsr⟩ := PolynomialReadout.single_readout b t
  refine ⟨Q, hQ1, fun {s} hs0 hs1 hne => ?_⟩
  have hex_ne : PolynomialReadout.excess b t Q s ≠ 0 :=
    fun h0 => hne ((hsr s).2.mp h0)
  have hiff_nz : (riemannZeta s = 0 → PolynomialReadout.excess b t Q s = 0) ↔ riemannZeta s ≠ 0 :=
    ⟨fun himp hz => hex_ne (himp hz), fun hnz hz => absurd hz hnz⟩
  exact ⟨hiff_nz, fun {_Λ} hΛ => hiff_nz.trans (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).symm⟩

/-- **Global critical-strip equivalence (`forall_strip_zeta_zero_forces_excess_zero_iff_riemannHypothesis`):**
at any fixed temperature `b` and duration `t`, `ζ`-vanishing forcing `excess b t Q s = 0` across
`OpenStrip` for the universal polynomial readout `Q` is unconditionally equivalent to `RiemannHypothesis`. -/
theorem forall_strip_zeta_zero_forces_excess_zero_iff_riemannHypothesis
    (b : TraceTemperature) (t : Duration) :
    ∃ Q : Polynomial ℝ,
      Q.eval (energy (ExactMomentTest.primeState t)) = 1 ∧
      ((∀ s : OpenStrip, riemannZeta s.val = 0 → PolynomialReadout.excess b t Q s.val = 0) ↔
        RiemannHypothesis) := by
  obtain ⟨Q, _, _, hQ1, hsr⟩ := PolynomialReadout.single_readout b t
  refine ⟨Q, hQ1, ?_⟩
  constructor
  · intro hall
    apply _root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mpr
    intro z hhalf hone hz
    let s : OpenStrip := ⟨z, by linarith only [hhalf], hone⟩
    have hre_half : z.re = 1 / 2 := (hsr z).2.mp (hall s hz)
    exact hhalf.ne' hre_half
  · intro hrh s hz
    have hnot_triv : ¬ ∃ n : ℕ, s.val = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hpos := s.2.1
      rw [hn] at hpos
      norm_num [Complex.mul_re] at hpos
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : s.val ≠ 1 := fun h => by
      have ht := s.2.2; rw [h, Complex.one_re] at ht; exact ht.false
    exact (hsr s.val).2.mpr (hrh s.val hz hnot_triv hne1)

/-! ### Section 4: Unconditional Stage-2 + Height-`184` Strict Prime-Gas Witness and Excess-Discharge Upgrade -/

/-- **Unconditional Stage-2 + height-`184` strict Prime-Gas witness and excess-vanishing upgrade:**
across the entire union of the reflected Stage-2 left strip `0 < Re s < 20013 / 160000`, the
Stage-2 right strip `139987 / 160000 < Re s < 1`, and the off-line height band `|Im s| ≤ 184`
(`0 < Re s < 1`, `Re s ≠ 1 / 2`), `riemannZeta s ≠ 0`, `HasStrictPrimeGasWitness s hs0 Λ` holds for
every `Λ > 0`, and `riemannZeta s = 0 → excess b t P s = 0` holds unconditionally for all `(b, t, P)`. -/
theorem hasStrictPrimeGasWitness_and_excess_discharge_stage2_and_height184
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hne_half : s.re ≠ 1 / 2)
    (hreg : s.re < 20013 / 160000 ∨ 139987 / 160000 < s.re ∨ |s.im| ≤ 184) :
    riemannZeta s ≠ 0 ∧
      (∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ) ∧
      ∀ (b : TraceTemperature) (t : Duration) (P : Polynomial ℝ),
        riemannZeta s = 0 → PolynomialReadout.excess b t P s = 0 := by
  have hζ : riemannZeta s ≠ 0 := by
    rcases hreg with hleft | hright | him
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_stage2_vertex_left hs0 hleft
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_stage2_vertex_lt_re hright
    · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour hs0 hs1 hne_half him).1
  exact ⟨hζ,
    fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mpr hζ,
    fun _ _ _ hz => absurd hz hζ⟩

end OccupationExcessDichotomy

/-! ### Section 5: Coherent Affine Energy-Trace Differential Decomposition and Height-Uniform Multiple-Zero Nonvanishing Law -/

section CoherentAffineEnergyTrace

open scoped Topology
open OccupationRefinement.NormalizedTrace

/-- Individual odd-harmonic logarithmic shift summand
`log((2k + 2)/(2k + 1)) · (2k + 1)^{-s}` (`k ≥ 0`), arising after exact cancellation of all even
Dirichlet shells `(2k + 2)^{-s}` between `AdjacentEnergyFilter.entry X` and `pairedEtaCoreDerivativeSummand`. -/
def oddLogShiftTerm (s : ℂ) (k : ℕ) : ℂ :=
  (Real.log (((2 * k + 2 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) : ℂ) *
    (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Convergent odd-harmonic logarithmic shift series
`R₁(s) = ∑'_{k=0}^∞ log((2k + 2)/(2k + 1)) · (2k + 1)^{-s}` on `Re s > 0`. -/
def oddLogShiftSeries (s : ℂ) : ℂ :=
  ∑' k : ℕ, oddLogShiftTerm s k

private theorem entry_X_add_etaDeriv_eq_oddLogShiftTerm (s : ℂ) (k : ℕ) :
    AdjacentEnergyFilter.entry Polynomial.X s (Equiv.pnatEquivNat.symm k) +
      RiemannGaussian.pairedEtaCoreDerivativeSummand s k +
      (Real.log 2 : ℂ) * RiemannGaussian.pairedEtaCoreSummand s k =
      oddLogShiftTerm s k := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2k2_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  have hpnat_coe : (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  have henergy : energy (Equiv.pnatEquivNat.symm k) = Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [energy, hpnat_coe]
  have hpair : AdjacentEnergyFilter.pair s (Equiv.pnatEquivNat.symm k) =
      RiemannGaussian.pairedEtaCoreSummand s k := by
    rw [AdjacentEnergyFilter.pair, Equiv.apply_symm_apply, adjacentDifference_eq]
  have hlog2k2 : Real.log ((2 * k + 2 : ℕ) : ℝ) =
      Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [show ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.log_mul two_ne_zero hk1_pos.ne']
  rw [AdjacentEnergyFilter.entry, Polynomial.eval_X, henergy, hpair]
  unfold RiemannGaussian.pairedEtaCoreDerivativeSummand
    RiemannGaussian.pairedEtaCoreSummand oddLogShiftTerm
  rw [← Complex.ofReal_log h2k1_pos.le, ← Complex.ofReal_log h2k2_pos.le,
    Real.log_div h2k2_pos.ne' h2k1_pos.ne', hlog2k2]
  push_cast
  ring

/-- **Exact right-half-plane differential decomposition of `AdjacentEnergyFilter.trace X`:**
throughout `Re s > 0`, `s ≠ 1`, the coherent linear energy-moment trace satisfies
`trace X s = -(log 2) · riemannZeta s - (1 - 2 · 2^{-s}) · deriv riemannZeta s + oddLogShiftSeries s`,
with `Summable (oddLogShiftTerm s)`. -/
theorem adjacentEnergy_trace_X_eq_zeta_deriv_plus_shift
    (s : AdjacentEnergyFilter.Positive) (hs1 : s.val ≠ 1) :
    Summable (oddLogShiftTerm s.val) ∧
      AdjacentEnergyFilter.trace Polynomial.X s =
        -(Real.log 2 : ℂ) * riemannZeta s.val -
          (1 - 2 * (2 : ℂ) ^ (-s.val)) * deriv riemannZeta s.val +
          oddLogShiftSeries s.val := by
  have hs_entry : HasSum
      (fun k : ℕ => AdjacentEnergyFilter.entry Polynomial.X s.val (Equiv.pnatEquivNat.symm k))
      (AdjacentEnergyFilter.trace Polynomial.X s) := by
    rw [AdjacentEnergyFilter.trace_eq]
    exact Equiv.pnatEquivNat.symm.hasSum_iff.mpr
      (AdjacentEnergyFilter.entry_summable Polynomial.X s).hasSum
  have hs_deriv : HasSum
      (RiemannGaussian.pairedEtaCoreDerivativeSummand s.val)
      (deriv RiemannGaussian.pairedEtaCore s.val) :=
    RiemannGaussian.hasSum_pairedEtaCoreDerivativeSummand_deriv s.property
  have hs_eta : HasSum
      (fun k : ℕ => (Real.log 2 : ℂ) * RiemannGaussian.pairedEtaCoreSummand s.val k)
      ((Real.log 2 : ℂ) * RiemannGaussian.pairedEtaCore s.val) :=
    (RiemannGaussian.summable_pairedEtaCoreSummand s.property).hasSum.mul_left (Real.log 2 : ℂ)
  have hs_shift : HasSum (oddLogShiftTerm s.val)
      (AdjacentEnergyFilter.trace Polynomial.X s +
        deriv RiemannGaussian.pairedEtaCore s.val +
        (Real.log 2 : ℂ) * RiemannGaussian.pairedEtaCore s.val) :=
    ((hs_entry.add hs_deriv).add hs_eta).congr_fun
      (fun k => (entry_X_add_etaDeriv_eq_oddLogShiftTerm s.val k).symm)
  have hseries_eq : oddLogShiftSeries s.val =
      AdjacentEnergyFilter.trace Polynomial.X s +
        deriv RiemannGaussian.pairedEtaCore s.val +
        (Real.log 2 : ℂ) * RiemannGaussian.pairedEtaCore s.val :=
    hs_shift.tsum_eq
  -- Compute `deriv pairedEtaCore s.val` via `pairedEtaCore =ᶠ[𝓝 s.val] pairedEtaFactor * riemannZeta`.
  have hev_eta : RiemannGaussian.pairedEtaCore =ᶠ[𝓝 s.val]
      fun w : ℂ => RiemannGaussian.pairedEtaFactor w * riemannZeta w := by
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds s.property,
      isOpen_compl_singleton.mem_nhds hs1] with w hw_re hw_ne1
    exact RiemannGaussian.pairedEtaCore_eq_factor_riemannZeta_of_re_pos_of_ne_one hw_re hw_ne1
  have hderiv_prod : HasDerivAt
      (fun w : ℂ => RiemannGaussian.pairedEtaFactor w * riemannZeta w)
      ((2 * Complex.log 2 * (2 : ℂ) ^ (-s.val)) * riemannZeta s.val +
        RiemannGaussian.pairedEtaFactor s.val * deriv riemannZeta s.val) s.val :=
    (RiemannGaussian.hasDerivAt_pairedEtaFactor s.val).mul
      (differentiableAt_riemannZeta hs1).hasDerivAt
  have hderiv_eta : deriv RiemannGaussian.pairedEtaCore s.val =
      (2 * (Real.log 2 : ℂ) * (2 : ℂ) ^ (-s.val)) * riemannZeta s.val +
        (1 - 2 * (2 : ℂ) ^ (-s.val)) * deriv riemannZeta s.val := by
    rw [(hev_eta.hasDerivAt_iff.mpr hderiv_prod).deriv]
    unfold RiemannGaussian.pairedEtaFactor
    rw [show Complex.log 2 = (Real.log 2 : ℂ) by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log zero_le_two]]
  have heta_val : RiemannGaussian.pairedEtaCore s.val =
      (1 - 2 * (2 : ℂ) ^ (-s.val)) * riemannZeta s.val :=
    RiemannGaussian.pairedEtaCore_eq_factor_riemannZeta_of_re_pos_of_ne_one s.property hs1
  refine ⟨hs_shift.summable, ?_⟩
  rw [hseries_eq, hderiv_eta, heta_val]
  ring

private theorem adjacentEnergy_trace_affine_eq (c a : ℝ) (s : AdjacentEnergyFilter.Positive) :
    AdjacentEnergyFilter.trace (Polynomial.C c + Polynomial.C a * Polynomial.X) s =
      (c : ℂ) * AdjacentEnergyFilter.trace 1 s +
        (a : ℂ) * AdjacentEnergyFilter.trace Polynomial.X s := by
  simp only [AdjacentEnergyFilter.trace_eq]
  have h := ((AdjacentEnergyFilter.entry_summable 1 s).hasSum.mul_left (c : ℂ)).add
    ((AdjacentEnergyFilter.entry_summable Polynomial.X s).hasSum.mul_left (a : ℂ))
  refine (h.congr_fun fun n => ?_).tsum_eq
  simp only [AdjacentEnergyFilter.entry, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
  ring

/-- **Exact affine energy-trace formula at any critical-strip zero of `riemannZeta`:**
at every `ρ ∈ OpenStrip` with `riemannZeta ρ = 0` and every `c, a ∈ ℝ`,
`trace (C c + C a * X) ρ = a · (oddLogShiftSeries ρ - (1 - 2 · 2^{-ρ}) · deriv riemannZeta ρ)`. -/
theorem adjacentEnergy_trace_affine_eq_at_strip_zero
    (c a : ℝ) (ρ : OpenStrip) (hz : riemannZeta ρ.val = 0) :
    AdjacentEnergyFilter.trace (Polynomial.C c + Polynomial.C a * Polynomial.X) ⟨ρ.val, ρ.2.1⟩ =
      (a : ℂ) *
        (oddLogShiftSeries ρ.val - (1 - 2 * (2 : ℂ) ^ (-ρ.val)) * deriv riemannZeta ρ.val) := by
  have hne1 : ρ.val ≠ 1 := fun h => by
    have ht := ρ.2.2; rw [h, Complex.one_re] at ht; exact ht.false
  rw [adjacentEnergy_trace_affine_eq c a ⟨ρ.val, ρ.2.1⟩,
    (AdjacentEnergyFilter.trace_one_zero_iff ρ).mpr hz,
    (adjacentEnergy_trace_X_eq_zeta_deriv_plus_shift ⟨ρ.val, ρ.2.1⟩ hne1).2, hz]
  ring

/-- **Height-uniform strict positivity `(oddLogShiftSeries s).re > 1 / 40` across `Re s ≥ 1 / 2`:**
for every `s : ℂ` with `1 / 2 ≤ s.re` and **arbitrary** imaginary height `s.im ∈ ℝ`, the head term
`k = 0` (`log 2 > 0.6931471803`) strictly dominates the `k = 1` term (`≤ 13583 / 81000`) plus the
telescoped `k ≥ 2` tail (`≤ 1 / √4 = 1 / 2`), leaving `(oddLogShiftSeries s).re > 1 / 40`. -/
theorem re_oddLogShiftSeries_gt_one_fortieth {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (1 / 40 : ℝ) < (oddLogShiftSeries s).re := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  -- Summability of `oddLogShiftTerm s` and norm-summability via `k ≥ 2` telescoping majorant.
  have hterm0 : oddLogShiftTerm s 0 = (Real.log 2 : ℂ) := by
    unfold oddLogShiftTerm
    norm_num [Complex.one_cpow]
  -- Bound `k = 1`: `‖oddLogShiftTerm s 1‖ ≤ 13583 / 81000`.
  have hlog_4_3 : Real.log (4 / 3 : ℝ) ≤ 47 / 162 := by
    have hI1 : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) MeasureTheory.volume 0 (1 / 3 : ℝ) := by
      refine (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_).intervalIntegrable_of_Icc (by norm_num)
      intro u hu; dsimp only [Pi.add_apply, id]; linarith only [hu.1]
    have hI2 : IntervalIntegrable (fun u : ℝ => 1 - u + u ^ 2) MeasureTheory.volume 0 (1 / 3 : ℝ) :=
      ((continuous_const.sub continuous_id).add (continuous_id.pow 2)).intervalIntegrable _ _
    have hd1 : ∀ u ∈ Set.uIcc 0 (1 / 3 : ℝ),
        HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
      have h1u : 0 < 1 + u := by linarith only [hu.1]
      exact (((hasDerivAt_id' u).const_add (1 : ℝ)).log h1u.ne').congr_deriv
        (by field_simp [h1u.ne'])
    have hd2 : ∀ u ∈ Set.uIcc 0 (1 / 3 : ℝ),
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3) (1 - u + u ^ 2) u := by
      intro u _
      exact ((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
        (((hasDerivAt_id' u).pow 3).div_const 3))).congr_deriv (by ring)
    have hv1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hI1
    have hv2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hI2
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 3) hI1 hI2 fun u hu => by
      have h1u : 0 < 1 + u := by linarith only [hu.1]
      exact (div_le_iff₀ h1u).mpr (by nlinarith only [hu.1, sq_nonneg u])
    rw [hv1, hv2] at hm
    have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    have h0_log : Real.log ((1 : ℝ) + 0) = 0 := by simp
    rw [h43, h0_log] at hm
    linarith only [hm, show (1 / 3 : ℝ) - (1 / 3) ^ 2 / 2 + (1 / 3) ^ 3 / 3 -
      ((0 : ℝ) - 0 ^ 2 / 2 + 0 ^ 3 / 3) = 47 / 162 by norm_num]
  have hsqrt3_inv : (3 : ℝ) ^ (-s.re) ≤ 289 / 500 := by
    have hr1 : (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])
    have hr2 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 3 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
    have hsq3 : (500 / 289 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500 / 289)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hr3 : 1 / Real.sqrt 3 ≤ 289 / 500 := by
      calc 1 / Real.sqrt 3 ≤ 1 / (500 / 289) :=
            one_div_le_one_div_of_le (by norm_num) hsq3
        _ = 289 / 500 := by norm_num
    exact hr1.trans (hr2.le.trans hr3)
  have hterm1 : ‖oddLogShiftTerm s 1‖ ≤ 13583 / 81000 := by
    unfold oddLogShiftTerm
    have hdiv : ((2 * 1 + 2 : ℕ) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) = 4 / 3 := by norm_num
    have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [hdiv, h3, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by norm_num)),
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    calc Real.log (4 / 3) * (3 : ℝ) ^ (-s.re)
        ≤ (47 / 162) * (289 / 500) :=
          mul_le_mul hlog_4_3 hsqrt3_inv (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      _ = 13583 / 81000 := by norm_num
  -- Pointwise telescoping bound for `k = m + 2`:
  -- `‖oddLogShiftTerm s (m + 2)‖ ≤ 1 / √(2m + 4) - 1 / √(2(m + 1) + 4)`.
  have htail_step : ∀ m : ℕ,
      ‖oddLogShiftTerm s (m + 2)‖ ≤
        1 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ) -
          1 / Real.sqrt ((2 * (m + 1) + 4 : ℕ) : ℝ) := by
    intro m
    set k : ℕ := m + 2
    set a_k : ℝ := ((2 * k : ℕ) : ℝ)
    set b_k : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    set c_k : ℝ := ((2 * k + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a_k := by dsimp only [a_k, k]; positivity
    have hb_pos : 0 < b_k := by dsimp only [b_k, k]; positivity
    have hc_pos : 0 < c_k := by dsimp only [c_k, k]; positivity
    have hb_ge1 : 1 ≤ b_k := by dsimp only [b_k, k]; exact_mod_cast (by omega : 1 ≤ 2 * (m + 2) + 1)
    have hlog_ub : Real.log (c_k / b_k) ≤ 1 / b_k := by
      have hcb : c_k / b_k = 1 + 1 / b_k := by
        dsimp only [c_k, b_k]; push_cast; field_simp [hb_pos.ne']; ring
      rw [hcb, Real.log_le_iff_le_exp (by positivity)]
      linarith only [Real.add_one_le_exp (1 / b_k)]
    have hrp_ub : b_k ^ (-s.re) ≤ 1 / Real.sqrt b_k := by
      calc b_k ^ (-s.re) ≤ b_k ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hb_ge1 (by linarith only [hs])
        _ = 1 / Real.sqrt b_k := by
            rw [Real.rpow_neg hb_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hnorm_ub : ‖oddLogShiftTerm s k‖ ≤ 1 / (b_k * Real.sqrt b_k) := by
      unfold oddLogShiftTerm
      change ‖(Real.log (c_k / b_k) : ℂ) * (b_k : ℂ) ^ (-s)‖ ≤ _
      have hcb_ge1 : 1 ≤ c_k / b_k :=
        (one_le_div hb_pos).mpr (by dsimp only [b_k, c_k]; exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hcb_ge1),
        Complex.norm_cpow_eq_rpow_re_of_pos hb_pos, Complex.neg_re]
      calc Real.log (c_k / b_k) * b_k ^ (-s.re)
          ≤ (1 / b_k) * (1 / Real.sqrt b_k) :=
            mul_le_mul hlog_ub hrp_ub (Real.rpow_nonneg hb_pos.le _) (by positivity)
        _ = 1 / (b_k * Real.sqrt b_k) := by ring
    -- Prove `1 / (b_k * √b_k) ≤ 1 / √a_k - 1 / √c_k`.
    have hac_le_b2 : Real.sqrt a_k * Real.sqrt c_k ≤ b_k := by
      rw [← Real.sqrt_mul ha_pos.le, ← Real.sqrt_sq hb_pos.le]
      refine Real.sqrt_le_sqrt ?_
      have hid : b_k ^ 2 - a_k * c_k = 1 := by dsimp only [a_k, b_k, c_k]; push_cast; ring
      linarith only [hid]
    have hsum_sqrt_le : Real.sqrt c_k + Real.sqrt a_k ≤ 2 * Real.sqrt b_k := by
      have hsq_le : (Real.sqrt c_k + Real.sqrt a_k) ^ 2 ≤ (2 * Real.sqrt b_k) ^ 2 := by
        have h1 : (Real.sqrt c_k + Real.sqrt a_k) ^ 2 =
            c_k + a_k + 2 * (Real.sqrt a_k * Real.sqrt c_k) := by
          nlinarith only [Real.sq_sqrt hc_pos.le, Real.sq_sqrt ha_pos.le]
        have h2 : (2 * Real.sqrt b_k) ^ 2 = 4 * b_k := by
          nlinarith only [Real.sq_sqrt hb_pos.le]
        have h3 : c_k + a_k = 2 * b_k := by dsimp only [a_k, b_k, c_k]; push_cast; ring
        linarith only [h1, h2, h3, hac_le_b2]
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
    have hprod_sqrt_le : (Real.sqrt a_k * Real.sqrt c_k) * (Real.sqrt c_k + Real.sqrt a_k) ≤
        2 * (b_k * Real.sqrt b_k) := by
      calc (Real.sqrt a_k * Real.sqrt c_k) * (Real.sqrt c_k + Real.sqrt a_k)
          ≤ b_k * (2 * Real.sqrt b_k) :=
            mul_le_mul hac_le_b2 hsum_sqrt_le (by positivity) hb_pos.le
        _ = 2 * (b_k * Real.sqrt b_k) := by ring
    have htel_ineq : 1 / (b_k * Real.sqrt b_k) ≤ 1 / Real.sqrt a_k - 1 / Real.sqrt c_k := by
      have hsa_pos : 0 < Real.sqrt a_k := Real.sqrt_pos.mpr ha_pos
      have hsc_pos : 0 < Real.sqrt c_k := Real.sqrt_pos.mpr hc_pos
      have hsb_pos : 0 < Real.sqrt b_k := Real.sqrt_pos.mpr hb_pos
      have hsum_pos : 0 < Real.sqrt c_k + Real.sqrt a_k := add_pos hsc_pos hsa_pos
      have hrhs_eq : 1 / Real.sqrt a_k - 1 / Real.sqrt c_k =
          2 / ((Real.sqrt a_k * Real.sqrt c_k) * (Real.sqrt c_k + Real.sqrt a_k)) := by
        have hdiff_c : c_k - a_k = 2 := by dsimp only [a_k, c_k]; push_cast; ring
        have hsq_diff : (Real.sqrt c_k - Real.sqrt a_k) * (Real.sqrt c_k + Real.sqrt a_k) = 2 := by
          nlinarith only [Real.sq_sqrt hc_pos.le, Real.sq_sqrt ha_pos.le, hdiff_c]
        field_simp [hsa_pos.ne', hsc_pos.ne', hsum_pos.ne']
        linarith only [hsq_diff]
      rw [hrhs_eq, div_le_div_iff₀ (mul_pos hb_pos hsb_pos) (mul_pos (mul_pos hsa_pos hsc_pos) hsum_pos)]
      linarith only [hprod_sqrt_le]
    have ha_eq : a_k = ((2 * m + 4 : ℕ) : ℝ) := by
      dsimp only [a_k, k]; exact_mod_cast (by omega : 2 * (m + 2) = 2 * m + 4)
    have hc_eq : c_k = ((2 * (m + 1) + 4 : ℕ) : ℝ) := by
      dsimp only [c_k, k]; exact_mod_cast (by omega : 2 * (m + 2) + 2 = 2 * (m + 1) + 4)
    rw [← ha_eq, ← hc_eq]
    exact hnorm_ub.trans htel_ineq
  -- Telescope `∑_{m < M} ‖oddLogShiftTerm s (m + 2)‖ ≤ 1 / 2` for every `M : ℕ`.
  have hpart_le_half : ∀ M : ℕ, ∑ m ∈ Finset.range M, ‖oddLogShiftTerm s (m + 2)‖ ≤ 1 / 2 := by
    intro M
    have htel_M : ∑ m ∈ Finset.range M,
        (1 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * (m + 1) + 4 : ℕ) : ℝ)) =
        1 / 2 - 1 / Real.sqrt ((2 * M + 4 : ℕ) : ℝ) := by
      induction M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, zero_add]
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two, sub_self]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]; ring
    calc ∑ m ∈ Finset.range M, ‖oddLogShiftTerm s (m + 2)‖
        ≤ ∑ m ∈ Finset.range M,
            (1 / Real.sqrt ((2 * m + 4 : ℕ) : ℝ) - 1 / Real.sqrt ((2 * (m + 1) + 4 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m _ => htail_step m
      _ = 1 / 2 - 1 / Real.sqrt ((2 * M + 4 : ℕ) : ℝ) := htel_M
      _ ≤ 1 / 2 := by
          have : 0 ≤ 1 / Real.sqrt ((2 * M + 4 : ℕ) : ℝ) := by positivity
          linarith only [this]
  have hsum_tail_norm : Summable (fun m : ℕ => ‖oddLogShiftTerm s (m + 2)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_le_half
  have htsum_tail_le : (∑' m : ℕ, ‖oddLogShiftTerm s (m + 2)‖) ≤ 1 / 2 :=
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart_le_half
  have hsum_full : Summable (oddLogShiftTerm s) :=
    ((summable_nat_add_iff 2).mp hsum_tail_norm.of_norm)
  have hsplit2 := hsum_full.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit2
  have htail_c_norm : ‖∑' m : ℕ, oddLogShiftTerm s (m + 2)‖ ≤ 1 / 2 :=
    (norm_tsum_le_tsum_norm hsum_tail_norm).trans htsum_tail_le
  have hre_split : (oddLogShiftSeries s).re =
      Real.log 2 + (oddLogShiftTerm s 1).re + (∑' m : ℕ, oddLogShiftTerm s (m + 2)).re := by
    rw [oddLogShiftSeries, ← hsplit2, hterm0, Complex.add_re, Complex.add_re, Complex.ofReal_re]
  have hre1 : -(13583 / 81000 : ℝ) ≤ (oddLogShiftTerm s 1).re := by
    have h := (Complex.abs_re_le_norm (oddLogShiftTerm s 1)).trans hterm1
    linarith only [(abs_le.mp h).1]
  have hre_tail : -(1 / 2 : ℝ) ≤ (∑' m : ℕ, oddLogShiftTerm s (m + 2)).re := by
    have h := (Complex.abs_re_le_norm (∑' m : ℕ, oddLogShiftTerm s (m + 2))).trans htail_c_norm
    linarith only [(abs_le.mp h).1]
  have hlog2_gt : (56108 / 81000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  linarith only [hre_split, hre1, hre_tail, hlog2_gt]

/-- **Height-uniform multiple-zero nonvanishing law (`affine_energy_trace_ne_zero_at_multiple_zero`):**
for **every** fixed nonconstant affine energy filter `P(X) = c + a X` (`a ≠ 0`) and **every**
multiple zero `ρ` of `riemannZeta` in `1 / 2 ≤ Re ρ < 1` at **arbitrary** imaginary height `Im ρ ∈ ℝ`,
`AdjacentEnergyFilter.trace (C c + C a * X) ρ` is strictly nonzero with norm `> |a| / 40`. -/
theorem affine_energy_trace_ne_zero_at_multiple_zero
    {c a : ℝ} (ha : a ≠ 0) (ρ : OpenStrip) (hre : 1 / 2 ≤ ρ.val.re)
    (hz : riemannZeta ρ.val = 0) (hdz : deriv riemannZeta ρ.val = 0) :
    |a| / 40 <
        ‖AdjacentEnergyFilter.trace
          (Polynomial.C c + Polynomial.C a * Polynomial.X) ⟨ρ.val, ρ.2.1⟩‖ ∧
      AdjacentEnergyFilter.trace
        (Polynomial.C c + Polynomial.C a * Polynomial.X) ⟨ρ.val, ρ.2.1⟩ ≠ 0 := by
  have htr := adjacentEnergy_trace_affine_eq_at_strip_zero c a ρ hz
  rw [hdz, mul_zero, sub_zero] at htr
  have hre_gt := re_oddLogShiftSeries_gt_one_fortieth hre
  have hnorm_gt : (1 / 40 : ℝ) < ‖oddLogShiftSeries ρ.val‖ :=
    hre_gt.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hprod_gt : |a| / 40 <
      ‖AdjacentEnergyFilter.trace
        (Polynomial.C c + Polynomial.C a * Polynomial.X) ⟨ρ.val, ρ.2.1⟩‖ := by
    rw [htr, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hnorm_gt ha_pos
  exact ⟨hprod_gt, fun h0 => (lt_trans (div_pos ha_pos (by norm_num)) hprod_gt).ne' (by rw [h0, norm_zero])⟩

/-- **Height-uniform simple-zero derivative floor (`affine_energy_trace_zero_forces_simple_zero_deriv_floor`):**
for every nonconstant affine filter `c + a X` (`a ≠ 0`) and every strip zero `ρ` (`1 / 2 ≤ Re ρ < 1`,
`riemannZeta ρ = 0`), if `AdjacentEnergyFilter.trace (C c + C a * X) ρ = 0`, then `ρ` is a **simple**
zero of `riemannZeta` satisfying the height-uniform derivative floor `‖deriv riemannZeta ρ‖ > 1 / 100`. -/
theorem affine_energy_trace_zero_forces_simple_zero_deriv_floor
    {c a : ℝ} (ha : a ≠ 0) (ρ : OpenStrip) (hre : 1 / 2 ≤ ρ.val.re)
    (hz : riemannZeta ρ.val = 0)
    (htr0 : AdjacentEnergyFilter.trace
      (Polynomial.C c + Polynomial.C a * Polynomial.X) ⟨ρ.val, ρ.2.1⟩ = 0) :
    deriv riemannZeta ρ.val ≠ 0 ∧ (1 / 100 : ℝ) < ‖deriv riemannZeta ρ.val‖ := by
  have htr := adjacentEnergy_trace_affine_eq_at_strip_zero c a ρ hz
  rw [htr0] at htr
  have hprod_zero := (mul_eq_zero.mp htr.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha)
  have hbalance : (1 - 2 * (2 : ℂ) ^ (-ρ.val)) * deriv riemannZeta ρ.val = oddLogShiftSeries ρ.val := by
    linear_combination -hprod_zero
  have hre_gt := re_oddLogShiftSeries_gt_one_fortieth hre
  have hshift_gt : (1 / 40 : ℝ) < ‖oddLogShiftSeries ρ.val‖ :=
    hre_gt.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  -- Upper bound `‖1 - 2 · 2^{-ρ}‖ ≤ 5 / 2` across all `Re ρ ≥ 1 / 2`.
  have hfac_le : ‖1 - 2 * (2 : ℂ) ^ (-ρ.val)‖ ≤ 5 / 2 := by
    have htri := norm_sub_le (1 : ℂ) (2 * (2 : ℂ) ^ (-ρ.val))
    have h2_cpow_norm : ‖(2 : ℂ) ^ (-ρ.val)‖ = (2 : ℝ) ^ (-ρ.val.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re]
    rw [norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, h2_cpow_norm] at htri
    have hrp_le : (2 : ℝ) ^ (-ρ.val.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hre])
    have h2_sqrt : 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 := by
      have hsq : (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul zero_le_two, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one]
        norm_num
      have hnn : 0 ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [hsq, hnn]
    linarith only [htri, hrp_le, h2_sqrt]
  have hnorm_bal : ‖1 - 2 * (2 : ℂ) ^ (-ρ.val)‖ * ‖deriv riemannZeta ρ.val‖ =
      ‖oddLogShiftSeries ρ.val‖ := by
    rw [← norm_mul, hbalance]
  have hd_gt : (1 / 100 : ℝ) < ‖deriv riemannZeta ρ.val‖ := by
    have hle_prod : ‖oddLogShiftSeries ρ.val‖ ≤ (5 / 2 : ℝ) * ‖deriv riemannZeta ρ.val‖ := by
      rw [← hnorm_bal]
      exact mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    linarith only [hshift_gt, hle_prod]
  exact ⟨fun h0 => (lt_trans (by norm_num : (0 : ℝ) < 1 / 100) hd_gt).ne' (by rw [h0, norm_zero]), hd_gt⟩

end CoherentAffineEnergyTrace

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

end

/-! ### Axiom Verification -/

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.wavepacket_prime_phase_ibp_bound
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zetaFree_unshifted_wavepacket_bornCoefficient_all_log_powers
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zetaFree_unshifted_smoothWavepacket_bornCoefficient_log_pow_tendsto_zero
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zeroReSup_le_one_sub_of_smoothWavepacket
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zeroReSup_le_one_sub_of_distributionalClock
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.smoothWavepacketClockWidthReading_of_zeroReSup_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.isRuler_smoothWavepacketClockWidthReading
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.isRuler_distributionalClockWidthReading
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.smoothWavepacketClockWidthReading_zero_iff_riemannHypothesis
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.distributionalClockWidthReading_zero_iff_riemannHypothesis
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.smoothWavepacketClockWidthReading_stage2_seed
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.distributionalClockWidthReading_stage2_seed
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.surviving_homogeneous_eq_ofReal_re
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.excess_eq_ofReal_re
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.real_strip_zeta_ne_zero_and_strict_excess_floor
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.no_occupation_predicate_separates_offLine_zeros
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.zeta_zero_forces_excess_zero_iff_zeta_ne_zero_and_strictWitness
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.forall_strip_zeta_zero_forces_excess_zero_iff_riemannHypothesis
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.hasStrictPrimeGasWitness_and_excess_discharge_stage2_and_height184
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.adjacentEnergy_trace_X_eq_zeta_deriv_plus_shift
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.adjacentEnergy_trace_affine_eq_at_strip_zero
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.re_oddLogShiftSeries_gt_one_fortieth
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.affine_energy_trace_ne_zero_at_multiple_zero
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.affine_energy_trace_zero_forces_simple_zero_deriv_floor
