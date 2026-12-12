import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.HarmonicClocks.Tomography.Calibration.LaurentReadout
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ExactSubsystems.Reflection.Repeated.Half.Arithmetic.Crossing.Family.Lattice.ReflectionOrder.Quadrature.Powers.Across.Spectrum.Growth.Operator
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane

/-!
# Antipodal Clock-Return Laurent Reflection Quantization, High-Ordinate Trailing-Coefficient Amplification, and Exact Whole-Prime-Tail Operator-Norm Phase Transition

This module establishes three unconditional theorem packages on Routes GCR and PGS:

1. **Schwarz conjugation of meromorphic jets and multiplicity-parity reflection quantization on
   `continuedClockReturn` (`analyticAt_conj_comp_conj`,
   `schwarz_meromorphicAt_order_and_trailingCoeff`,
   `riemannZeta_trailingCoeff_reflection_of_mem_strip`,
   `continuedClockReturn_trailingCoeff_reflection_of_mem_strip`)**:
   - Any Schwarz-symmetric meromorphic function `f : ℂ → ℂ` (`∀ z, f (conj z) = conj (f z)`)
     satisfies `meromorphicOrderAt f (conj s) = meromorphicOrderAt f s` and
     `meromorphicTrailingCoeffAt f (conj s) = conj (meromorphicTrailingCoeffAt f s)`.
   - Across `0 < Re s < 1`, setting `m(s) := (meromorphicOrderAt riemannZeta s).untop₀`,
     functional-equation reflection quantizes
     `meromorphicTrailingCoeffAt riemannZeta (1 - s) = (-1)^{m(s)} * zetaChi (1 - s) * meromorphicTrailingCoeffAt riemannZeta s`
     and, for every prime harmonic clock `(p, D)`,
     `(c_{C_{p,D}}(s) / c_{C_{p,D}}(1 - s)) * ((1 - p^{-Ds}) / (1 - p^{-D(1-s)})) * zetaChi s = (-1)^{m(s)} ∈ {1, -1}`,
     resolving why single-point period-doubling ratios cancel `c_ζ(s)` while antipodal reflection
     retains `zetaChi s` and multiplicity parity `(-1)^{m(s)}`.

2. **Antipodal clock-return trailing-coefficient amplification above height `184` and `D → ∞`
   limit `RiemannHypothesis` equivalence
   (`continuedClockReturn_antipodal_norm_ratio_of_mem_strip`,
   `continuedClockReturn_antipodal_amplification_above_184`,
   `tendsto_continuedClockReturn_antipodal_norm_ratio_atTop`,
   `rh_iff_continuedClockReturn_antipodal_limit_eq_one`)**:
   - Across `0 < Re s < 1`,
     `‖c_{C_{p,D}}(1 - conj s)‖ / ‖c_{C_{p,D}}(s)‖ = ‖zetaChi (1 - conj s)‖⁻¹ * (‖1 - p^{-Ds}‖ / ‖1 - p^{-D(1 - conj s)}‖)`
     and converges as `D → ∞` to `‖zetaChi (1 - conj s)‖⁻¹ = ‖zetaChi s‖`.
   - On `0 < Re s < 1 / 2` with `184 < |Im s|`, this ratio exceeds
     `((1 - p^{-D Re s}) / (1 + p^{-D(1 - Re s)})) * (|Im s| / 7)^{1/2 - Re s}`, with `D → ∞`
     limit `≥ (|Im s| / 7)^{1/2 - Re s} > 1`, characterizing `RiemannHypothesis` on the Stage-3
     residual strip `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`.

3. **Uniqueness, exact three-regime `N → ∞` operator-norm phase transition, and Stage-3 bound for
   Route PGS whole-prime-tail operators
   (`realized_operator_eq_lpDiagonalCLM_and_unique`,
   `realized_operator_norm_phase_transition`,
   `stage3_openStrip_zero_displacement_and_realized`,
   `rh_iff_realized_zero_sub_69993_above_184`)**:
   - Any `T : Sector N →L[ℂ] Sector N` realizing `entry s β` on `lp.single 2 q 1` (`q : Tail N`)
     is unique (`(T f) q = entry s β q * f q`) and satisfies `‖T‖ = 0` when `Re s = 1 / 2`,
     `‖T‖ = 1` identically for every `N : ℕ` when `Re s ≠ 1 / 2` and `β = displacement s`, and
     `0 < ‖T‖ ≤ (N + 1)^{displacement s - β} → 0` as `N → ∞` when `Re s ≠ 1 / 2` and
     `β > displacement s`.
   - Every open-strip zero `s : OpenStrip` (`riemannZeta s.val = 0`) satisfies
     `displacement s.val ≤ 29993 / 80000` and `Realized N s.val (29993 / 80000)` unconditionally.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ClockReturnReflection

open Complex Filter Set Topology
open scoped ComplexConjugate ENNReal
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.ShellMixing
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.Repeated.Half.Arithmetic.Crossing.Family.Lattice.ReflectionOrder.Quadrature.Powers.Across.Spectrum.Growth
open GaloisForLFunctions.HTGeometry (OpenStrip)

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Schwarz Conjugation of Meromorphic Jets and Multiplicity-Parity Quantization -/

private lemma tendsto_conj_nhdsNE (s : ℂ) :
    Tendsto (fun w : ℂ => conj w) (𝓝[≠] (conj s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact ((Complex.continuous_conj.tendsto (conj s)).mono_left nhdsWithin_le_nhds).trans_eq
      (Complex.conj_conj s)
  · refine eventually_nhdsWithin_of_forall fun w hw heq => hw ?_
    have h1 := congrArg conj heq
    rw [Complex.conj_conj] at h1
    exact h1

private lemma tendsto_one_sub_nhdsNE (s : ℂ) :
    Tendsto (fun w : ℂ => (1 : ℂ) - w) (𝓝[≠] ((1 : ℂ) - s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (((continuous_const.sub continuous_id).tendsto (1 - s)).mono_left
      nhdsWithin_le_nhds).trans_eq (sub_sub_cancel 1 s)
  · refine eventually_nhdsWithin_of_forall fun w hw heq => hw ?_
    calc w = 1 - (1 - w) := (sub_sub_cancel 1 w).symm
      _ = 1 - s := by rw [heq]

/-- **Schwarz conjugation of analytic germs:** if `g : ℂ → ℂ` is analytic at `s`, then
`w ↦ conj (g (conj w))` is analytic at `conj s`. -/
theorem analyticAt_conj_comp_conj {g : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s) :
    AnalyticAt ℂ (fun w : ℂ => conj (g (conj w))) (conj s) := by
  obtain ⟨U, hU_def⟩ : ∃ U : Set ℂ, U = {w : ℂ | AnalyticAt ℂ g (conj w)} := ⟨_, rfl⟩
  have hU_open : IsOpen U := by
    rw [hU_def]
    exact isOpen_analyticAt.preimage Complex.continuous_conj
  have hs_mem : conj s ∈ U := by
    rw [hU_def, Set.mem_setOf_eq, Complex.conj_conj]
    exact hg
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => conj (g (conj z))) U := by
    intro w hw
    rw [hU_def, Set.mem_setOf_eq] at hw
    have hgw : DifferentiableAt ℂ g (conj w) := hw.differentiableAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hgw.hasDerivAt
    have h0 : Tendsto (fun t : ℂ => conj t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      simpa only [map_zero] using tendsto_conj_nhdsNE (0 : ℂ)
    have hcomp := (Complex.continuous_conj.tendsto (deriv g (conj w))).comp (hslope.comp h0)
    have hderiv : HasDerivAt (fun z : ℂ => conj (g (conj z))) (conj (deriv g (conj w))) w := by
      refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr fun t => ?_)
      simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
        Complex.conj_conj]
    exact hderiv.differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (hU_open.mem_nhds hs_mem)

/-- **Schwarz conjugation of `meromorphicOrderAt` and `meromorphicTrailingCoeffAt`:**
for every `f : ℂ → ℂ` satisfying `∀ z, f (conj z) = conj (f z)` and `MeromorphicAt f s`,
`f` is meromorphic at `conj s` with `meromorphicOrderAt f (conj s) = meromorphicOrderAt f s`
and `meromorphicTrailingCoeffAt f (conj s) = conj (meromorphicTrailingCoeffAt f s)`. -/
theorem schwarz_meromorphicAt_order_and_trailingCoeff {f : ℂ → ℂ}
    (hf_conj : ∀ z : ℂ, f (conj z) = conj (f z)) {s : ℂ} (hm : MeromorphicAt f s) :
    MeromorphicAt f (conj s) ∧
      meromorphicOrderAt f (conj s) = meromorphicOrderAt f s ∧
      meromorphicTrailingCoeffAt f (conj s) = conj (meromorphicTrailingCoeffAt f s) := by
  have hconj_s := tendsto_conj_nhdsNE s
  by_cases ho : meromorphicOrderAt f s = ⊤
  · have heq0 : f =ᶠ[𝓝[≠] s] (0 : ℂ → ℂ) := meromorphicOrderAt_eq_top_iff.mp ho
    have heq0_conj : f =ᶠ[𝓝[≠] (conj s)] (0 : ℂ → ℂ) := by
      filter_upwards [hconj_s.eventually heq0] with w hw
      calc f w = conj (conj (f w)) := (Complex.conj_conj _).symm
        _ = conj (f (conj w)) := by rw [hf_conj]
        _ = 0 := by rw [hw, Pi.zero_apply, map_zero]
    have hm_conj : MeromorphicAt f (conj s) :=
      (MeromorphicAt.meromorphicAt_congr heq0_conj).mpr
        (analyticAt_const (v := (0 : ℂ))).meromorphicAt
    have ho_conj : meromorphicOrderAt f (conj s) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr heq0_conj
    refine ⟨hm_conj, ho_conj.trans ho.symm, ?_⟩
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top ho_conj,
      MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top ho, map_zero]
  · obtain ⟨n, hn_def⟩ : ∃ n : ℤ, n = (meromorphicOrderAt f s).untop₀ := ⟨_, rfl⟩
    have hn_eq : meromorphicOrderAt f s = (n : WithTop ℤ) := by
      rw [hn_def]
      exact (WithTop.coe_untop₀_of_ne_top ho).symm
    obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff hm).mp hn_eq
    have hc_s : meromorphicTrailingCoeffAt f s = g s :=
      hg_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne hfg
    obtain ⟨g_conj, hgc_def⟩ : ∃ g_conj : ℂ → ℂ, g_conj = fun w => conj (g (conj w)) := ⟨_, rfl⟩
    have hg_conj_an : AnalyticAt ℂ g_conj (conj s) := by
      rw [hgc_def]; exact analyticAt_conj_comp_conj hg_an
    have hg_conj_val : g_conj (conj s) = conj (g s) := by
      rw [hgc_def]; dsimp only; rw [Complex.conj_conj]
    have hg_conj_ne : g_conj (conj s) ≠ 0 := by
      rw [hg_conj_val]
      intro h0
      apply hg_ne
      have h1 := congrArg conj h0
      rwa [Complex.conj_conj, map_zero] at h1
    have hfg_conj : f =ᶠ[𝓝[≠] (conj s)] fun w => (w - conj s) ^ n • g_conj w := by
      filter_upwards [hconj_s.eventually hfg] with w hw
      calc f w = conj (conj (f w)) := (Complex.conj_conj _).symm
        _ = conj (f (conj w)) := by rw [hf_conj]
        _ = conj ((conj w - s) ^ n • g (conj w)) := by rw [hw]
        _ = (w - conj s) ^ n • g_conj w := by
            rw [hgc_def]
            simp only [smul_eq_mul, map_mul, map_zpow₀, map_sub, Complex.conj_conj]
    have hm_rhs : MeromorphicAt (fun w : ℂ => (w - conj s) ^ n • g_conj w) (conj s) := by
      have hmul : (fun w : ℂ => (w - conj s) ^ n • g_conj w) =
          fun w : ℂ => (w - conj s) ^ n * g_conj w := rfl
      rw [hmul]
      exact (((analyticAt_id.sub analyticAt_const).meromorphicAt).zpow n).mul
        hg_conj_an.meromorphicAt
    have hm_conj : MeromorphicAt f (conj s) :=
      (MeromorphicAt.meromorphicAt_congr hfg_conj).mpr hm_rhs
    have ho_conj : meromorphicOrderAt f (conj s) = (n : WithTop ℤ) :=
      (meromorphicOrderAt_eq_int_iff hm_conj).mpr ⟨g_conj, hg_conj_an, hg_conj_ne, hfg_conj⟩
    have hc_conj : meromorphicTrailingCoeffAt f (conj s) = g_conj (conj s) :=
      hg_conj_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_conj_ne hfg_conj
    exact ⟨hm_conj, ho_conj.trans hn_eq.symm, by rw [hc_conj, hg_conj_val, hc_s]⟩

lemma heat_conj (z : ℂ) (a : ℕ+) : heat (conj z) a = conj (heat z a) := by
  unfold heat
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal]

lemma continuedClockReturn_conj (p : Nat.Primes) (D : ℕ+) (z : ℂ) :
    continuedClockReturn p D (conj z) = conj (continuedClockReturn p D z) := by
  simp only [continuedClockReturn, deletedPartition, Pi.inv_apply, heat_conj, riemannZeta_conj]
  rw [← map_one (starRingEnd ℂ), ← map_sub, ← map_mul, ← map_inv₀]

private lemma zpow_neg_one_dichotomy (m : ℤ) :
    (-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1 := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [← two_mul, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  · right
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]

/-- **Functional-equation reflection of `meromorphicOrderAt` and `meromorphicTrailingCoeffAt` for
`riemannZeta` across `0 < Re s < 1`:**
setting `m(s) := (meromorphicOrderAt riemannZeta s).untop₀`, reflection `s ↔ 1 - s` preserves
meromorphic order and multiplies the trailing Laurent coefficient by `(-1)^{m(s)} * zetaChi (1 - s)`. -/
theorem riemannZeta_trailingCoeff_reflection_of_mem_strip
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    let m : ℤ := (meromorphicOrderAt riemannZeta s).untop₀
    meromorphicOrderAt riemannZeta (1 - s) = meromorphicOrderAt riemannZeta s ∧
      meromorphicTrailingCoeffAt riemannZeta (1 - s) =
        (-1 : ℂ) ^ m * _root_.RHTower.zetaChi (1 - s) *
          meromorphicTrailingCoeffAt riemannZeta s ∧
      _root_.RHTower.zetaChi s *
        (meromorphicTrailingCoeffAt riemannZeta (1 - s) /
          meromorphicTrailingCoeffAt riemannZeta s) = (-1 : ℂ) ^ m ∧
      ((-1 : ℂ) ^ m = 1 ∨ (-1 : ℂ) ^ m = -1) := by
  dsimp only
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = (meromorphicOrderAt riemannZeta s).untop₀ := ⟨_, rfl⟩
  rw [← hm_def]
  have hm_s := HTGeometry.ZeroForcingCalculus.meromorphicAt_riemannZeta s
  have hne_top := HTGeometry.ZeroForcingCalculus.meromorphicOrderAt_riemannZeta_ne_top s
  have hn_eq : meromorphicOrderAt riemannZeta s = (m : WithTop ℤ) := by
    rw [hm_def]
    exact (WithTop.coe_untop₀_of_ne_top hne_top).symm
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (meromorphicOrderAt_eq_int_iff hm_s).mp hn_eq
  have hc_s : meromorphicTrailingCoeffAt riemannZeta s = g s :=
    hg_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne hfg
  have hc_s_ne : meromorphicTrailingCoeffAt riemannZeta s ≠ 0 := by rwa [hc_s]
  have hchi_prod := _root_.RHTower.zetaChi_mul_one_sub_of_mem_strip hs0 hs1
  have hchi_1s_ne : _root_.RHTower.zetaChi (1 - s) ≠ 0 :=
    right_ne_zero_of_mul_eq_one hchi_prod
  obtain ⟨h, hh_def⟩ : ∃ h : ℂ → ℂ,
      h = fun w => (-1 : ℂ) ^ m * _root_.RHTower.zetaChi w * g (1 - w) := ⟨_, rfl⟩
  have hh_an : AnalyticAt ℂ h (1 - s) := by
    rw [hh_def]
    have hΓ_ne : Complex.Gammaℝ (1 - (1 - s)) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by rw [sub_sub_cancel]; exact hs0)
    have hg_an' : AnalyticAt ℂ g (1 - (1 - s)) := by rwa [sub_sub_cancel]
    exact (analyticAt_const.mul (_root_.RHTower.zetaChi_analyticAt hΓ_ne)).mul
      (hg_an'.comp (analyticAt_const.sub analyticAt_id))
  have hh_val : h (1 - s) = (-1 : ℂ) ^ m * _root_.RHTower.zetaChi (1 - s) * g s := by
    rw [hh_def]; dsimp only; rw [sub_sub_cancel]
  have hh_ne : h (1 - s) ≠ 0 := by
    rw [hh_val]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero m (by norm_num)) hchi_1s_ne) hg_ne
  have hstrip_nhds : {w : ℂ | 0 < w.re ∧ w.re < 1} ∈ 𝓝 (1 - s) := by
    have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    refine hopen.mem_nhds ⟨?_, ?_⟩
    · rw [Complex.sub_re, Complex.one_re]; linarith
    · rw [Complex.sub_re, Complex.one_re]; linarith
  have hstrip_nhdsNE : {w : ℂ | 0 < w.re ∧ w.re < 1} ∈ 𝓝[≠] (1 - s) :=
    nhdsWithin_le_nhds hstrip_nhds
  have hfe_loc : riemannZeta =ᶠ[𝓝[≠] (1 - s)] fun w => (w - (1 - s)) ^ m • h w := by
    filter_upwards [hstrip_nhdsNE, (tendsto_one_sub_nhdsNE s).eventually hfg] with w hw hgw
    have hw_ne0 : w ≠ 0 := fun h0 => hw.1.ne' (by rw [h0, Complex.zero_re])
    have hw_ne1 : w ≠ 1 := fun h1 => hw.2.ne (by rw [h1, Complex.one_re])
    have h1w_re : 0 < (1 - w).re := by rw [Complex.sub_re, Complex.one_re]; linarith [hw.2]
    have hfe_w := _root_.RHTower.zeta_eq_zetaChi_mul hw_ne0 hw_ne1
      (Complex.Gammaℝ_ne_zero_of_re_pos h1w_re)
    have hdiff_w : (1 - w) - s = (-1 : ℂ) * (w - (1 - s)) := by ring
    rw [hfe_w, hgw, hh_def]
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, hdiff_w, mul_zpow]
    ring
  have hm_1s := HTGeometry.ZeroForcingCalculus.meromorphicAt_riemannZeta (1 - s)
  have ho_1s : meromorphicOrderAt riemannZeta (1 - s) = (m : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hm_1s).mpr ⟨h, hh_an, hh_ne, hfe_loc⟩
  have hc_1s : meromorphicTrailingCoeffAt riemannZeta (1 - s) = h (1 - s) :=
    hh_an.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hh_ne hfe_loc
  have hrefl : meromorphicTrailingCoeffAt riemannZeta (1 - s) =
      (-1 : ℂ) ^ m * _root_.RHTower.zetaChi (1 - s) * meromorphicTrailingCoeffAt riemannZeta s := by
    rw [hc_1s, hh_val, hc_s]
  have hinv_id : _root_.RHTower.zetaChi s *
      (meromorphicTrailingCoeffAt riemannZeta (1 - s) /
        meromorphicTrailingCoeffAt riemannZeta s) = (-1 : ℂ) ^ m := by
    rw [hrefl, mul_div_cancel_right₀ _ hc_s_ne]
    calc _root_.RHTower.zetaChi s * ((-1 : ℂ) ^ m * _root_.RHTower.zetaChi (1 - s))
        = (-1 : ℂ) ^ m * (_root_.RHTower.zetaChi s * _root_.RHTower.zetaChi (1 - s)) := by ring
      _ = (-1 : ℂ) ^ m := by rw [hchi_prod, mul_one]
  exact ⟨ho_1s.trans hn_eq.symm, hrefl, hinv_id, zpow_neg_one_dichotomy m⟩

/-- **Multiplicity-parity reflection quantization on `continuedClockReturn` (`0 < Re s < 1`):**
for every prime harmonic clock `(p, D)`, `continuedClockReturn p D` has equal meromorphic order at
`s` and `1 - s`, nonzero trailing coefficients at both points, and exact parity-quantized invariant
`(c_{C_{p,D}}(s) / c_{C_{p,D}}(1 - s)) * ((1 - p^{-Ds}) / (1 - p^{-D(1 - s)})) * zetaChi s = (-1)^{m(s)}`. -/
theorem continuedClockReturn_trailingCoeff_reflection_of_mem_strip
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    let m : ℤ := (meromorphicOrderAt riemannZeta s).untop₀
    let a : ℕ+ := primeRayLabel p D.val
    meromorphicOrderAt (continuedClockReturn p D) (1 - s) =
      meromorphicOrderAt (continuedClockReturn p D) s ∧
    meromorphicTrailingCoeffAt (continuedClockReturn p D) s ≠ 0 ∧
    meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s) ≠ 0 ∧
    (meromorphicTrailingCoeffAt (continuedClockReturn p D) s /
        meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s)) *
      ((1 - heat s a) / (1 - heat (1 - s) a)) *
      _root_.RHTower.zetaChi s = (-1 : ℂ) ^ m := by
  dsimp only
  have h1s0 : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  obtain ⟨ho_z, hc_z, hchi_id, -⟩ := riemannZeta_trailingCoeff_reflection_of_mem_strip hs0 hs1
  dsimp only at ho_z hc_z hchi_id
  have ho_ret : meromorphicOrderAt (continuedClockReturn p D) (1 - s) =
      meromorphicOrderAt (continuedClockReturn p D) s := by
    rw [continuedClockReturn_order p D h1s0, continuedClockReturn_order p D hs0, ho_z]
  have hcz_s_ne :=
    (HTGeometry.ZeroForcingCalculus.meromorphicAt_riemannZeta s).meromorphicTrailingCoeffAt_ne_zero
      (HTGeometry.ZeroForcingCalculus.meromorphicOrderAt_riemannZeta_ne_top s)
  have hcz_1s_ne :=
    (HTGeometry.ZeroForcingCalculus.meromorphicAt_riemannZeta (1 - s)).meromorphicTrailingCoeffAt_ne_zero
      (HTGeometry.ZeroForcingCalculus.meromorphicOrderAt_riemannZeta_ne_top (1 - s))
  have hcf_s_ne := clockFactor_ne_zero p D hs0
  have hcf_1s_ne := clockFactor_ne_zero p D h1s0
  have hc_ret_s := continuedClockReturn_coefficient p D hs0
  have hc_ret_1s := continuedClockReturn_coefficient p D h1s0
  have hret_s_ne : meromorphicTrailingCoeffAt (continuedClockReturn p D) s ≠ 0 := by
    rw [hc_ret_s]; exact inv_ne_zero (mul_ne_zero hcf_s_ne hcz_s_ne)
  have hret_1s_ne : meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s) ≠ 0 := by
    rw [hc_ret_1s]; exact inv_ne_zero (mul_ne_zero hcf_1s_ne hcz_1s_ne)
  refine ⟨ho_ret, hret_s_ne, hret_1s_ne, ?_⟩
  rw [hc_ret_s, hc_ret_1s]
  have halg : (((1 - heat s (primeRayLabel p D.val)) *
          meromorphicTrailingCoeffAt riemannZeta s)⁻¹ /
        (((1 - heat (1 - s) (primeRayLabel p D.val)) *
          meromorphicTrailingCoeffAt riemannZeta (1 - s))⁻¹)) *
      ((1 - heat s (primeRayLabel p D.val)) / (1 - heat (1 - s) (primeRayLabel p D.val))) *
      _root_.RHTower.zetaChi s =
      _root_.RHTower.zetaChi s *
        (meromorphicTrailingCoeffAt riemannZeta (1 - s) /
          meromorphicTrailingCoeffAt riemannZeta s) := by
    field_simp [hcf_s_ne, hcf_1s_ne, hcz_s_ne, hcz_1s_ne]
  rw [halg, hchi_id]

/-! ### Part 2: Antipodal Clock-Return Amplification Above Height `184` and `D → ∞` Limit -/

/-- **Exact antipodal trailing-coefficient norm ratio between `s` and `1 - conj s` (`0 < Re s < 1`):**
comparing `continuedClockReturn p D` across `s ↔ 1 - conj s` eliminates `(-1)^{m(s)}` and isolates
`‖zetaChi (1 - conj s)‖⁻¹ * (‖1 - p^{-Ds}‖ / ‖1 - p^{-D(1 - conj s)}‖)`. -/
theorem continuedClockReturn_antipodal_norm_ratio_of_mem_strip
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    let a : ℕ+ := primeRayLabel p D.val
    ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - conj s)‖ /
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ =
      (‖_root_.RHTower.zetaChi (1 - conj s)‖)⁻¹ *
        (‖1 - heat s a‖ / ‖1 - heat (1 - conj s) a‖) ∧
    ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - conj s)‖ /
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ =
      ‖_root_.RHTower.zetaChi s‖ *
        (‖1 - heat s a‖ / ‖1 - heat (1 - conj s) a‖) := by
  dsimp only
  have h1cs_eq : (1 : ℂ) - conj s = conj (1 - s) := by
    rw [map_sub, map_one]
  obtain ⟨-, -, hsch_c⟩ :=
    schwarz_meromorphicAt_order_and_trailingCoeff (continuedClockReturn_conj p D)
      (continuedClockReturn_meromorphic p D (1 - s))
  have hnorm_ret_conj :
      ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - conj s)‖ =
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s)‖ := by
    rw [h1cs_eq, hsch_c, Complex.norm_conj]
  have hnorm_heat_conj :
      ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p D.val)‖ =
        ‖(1 : ℂ) - heat (1 - s) (primeRayLabel p D.val)‖ := by
    rw [h1cs_eq, heat_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
  have hnorm_chi_conj :
      ‖_root_.RHTower.zetaChi (1 - conj s)‖ = ‖_root_.RHTower.zetaChi (1 - s)‖ := by
    rw [h1cs_eq, _root_.RHTower.zetaChi_conj, Complex.norm_conj]
  have hchi_prod := congrArg norm (_root_.RHTower.zetaChi_mul_one_sub_of_mem_strip hs0 hs1)
  rw [norm_mul, norm_one] at hchi_prod
  have hchi_inv : (‖_root_.RHTower.zetaChi (1 - conj s)‖)⁻¹ = ‖_root_.RHTower.zetaChi s‖ := by
    rw [hnorm_chi_conj]
    exact (eq_inv_of_mul_eq_one_left hchi_prod).symm
  obtain ⟨-, hret_s_ne, hret_1s_ne, hquant⟩ :=
    continuedClockReturn_trailingCoeff_reflection_of_mem_strip p D hs0 hs1
  dsimp only at hquant
  have hnorm_q := congrArg norm hquant
  rw [norm_mul, norm_mul, norm_div, norm_div,
    norm_zpow, norm_neg, norm_one, one_zpow] at hnorm_q
  have hns_ne : ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hret_s_ne
  have hn1s_ne : ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hret_1s_ne
  have h1s0 : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hcf_s_ne : ‖(1 : ℂ) - heat s (primeRayLabel p D.val)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (clockFactor_ne_zero p D hs0)
  have hcf_1s_ne : ‖(1 : ℂ) - heat (1 - s) (primeRayLabel p D.val)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (clockFactor_ne_zero p D h1s0)
  have hchi_s_ne : ‖_root_.RHTower.zetaChi s‖ ≠ 0 :=
    fun h0 => zero_ne_one (by rw [h0, zero_mul] at hchi_prod; exact hchi_prod)
  have hmain :
      ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s)‖ /
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ =
      ‖_root_.RHTower.zetaChi s‖ *
        (‖1 - heat s (primeRayLabel p D.val)‖ /
          ‖1 - heat (1 - s) (primeRayLabel p D.val)‖) := by
    have hcleared :
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ *
          ‖1 - heat s (primeRayLabel p D.val)‖ * ‖_root_.RHTower.zetaChi s‖ =
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - s)‖ *
          ‖1 - heat (1 - s) (primeRayLabel p D.val)‖ := by
      field_simp [hns_ne, hn1s_ne, hcf_s_ne, hcf_1s_ne] at hnorm_q
      linarith
    field_simp [hns_ne, hcf_1s_ne]
    linarith
  rw [hnorm_ret_conj, hnorm_heat_conj, hchi_inv]
  exact ⟨hmain, hmain⟩

private lemma norm_heat_primeRayLabel_eq_rpow (p : Nat.Primes) (k : ℕ) (z : ℂ) :
    ‖heat z (primeRayLabel p k)‖ = (p.val : ℝ) ^ (-(k : ℝ) * z.re) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  rw [norm_heat, energy_primeRayLabel, Real.rpow_def_of_pos hp_pos]
  congr 1
  unfold energy
  have hpnat : ((primePNat p : ℕ+) : ℕ) = p.val := rfl
  rw [hpnat]
  ring

/-- **Quantitative antipodal clock-return trailing-coefficient amplification above height `184`:**
for every `s` with `0 < Re s < 1 / 2` and `184 < |Im s|`,
`‖c_{C_{p,D}}(1 - conj s)‖ / ‖c_{C_{p,D}}(s)‖ ≥ ((1 - p^{-D Re s}) / (1 + p^{-D(1 - Re s)})) * (|Im s| / 7)^{1/2 - Re s}`. -/
theorem continuedClockReturn_antipodal_amplification_above_184
    (p : Nat.Primes) (D : ℕ+) {s : ℂ}
    (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) (him : 184 < |s.im|) :
    ((1 - (p.val : ℝ) ^ (-(D.val : ℝ) * s.re)) /
        (1 + (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re)))) *
      (|s.im| / 7) ^ (1 / 2 - s.re) ≤
    ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) (1 - conj s)‖ /
      ‖meromorphicTrailingCoeffAt (continuedClockReturn p D) s‖ := by
  have hs1 : s.re < 1 := by linarith
  rw [(continuedClockReturn_antipodal_norm_ratio_of_mem_strip p D hs0 hs1).2]
  have hchi_ge := (norm_zetaChi_ge_rpow_above_oneHundredEightyFour hs0 hhi him).2.2
  have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hD_pos : (0 : ℝ) < (D.val : ℝ) := Nat.cast_pos.mpr D.pos
  have hnh_s : ‖heat s (primeRayLabel p D.val)‖ = (p.val : ℝ) ^ (-(D.val : ℝ) * s.re) :=
    norm_heat_primeRayLabel_eq_rpow p D.val s
  have h1cs_re : ((1 : ℂ) - conj s).re = 1 - s.re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  have hnh_1cs : ‖heat (1 - conj s) (primeRayLabel p D.val)‖ =
      (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re)) := by
    rw [norm_heat_primeRayLabel_eq_rpow, h1cs_re]
  have hnum_lt1 : (p.val : ℝ) ^ (-(D.val : ℝ) * s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by nlinarith only [hD_pos, hs0])
  have hnum_ge : 1 - (p.val : ℝ) ^ (-(D.val : ℝ) * s.re) ≤
      ‖(1 : ℂ) - heat s (primeRayLabel p D.val)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (heat s (primeRayLabel p D.val))
    rw [norm_one, hnh_s] at h
    exact h
  have hden_le : ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p D.val)‖ ≤
      1 + (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re)) := by
    have h := norm_sub_le (1 : ℂ) (heat (1 - conj s) (primeRayLabel p D.val))
    rw [norm_one, hnh_1cs] at h
    exact h
  have hden_pos : 0 < ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p D.val)‖ :=
    norm_pos_iff.mpr (clockFactor_ne_zero p D (by rw [h1cs_re]; linarith))
  have hquo_ge :
      (1 - (p.val : ℝ) ^ (-(D.val : ℝ) * s.re)) /
          (1 + (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re))) ≤
        ‖(1 : ℂ) - heat s (primeRayLabel p D.val)‖ /
          ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p D.val)‖ := by
    exact div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
  calc ((1 - (p.val : ℝ) ^ (-(D.val : ℝ) * s.re)) /
          (1 + (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re)))) *
        (|s.im| / 7) ^ (1 / 2 - s.re)
      = (|s.im| / 7) ^ (1 / 2 - s.re) *
          ((1 - (p.val : ℝ) ^ (-(D.val : ℝ) * s.re)) /
            (1 + (p.val : ℝ) ^ (-(D.val : ℝ) * (1 - s.re)))) := mul_comm _ _
    _ ≤ ‖_root_.RHTower.zetaChi s‖ *
          (‖(1 : ℂ) - heat s (primeRayLabel p D.val)‖ /
            ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p D.val)‖) :=
        mul_le_mul hchi_ge hquo_ge (by positivity) (norm_nonneg _)

private lemma tendsto_norm_one_sub_heat_primeRayLabel (p : Nat.Primes) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ‖(1 : ℂ) - heat z (primeRayLabel p (n + 1))‖) atTop (𝓝 1) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.exp (-z.re * energy (primePNat p)) := ⟨_, rfl⟩
  have hr_nn : 0 ≤ r := by rw [hr_def]; exact Real.exp_nonneg _
  have hr_lt1 : r < 1 := by
    rw [hr_def, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (prime_energy_pos p)
  have hpow0 : Tendsto (fun n : ℕ => r ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).comp (tendsto_add_atTop_nat 1)
  have hnorm_eq : (fun n : ℕ => ‖heat z (primeRayLabel p (n + 1))‖) = fun n : ℕ => r ^ (n + 1) := by
    funext n
    rw [norm_heat, energy_primeRayLabel, hr_def, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hheat0 : Tendsto (fun n : ℕ => heat z (primeRayLabel p (n + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, hnorm_eq]
    exact hpow0
  have hsub1 : Tendsto (fun n : ℕ => (1 : ℂ) - heat z (primeRayLabel p (n + 1))) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hheat0
  simpa only [norm_one] using hsub1.norm

/-- **Exact `D → ∞` limit of the antipodal clock-return trailing-coefficient ratio (`0 < Re s < 1`):**
as the prime-block exponent `D = n + 1 → ∞`, the local clock factors `(1 - p^{-Ds})` tend to `1`
and `‖c_{C_{p, n+1}}(1 - conj s)‖ / ‖c_{C_{p, n+1}}(s)‖ → ‖zetaChi (1 - conj s)‖⁻¹ = ‖zetaChi s‖`. -/
theorem tendsto_continuedClockReturn_antipodal_norm_ratio_atTop
    (p : Nat.Primes) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun n : ℕ =>
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) (1 - conj s)‖ /
          ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s‖)
      atTop (𝓝 ((‖_root_.RHTower.zetaChi (1 - conj s)‖)⁻¹)) ∧
    Tendsto
      (fun n : ℕ =>
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) (1 - conj s)‖ /
          ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s‖)
      atTop (𝓝 ‖_root_.RHTower.zetaChi s‖) := by
  have h1cs0 : 0 < ((1 : ℂ) - conj s).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  have ht_num := tendsto_norm_one_sub_heat_primeRayLabel p hs0
  have ht_den := tendsto_norm_one_sub_heat_primeRayLabel p h1cs0
  have ht_quo : Tendsto
      (fun n : ℕ =>
        ‖(1 : ℂ) - heat s (primeRayLabel p (n + 1))‖ /
          ‖(1 : ℂ) - heat (1 - conj s) (primeRayLabel p (n + 1))‖)
      atTop (𝓝 1) := by
    simpa only [div_one] using ht_num.div ht_den one_ne_zero
  have h1 : Tendsto
      (fun n : ℕ =>
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) (1 - conj s)‖ /
          ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s‖)
      atTop (𝓝 ((‖_root_.RHTower.zetaChi (1 - conj s)‖)⁻¹)) := by
    have hmul := ht_quo.const_mul ((‖_root_.RHTower.zetaChi (1 - conj s)‖)⁻¹)
    rw [mul_one] at hmul
    exact hmul.congr fun n =>
      ((continuedClockReturn_antipodal_norm_ratio_of_mem_strip p
        ⟨n + 1, Nat.succ_pos n⟩ hs0 hs1).1).symm
  have h2 : Tendsto
      (fun n : ℕ =>
        ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) (1 - conj s)‖ /
          ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s‖)
      atTop (𝓝 ‖_root_.RHTower.zetaChi s‖) := by
    have hmul := ht_quo.const_mul ‖_root_.RHTower.zetaChi s‖
    rw [mul_one] at hmul
    exact hmul.congr fun n =>
      ((continuedClockReturn_antipodal_norm_ratio_of_mem_strip p
        ⟨n + 1, Nat.succ_pos n⟩ hs0 hs1).2).symm
  exact ⟨h1, h2⟩

/-- **Antipodal clock-return Laurent `RiemannHypothesis` equivalence on the Stage-3 residual strip:**
for any prime `p`, `RiemannHypothesis` holds if and only if at every open-strip pole of
`continuedClockReturn p 1` (and equivalently across `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`),
the `D → ∞` antipodal trailing-coefficient ratio limit equals `1`. -/
theorem rh_iff_continuedClockReturn_antipodal_limit_eq_one (p : Nat.Primes) :
    (RiemannHypothesis ↔
      ∀ s : OpenStrip, meromorphicOrderAt (continuedClockReturn p 1) s.val < 0 →
        Tendsto
          (fun n : ℕ =>
            ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩)
                (1 - conj s.val)‖ /
              ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s.val‖)
          atTop (𝓝 1)) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        meromorphicOrderAt (continuedClockReturn p 1) s = 0) := by
  constructor
  · constructor
    · intro hRH s hpole
      have hζ0 : riemannZeta s.val = 0 := (continuedClockReturn_pole_iff p 1 s).mp hpole
      have hne_triv : ∀ n : ℕ, s.val ≠ -2 * ((n : ℂ) + 1) := by
        intro n heq
        have hre := congrArg Complex.re heq
        have hs0 := s.property.1
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.add_re,
          Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.ofReal_im, Complex.add_im,
          Complex.natCast_im, Complex.one_im, add_zero, mul_zero, sub_zero] at hre
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hs_ne1 : s.val ≠ 1 := fun heq => s.property.2.ne (by rw [heq, Complex.one_re])
      have hre_half : s.val.re = 1 / 2 := hRH s.val hζ0 hne_triv hs_ne1
      have h1cs_self : (1 : ℂ) - conj s.val = s.val := by
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
        · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
      have hconst : (fun n : ℕ =>
          ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩)
              (1 - conj s.val)‖ /
            ‖meromorphicTrailingCoeffAt (continuedClockReturn p ⟨n + 1, Nat.succ_pos n⟩) s.val‖) =
          fun _ => (1 : ℝ) := by
        funext n
        obtain ⟨-, hret_ne, -, -⟩ :=
          continuedClockReturn_trailingCoeff_reflection_of_mem_strip p
            ⟨n + 1, Nat.succ_pos n⟩ s.property.1 s.property.2
        rw [h1cs_self]
        exact div_self (norm_ne_zero_iff.mpr hret_ne)
      rw [hconst]
      exact tendsto_const_nhds
    · intro hlim
      rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
      intro w hw_lo hw_hi hζw
      by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
      · rcases hreg with hgt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
            hgt hζw
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            (by linarith) hw_hi (by linarith) him).1 hζw
      · rw [not_or, not_lt, not_le] at hreg
        obtain ⟨s, hs_def⟩ : ∃ s : ℂ, s = 1 - w := ⟨_, rfl⟩
        have hs0 : 0 < s.re := by rw [hs_def, Complex.sub_re, Complex.one_re]; linarith
        have hs_half : s.re < 1 / 2 := by rw [hs_def, Complex.sub_re, Complex.one_re]; linarith
        have hs1 : s.re < 1 := by linarith
        have hs_im : 184 < |s.im| := by
          rw [hs_def, Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
          exact hreg.2
        have hζs : riemannZeta s = 0 := by
          rw [hs_def]
          exact _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζw (by linarith) hw_hi
        let s_os : OpenStrip := ⟨s, hs0, hs1⟩
        have hpole : meromorphicOrderAt (continuedClockReturn p 1) s_os.val < 0 :=
          (continuedClockReturn_pole_iff p 1 s_os).mpr hζs
        have ht1 := hlim s_os hpole
        have ht2 := (tendsto_continuedClockReturn_antipodal_norm_ratio_atTop p hs0 hs1).2
        have heq_chi : ‖_root_.RHTower.zetaChi s‖ = 1 := tendsto_nhds_unique ht2 ht1
        obtain ⟨h1_lt, h2_lt, h3_le⟩ :=
          norm_zetaChi_ge_rpow_above_oneHundredEightyFour hs0 hs_half hs_im
        linarith
  · constructor
    · intro hRH s hlo hhi him
      have hs0 : 0 < s.re := by linarith
      have hs1 : s.re < 1 := by linarith
      have hζ_ne : riemannZeta s ≠ 0 := by
        intro hζs
        have h1s_lo : 1 / 2 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
        have h1s_hi : (1 - s).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
        exact (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
          (1 - s) h1s_lo h1s_hi
          (_root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζs hs0 hs1)
      have ha_z := HTGeometry.analyticAt_riemannZeta (fun heq => hs1.ne (by rw [heq, Complex.one_re]))
      rw [continuedClockReturn_order p 1 hs0,
        meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero ha_z hζ_ne, neg_zero]
    · intro hord
      rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
      intro w hw_lo hw_hi hζw
      by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
      · rcases hreg with hgt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
            hgt hζw
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            (by linarith) hw_hi (by linarith) him).1 hζw
      · rw [not_or, not_lt, not_le] at hreg
        have hs_lo : 10007 / 80000 ≤ (1 - w).re := by
          rw [Complex.sub_re, Complex.one_re]; linarith [hreg.1]
        have hs_hi : (1 - w).re < 1 / 2 := by
          rw [Complex.sub_re, Complex.one_re]; linarith
        have hs_im : 184 < |(1 - w).im| := by
          rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact hreg.2
        have hζs : riemannZeta (1 - w) = 0 :=
          _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζw (by linarith) hw_hi
        let s_os : OpenStrip := ⟨1 - w, by linarith, by linarith⟩
        have hpole : meromorphicOrderAt (continuedClockReturn p 1) s_os.val < 0 :=
          (continuedClockReturn_pole_iff p 1 s_os).mpr hζs
        have hzero := hord (1 - w) hs_lo hs_hi hs_im
        exact hpole.ne hzero

/-! ### Part 3: Uniqueness, Exact Three-Regime `N → ∞` Operator-Norm Phase Transition, and Stage-3 Bound for Route PGS Whole-Prime-Tail Operators -/

/-- **Uniqueness and pointwise diagonal formula for Route PGS whole-prime-tail operators:**
any `T : Sector N →L[ℂ] Sector N` mapping `lp.single 2 q 1 ↦ lp.single 2 q (entry s β q)` for all
`q : Tail N` satisfies `∀ q, ‖entry s β q‖ ≤ ‖T‖`, equals `lpDiagonalCLM (entry s β) ...`, acts
coordinatewise by `(T f) q = entry s β q * f q`, and is unique. -/
theorem realized_operator_eq_lpDiagonalCLM_and_unique
    {N : ℕ} {s : ℂ} {β : ℝ} (T : Sector N →L[ℂ] Sector N)
    (hT : ∀ q : Tail N, T (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q)) :
    (∀ q : Tail N, ‖entry s β q‖ ≤ ‖T‖) ∧
    (∀ (f : Sector N) (q : Tail N), (T f) q = entry s β q * f q) ∧
    ∀ T' : Sector N →L[ℂ] Sector N,
      (∀ q : Tail N, T' (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q)) → T' = T := by
  have hbd : ∀ q : Tail N, ‖entry s β q‖ ≤ ‖T‖ := fun q => by
    have h := T.le_opNorm (lp.single 2 q (1 : ℂ))
    rwa [hT q, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one] at h
  have hunique : ∀ T' : Sector N →L[ℂ] Sector N,
      (∀ q : Tail N, T' (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q)) → T' = T := by
    intro T' hT'
    refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun q => ?_
    refine ContinuousLinearMap.ext_ring ?_
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hT' q, hT q]
  let D_op : Sector N →L[ℂ] Sector N :=
    _root_.GaloisForLFunctions.lpDiagonalCLM (entry s β) (norm_nonneg T) hbd
  have hD_eq : T = D_op :=
    (hunique D_op
      (_root_.GaloisForLFunctions.lpDiagonalCLM_single (entry s β) (norm_nonneg T) hbd)).symm
  refine ⟨hbd, fun f q => ?_, hunique⟩
  rw [hD_eq]
  rfl

private lemma norm_entry_eq_adjusted {N : ℕ} (s : ℂ) (β : ℝ) (q : Tail N) :
    ‖entry s β q‖ = adjusted s β q.val := by
  have hpos : 0 < (q.val.val : ℝ) ^ β :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr q.val.property.pos) β
  rw [entry, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos, adjusted]

/-- **Exact three-regime operator-norm phase transition on `Sector N = ℓ²({q prime : q > N})`:**
1. **Critical line (`s.re = 1 / 2`):** every realizing operator satisfies `T = 0` and `‖T‖ = 0`.
2. **Critical exponent (`s.re ≠ 1 / 2`, `β = displacement s`):** every realizing operator has
   **exact tail-invariant unit norm `‖T‖ = 1` for every `N : ℕ`**.
3. **Subcritical exponent (`s.re ≠ 1 / 2`, `displacement s < β`):** every realizing operator
   satisfies `0 < ‖T‖ ≤ ((N + 1 : ℕ) : ℝ) ^ (displacement s - β)`, which decays to `0` as `N → ∞`. -/
theorem realized_operator_norm_phase_transition :
    (∀ (N : ℕ) (s : ℂ) (β : ℝ) (T : Sector N →L[ℂ] Sector N),
      s.re = 1 / 2 →
      (∀ q : Tail N, T (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q)) →
      T = 0 ∧ ‖T‖ = 0) ∧
    (∀ (N : ℕ) (s : ℂ) (T : Sector N →L[ℂ] Sector N),
      s.re ≠ 1 / 2 →
      (∀ q : Tail N,
        T (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s (displacement s) q)) →
      ‖T‖ = 1) ∧
    (∀ (s : ℂ) (β : ℝ), s.re ≠ 1 / 2 → displacement s < β →
      (∀ (N : ℕ) (T : Sector N →L[ℂ] Sector N),
        (∀ q : Tail N, T (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q)) →
        0 < ‖T‖ ∧ ‖T‖ ≤ ((N + 1 : ℕ) : ℝ) ^ (displacement s - β)) ∧
      Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (displacement s - β)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N s β T hhalf hT
    have hent0 : ∀ q : Tail N, entry s β q = 0 := fun q => by
      have hadj0 : adjusted s β q.val = 0 := by
        simp only [adjusted, raw_formula, displacement, hhalf, sub_self, abs_zero, neg_zero,
          Real.rpow_zero, zero_mul, zero_div]
      exact norm_eq_zero.mp ((norm_entry_eq_adjusted s β q).trans hadj0)
    have h0_act : ∀ q : Tail N,
        (0 : Sector N →L[ℂ] Sector N) (lp.single 2 q (1 : ℂ)) = lp.single 2 q (entry s β q) := by
      intro q; rw [hent0 q, lp.single_zero, ContinuousLinearMap.zero_apply]
    have hTeq0 : T = 0 :=
      ((realized_operator_eq_lpDiagonalCLM_and_unique T hT).2.2 0 h0_act).symm
    exact ⟨hTeq0, by rw [hTeq0, norm_zero]⟩
  · intro N s T hoff hT
    have club := sharp_tail s hoff N
    have hbd1 : ∀ q : Tail N, ‖entry s (displacement s) q‖ ≤ 1 := fun q => by
      rw [norm_entry_eq_adjusted]
      exact club.1 ⟨q.val, q.property, rfl⟩
    let D_op : Sector N →L[ℂ] Sector N :=
      _root_.GaloisForLFunctions.lpDiagonalCLM (entry s (displacement s)) zero_le_one hbd1
    have hTeq : T = D_op :=
      ((realized_operator_eq_lpDiagonalCLM_and_unique T hT).2.2 D_op
        (_root_.GaloisForLFunctions.lpDiagonalCLM_single (entry s (displacement s))
          zero_le_one hbd1)).symm
    have hle1 : ‖T‖ ≤ 1 := by
      rw [hTeq]
      exact _root_.GaloisForLFunctions.norm_lpDiagonalCLM_le
        (entry s (displacement s)) zero_le_one hbd1
    have hge1 : 1 ≤ ‖T‖ := by
      refine club.2 ?_
      rintro _ ⟨p, hpN, rfl⟩
      have hq := (realized_operator_eq_lpDiagonalCLM_and_unique T hT).1 ⟨p, hpN⟩
      rwa [norm_entry_eq_adjusted] at hq
    exact le_antisymm hle1 hge1
  · intro s β hoff hlt
    refine ⟨fun N T hT => ?_, ?_⟩
    · have club := sharp_tail s hoff N
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hbdN : ∀ q : Tail N,
          ‖entry s β q‖ ≤ ((N + 1 : ℕ) : ℝ) ^ (displacement s - β) := fun q => by
        have hq_pos : (0 : ℝ) < (q.val.val : ℝ) := Nat.cast_pos.mpr q.val.property.pos
        have hq_ge : ((N + 1 : ℕ) : ℝ) ≤ (q.val.val : ℝ) :=
          Nat.cast_le.mpr (Nat.succ_le_of_lt q.property)
        have hreb : adjusted s β q.val =
            (q.val.val : ℝ) ^ (displacement s - β) * adjusted s (displacement s) q.val := by
          unfold adjusted
          rw [Real.rpow_sub hq_pos]
          have hpβ : (q.val.val : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hq_pos β).ne'
          have hpd : (q.val.val : ℝ) ^ (displacement s) ≠ 0 :=
            (Real.rpow_pos_of_pos hq_pos (displacement s)).ne'
          field_simp [hpβ, hpd]
        have hadj_le1 : adjusted s (displacement s) q.val ≤ 1 := club.1 ⟨q.val, q.property, rfl⟩
        have hadj_nn : 0 ≤ adjusted s (displacement s) q.val :=
          div_nonneg (abs_nonneg _) (Real.rpow_nonneg hq_pos.le _)
        have hpow_le : (q.val.val : ℝ) ^ (displacement s - β) ≤
            ((N + 1 : ℕ) : ℝ) ^ (displacement s - β) :=
          Real.rpow_le_rpow_of_nonpos hN1_pos hq_ge (by linarith)
        rw [norm_entry_eq_adjusted, hreb]
        exact (mul_le_of_le_one_right (Real.rpow_nonneg hq_pos.le _) hadj_le1).trans hpow_le
      let D_op : Sector N →L[ℂ] Sector N :=
        _root_.GaloisForLFunctions.lpDiagonalCLM (entry s β)
          (Real.rpow_nonneg hN1_pos.le _) hbdN
      have hTeq : T = D_op :=
        ((realized_operator_eq_lpDiagonalCLM_and_unique T hT).2.2 D_op
          (_root_.GaloisForLFunctions.lpDiagonalCLM_single (entry s β)
            (Real.rpow_nonneg hN1_pos.le _) hbdN)).symm
      have hle_N : ‖T‖ ≤ ((N + 1 : ℕ) : ℝ) ^ (displacement s - β) := by
        rw [hTeq]
        exact _root_.GaloisForLFunctions.norm_lpDiagonalCLM_le (entry s β)
          (Real.rpow_nonneg hN1_pos.le _) hbdN
      have hex_half : ∃ p : Nat.Primes, N < p.val ∧ 1 / 2 < adjusted s (displacement s) p := by
        by_contra hno
        push_neg at hno
        have habs : (1 : ℝ) ≤ 1 / 2 := club.2 (by rintro _ ⟨p, hpN, rfl⟩; exact hno p hpN)
        norm_num at habs
      obtain ⟨p₀, hp₀N, hp₀_gt⟩ := hex_half
      have hp₀_pos : (0 : ℝ) < (p₀.val : ℝ) := Nat.cast_pos.mpr p₀.property.pos
      have hreb₀ : adjusted s β p₀ =
          (p₀.val : ℝ) ^ (displacement s - β) * adjusted s (displacement s) p₀ := by
        unfold adjusted
        rw [Real.rpow_sub hp₀_pos]
        have hpβ : (p₀.val : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hp₀_pos β).ne'
        have hpd : (p₀.val : ℝ) ^ (displacement s) ≠ 0 :=
          (Real.rpow_pos_of_pos hp₀_pos (displacement s)).ne'
        field_simp [hpβ, hpd]
      have hadj₀_pos : 0 < adjusted s β p₀ := by
        rw [hreb₀]
        exact mul_pos (Real.rpow_pos_of_pos hp₀_pos _) (by linarith)
      have hq₀ := (realized_operator_eq_lpDiagonalCLM_and_unique T hT).1 ⟨p₀, hp₀N⟩
      rw [norm_entry_eq_adjusted] at hq₀
      exact ⟨hadj₀_pos.trans_le hq₀, hle_N⟩
    · have hexp_pos : 0 < β - displacement s := sub_pos.mpr hlt
      have hbase := GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hexp_pos
      have hcomp := hbase.comp (tendsto_add_atTop_nat 1)
      exact hcomp.congr fun N => by
        dsimp only [Function.comp_apply]
        rw [show -(β - displacement s) = displacement s - β by ring]

/-- **Unconditional Stage-3 zero-displacement bound (`displacement s.val ≤ 29993 / 80000`) and
uniform prime-tail operator realization across all open-strip zeros:**
every open-strip zero `s : OpenStrip` (`riemannZeta s.val = 0`) satisfies
`10007 / 80000 ≤ s.val.re ≤ 69993 / 80000`, `displacement s.val ≤ 29993 / 80000 < 3 / 8`, and
`Realized N s.val (29993 / 80000)` for every `N : ℕ`. -/
theorem stage3_openStrip_zero_displacement_and_realized
    (s : OpenStrip) (hζ : riemannZeta s.val = 0) :
    (10007 / 80000 : ℝ) ≤ s.val.re ∧
    s.val.re ≤ 69993 / 80000 ∧
    displacement s.val ≤ 29993 / 80000 ∧
    ∀ N : ℕ, Realized N s.val (29993 / 80000) := by
  have hlo : (10007 / 80000 : ℝ) ≤ s.val.re := by
    by_contra hlt
    exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
      s.property.1 (not_le.mp hlt) hζ
  have hhi : s.val.re ≤ 69993 / 80000 := by
    by_contra hgt
    exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
      (not_le.mp hgt) hζ
  have hdisp : displacement s.val ≤ 29993 / 80000 := by
    unfold displacement
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hlo, hhi, hdisp, fun N => (realization_iff N s.val (29993 / 80000)).mpr (Or.inr hdisp)⟩

/-- **Stage-3 residual-strip tightening of Route PGS `rh_iff_bounded_at_zeros`:**
for every `N : ℕ`, `RiemannHypothesis` holds if and only if `Realized N s 0` holds at every zeta
zero in the Stage-3 residual left strip `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`. -/
theorem rh_iff_realized_zero_sub_69993_above_184 (N : ℕ) :
    RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        riemannZeta s = 0 → Realized N s 0 := by
  rw [rh_iff_bounded_at_zeros N]
  constructor
  · intro h s hlo hhi _ hζ
    exact h ⟨s, by linarith, by linarith⟩ hζ
  · intro h s hζ
    obtain ⟨hlo, hhi, -, -⟩ := stage3_openStrip_zero_displacement_and_realized s hζ
    rcases lt_trichotomy s.val.re (1 / 2) with hlt | heq | hgt
    · by_cases him : |s.val.im| ≤ 184
      · exact False.elim ((riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          s.property.1 s.property.2 hlt.ne him).1 hζ)
      · exact h s.val hlo hlt (not_le.mp him) hζ
    · exact (realization_iff N s.val 0).mpr (Or.inl heq)
    · by_cases him : |s.val.im| ≤ 184
      · exact False.elim ((riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          s.property.1 s.property.2 hgt.ne' him).1 hζ)
      · have h1s_lo : 10007 / 80000 ≤ (1 - s.val).re := by
          rw [Complex.sub_re, Complex.one_re]; linarith
        have h1s_hi : (1 - s.val).re < 1 / 2 := by
          rw [Complex.sub_re, Complex.one_re]; linarith
        have h1s_im : 184 < |(1 - s.val).im| := by
          rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact not_le.mp him
        have hζ1 : riemannZeta (1 - s.val) = 0 :=
          _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζ s.property.1 s.property.2
        have hreal1 := h (1 - s.val) h1s_lo h1s_hi h1s_im hζ1
        rw [realization_iff] at hreal1
        rcases hreal1 with heq1 | hdisp1
        · linarith
        · unfold displacement at hdisp1
          have habs : |(1 - s.val).re - 1 / 2| ≤ 0 := hdisp1
          rw [Complex.sub_re, Complex.one_re] at habs
          have := abs_nonneg ((1 - s.val.re) - 1 / 2)
          linarith

#print axioms analyticAt_conj_comp_conj
#print axioms schwarz_meromorphicAt_order_and_trailingCoeff
#print axioms riemannZeta_trailingCoeff_reflection_of_mem_strip
#print axioms continuedClockReturn_trailingCoeff_reflection_of_mem_strip
#print axioms continuedClockReturn_antipodal_norm_ratio_of_mem_strip
#print axioms continuedClockReturn_antipodal_amplification_above_184
#print axioms tendsto_continuedClockReturn_antipodal_norm_ratio_atTop
#print axioms rh_iff_continuedClockReturn_antipodal_limit_eq_one
#print axioms realized_operator_eq_lpDiagonalCLM_and_unique
#print axioms realized_operator_norm_phase_transition
#print axioms stage3_openStrip_zero_displacement_and_realized
#print axioms rh_iff_realized_zero_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ClockReturnReflection
