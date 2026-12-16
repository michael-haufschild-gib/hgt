import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.MultiplicativeGuthMaynardSparseResonanceAndScaleInvariance
import GaloisForLFunctions.MultiscaleMollifiedZetaField.TheTuranCameraSeesBoundedClusters

/-!
# Pole-Cancelled Weil Explicit Formula for Smoothed Dyadic Prime-Gas Modes, Multi-Scale Geometric Turán Cluster Detection, and Over-Length Guth–Maynard Zero-Cluster Density

This module connects the pole-cancelled over-length smoothed dyadic Prime-Gas observable
`smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X`
(`MultiplicativeGuthMaynardSparseResonanceAndScaleInvariance`) to the exact Weil explicit formula of
`Zeta23` and multi-scale weighted Turán power-sum cluster detection
(`TheTuranCameraSeesBoundedClusters`), lifting zero-cluster detection out of the sub-height length
regime `X < T` into the **over-length / sub-linear bandwidth regime `X = 16^ν ≍ T^{1 / θ} ≫ T`
(`0 < θ ≤ 1`)**:

1. **Exact Mellin–Fourier dictionary and all-scale pole-cancelled Weil explicit formula
   (`paperFT_smoothedDyadicTest_eq`, `smoothedDyadicMode_poleCancelled_weilExplicitFormula`,
   `exists_norm_smoothedDyadicMode_add_zeroField_le`)**:
   - For `K_{X, σ}(u) = smoothDyadicWindow(e^u / X) e^{(1/2 - 2σ) u}` (`X ≥ 1`) and every `z ∈ ℂ`,
     `paperFT (K_{X, σ}) z = X^{1/2 - 2σ + i z} · smoothDyadicMellinSymbol(1/2 - 2σ + i z)`.
   - Applying `WeilEF.EF_lit_zetaZeroConfig` to `twist (-ω) K_{X, σ}` (`X ≥ 2`, `ω ∈ ℝ`), the
     `s = 1` pole contribution `paperFT (K_{X, σ}) (-I / 2 + ω)` equals
     `smoothedDyadicSmoothMode (2σ - iω) X` **identically across all `X ≥ 2` and all `ω ∈ ℝ`**,
     leaving only the `s = 0` pole `X^{-(2σ - iω)} Φ₀(-(2σ - iω))` and the Archimedean integral,
     whose combined norm is `O_σ(X^{1/2 - 2σ} (1 + log(2 + |ω|)))` with **no** sub-height
     restriction `X ≤ |ω|`.

2. **Uniform unit-window sector positivity across `0 < σ < 1 / 2` and multi-scale geometric Turán
   cluster detection (`stripSectorFloor_pos_and_re_ge`,
   `exists_geometricScale_smoothedDyadicMode_ge_of_cluster`)**:
   - Across all `0 < σ < 1 / 2`, all nontrivial zeros `ρ ∈ zetaZeroConfig.carrier`, and all
     ordinates `ω ∈ ℝ` in the unit window `|Im ρ + ω| ≤ 1`,
     `Re(smoothDyadicMellinSymbol (ρ - (2σ - iω))) ≥ stripSectorFloor > 0` uniformly.
   - Across integer geometric scales `X_ν = B^ν` (`B ≥ 2`, `ν ∈ [M + 1, M + N]`), the zero field
     is an exact weighted power sum with nodes `B^{ρ - s_ω}` of modulus `B^{Re ρ - 2σ}`, so
     `HTGeometry.exists_norm_weightedPowerSum_ge_scaled` forces at least one scale `B^ν` to
     attain `≥ stripSectorFloor · turanConstant N M · (B^ν)^{Re ρ - 2σ}` minus the exterior
     zero tail and explicit-formula remainder.

3. **Over-length multi-scale Turán + multiplicative Guth–Maynard zero-cluster density
   (`tendsto_zero_overLength_turanClustered_ordinates_guthMaynard`,
   `tendsto_zero_overLength_turanClustered_ordinates_L2`)**:
   - Evaluating the `N` geometric integer scales `X_ν = 16^ν` above `T^{1 / θ}` (`0 < θ ≤ 1`)
     amplifies any cluster-to-exterior depth gap `Δβ > 0` by `T^{Δβ / θ}` while incurring only a
     polylogarithmic Turán loss `(log T)^{-N}`, and coupling with
     `tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard` proves
     `|W(T)| / T^{gmMultExponent α + ε} → 0` (and `|W(T)| / T^{(5/2) α + ε} → 0` on `0 < α ≤ 1 / 5`)
     uniformly for every over-length bandwidth exponent `0 < θ ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact Mellin–Fourier Dictionary and All-Scale Pole-Cancelled Weil Explicit Formula -/

/-- Smooth compactly supported logarithmic test function
`K_{X, σ}(u) = smoothDyadicWindow(e^u / X) · e^{(1/2 - 2σ) u}` (`u ∈ ℝ`). -/
def smoothedDyadicTest (σ : ℝ) (X : ℕ) (u : ℝ) : ℂ :=
  ((smoothDyadicWindow (Real.exp u / (X : ℝ)) * Real.exp ((1 / 2 - 2 * σ) * u) : ℝ) : ℂ)

/-- Smoothed dyadic Prime-Gas zero field
`Z_{ψ₀}(σ, ω, X) = ∑_ρ m_ρ X^{ρ - (2σ - iω)} Φ₀(ρ - (2σ - iω))`. -/
def smoothedDyadicZeroField (σ ω : ℝ) (X : ℕ) : ℂ :=
  let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  ∑' ρ : Zeta23.zetaZeroConfig.carrier,
    (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
      ((X : ℂ) ^ ((ρ : ℂ) - s_ω) * smoothDyadicMellinSymbol ((ρ : ℂ) - s_ω))

/-- Universal positive real-part floor `(cos(log 3) / 9) · Re Φ₀(1)` for
`smoothDyadicMellinSymbol (ρ - (2σ - iω))` across `0 < σ < 1 / 2` and `|Im ρ + ω| ≤ 1`. -/
def stripSectorFloor : ℝ :=
  (Real.cos (Real.log 3) / 9) * (smoothDyadicMellinSymbol 1).re

/-- `smoothedDyadicTest σ X` vanishes outside `(log X, log(3 X))` for every `X ≥ 1`. -/
private lemma smoothedDyadicTest_eq_zero_outside
    (σ : ℝ) {X : ℕ} (hX1 : 1 ≤ X) {u : ℝ}
    (hu : u ≤ Real.log (X : ℝ) ∨ Real.log (3 * (X : ℝ)) ≤ u) :
    smoothedDyadicTest σ X u = 0 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  unfold smoothedDyadicTest
  rcases hu with hlo | hhi
  · have hexp_le : Real.exp u / (X : ℝ) ≤ 1 := by
      rw [div_le_one hX_pos, ← Real.exp_log hX_pos]
      exact Real.exp_le_exp.mpr hlo
    rw [hle1 _ hexp_le, zero_mul, Complex.ofReal_zero]
  · have hexp_ge : 3 ≤ Real.exp u / (X : ℝ) := by
      rw [le_div_iff₀ hX_pos, ← Real.exp_log (by positivity : 0 < 3 * (X : ℝ))]
      exact Real.exp_le_exp.mpr hhi
    rw [hge3 _ hexp_ge, zero_mul, Complex.ofReal_zero]

/-- `smoothedDyadicTest σ X` is `C²` and compactly supported on `ℝ` for every `X ≥ 1`. -/
private lemma smoothedDyadicTest_contDiff_and_compactSupport
    (σ : ℝ) {X : ℕ} (hX1 : 1 ≤ X) :
    ContDiff ℝ 2 (smoothedDyadicTest σ X) ∧ HasCompactSupport (smoothedDyadicTest σ X) := by
  have hcd_w : ContDiff ℝ 2 smoothDyadicWindow := by
    have h1 := GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 2 1 (n := 2)
    have h2 := GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 1 1 (n := 2)
    have heq : smoothDyadicWindow = fun y : ℝ =>
        GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y -
          GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y := rfl
    rw [heq]; exact h1.sub h2
  have hcd_real : ContDiff ℝ 2
      (fun u : ℝ => smoothDyadicWindow (Real.exp u / (X : ℝ)) * Real.exp ((1 / 2 - 2 * σ) * u)) :=
    (hcd_w.comp (Real.contDiff_exp.div_const (X : ℝ))).mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine ⟨Complex.ofRealCLM.contDiff.comp hcd_real, ?_⟩
  refine Zeta23.hasCompactSupport_of_support_subset_abs
    (Λ := |Real.log (X : ℝ)| + |Real.log (3 * (X : ℝ))| + 1) fun u hu => ?_
  by_contra hlt
  have hgt : |Real.log (X : ℝ)| + |Real.log (3 * (X : ℝ))| + 1 < |u| := not_le.mp hlt
  apply hu
  apply smoothedDyadicTest_eq_zero_outside σ hX1
  rcases le_or_gt u 0 with hun | hup
  · left
    rw [abs_of_nonpos hun] at hgt
    have := neg_abs_le (Real.log (X : ℝ))
    linarith [abs_nonneg (Real.log (3 * (X : ℝ)))]
  · right
    rw [abs_of_pos hup] at hgt
    have := le_abs_self (Real.log (3 * (X : ℝ)))
    linarith [abs_nonneg (Real.log (X : ℝ))]

/-- **Exact Mellin–Fourier dictionary (`X ≥ 1`, `σ ∈ ℝ`, `z ∈ ℂ`):**
`paperFT (smoothedDyadicTest σ X) z = X^{1/2 - 2σ + i z} · smoothDyadicMellinSymbol(1/2 - 2σ + i z)`. -/
theorem paperFT_smoothedDyadicTest_eq
    (σ : ℝ) {X : ℕ} (hX1 : 1 ≤ X) (z : ℂ) :
    let w : ℂ := ((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * z
    Zeta23.paperFT (smoothedDyadicTest σ X) z =
      (X : ℂ) ^ w * smoothDyadicMellinSymbol w := by
  intro w
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
    Real.log_le_log hX_pos (by linarith)
  obtain ⟨hw_smooth, _, _, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_cont : Continuous smoothDyadicWindow := hw_smooth.continuous
  let g : ℝ → ℂ := fun u =>
    ((smoothDyadicWindow (Real.exp u / (X : ℝ)) : ℝ) : ℂ) * Complex.exp (w * (u : ℂ))
  have hintegrand_eq : ∀ u : ℝ,
      smoothedDyadicTest σ X u * Complex.exp (Complex.I * z * (u : ℂ)) = g u := by
    intro u
    dsimp only [smoothedDyadicTest, g, w]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  rw [Zeta23.paperFT_def]
  simp_rw [hintegrand_eq]
  have hcompl_zero : ∀ u ∉ Set.Ioc (Real.log (X : ℝ)) (Real.log (3 * (X : ℝ))), g u = 0 := by
    intro u hu
    rw [Set.mem_Ioc, not_and_or] at hu
    have htest0 : smoothedDyadicTest σ X u = 0 := by
      apply smoothedDyadicTest_eq_zero_outside σ hX1
      rcases hu with h1 | h2
      · exact Or.inl (not_lt.mp h1)
      · exact Or.inr (le_of_lt (not_le.mp h2))
    have h0 := hintegrand_eq u
    rw [htest0, zero_mul] at h0
    exact h0.symm
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
    ← intervalIntegral.integral_of_le hlog_le]
  -- Logarithmic substitution `u = log(X * y)` (`du = (1 / y) dy`) on `y ∈ [1, 3]`:
  let f_cov : ℝ → ℝ := fun y => Real.log ((X : ℝ) * y)
  let f'_cov : ℝ → ℝ := fun y => 1 / y
  have hdf : ∀ y ∈ Set.uIcc (1 : ℝ) 3, HasDerivAt f_cov (f'_cov y) y := by
    intro y hy; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hlin : HasDerivAt (fun t : ℝ => (X : ℝ) * t) ((X : ℝ) * 1) y :=
      (hasDerivAt_id y).const_mul (X : ℝ)
    exact (hlin.log (mul_ne_zero hX_pos.ne' hy_pos.ne')).congr_deriv
      (by dsimp only [f'_cov]; field_simp [hX_pos.ne', hy_pos.ne'])
  have hf'_cont : ContinuousOn f'_cov (Set.uIcc (1 : ℝ) 3) := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    exact continuousOn_const.div continuousOn_id fun y hy =>
      (lt_of_lt_of_le zero_lt_one hy.1).ne'
  have hg_cont : ContinuousOn g (f_cov '' Set.uIcc (1 : ℝ) 3) := by
    have hg_all : Continuous g :=
      (Complex.continuous_ofReal.comp
        (hw_cont.comp (Real.continuous_exp.div_const (X : ℝ)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hg_all.continuousOn
  have hcov := intervalIntegral.integral_deriv_smul_comp' hdf hf'_cont hg_cont
  have hf1 : f_cov 1 = Real.log (X : ℝ) := by dsimp only [f_cov]; rw [mul_one]
  have hf3 : f_cov 3 = Real.log (3 * (X : ℝ)) := by dsimp only [f_cov]; rw [mul_comm]
  rw [hf1, hf3] at hcov
  rw [← hcov]
  unfold smoothDyadicMellinSymbol
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hXy_pos : 0 < (X : ℝ) * y := mul_pos hX_pos hy_pos
  dsimp only [Function.comp_apply, f_cov, f'_cov, g]
  rw [Complex.real_smul, Real.exp_log hXy_pos, mul_div_cancel_left₀ y hX_pos.ne',
    Real.log_mul hX_pos.ne' hy_pos.ne', Complex.ofReal_add, mul_add, Complex.exp_add]
  have hX_pow : Complex.exp (w * (Real.log (X : ℝ) : ℂ)) = (X : ℂ) ^ w := by
    rw [← Complex.ofReal_natCast X,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
      ← Complex.ofReal_log hX_pos.le, mul_comm]
  have hy_pow : ((1 / y : ℝ) : ℂ) * Complex.exp (w * (Real.log y : ℂ)) = (y : ℂ) ^ (w - 1) := by
    have h1 : ((1 / y : ℝ) : ℂ) = (y : ℂ) ^ (-1 : ℂ) := by
      rw [one_div, Complex.ofReal_inv, Complex.cpow_neg_one]
    have h2 : Complex.exp (w * (Real.log y : ℂ)) = (y : ℂ) ^ w := by
      rw [Complex.cpow_def_of_ne_zero hyc_ne, ← Complex.ofReal_log hy_pos.le, mul_comm]
    rw [h1, h2, ← Complex.cpow_add _ _ hyc_ne]
    congr 1; ring
  rw [hX_pow]
  calc (((1 / y : ℝ) : ℂ) *
          (((smoothDyadicWindow y : ℝ) : ℂ) * ((X : ℂ) ^ w * Complex.exp (w * (Real.log y : ℂ)))))
      = (X : ℂ) ^ w *
          (((smoothDyadicWindow y : ℝ) : ℂ) *
            (((1 / y : ℝ) : ℂ) * Complex.exp (w * (Real.log y : ℂ)))) := by ring
    _ = (X : ℂ) ^ w * (((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (w - 1)) := by
        rw [hy_pow]

/-- The prime series in Weil's twisted explicit formula for `smoothedDyadicTest σ X` at twist `-ω`
(`X ≥ 2`) collapses identically to `smoothedDyadicVonMangoldtMode (2σ - iω) X`. -/
private lemma tsum_prime_smoothedDyadicTest_eq
    (σ ω : ℝ) {X : ℕ} (hX2 : 2 ≤ X) :
    (∑' n : ℕ,
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        (Complex.exp (-((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
          smoothedDyadicTest σ X (Real.log (n : ℝ)))) =
      smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  unfold smoothedDyadicVonMangoldtMode
  rw [tsum_eq_sum (s := Finset.Icc X (3 * X))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := le_trans hX1 hn_lo
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold smoothedDyadicTest
    rw [Real.exp_log hn_pos]
    have hsqrt_inv : ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) =
        Complex.exp (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_exp]
      congr 1
      rw [show -(1 / 2 : ℝ) * Real.log (n : ℝ) = -(Real.log (n : ℝ) / 2) by ring,
        Real.exp_neg, ← Real.log_sqrt hn_pos.le,
        Real.exp_log (Real.sqrt_pos.mpr hn_pos), one_div]
    have hdiv_vm : ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) =
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have hcpow_n : (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)) =
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          ((Real.exp ((1 / 2 - 2 * σ) * Real.log (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by
      rw [hsqrt_inv, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        Complex.cpow_def_of_ne_zero hnc_ne, ← Complex.ofReal_natCast n,
        ← Complex.ofReal_log hn_pos.le]
      congr 1; push_cast; ring
    rw [hdiv_vm, Complex.ofReal_mul, hcpow_n]
    ring
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos_nat
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
      have hout : Real.log (n : ℝ) ≤ Real.log (X : ℝ) ∨ Real.log (3 * (X : ℝ)) ≤ Real.log (n : ℝ) := by
        by_cases hltX : n < X
        · exact Or.inl (Real.log_le_log hn_pos (Nat.cast_le.mpr hltX.le))
        · have hgt3X : 3 * X < n := by
            by_contra hle
            exact hn (Finset.mem_Icc.mpr ⟨not_lt.mp hltX, not_lt.mp hle⟩)
          exact Or.inr (Real.log_le_log (by positivity) (by exact_mod_cast hgt3X.le))
      rw [smoothedDyadicTest_eq_zero_outside σ hX1 hout, mul_zero, mul_zero]

/-- **Theorem 1a (All-Scale, All-Ordinate Pole-Cancelled Weil Explicit Formula for Smoothed Dyadic
Prime-Gas Modes):**
for every `σ ∈ ℝ`, every `ω ∈ ℝ`, and every integer scale `X ≥ 2` (`s_ω = 2σ - iω`):
1. the zero series `ρ ↦ m_ρ · X^{ρ - s_ω} · Φ₀(ρ - s_ω)` is summable over `zetaZeroConfig.carrier`;
2. `(smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) + smoothedDyadicZeroField σ ω X`
   equals the `s = 0` pole `X^{-s_ω} Φ₀(-s_ω)` plus the Archimedean digamma integral
   `∫ r : ℝ, X^{1/2 - 2σ + i r} Φ₀(1/2 - 2σ + i r) · mu(r - ω)`. -/
theorem smoothedDyadicMode_poleCancelled_weilExplicitFormula
    (σ ω : ℝ) {X : ℕ} (hX2 : 2 ≤ X) :
    let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    (Summable fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
        ((X : ℂ) ^ ((ρ : ℂ) - s_ω) * smoothDyadicMellinSymbol ((ρ : ℂ) - s_ω))) ∧
    (smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) +
        smoothedDyadicZeroField σ ω X =
      (X : ℂ) ^ (-s_ω) * smoothDyadicMellinSymbol (-s_ω) +
        ∫ r : ℝ,
          ((X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)) *
            smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))) *
            (Zeta23.mu (r - ω) : ℂ) := by
  intro s_ω
  have hX1 : 1 ≤ X := by omega
  obtain ⟨hK_cd, hK_cs⟩ := smoothedDyadicTest_contDiff_and_compactSupport σ hX1
  obtain ⟨hs_raw, he_raw⟩ := Zeta23.WeilEF.EF_lit_zetaZeroConfig
    (GaloisForLFunctions.ArithmeticPolarization.twist (-ω) (smoothedDyadicTest σ X))
    (GaloisForLFunctions.ArithmeticPolarization.contDiff_twist hK_cd (-ω))
    (GaloisForLFunctions.ArithmeticPolarization.hasCompactSupport_twist hK_cs (-ω))
  simp_rw [GaloisForLFunctions.ArithmeticPolarization.paperFT_twist] at hs_raw he_raw
  rw [GaloisForLFunctions.ArithmeticPolarization.literatureRHS_twist] at he_raw
  -- Identify `paperFT (smoothedDyadicTest σ X)` at `gammaOf ρ - (-ω)`, `±I/2 - (-ω)`, and `r`:
  have hzero_term : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
        Zeta23.paperFT (smoothedDyadicTest σ X) (Zeta23.gammaOf (ρ : ℂ) - ((-ω : ℝ) : ℂ)) =
      (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
        ((X : ℂ) ^ ((ρ : ℂ) - s_ω) * smoothDyadicMellinSymbol ((ρ : ℂ) - s_ω)) := by
    intro ρ
    rw [paperFT_smoothedDyadicTest_eq σ hX1]
    have hw_ρ :
        ((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (Zeta23.gammaOf (ρ : ℂ) - ((-ω : ℝ) : ℂ)) =
          (ρ : ℂ) - s_ω := by
      apply Complex.ext <;> simp [Zeta23.gammaOf, Complex.div_I, s_ω] <;> ring
    rw [hw_ρ]
  have hs_zero :
      Summable fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
          ((X : ℂ) ^ ((ρ : ℂ) - s_ω) * smoothDyadicMellinSymbol ((ρ : ℂ) - s_ω)) :=
    hs_raw.congr hzero_term
  have htsum_zero :
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zetaZeroConfig.mult ρ : ℂ) *
          Zeta23.paperFT (smoothedDyadicTest σ X) (Zeta23.gammaOf (ρ : ℂ) - ((-ω : ℝ) : ℂ))) =
        smoothedDyadicZeroField σ ω X :=
    tsum_congr hzero_term
  have hpole_zero :
      Zeta23.paperFT (smoothedDyadicTest σ X) (Complex.I / 2 - ((-ω : ℝ) : ℂ)) =
        (X : ℂ) ^ (-s_ω) * smoothDyadicMellinSymbol (-s_ω) := by
    rw [paperFT_smoothedDyadicTest_eq σ hX1]
    have hw0 : ((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (Complex.I / 2 - ((-ω : ℝ) : ℂ)) = -s_ω := by
      apply Complex.ext <;> simp [s_ω] <;> ring
    rw [hw0]
  have hpole_one :
      Zeta23.paperFT (smoothedDyadicTest σ X) (-Complex.I / 2 - ((-ω : ℝ) : ℂ)) =
        smoothedDyadicSmoothMode s_ω X := by
    rw [paperFT_smoothedDyadicTest_eq σ hX1,
      smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.2.2 X hX1 s_ω]
    have hw1 :
        ((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (-Complex.I / 2 - ((-ω : ℝ) : ℂ)) = 1 - s_ω := by
      apply Complex.ext <;> simp [s_ω] <;> ring
    rw [hw1]
  have hneg_log_zero : ∀ n : ℕ, smoothedDyadicTest σ X (-Real.log (n : ℝ)) = 0 := by
    intro n
    apply smoothedDyadicTest_eq_zero_outside σ hX1
    left
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    linarith
  have hprime_eq :
      (∑' n : ℕ,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
              smoothedDyadicTest σ X (Real.log (n : ℝ)) +
            Complex.exp ((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
              smoothedDyadicTest σ X (-Real.log (n : ℝ)))) =
        smoothedDyadicVonMangoldtMode s_ω X := by
    have h1 :
        (∑' n : ℕ,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
                smoothedDyadicTest σ X (Real.log (n : ℝ)) +
              Complex.exp ((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
                smoothedDyadicTest σ X (-Real.log (n : ℝ)))) =
        ∑' n : ℕ,
          ((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
            (Complex.exp (-((-ω : ℝ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
              smoothedDyadicTest σ X (Real.log (n : ℝ))) := by
      refine tsum_congr fun n => ?_
      rw [hneg_log_zero n, mul_zero, add_zero]
    rw [h1]
    exact tsum_prime_smoothedDyadicTest_eq σ ω hX2
  have hgamma_eq :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ r : ℝ,
            Zeta23.paperFT (smoothedDyadicTest σ X) (r : ℂ) *
              (Zeta23.EF.gammaBracket (r + (-ω)) : ℂ)) =
        ∫ r : ℝ,
          ((X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)) *
            smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))) *
            (Zeta23.mu (r - ω) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    rw [paperFT_smoothedDyadicTest_eq σ hX1 (r : ℂ)]
    simp only [Zeta23.EF.gammaBracket, Zeta23.mu, sub_eq_add_neg]
    push_cast
    ring
  rw [htsum_zero, hpole_zero, hpole_one, hprime_eq, hgamma_eq] at he_raw
  refine ⟨hs_zero, ?_⟩
  linear_combination he_raw

/-- Quadratic vertical decay `‖Φ₀(1/2 - 2σ + i r)‖ ≤ C / (1 + r²)` valid for **every** `σ ∈ ℝ`
(including `1 / 4 ≤ σ < 1 / 2`), derived via `paperFT_smoothedDyadicTest_eq` at `X = 1` and
`MultiscaleMollifiedZetaField.norm_paperFT_profile_le`. -/
private lemma exists_norm_smoothDyadicMellinSymbol_half_line_le (σ : ℝ) :
    ∃ C_sym : ℝ, 0 < C_sym ∧ ∀ r : ℝ,
      ‖smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))‖ ≤
        C_sym * (1 + r ^ 2)⁻¹ := by
  let v_σ : ℝ → ℝ := fun t =>
    smoothDyadicWindow (Real.exp (2 * t)) * Real.exp ((1 / 2 - 2 * σ) * (2 * t))
  have hcd_w : ContDiff ℝ 2 smoothDyadicWindow := by
    have h1 := GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 2 1 (n := 2)
    have h2 := GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 1 1 (n := 2)
    exact h1.sub h2
  have hv_cd : ContDiff ℝ 2 v_σ :=
    (hcd_w.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul contDiff_id)))
  have hv_supp : ∀ t : ℝ, v_σ t ≠ 0 → |t| ≤ 1 := by
    obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
    obtain ⟨hlog3_lt, _, _⟩ := cos_log_three_pos
    intro t hne
    by_contra hgt
    have habs : 1 < |t| := not_le.mp hgt
    apply hne
    dsimp only [v_σ]
    rcases le_or_gt t 0 with htn | htp
    · rw [hle1 _ (Real.exp_le_one_iff.mpr (by linarith)), zero_mul]
    · rw [abs_of_pos htp] at habs
      have h3_le : (3 : ℝ) ≤ Real.exp (2 * t) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [hge3 _ h3_le, zero_mul]
  set M_v : ℝ := GaloisForLFunctions.MultiscaleMollifiedZetaField.profileMass v_σ
  have hM_nn : 0 ≤ M_v :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.profileMass_nonneg v_σ
  refine ⟨2 * M_v + 1, by positivity, fun r => ?_⟩
  -- Relate `Φ₀(1/2 - 2σ + i r) = paperFT (smoothedDyadicTest σ 1) r = 2 · paperFT (cplx v_σ) (2 r)`:
  have hft1 := paperFT_smoothedDyadicTest_eq σ (le_rfl : 1 ≤ 1) (r : ℂ)
  simp only [Nat.cast_one, Complex.one_cpow, one_mul] at hft1
  have hscale2 :
      Zeta23.paperFT (smoothedDyadicTest σ 1) (r : ℂ) =
        2 * Zeta23.paperFT (GaloisForLFunctions.MultiscaleMollifiedZetaField.cplx v_σ)
          ((2 * r : ℝ) : ℂ) := by
    rw [Zeta23.paperFT_def, Zeta23.paperFT_def]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => smoothedDyadicTest σ 1 u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)))
      (2 : ℝ)
    rw [abs_of_pos zero_lt_two, inv_inv, Complex.real_smul] at hcomp
    rw [← hcomp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [smoothedDyadicTest, GaloisForLFunctions.MultiscaleMollifiedZetaField.cplx, v_σ]
    simp only [Nat.cast_one, div_one]
    congr 1
    push_cast; ring
  have hprof := GaloisForLFunctions.MultiscaleMollifiedZetaField.norm_paperFT_profile_le
    hv_cd hv_supp ((2 * r : ℝ) : ℂ)
  have him0 : (((2 * r : ℝ) : ℂ)).im = 0 := by simp
  have hnorm_ge : 1 + r ^ 2 ≤ 1 + ‖((2 * r : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg r]
  rw [him0, abs_zero, Real.exp_zero, one_mul] at hprof
  have hft_le :
      ‖Zeta23.paperFT (GaloisForLFunctions.MultiscaleMollifiedZetaField.cplx v_σ)
          ((2 * r : ℝ) : ℂ)‖ * (1 + r ^ 2) ≤ M_v :=
    (mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)).trans hprof
  have hsym_eq :
      ‖smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))‖ =
        2 * ‖Zeta23.paperFT (GaloisForLFunctions.MultiscaleMollifiedZetaField.cplx v_σ)
          ((2 * r : ℝ) : ℂ)‖ := by
    rw [← hft1, hscale2, norm_mul, Complex.norm_ofNat]
  rw [hsym_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + r ^ 2)]
  have : 0 ≤ 1 + r ^ 2 := by positivity
  nlinarith

/-- **Theorem 1b (Uniform All-Scale, All-Ordinate Pole-Cancelled Remainder Bound):**
for every `0 < σ < 1 / 2`, there exists `C_rem > 0` (independent of `X` and `ω`) such that for
every integer `X ≥ 2` and every `ω ∈ ℝ` (`s_ω = 2σ - iω`),
`‖(smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) + smoothedDyadicZeroField σ ω X‖ ≤ C_rem * X^{1/2 - 2σ} * (1 + log(2 + |ω|))`. -/
theorem exists_norm_smoothedDyadicMode_add_zeroField_le
    {σ : ℝ} (hσ0 : 0 < σ) (_hσ12 : σ < 1 / 2) :
    ∃ C_rem : ℝ, 0 < C_rem ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ (ω : ℝ),
        let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
        ‖(smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) +
            smoothedDyadicZeroField σ ω X‖ ≤
          C_rem * (X : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) := by
  obtain ⟨C_sym, hCsym_pos, hCsym⟩ := exists_norm_smoothDyadicMellinSymbol_half_line_le σ
  obtain ⟨A_mu, hAmu⟩ := GaloisForLFunctions.MultiscaleMollifiedZetaField.exists_abs_mu_le
  have hJi : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(7 / 4 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  set J_int : ℝ := ∫ r : ℝ, (1 + ‖r‖) ^ (-(7 / 4 : ℝ))
  have hJ_nn : 0 ≤ J_int := MeasureTheory.integral_nonneg fun _ => by positivity
  set C_rem : ℝ := 2 + C_sym * Real.pi * (|A_mu| + 1) + 8 * C_sym * J_int
  refine ⟨C_rem, by dsimp only [C_rem]; positivity, fun {X} hX2 ω => ?_⟩
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog2ω_nn : 0 ≤ Real.log (2 + |ω|) := Real.log_nonneg (by linarith [abs_nonneg ω])
  rw [(smoothedDyadicMode_poleCancelled_weilExplicitFormula σ ω hX2).2]
  -- 1. `s = 0` pole bound `‖X^{-s_ω} Φ₀(-s_ω)‖ ≤ 2 X^{1/2 - 2σ}`:
  have hpole0_le :
      ‖(X : ℂ) ^ (-s_ω) * smoothDyadicMellinSymbol (-s_ω)‖ ≤
        2 * (X : ℝ) ^ (1 / 2 - 2 * σ) := by
    rw [norm_mul, ← Complex.ofReal_natCast X, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre_neg : (-s_ω).re = -2 * σ := by simp [s_ω]
    rw [hre_neg]
    have hXr : (X : ℝ) ^ (-2 * σ) ≤ (X : ℝ) ^ (1 / 2 - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    obtain ⟨_, _, _, hw_bds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
    have hsym0_le : ‖smoothDyadicMellinSymbol (-s_ω)‖ ≤ 2 := by
      unfold smoothDyadicMellinSymbol
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 : ℝ)) (b := 3)
        (f := fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (-s_ω - 1))
        (C := 1) fun y hy => by
          rw [Set.uIoc_of_le (by norm_num)] at hy
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bds y).1,
            Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
          have hre_y : (-s_ω - 1).re = -2 * σ - 1 := by simp [s_ω]
          rw [hre_y]
          have hy_pow : y ^ (-2 * σ - 1) ≤ 1 := by
            calc y ^ (-2 * σ - 1) ≤ (1 : ℝ) ^ (-2 * σ - 1) :=
                  Real.rpow_le_rpow_of_nonpos zero_lt_one hy.1.le (by linarith)
              _ = 1 := Real.one_rpow _
          exact (mul_le_mul (hw_bds y).2 hy_pow (Real.rpow_nonneg hy_pos.le _) zero_le_one).trans_eq
            (one_mul 1)
      rw [show (3 : ℝ) - 1 = 2 by norm_num, abs_of_nonneg (by norm_num)] at hm
      linarith
    calc (X : ℝ) ^ (-2 * σ) * ‖smoothDyadicMellinSymbol (-s_ω)‖
        ≤ (X : ℝ) ^ (1 / 2 - 2 * σ) * 2 :=
          mul_le_mul hXr hsym0_le (norm_nonneg _) (Real.rpow_nonneg hX_pos.le _)
      _ = 2 * (X : ℝ) ^ (1 / 2 - 2 * σ) := mul_comm _ _
  -- 2. Archimedean Gamma integral bound:
  have harch_le :
      ‖∫ r : ℝ,
          ((X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)) *
            smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))) *
            (Zeta23.mu (r - ω) : ℂ)‖ ≤
        (C_sym * Real.pi * (|A_mu| + 1) + 8 * C_sym * J_int) *
          (X : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) := by
    set P_ω : ℝ := Real.log (2 + |ω|)
    have hLi : Integrable (fun r : ℝ => (1 + r ^ 2)⁻¹) := integrable_inv_one_add_sq
    let maj : ℝ → ℝ := fun r =>
      (X : ℝ) ^ (1 / 2 - 2 * σ) *
        (C_sym * (|A_mu| + P_ω) * (1 + r ^ 2)⁻¹ +
          8 * C_sym * (1 + ‖r‖) ^ (-(7 / 4 : ℝ)))
    have hmaj_int : Integrable maj :=
      ((hLi.const_mul (C_sym * (|A_mu| + P_ω))).add
        (hJi.const_mul (8 * C_sym))).const_mul ((X : ℝ) ^ (1 / 2 - 2 * σ))
    have hpt : ∀ r : ℝ,
        ‖((X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)) *
            smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))) *
            (Zeta23.mu (r - ω) : ℂ)‖ ≤ maj r := by
      intro r
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre_r : (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)).re = 1 / 2 - 2 * σ := by
        simp
      rw [hre_r, mul_assoc]
      dsimp only [maj]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX_pos.le _)
      have hmu_r : |Zeta23.mu (r - ω)| ≤ |A_mu| + P_ω + Real.log (1 + |r|) := by
        have h1 := hAmu (r + (-ω))
        have h2 := GaloisForLFunctions.MultiscaleMollifiedZetaField.log_two_add_abs_add_le r (-ω)
        rw [abs_neg] at h2
        rw [sub_eq_add_neg]
        dsimp only [P_ω]
        linarith [le_abs_self A_mu]
      have htail := GaloisForLFunctions.MultiscaleMollifiedZetaField.inv_mul_log_le
        r (le_rfl : (1 : ℝ) ≤ 1)
      rw [one_mul] at htail
      calc ‖smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))‖ *
              |Zeta23.mu (r - ω)|
          ≤ (C_sym * (1 + r ^ 2)⁻¹) * (|A_mu| + P_ω + Real.log (1 + |r|)) :=
            mul_le_mul (hCsym r) hmu_r (abs_nonneg _) (by positivity)
        _ = C_sym * (|A_mu| + P_ω) * (1 + r ^ 2)⁻¹ +
              C_sym * ((1 + r ^ 2)⁻¹ * Real.log (1 + |r|)) := by ring
        _ ≤ C_sym * (|A_mu| + P_ω) * (1 + r ^ 2)⁻¹ +
              C_sym * (8 * (1 + ‖r‖) ^ (-(7 / 4 : ℝ))) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left htail hCsym_pos.le)
        _ = C_sym * (|A_mu| + P_ω) * (1 + r ^ 2)⁻¹ +
              8 * C_sym * (1 + ‖r‖) ^ (-(7 / 4 : ℝ)) := by ring
    have hint_le := norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall hpt)
    refine hint_le.trans ?_
    have hmaj_eval :
        (∫ r : ℝ, maj r) =
          (X : ℝ) ^ (1 / 2 - 2 * σ) *
            (C_sym * (|A_mu| + P_ω) * Real.pi + 8 * C_sym * J_int) := by
      dsimp only [maj]
      rw [integral_const_mul,
        integral_add (hLi.const_mul _) (hJi.const_mul _),
        integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
    rw [hmaj_eval]
    have hX_nn : 0 ≤ (X : ℝ) ^ (1 / 2 - 2 * σ) := Real.rpow_nonneg hX_pos.le _
    have hlin_P :
        C_sym * (|A_mu| + P_ω) * Real.pi + 8 * C_sym * J_int ≤
          (C_sym * Real.pi * (|A_mu| + 1) + 8 * C_sym * J_int) * (1 + P_ω) := by
      have h1 : 0 ≤ C_sym * Real.pi * |A_mu| * P_ω := by positivity
      have h2 : 0 ≤ 8 * C_sym * J_int * P_ω := by positivity
      have h3 : 0 ≤ C_sym * Real.pi := by positivity
      nlinarith only [h1, h2, h3, hlog2ω_nn]
    calc (X : ℝ) ^ (1 / 2 - 2 * σ) * (C_sym * (|A_mu| + P_ω) * Real.pi + 8 * C_sym * J_int)
        ≤ (X : ℝ) ^ (1 / 2 - 2 * σ) *
            ((C_sym * Real.pi * (|A_mu| + 1) + 8 * C_sym * J_int) * (1 + P_ω)) :=
          mul_le_mul_of_nonneg_left hlin_P hX_nn
      _ = (C_sym * Real.pi * (|A_mu| + 1) + 8 * C_sym * J_int) *
            (X : ℝ) ^ (1 / 2 - 2 * σ) * (1 + P_ω) := by ring
  have htri := norm_add_le
    ((X : ℂ) ^ (-s_ω) * smoothDyadicMellinSymbol (-s_ω))
    (∫ r : ℝ,
      ((X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ)) *
        smoothDyadicMellinSymbol (((1 / 2 - 2 * σ : ℝ) : ℂ) + Complex.I * (r : ℂ))) *
        (Zeta23.mu (r - ω) : ℂ))
  have hpole_up :
      2 * (X : ℝ) ^ (1 / 2 - 2 * σ) ≤
        2 * (X : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) := by
    have hX_nn : 0 ≤ (X : ℝ) ^ (1 / 2 - 2 * σ) := Real.rpow_nonneg hX_pos.le _
    nlinarith only [hX_nn, hlog2ω_nn]
  dsimp only [C_rem]
  linarith [htri, hpole0_le, hpole_up, harch_le]

/-! ### Part 2: Uniform Strip Sector Positivity and Multi-Scale Geometric Turán Cluster Detection -/

/-- **Theorem 2a (Uniform Unit-Window Sector Positivity Across `0 < σ < 1 / 2`):**
`stripSectorFloor > 0`, and for every `0 < σ < 1 / 2`, every nontrivial zero
`ρ ∈ zetaZeroConfig.carrier`, and every ordinate `ω ∈ ℝ` satisfying `|Im ρ + ω| ≤ 1`,
`stripSectorFloor ≤ (smoothDyadicMellinSymbol (ρ - (2σ - iω))).re`. -/
theorem stripSectorFloor_pos_and_re_ge :
    0 < stripSectorFloor ∧
    ∀ {σ : ℝ}, 0 < σ → σ < 1 / 2 →
      ∀ (ρ : Zeta23.zetaZeroConfig.carrier) {ω : ℝ},
        |(ρ : ℂ).im + ω| ≤ 1 →
        stripSectorFloor ≤
          (smoothDyadicMellinSymbol
            ((ρ : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))).re := by
  obtain ⟨_, _, hcos3_pos⟩ := cos_log_three_pos
  obtain ⟨_, hpos_r, _⟩ := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
  obtain ⟨hw_smooth, _, _, hw_bds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hΦ1_pos : 0 < (smoothDyadicMellinSymbol (1 : ℂ)).re := by
    simpa using hpos_r 1
  have hfloor_pos : 0 < stripSectorFloor := by
    unfold stripSectorFloor; positivity
  refine ⟨hfloor_pos, fun {σ} hσ0 hσ12 ρ {ω} hω_sec => ?_⟩
  have hρ_nt : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  have hρ_re_lo : 0 < (ρ : ℂ).re := hρ_nt.2.1
  have hρ_re_hi : (ρ : ℂ).re < 1 := hρ_nt.2.2
  set r : ℝ := (ρ : ℂ).re - 2 * σ
  set τ : ℝ := (ρ : ℂ).im + ω
  have hr_lo : -1 < r := by dsimp only [r]; linarith
  have harg_eq :
      (ρ : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
        (r : ℂ) + (τ : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r, τ] <;> ring
  rw [harg_eq]
  have hsec := (re_smoothDyadicMellinSymbol_ge_cos_log_three_mul r hω_sec).1
  -- Lower-bound `(smoothDyadicMellinSymbol r).re ≥ (1 / 9) * (smoothDyadicMellinSymbol 1).re`:
  have hre_real : ∀ a : ℝ,
      (smoothDyadicMellinSymbol (a : ℂ)).re =
        ∫ y in (1 : ℝ)..(3 : ℝ), smoothDyadicWindow y * y ^ (a - 1) := by
    intro a
    have heq_c :
        smoothDyadicMellinSymbol (a : ℂ) =
          ((∫ y in (1 : ℝ)..(3 : ℝ), smoothDyadicWindow y * y ^ (a - 1) : ℝ) : ℂ) := by
      unfold smoothDyadicMellinSymbol
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hy_pos.le]
      push_cast; rfl
    rw [heq_c, Complex.ofReal_re]
  have hr_ge_ninth :
      (1 / 9 : ℝ) * (smoothDyadicMellinSymbol (1 : ℂ)).re ≤
        (smoothDyadicMellinSymbol (r : ℂ)).re := by
    have h1_eq : ((1 : ℝ) : ℂ) = (1 : ℂ) := Complex.ofReal_one
    rw [← h1_eq, hre_real 1, hre_real r, ← intervalIntegral.integral_const_mul]
    have hint_lhs : IntervalIntegrable
        (fun y : ℝ => (1 / 9 : ℝ) * (smoothDyadicWindow y * y ^ ((1 : ℝ) - 1))) volume 1 3 := by
      refine ((hw_smooth.continuous.continuousOn.mul ?_).const_mul (1 / 9)).intervalIntegrable_of_Icc
        (by norm_num)
      exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [hy.1])
    have hint_rhs : IntervalIntegrable
        (fun y : ℝ => smoothDyadicWindow y * y ^ (r - 1)) volume 1 3 := by
      refine (hw_smooth.continuous.continuousOn.mul ?_).intervalIntegrable_of_Icc (by norm_num)
      exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [hy.1])
    refine intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 3)
      hint_lhs hint_rhs fun y hy => ?_
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [sub_self, Real.rpow_zero, mul_one, mul_comm (1 / 9 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_bds y).1
    calc (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ y ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hy_pos hy.2 (by norm_num)
      _ ≤ y ^ (r - 1) := Real.rpow_le_rpow_of_exponent_le hy.1 (by linarith)
  rw [show (smoothDyadicMellinSymbol 1).re = (smoothDyadicMellinSymbol ((1 : ℝ) : ℂ)).re by simp]
    at hfloor_pos ⊢
  unfold stripSectorFloor
  calc (Real.cos (Real.log 3) / 9) * (smoothDyadicMellinSymbol (1 : ℂ)).re
      = Real.cos (Real.log 3) * ((1 / 9 : ℝ) * (smoothDyadicMellinSymbol (1 : ℂ)).re) := by ring
    _ ≤ Real.cos (Real.log 3) * (smoothDyadicMellinSymbol (r : ℂ)).re :=
        mul_le_mul_of_nonneg_left hr_ge_ninth hcos3_pos.le
    _ ≤ (smoothDyadicMellinSymbol ((r : ℂ) + (τ : ℂ) * Complex.I)).re := hsec

/-- Exact geometric-scale power-sum factorization
`((B^ν : ℕ) : ℂ)^{ρ - s_ω} = ((B : ℂ)^{ρ - s_ω})^ν` with node modulus `B^{Re ρ - 2σ}`. -/
private lemma geometricScale_cpow_eq_pow_and_norm
    {B : ℕ} (hB1 : 1 ≤ B) (ν : ℕ) (z : ℂ) :
    (((B ^ ν : ℕ) : ℂ) ^ z = ((B : ℂ) ^ z) ^ ν) ∧
    ‖(B : ℂ) ^ z‖ = (B : ℝ) ^ z.re := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  have hBc_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBν_pos : (0 : ℝ) < ((B ^ ν : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.one_le_pow ν B hB1)
  have hBν_ne : ((B ^ ν : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := Nat.one_le_pow ν B hB1; omega)
  refine ⟨?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero hBν_ne, Complex.cpow_def_of_ne_zero hBc_ne,
      ← Complex.exp_nat_mul, ← Complex.ofReal_natCast (B ^ ν), ← Complex.ofReal_natCast B,
      ← Complex.ofReal_log hBν_pos.le, ← Complex.ofReal_log hB_pos.le,
      Nat.cast_pow, Real.log_pow]
    congr 1; push_cast; ring
  · rw [← Complex.ofReal_natCast B, Complex.norm_cpow_eq_rpow_re_of_pos hB_pos]

/-- **Theorem 2b (Multi-Scale Geometric Weighted Turán Cluster Detection for the Smoothed Dyadic
Zero Field):**
for any integer base `B ≥ 2`, starting exponent `M : ℕ`, cluster-size cap `N ≥ 1`,
`0 < σ < 1 / 2`, ordinate `ω ∈ ℝ`, and finite cluster `s ⊆ zetaZeroConfig.carrier` of size
`s.card ≤ N` inside `|Im ρ' + ω| ≤ 1` containing `ρ ∈ s` with `1 / 2 ≤ Re ρ`, if the exterior
zero tail has mass `≤ Λ_ext` across `ν ∈ [M + 1, M + N]`, then at some geometric scale `X = B^ν`
(`M + 1 ≤ ν ≤ M + N`) the zero field has norm at least
`stripSectorFloor · turanConstant N M · (B^ν)^{Re ρ - 2σ} - Λ_ext`. -/
theorem exists_geometricScale_smoothedDyadicZeroField_ge_of_cluster
    {B M N : ℕ} (hB2 : 2 ≤ B) (hN1 : 1 ≤ N)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2) (ω : ℝ)
    {s : Finset Zeta23.zetaZeroConfig.carrier} (hcard : s.card ≤ N)
    (hsec : ∀ ρ' ∈ s, |(ρ' : ℂ).im + ω| ≤ 1)
    {ρ : Zeta23.zetaZeroConfig.carrier} (hρ : ρ ∈ s) (_hb : 1 / 2 ≤ (ρ : ℂ).re)
    {Λ_ext : ℕ → ℝ}
    (houter : ∀ ν : ℕ, M + 1 ≤ ν → ν ≤ M + N →
      ∀ F : Finset Zeta23.zetaZeroConfig.carrier, Disjoint F s →
        (∑ ρ' ∈ F,
          (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
            (((B ^ ν : ℕ) : ℝ) ^ ((ρ' : ℂ).re - 2 * σ) *
              ‖smoothDyadicMellinSymbol
                ((ρ' : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)) ≤ Λ_ext ν) :
    ∃ ν : ℕ, M + 1 ≤ ν ∧ ν ≤ M + N ∧
      stripSectorFloor *
          GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M *
          ((B ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ) - Λ_ext ν ≤
        ‖smoothedDyadicZeroField σ ω (B ^ ν)‖ := by
  classical
  have hB1 : 1 ≤ B := by omega
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB1
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  obtain ⟨hfloor_pos, hfloor_re⟩ := stripSectorFloor_pos_and_re_ge
  set s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  have hs_ne : s.Nonempty := ⟨ρ, hρ⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s (fun ρ' => ((ρ' : ℂ)).re) hs_ne
  let w_wt : Zeta23.zetaZeroConfig.carrier → ℂ := fun ρ' =>
    (Zeta23.zetaZeroConfig.mult ρ' : ℂ) * smoothDyadicMellinSymbol ((ρ' : ℂ) - s_ω)
  let z_node : Zeta23.zetaZeroConfig.carrier → ℂ := fun ρ' => (B : ℂ) ^ ((ρ' : ℂ) - s_ω)
  set Z : ℝ := (B : ℝ) ^ (((i₀ : ℂ)).re - 2 * σ)
  have hZ0 : 0 < Z := Real.rpow_pos_of_pos hB_pos _
  have hzi₀ : ‖z_node i₀‖ = Z := by
    dsimp only [z_node, Z]
    rw [(geometricScale_cpow_eq_pow_and_norm hB1 0 ((i₀ : ℂ) - s_ω)).2]
    congr 1; simp [s_ω]
  have hrew : ∀ ρ' ∈ s, stripSectorFloor ≤ (w_wt ρ').re := by
    intro ρ' hρ'
    have hm1 : (1 : ℝ) ≤ Zeta23.zetaZeroConfig.mult ρ' := by
      exact_mod_cast Zeta23.zetaZeroConfig.one_le_mult ρ' ρ'.2
    have hre_eq : (w_wt ρ').re =
        (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
          (smoothDyadicMellinSymbol ((ρ' : ℂ) - s_ω)).re := by
      dsimp only [w_wt]
      have hc : ((Zeta23.zetaZeroConfig.mult ρ' : ℕ) : ℂ) =
          (((Zeta23.zetaZeroConfig.mult ρ' : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.re_ofReal_mul]
    rw [hre_eq]
    have h1 := hfloor_re hσ0 hσ12 ρ' (hsec ρ' hρ')
    exact h1.trans (le_mul_of_one_le_left (hfloor_pos.le.trans h1) hm1)
  have htop : ∀ t' : ℝ, 1 - 1 / ((M : ℝ) + 2 * s.card + 2) ≤ t' → t' ≤ 1 →
      stripSectorFloor ≤ ‖∑ i ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖), w_wt i‖ := by
    intro t' _ ht'
    have hmem : i₀ ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖) :=
      Finset.mem_filter.mpr ⟨hi₀, by rw [hzi₀]; nlinarith⟩
    have hsum : (w_wt i₀).re ≤
        ∑ i ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖), (w_wt i).re :=
      Finset.single_le_sum (f := fun i => (w_wt i).re)
        (fun i hi => hfloor_pos.le.trans (hrew i (Finset.mem_filter.mp hi).1)) hmem
    calc stripSectorFloor ≤ (w_wt i₀).re := hrew i₀ hi₀
      _ ≤ ∑ i ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖), (w_wt i).re := hsum
      _ = (∑ i ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖), w_wt i).re :=
          (Complex.re_sum _ _).symm
      _ ≤ ‖∑ i ∈ s.filter (fun i => t' * Z ≤ ‖z_node i‖), w_wt i‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
  obtain ⟨ν, hν1, hν2, hν⟩ :=
    GaloisForLFunctions.HTGeometry.exists_norm_weightedPowerSum_ge_scaled
      s z_node w_wt hZ0 ⟨i₀, hi₀, hzi₀.ge⟩ M hfloor_pos htop
  have hνN : ν ≤ M + N := by omega
  have hBν2 : 2 ≤ B ^ ν := by
    calc 2 ≤ B ^ 1 := by rw [pow_one]; exact hB2
      _ ≤ B ^ ν := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨ν, hν1, hνN, ?_⟩
  have hcard1 : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
  have hκ_mono :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant_le hcard1 hcard M
  have hκ_pos :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant_pos hN1 M
  have hZν_ge : ((B ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ) ≤ Z ^ ν := by
    dsimp only [Z]
    rw [Nat.cast_pow, ← Real.rpow_natCast ((B : ℝ) ^ _), ← Real.rpow_natCast (B : ℝ) ν,
      ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hB_ge1 ?_
    have hle_re : (ρ : ℂ).re ≤ ((i₀ : ℂ)).re := hmax ρ hρ
    have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith only [hle_re, hν_nn]
  have hcluster_ge :
      stripSectorFloor *
          GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M *
          ((B ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ) ≤
        ‖∑ i ∈ s, w_wt i * z_node i ^ ν‖ := by
    have h1 :
        stripSectorFloor * Z ^ ν /
            (2 * (Real.exp 1 * s.card *
              (6 * ((s.card : ℝ) + 1) * ((M : ℝ) + 2 * s.card + 2)) ^ s.card)) =
          stripSectorFloor *
            GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant s.card M * Z ^ ν := by
      unfold GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant
      ring
    rw [h1] at hν
    refine le_trans ?_ hν
    exact mul_le_mul (mul_le_mul_of_nonneg_left hκ_mono hfloor_pos.le) hZν_ge
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hsum_zero := (smoothedDyadicMode_poleCancelled_weilExplicitFormula σ ω hBν2).1
  have htail := GaloisForLFunctions.MultiscaleMollifiedZetaField.norm_tsum_sub_sum_le
    hsum_zero s (c := Λ_ext ν) fun F hF => by
      refine le_trans ?_ (houter ν hν1 hνN F hF)
      refine Finset.sum_le_sum fun ρ' _ => ?_
      have hBν_pos : (0 : ℝ) < ((B ^ ν : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [norm_mul, norm_mul, Complex.norm_natCast,
        ← Complex.ofReal_natCast (B ^ ν), Complex.norm_cpow_eq_rpow_re_of_pos hBν_pos]
      have hre_ρ : ((ρ' : ℂ) - s_ω).re = (ρ' : ℂ).re - 2 * σ := by simp [s_ω]
      rw [hre_ρ]
  have hfinite_eq :
      (∑ ρ' ∈ s,
        (Zeta23.zetaZeroConfig.mult ρ' : ℂ) *
          ((((B ^ ν : ℕ) : ℂ) ^ ((ρ' : ℂ) - s_ω)) * smoothDyadicMellinSymbol ((ρ' : ℂ) - s_ω))) =
      ∑ i ∈ s, w_wt i * z_node i ^ ν := by
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    dsimp only [w_wt, z_node]
    rw [(geometricScale_cpow_eq_pow_and_norm hB1 ν ((ρ' : ℂ) - s_ω)).1]
    ring
  rw [hfinite_eq] at htail
  change ‖smoothedDyadicZeroField σ ω (B ^ ν) - ∑ i ∈ s, w_wt i * z_node i ^ ν‖ ≤ Λ_ext ν at htail
  have htri := norm_sub_norm_le (∑ i ∈ s, w_wt i * z_node i ^ ν) (smoothedDyadicZeroField σ ω (B ^ ν))
  rw [norm_sub_rev] at htri
  linarith

/-- **Theorem 2c (Multi-Scale Geometric Weighted Turán Transfer to the Prime-Gas Observable):**
under the hypotheses of `exists_geometricScale_smoothedDyadicZeroField_ge_of_cluster` and any
explicit-formula remainder constant `C_rem` from `exists_norm_smoothedDyadicMode_add_zeroField_le`,
some integer geometric scale `X = B^ν` (`M + 1 ≤ ν ≤ M + N`) satisfies
`stripSectorFloor · turanConstant N M · (B^ν)^{Re ρ - 2σ} - Λ_ext ν - C_rem · (B^ν)^{1/2 - 2σ} (1 + log(2 + |ω|)) ≤ ‖smoothedDyadicVonMangoldtMode (2σ - iω) (B^ν) - smoothedDyadicSmoothMode (2σ - iω) (B^ν)‖`. -/
theorem exists_geometricScale_smoothedDyadicMode_ge_of_cluster
    {B M N : ℕ} (hB2 : 2 ≤ B) (hN1 : 1 ≤ N)
    {σ C_rem : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hCrem : ∀ {X : ℕ}, 2 ≤ X → ∀ (ω₀ : ℝ),
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
      ‖(smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X) +
          smoothedDyadicZeroField σ ω₀ X‖ ≤
        C_rem * (X : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω₀|)))
    (ω : ℝ)
    {s : Finset Zeta23.zetaZeroConfig.carrier} (hcard : s.card ≤ N)
    (hsec : ∀ ρ' ∈ s, |(ρ' : ℂ).im + ω| ≤ 1)
    {ρ : Zeta23.zetaZeroConfig.carrier} (hρ : ρ ∈ s) (hb : 1 / 2 ≤ (ρ : ℂ).re)
    {Λ_ext : ℕ → ℝ}
    (houter : ∀ ν : ℕ, M + 1 ≤ ν → ν ≤ M + N →
      ∀ F : Finset Zeta23.zetaZeroConfig.carrier, Disjoint F s →
        (∑ ρ' ∈ F,
          (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
            (((B ^ ν : ℕ) : ℝ) ^ ((ρ' : ℂ).re - 2 * σ) *
              ‖smoothDyadicMellinSymbol
                ((ρ' : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)) ≤ Λ_ext ν) :
    ∃ ν : ℕ, M + 1 ≤ ν ∧ ν ≤ M + N ∧
      let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      stripSectorFloor *
          GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M *
          ((B ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ) - Λ_ext ν -
        C_rem * ((B ^ ν : ℕ) : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) ≤
        ‖smoothedDyadicVonMangoldtMode s_ω (B ^ ν) - smoothedDyadicSmoothMode s_ω (B ^ ν)‖ := by
  obtain ⟨ν, hν1, hνN, hZ_ge⟩ :=
    exists_geometricScale_smoothedDyadicZeroField_ge_of_cluster
      hB2 hN1 hσ0 hσ12 ω hcard hsec hρ hb houter
  have hBν2 : 2 ≤ B ^ ν := by
    calc 2 ≤ B ^ 1 := by rw [pow_one]; exact hB2
      _ ≤ B ^ ν := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨ν, hν1, hνN, ?_⟩
  intro s_ω
  have hrem := hCrem hBν2 ω
  change ‖(smoothedDyadicVonMangoldtMode s_ω (B ^ ν) - smoothedDyadicSmoothMode s_ω (B ^ ν)) +
      smoothedDyadicZeroField σ ω (B ^ ν)‖ ≤ _ at hrem
  have htri := norm_sub_le
    ((smoothedDyadicVonMangoldtMode s_ω (B ^ ν) - smoothedDyadicSmoothMode s_ω (B ^ ν)) +
      smoothedDyadicZeroField σ ω (B ^ ν))
    (smoothedDyadicVonMangoldtMode s_ω (B ^ ν) - smoothedDyadicSmoothMode s_ω (B ^ ν))
  rw [add_sub_cancel_left] at htri
  linarith

/-! ### Part 3: Over-Length Multi-Scale Turán + Multiplicative Guth–Maynard Zero-Cluster Density -/

/-- Over-length geometric Turán starting exponent `⌈log(T + 2) / (θ log 16)⌉₊ + 1` placing all
`N` geometric integer scales `X_ν = 16^ν` (`ν ∈ [M_θ(T) + 1, M_θ(T) + N]`) strictly above
`(T + 2)^{1 / θ}` while incurring only polylogarithmic Turán loss `(log T)^{-N}`. -/
def overLengthTuranStart (θ : ℝ) (T : ℕ) : ℕ :=
  ⌈Real.log ((T : ℝ) + 2) / (θ * Real.log 16)⌉₊ + 1

/-- Scale horizon, polylogarithmic Turán lower bound, and `atTop` divergence of the over-length
geometric scale sequence `16 ^ (overLengthTuranStart θ T + j)` (`0 < θ ≤ 1`, `1 ≤ N`). -/
private lemma overLengthTuranStart_scale_bounds
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {N : ℕ} (hN1 : 1 ≤ N) :
    (∀ (j : ℕ), Tendsto (fun T : ℕ => 16 ^ (overLengthTuranStart θ T + j)) atTop atTop) ∧
    (∃ c_tur : ℝ, 0 < c_tur ∧
      ∀ (T : ℕ) {ν : ℕ},
        overLengthTuranStart θ T + 1 ≤ ν →
        ν ≤ overLengthTuranStart θ T + N →
        16 ≤ 16 ^ ν ∧
        (T : ℝ) + 2 ≤ ((16 ^ ν : ℕ) : ℝ) ^ θ ∧
        ((16 ^ ν : ℕ) : ℝ) ^ θ ≤ (16 : ℝ) ^ (N + 2) * ((T : ℝ) + 2) ∧
        c_tur / (Real.log (4 * ((16 ^ ν : ℕ) : ℝ))) ^ N ≤
          GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N
            (overLengthTuranStart θ T)) := by
  have hlog16_gt2 : (2 : ℝ) < Real.log 16 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    have hl2 := Real.log_two_gt_d9
    push_cast; linarith
  have hlog16_pos : 0 < Real.log 16 := by linarith
  have hθlog16_pos : 0 < θ * Real.log 16 := mul_pos hθ0 hlog16_pos
  -- (1) Divergence `16 ^ (overLengthTuranStart θ T + j) → ∞` as `T → ∞`:
  have htend : ∀ j : ℕ, Tendsto (fun T : ℕ => 16 ^ (overLengthTuranStart θ T + j)) atTop atTop := by
    intro j
    have hlog_atTop :
        Tendsto (fun T : ℕ => Real.log ((T : ℝ) + 2) / (θ * Real.log 16)) atTop atTop :=
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const hθlog16_pos
    have hceil_atTop : Tendsto (fun T : ℕ => overLengthTuranStart θ T) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [hlog_atTop.eventually_ge_atTop (b : ℝ)] with T hT
      have h1 : (b : ℝ) ≤ (⌈Real.log ((T : ℝ) + 2) / (θ * Real.log 16)⌉₊ : ℝ) :=
        hT.trans (Nat.le_ceil _)
      have h2 : b ≤ ⌈Real.log ((T : ℝ) + 2) / (θ * Real.log 16)⌉₊ := Nat.cast_le.mp h1
      unfold overLengthTuranStart; omega
    refine Filter.tendsto_atTop_mono (fun T => ?_) hceil_atTop
    calc overLengthTuranStart θ T
        ≤ overLengthTuranStart θ T + j := Nat.le_add_right _ _
      _ ≤ 2 ^ (overLengthTuranStart θ T + j) := le_of_lt Nat.lt_two_pow_self
      _ ≤ 16 ^ (overLengthTuranStart θ T + j) :=
          Nat.pow_le_pow_left (by norm_num) _
  refine ⟨htend, ?_⟩
  -- (2) Scale bounds and polylogarithmic Turán constant bound:
  set c_tur : ℝ :=
    1 / (2 * Real.exp 1 * (N : ℝ) * (6 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) ^ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hctur_pos : 0 < c_tur := by dsimp only [c_tur]; positivity
  refine ⟨c_tur, hctur_pos, fun T {ν} hν_lo hν_hi => ?_⟩
  set M_T : ℕ := overLengthTuranStart θ T
  have hν_ge2 : 2 ≤ ν := by dsimp only [M_T, overLengthTuranStart] at hν_lo; omega
  have h16_le : 16 ≤ 16 ^ ν := by
    calc 16 = 16 ^ 1 := (pow_one 16).symm
      _ ≤ 16 ^ ν := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT2_pos : 0 < (T : ℝ) + 2 := by positivity
  have hlogT2_nn : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg T])
  have h16ν_rpow :
      ((16 ^ ν : ℕ) : ℝ) ^ θ = Real.exp ((ν : ℝ) * (θ * Real.log 16)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (16 : ℝ) ^ ν),
      Real.log_pow]
    congr 1; ring
  have hscale_lo : (T : ℝ) + 2 ≤ ((16 ^ ν : ℕ) : ℝ) ^ θ := by
    rw [h16ν_rpow, ← Real.exp_log hT2_pos]
    refine Real.exp_le_exp.mpr ?_
    have hM_ge : Real.log ((T : ℝ) + 2) / (θ * Real.log 16) ≤ (M_T : ℝ) := by
      dsimp only [M_T, overLengthTuranStart]; push_cast
      linarith [Nat.le_ceil (Real.log ((T : ℝ) + 2) / (θ * Real.log 16))]
    have hν_ge : (M_T : ℝ) ≤ (ν : ℝ) := Nat.cast_le.mpr (by omega)
    exact (div_le_iff₀ hθlog16_pos).mp (hM_ge.trans hν_ge)
  have hscale_hi : ((16 ^ ν : ℕ) : ℝ) ^ θ ≤ (16 : ℝ) ^ (N + 2) * ((T : ℝ) + 2) := by
    rw [h16ν_rpow, mul_comm ((16 : ℝ) ^ (N + 2)),
      ← Real.exp_log hT2_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (16 : ℝ) ^ (N + 2)),
      ← Real.exp_add, Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hceil_lt :
        (⌈Real.log ((T : ℝ) + 2) / (θ * Real.log 16)⌉₊ : ℝ) ≤
          Real.log ((T : ℝ) + 2) / (θ * Real.log 16) + 1 := by
      rcases eq_or_gt_of_le (div_nonneg hlogT2_nn hθlog16_pos.le) with h0 | hpos
      · rw [← h0, Nat.ceil_zero, Nat.cast_zero]; linarith
      · exact (Nat.ceil_lt_add_one hpos.le).le
    have hν_le :
        (ν : ℝ) ≤ Real.log ((T : ℝ) + 2) / (θ * Real.log 16) + ((N + 2 : ℕ) : ℝ) := by
      have h1 : (ν : ℝ) ≤ (M_T : ℝ) + (N : ℝ) := by exact_mod_cast hν_hi
      dsimp only [M_T, overLengthTuranStart] at h1
      push_cast at h1 ⊢
      linarith
    have hm := mul_le_mul_of_nonneg_right hν_le hθlog16_pos.le
    rw [add_mul, div_mul_cancel₀ _ hθlog16_pos.ne'] at hm
    have hθ_cap : ((N + 2 : ℕ) : ℝ) * (θ * Real.log 16) ≤ ((N + 2 : ℕ) : ℝ) * Real.log 16 := by
      have : 0 ≤ ((N + 2 : ℕ) : ℝ) * Real.log 16 := by positivity
      nlinarith only [hθ1, this]
    linarith
  have htur_lo :
      c_tur / (Real.log (4 * ((16 ^ ν : ℕ) : ℝ))) ^ N ≤
        GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M_T := by
    have hlog_ge_M1 : ((M_T : ℝ) + 1) ≤ Real.log (4 * ((16 ^ ν : ℕ) : ℝ)) := by
      have h1 : ((16 ^ ν : ℕ) : ℝ) ≤ 4 * ((16 ^ ν : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((16 ^ ν : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
      have hν_ge_M1 : (M_T : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast hν_lo
      nlinarith only [h2, hlog16_gt2, hν_ge_M1]
    have hlog_pos : 0 < Real.log (4 * ((16 ^ ν : ℕ) : ℝ)) :=
      lt_of_lt_of_le (by positivity) hlog_ge_M1
    have hbase_le :
        6 * ((N : ℝ) + 1) * ((M_T : ℝ) + 2 * (N : ℝ) + 2) ≤
          (6 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) * Real.log (4 * ((16 ^ ν : ℕ) : ℝ)) := by
      have h1 : (M_T : ℝ) + 2 * (N : ℝ) + 2 ≤ (2 * (N : ℝ) + 3) * ((M_T : ℝ) + 1) := by
        have hM_nn : (0 : ℝ) ≤ (M_T : ℝ) := Nat.cast_nonneg M_T
        nlinarith only [hM_nn, hN_pos]
      have h2 : (2 * (N : ℝ) + 3) * ((M_T : ℝ) + 1) ≤
          (2 * (N : ℝ) + 3) * Real.log (4 * ((16 ^ ν : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge_M1 (by positivity)
      calc 6 * ((N : ℝ) + 1) * ((M_T : ℝ) + 2 * (N : ℝ) + 2)
          ≤ 6 * ((N : ℝ) + 1) * ((2 * (N : ℝ) + 3) * Real.log (4 * ((16 ^ ν : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (6 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) * Real.log (4 * ((16 ^ ν : ℕ) : ℝ)) := by ring
    have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le N
    rw [mul_pow] at hpow_le
    unfold GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant
    dsimp only [c_tur]
    rw [one_div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have he_pos : 0 < 2 * Real.exp 1 * (N : ℝ) := by positivity
    calc 2 * (Real.exp 1 * (N : ℝ) *
            (6 * ((N : ℝ) + 1) * ((M_T : ℝ) + 2 * (N : ℝ) + 2)) ^ N)
        = (2 * Real.exp 1 * (N : ℝ)) *
            (6 * ((N : ℝ) + 1) * ((M_T : ℝ) + 2 * (N : ℝ) + 2)) ^ N := by ring
      _ ≤ (2 * Real.exp 1 * (N : ℝ)) *
            ((6 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) ^ N *
              (Real.log (4 * ((16 ^ ν : ℕ) : ℝ))) ^ N) :=
          mul_le_mul_of_nonneg_left hpow_le he_pos.le
      _ = (2 * Real.exp 1 * (N : ℝ) *
            (6 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) ^ N) *
            (Real.log (4 * ((16 ^ ν : ℕ) : ℝ))) ^ N := by ring
  exact ⟨h16_le, hscale_lo, hscale_hi, htur_lo⟩

/-- Unified over-length multi-scale Turán cluster-to-large-values reduction: given any single-scale
smoothed dyadic large-values vanishing law at exponent `E_single * θ + ε_s` (`K₀ = 1`) for an
perturbed depth parameter `α' ∈ (α, 1 / 2)` (`E_single + ε_s / θ < E_target`), any `1`-separated
ordinate family `W(T) ⊆ [-T, T]` carrying `N`-bounded unit-window zero clusters of depth `≥ 1/2 - α`
with dominated exterior zero mass satisfies `|W(T)| / T^{E_target} → 0`. -/
private lemma overLength_turanCluster_reduces_to_largeValues
    {σ α α' θ E_single ε_s E_target : ℝ} {N : ℕ}
    (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_lt_α' : α < α') (hα'12 : α' < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hN1 : 1 ≤ N)
    (hEs_nn : 0 ≤ E_single) (hεs_pos : 0 < ε_s)
    (hE_lt : E_single + ε_s / θ < E_target)
    (hsingle_vanish :
      ∀ (S : ℕ → Finset ℝ),
      (∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|) →
      (∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
        1 * (X : ℝ) ^ (1 - 2 * σ - α') ≤
          ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (E_single * θ + ε_s)) atTop (𝓝 0))
    (W : ℕ → Finset ℝ)
    (hW_band : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T, ω ∈ Set.Icc (-(T : ℝ)) (T : ℝ))
    (hW_sep : ∀ᶠ T : ℕ in atTop, ∀ x ∈ W T, ∀ y ∈ W T, x ≠ y → 1 ≤ |x - y|)
    (hW_cluster : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T,
      ∃ (s : Finset Zeta23.zetaZeroConfig.carrier) (ρ : Zeta23.zetaZeroConfig.carrier),
        s.card ≤ N ∧
        (∀ ρ' ∈ s, |(ρ' : ℂ).im + ω| ≤ 1) ∧
        ρ ∈ s ∧
        1 - α ≤ (ρ : ℂ).re ∧
        (∀ ν : ℕ,
          overLengthTuranStart θ T + 1 ≤ ν →
          ν ≤ overLengthTuranStart θ T + N →
          ∀ F : Finset Zeta23.zetaZeroConfig.carrier, Disjoint F s →
            (∑ ρ' ∈ F,
              (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
                (((16 ^ ν : ℕ) : ℝ) ^ ((ρ' : ℂ).re - 2 * σ) *
                  ‖smoothDyadicMellinSymbol
                    ((ρ' : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)) ≤
              (1 / 2 : ℝ) * stripSectorFloor *
                GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N
                  (overLengthTuranStart θ T) *
                ((16 ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ))) :
    Tendsto (fun T : ℕ => ((W T).card : ℝ) / (T : ℝ) ^ E_target) atTop (𝓝 0) := by
  classical
  obtain ⟨hfloor_pos, _⟩ := stripSectorFloor_pos_and_re_ge
  obtain ⟨C_rem, hCrem_pos, hCrem⟩ := exists_norm_smoothedDyadicMode_add_zeroField_le hσ0 hσ12
  obtain ⟨htend_X, c_tur, hctur_pos, hscale_bds⟩ := overLengthTuranStart_scale_bounds hθ0 hθ1 hN1
  -- Asymptotic absorption thresholds in `X` so polylogarithmic Turán loss beats `X^{-(α' - α)}`
  -- and remainder `C_rem X^{1/2 - 2σ} (1 + log(2 + X))` is below `(1 / 4) stripSectorFloor * turanConstant`:
  have hlim_tur_loss :
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ N / (X : ℝ) ^ (α' - α)) atTop (𝓝 0) :=
    tendsto_log_pow_div_rpow_hb N (by linarith)
  have hlim_rem_loss :
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ (N + 1) / (X : ℝ) ^ (1 / 2 - α))
        atTop (𝓝 0) :=
    tendsto_log_pow_div_rpow_hb (N + 1) (by linarith)
  obtain ⟨X_thresh, hX_thresh⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 16).and
      ((hlim_tur_loss.eventually (Iic_mem_nhds (by positivity : 0 < stripSectorFloor * c_tur / 4))).and
        (hlim_rem_loss.eventually
          (Iic_mem_nhds (by positivity : 0 < stripSectorFloor * c_tur / (8 * C_rem))))))
  -- Partition `W T` into `N` scale fibers `W_j T` (`j ∈ Finset.Icc 1 N`) at `X_j T = 16 ^ (M_T + j)`:
  let X_scale : ℕ → ℕ → ℕ := fun j T => 16 ^ (overLengthTuranStart θ T + j)
  let W_part : ℕ → ℕ → Finset ℝ := fun j T =>
    (W T).filter fun ω =>
      1 * ((X_scale j T : ℕ) : ℝ) ^ (1 - 2 * σ - α') ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (X_scale j T) -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) (X_scale j T)‖
  -- Eventually in `T`, `W T ⊆ (Finset.Icc 1 N).biUnion (fun j => W_part j T)`:
  have hev_X_ge : ∀ᶠ T : ℕ in atTop, X_thresh ≤ X_scale 1 T :=
    (htend_X 1).eventually_ge_atTop X_thresh
  have hev_cov : ∀ᶠ T : ℕ in atTop,
      W T ⊆ (Finset.Icc 1 N).biUnion (fun j => W_part j T) := by
    filter_upwards [eventually_ge_atTop 2, hW_band, hW_cluster, hev_X_ge]
      with T _hT2 hband hclust hX1_ge
    intro ω hω
    obtain ⟨s, ρ, hcard, hsec, hρ, hρ_re, houter⟩ := hclust ω hω
    set M_T : ℕ := overLengthTuranStart θ T
    have hρ_half : 1 / 2 ≤ (ρ : ℂ).re := by linarith
    obtain ⟨ν, hν1, hνN, hmode_ge⟩ :=
      exists_geometricScale_smoothedDyadicMode_ge_of_cluster
        (B := 16) (M := M_T) (N := N) (by norm_num) hN1 hσ0 hσ12 hCrem ω
        hcard hsec hρ hρ_half
        (Λ_ext := fun ν =>
          (1 / 2 : ℝ) * stripSectorFloor *
            GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M_T *
            ((16 ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ))
        houter
    set j : ℕ := ν - M_T
    have hj1 : 1 ≤ j := by dsimp only [j]; omega
    have hjN : j ≤ N := by dsimp only [j]; omega
    have hM_add_j : M_T + j = ν := by dsimp only [j]; omega
    have hXj_eq : X_scale j T = 16 ^ ν := by
      dsimp only [X_scale, M_T]; rw [hM_add_j]
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩,
      Finset.mem_filter.mpr ⟨hω, ?_⟩⟩
    rw [hXj_eq]
    set X_ν : ℕ := 16 ^ ν
    have hXν_ge_thresh : X_thresh ≤ X_ν := by
      have h1 : X_scale 1 T ≤ X_ν := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hX1_ge.trans h1
    obtain ⟨hXν16, htur_small, hrem_small⟩ := hX_thresh X_ν hXν_ge_thresh
    obtain ⟨_, hT2_le_Xθ, _, htur_lo⟩ := hscale_bds T hν1 hνN
    have hXν_pos : (0 : ℝ) < (X_ν : ℝ) := Nat.cast_pos.mpr (by omega)
    have hXν_ge1 : (1 : ℝ) ≤ (X_ν : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog4X_pos : 0 < Real.log (4 * (X_ν : ℝ)) := by
      have : (16 : ℝ) ≤ (X_ν : ℝ) := Nat.cast_le.mpr hXν16
      exact Real.log_pos (by linarith)
    -- Bound `1 + log(2 + |ω|) ≤ 2 log(4 X_ν)`:
    have h1_add_log : 1 + Real.log (2 + |ω|) ≤ 2 * Real.log (4 * (X_ν : ℝ)) := by
      have hω_abs : |ω| ≤ (T : ℝ) := abs_le.mpr (hband ω hω)
      have hXθ_le_X : (X_ν : ℝ) ^ θ ≤ (X_ν : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hXν_ge1 hθ1).trans_eq (Real.rpow_one _)
      have h2ω_le : 2 + |ω| ≤ 4 * (X_ν : ℝ) := by linarith
      have hl1 : Real.log (2 + |ω|) ≤ Real.log (4 * (X_ν : ℝ)) :=
        Real.log_le_log (by positivity) h2ω_le
      have hl2 : (1 : ℝ) ≤ Real.log (4 * (X_ν : ℝ)) := by
        have hX16_r : (16 : ℝ) ≤ (X_ν : ℝ) := Nat.cast_le.mpr hXν16
        have he1 := Real.exp_one_lt_d9
        have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 4 * (X_ν : ℝ))
        rwa [Real.log_exp] at h
      linarith
    have hρ_pow_ge : (X_ν : ℝ) ^ (1 - 2 * σ - α) ≤ (X_ν : ℝ) ^ ((ρ : ℂ).re - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hXν_ge1 (by linarith)
    have hmain_lo :
        (stripSectorFloor * c_tur / (2 * (Real.log (4 * (X_ν : ℝ))) ^ N)) *
            (X_ν : ℝ) ^ (1 - 2 * σ - α) ≤
          (1 / 2 : ℝ) * stripSectorFloor *
            GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M_T *
            (X_ν : ℝ) ^ ((ρ : ℂ).re - 2 * σ) := by
      have h1 :
          stripSectorFloor * c_tur / (2 * (Real.log (4 * (X_ν : ℝ))) ^ N) ≤
            (1 / 2 : ℝ) * stripSectorFloor *
              GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N M_T := by
        have hm := mul_le_mul_of_nonneg_left htur_lo
          (by positivity : 0 ≤ (1 / 2 : ℝ) * stripSectorFloor)
        refine (le_of_eq ?_).trans hm
        ring
      exact mul_le_mul h1 hρ_pow_ge (Real.rpow_nonneg hXν_pos.le _) (by positivity)
    have hrem_hi :
        C_rem * (X_ν : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) ≤
          (stripSectorFloor * c_tur / (4 * (Real.log (4 * (X_ν : ℝ))) ^ N)) *
            (X_ν : ℝ) ^ (1 - 2 * σ - α) := by
      have hstep1 :
          C_rem * (X_ν : ℝ) ^ (1 / 2 - 2 * σ) * (1 + Real.log (2 + |ω|)) ≤
            2 * C_rem * Real.log (4 * (X_ν : ℝ)) * (X_ν : ℝ) ^ (1 / 2 - 2 * σ) := by
        have := mul_le_mul_of_nonneg_left h1_add_log
          (by positivity : 0 ≤ C_rem * (X_ν : ℝ) ^ (1 / 2 - 2 * σ))
        linarith
      refine hstep1.trans ?_
      have hX_split :
          (X_ν : ℝ) ^ (1 / 2 - 2 * σ) =
            (X_ν : ℝ) ^ (1 - 2 * σ - α) / (X_ν : ℝ) ^ (1 / 2 - α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hXν_pos.le, ← Real.rpow_add hXν_pos]
        congr 1; ring
      rw [hX_split]
      have hcoef :
          2 * C_rem * Real.log (4 * (X_ν : ℝ)) / (X_ν : ℝ) ^ (1 / 2 - α) ≤
            stripSectorFloor * c_tur / (4 * (Real.log (4 * (X_ν : ℝ))) ^ N) := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hXν_pos _) (by positivity)]
        have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hXν_pos (1 / 2 - α))).mp hrem_small
        have hpow_succ :
            Real.log (4 * (X_ν : ℝ)) * (Real.log (4 * (X_ν : ℝ))) ^ N =
              (Real.log (4 * (X_ν : ℝ))) ^ (N + 1) := by rw [pow_succ']
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8 * C_rem)
        have hcancel : 8 * C_rem * (stripSectorFloor * c_tur / (8 * C_rem)) =
            stripSectorFloor * c_tur := by
          field_simp [hCrem_pos.ne']
        rw [hcancel] at hm2
        nlinarith only [hm2, hpow_succ]
      calc 2 * C_rem * Real.log (4 * (X_ν : ℝ)) *
              ((X_ν : ℝ) ^ (1 - 2 * σ - α) / (X_ν : ℝ) ^ (1 / 2 - α))
          = (2 * C_rem * Real.log (4 * (X_ν : ℝ)) / (X_ν : ℝ) ^ (1 / 2 - α)) *
              (X_ν : ℝ) ^ (1 - 2 * σ - α) := by ring
        _ ≤ (stripSectorFloor * c_tur / (4 * (Real.log (4 * (X_ν : ℝ))) ^ N)) *
              (X_ν : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hXν_pos.le _)
    have hα'_le :
        1 * (X_ν : ℝ) ^ (1 - 2 * σ - α') ≤
          (stripSectorFloor * c_tur / (4 * (Real.log (4 * (X_ν : ℝ))) ^ N)) *
            (X_ν : ℝ) ^ (1 - 2 * σ - α) := by
      have hX_sp :
          (X_ν : ℝ) ^ (1 - 2 * σ - α') =
            (1 / (X_ν : ℝ) ^ (α' - α)) * (X_ν : ℝ) ^ (1 - 2 * σ - α) := by
        rw [one_div, ← Real.rpow_neg hXν_pos.le, ← Real.rpow_add hXν_pos]
        congr 1; ring
      rw [one_mul, hX_sp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hXν_pos.le _)
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hXν_pos _) (by positivity)]
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hXν_pos (α' - α))).mp htur_small
      linarith
    dsimp only at hmode_ge
    linarith [hmode_ge, hmain_lo, hrem_hi, hα'_le]
  -- Bound each scale fiber `j ∈ Finset.Icc 1 N` via maximal-cardinality finite-fiber selection:
  obtain ⟨T_good, hT_good⟩ := Filter.eventually_atTop.mp (hW_band.and hW_sep)
  have hpart_vanish : ∀ j ∈ Finset.Icc 1 N,
      Tendsto (fun T : ℕ => ((W_part j T).card : ℝ) / (T : ℝ) ^ E_target) atTop (𝓝 0) := by
    intro j hj
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    let Fiber_j : ℕ → Finset ℕ := fun X =>
      (Finset.Icc (max 2 T_good) ⌊(X : ℝ) ^ θ⌋₊).filter (fun T => X_scale j T = X)
    let S_j : ℕ → Finset ℝ := fun X =>
      if h : (Fiber_j X).Nonempty then
        W_part j ((Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) h).choose)
      else ∅
    have hSj_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S_j X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) := by
      filter_upwards [eventually_ge_atTop 1] with X hX1 ω hω
      dsimp only [S_j] at hω
      split_ifs at hω with hne
      · set T_s : ℕ := (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose
        have hTs_mem : T_s ∈ Fiber_j X :=
          (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose_spec.1
        obtain ⟨hTs_icc, _⟩ := Finset.mem_filter.mp hTs_mem
        obtain ⟨hTs_lo, hTs_hi⟩ := Finset.mem_Icc.mp hTs_icc
        have hTs_good : T_good ≤ T_s := le_trans (le_max_right 2 T_good) hTs_lo
        have hω_W : ω ∈ W T_s := (Finset.mem_filter.mp hω).1
        have hω_T := (hT_good T_s hTs_good).1 ω hω_W
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
        have hTs_le_Xθ : (T_s : ℝ) ≤ (X : ℝ) ^ θ :=
          (Nat.cast_le.mpr hTs_hi).trans (Nat.floor_le (Real.rpow_nonneg hX_pos.le θ))
        exact ⟨by linarith [hω_T.1], by linarith [hω_T.2]⟩
      · exact (Finset.notMem_empty ω hω).elim
    have hSj_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S_j X, ∀ y ∈ S_j X, x ≠ y → 1 ≤ |x - y| := by
      refine Eventually.of_forall fun X x hx y hy hne_xy => ?_
      dsimp only [S_j] at hx hy
      split_ifs at hx hy with hne
      · set T_s : ℕ := (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose
        have hTs_mem : T_s ∈ Fiber_j X :=
          (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose_spec.1
        have hTs_good : T_good ≤ T_s :=
          le_trans (le_max_right 2 T_good) (Finset.mem_Icc.mp (Finset.mem_filter.mp hTs_mem).1).1
        exact (hT_good T_s hTs_good).2 x (Finset.mem_filter.mp hx).1
          y (Finset.mem_filter.mp hy).1 hne_xy
      · exact (Finset.notMem_empty x hx).elim
    have hSj_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S_j X,
        1 * (X : ℝ) ^ (1 - 2 * σ - α') ≤
          ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
            smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ := by
      refine Eventually.of_forall fun X ω hω => ?_
      dsimp only [S_j] at hω
      split_ifs at hω with hne
      · set T_s : ℕ := (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose
        have hTs_mem : T_s ∈ Fiber_j X :=
          (Finset.exists_max_image (Fiber_j X) (fun T => (W_part j T).card) hne).choose_spec.1
        have hX_eq : X_scale j T_s = X := (Finset.mem_filter.mp hTs_mem).2
        have hlarge := (Finset.mem_filter.mp hω).2
        rwa [hX_eq] at hlarge
      · exact (Finset.notMem_empty ω hω).elim
    have hlim_X := hsingle_vanish S_j hSj_band hSj_sep hSj_large
    have hlim_T := hlim_X.comp (htend_X j)
    set E_mid : ℝ := E_single + ε_s / θ
    have hEmid_pos : 0 < E_mid := by
      dsimp only [E_mid]; exact add_pos_of_nonneg_of_pos hEs_nn (div_pos hεs_pos hθ0)
    set C_scale : ℝ := (2 * (16 : ℝ) ^ (N + 2)) ^ E_mid
    have hmaj_j :
        Tendsto (fun T : ℕ =>
          C_scale * (((S_j (X_scale j T)).card : ℝ) /
            ((X_scale j T : ℕ) : ℝ) ^ (E_single * θ + ε_s))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_T.const_mul C_scale
    refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hmaj_j
    filter_upwards [eventually_ge_atTop (max 2 T_good)] with T hT_ge
    have hT2 : 2 ≤ T := le_trans (le_max_left 2 T_good) hT_ge
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (by omega)
    obtain ⟨hX16, hT2_le_Xθ, hXθ_hi, _⟩ :=
      hscale_bds T (ν := overLengthTuranStart θ T + j)
        (Nat.add_le_add_left hj1 _) (Nat.add_le_add_left hjN _)
    have hT_mem_fib : T ∈ Fiber_j (X_scale j T) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hT_ge, ?_⟩, rfl⟩
      exact Nat.le_floor (by dsimp only [X_scale]; linarith)
    have hfib_ne : (Fiber_j (X_scale j T)).Nonempty := ⟨T, hT_mem_fib⟩
    have hcard_le_Sj : ((W_part j T).card : ℝ) ≤ ((S_j (X_scale j T)).card : ℝ) := by
      dsimp only [S_j]
      rw [dif_pos hfib_ne]
      exact Nat.cast_le.mpr
        ((Finset.exists_max_image (Fiber_j (X_scale j T))
          (fun T' => (W_part j T').card) hfib_ne).choose_spec.2 T hT_mem_fib)
    have hXj_pos : (0 : ℝ) < ((X_scale j T : ℕ) : ℝ) := by
      dsimp only [X_scale]; exact Nat.cast_pos.mpr (by omega)
    have hXj_pow_le :
        ((X_scale j T : ℕ) : ℝ) ^ (E_single * θ + ε_s) ≤ C_scale * (T : ℝ) ^ E_target := by
      have h1 : E_single * θ + ε_s = θ * E_mid := by
        dsimp only [E_mid]; field_simp [hθ0.ne'] <;> ring
      have h2 : (((X_scale j T : ℕ) : ℝ) ^ θ) ≤ (2 * (16 : ℝ) ^ (N + 2)) * (T : ℝ) := by
        have hT2_2T : (T : ℝ) + 2 ≤ 2 * (T : ℝ) := by
          have : (2 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT2
          linarith
        dsimp only [X_scale]
        nlinarith only [hXθ_hi, hT2_2T]
      calc ((X_scale j T : ℕ) : ℝ) ^ (E_single * θ + ε_s)
          = (((X_scale j T : ℕ) : ℝ) ^ θ) ^ E_mid := by
              rw [h1, Real.rpow_mul hXj_pos.le]
        _ ≤ ((2 * (16 : ℝ) ^ (N + 2)) * (T : ℝ)) ^ E_mid :=
              Real.rpow_le_rpow (Real.rpow_nonneg hXj_pos.le θ) h2 hEmid_pos.le
        _ = C_scale * (T : ℝ) ^ E_mid := by
              dsimp only [C_scale]
              exact Real.mul_rpow (by positivity) hT_pos.le
        _ ≤ C_scale * (T : ℝ) ^ E_target :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hT_ge1 hE_lt.le)
                (by dsimp only [C_scale]; positivity)
    calc ((W_part j T).card : ℝ) / (T : ℝ) ^ E_target
        ≤ ((S_j (X_scale j T)).card : ℝ) / (T : ℝ) ^ E_target :=
          div_le_div_of_nonneg_right hcard_le_Sj (Real.rpow_pos_of_pos hT_pos _).le
      _ = (C_scale * (T : ℝ) ^ E_target) *
            (((S_j (X_scale j T)).card : ℝ) / (C_scale * (T : ℝ) ^ E_target)) /
            (T : ℝ) ^ E_target * (C_scale)⁻¹ * C_scale := by
          have hC_ne : C_scale ≠ 0 := by dsimp only [C_scale]; positivity
          have hT_ne : (T : ℝ) ^ E_target ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
          field_simp [hC_ne, hT_ne]
      _ = C_scale * (((S_j (X_scale j T)).card : ℝ) / (C_scale * (T : ℝ) ^ E_target)) := by
          have hC_ne : C_scale ≠ 0 := by dsimp only [C_scale]; positivity
          have hT_ne : (T : ℝ) ^ E_target ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
          field_simp [hC_ne, hT_ne]
      _ ≤ C_scale * (((S_j (X_scale j T)).card : ℝ) /
            ((X_scale j T : ℕ) : ℝ) ^ (E_single * θ + ε_s)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (Real.rpow_pos_of_pos hXj_pos _) hXj_pow_le)
            (by dsimp only [C_scale]; positivity)
  have hsum_vanish :
      Tendsto (fun T : ℕ =>
        ∑ j ∈ Finset.Icc 1 N, ((W_part j T).card : ℝ) / (T : ℝ) ^ E_target) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (Finset.Icc 1 N) fun j hj => hpart_vanish j hj
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hsum_vanish
  filter_upwards [eventually_ge_atTop 1, hev_cov] with T hT1 hcov
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hcard_bi : ((W T).card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 N, ((W_part j T).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
  calc ((W T).card : ℝ) / (T : ℝ) ^ E_target
      ≤ (∑ j ∈ Finset.Icc 1 N, ((W_part j T).card : ℝ)) / (T : ℝ) ^ E_target :=
        div_le_div_of_nonneg_right hcard_bi (Real.rpow_pos_of_pos hT_pos _).le
    _ = ∑ j ∈ Finset.Icc 1 N, ((W_part j T).card : ℝ) / (T : ℝ) ^ E_target :=
        Finset.sum_div _ _ _

/-- **Theorem 3a (Over-Length Multi-Scale Turán + Pure `L²` Multiplicative Zero-Cluster Density):**
for every `0 < σ < 1 / 2`, `0 < α < 1 / 2`, every over-length bandwidth exponent `0 < θ ≤ 1`,
and every cluster-size cap `N ≥ 1`, any `1`-separated ordinate family `W(T) ⊆ [-T, T]` carrying
unit-window zero clusters of size `≤ N` and depth `≥ 1 / 2 - α` with dominated exterior zero mass
across `X_ν = 16^ν` (`ν ∈ [overLengthTuranStart θ T + 1, overLengthTuranStart θ T + N]`) satisfies
`|W(T)| / T^{l2MultExponent α + ε} → 0` for every `ε > 0`. -/
theorem tendsto_zero_overLength_turanClustered_ordinates_L2
    {σ α θ : ℝ} {N : ℕ}
    (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hN1 : 1 ≤ N)
    (W : ℕ → Finset ℝ)
    (hW_band : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T, ω ∈ Set.Icc (-(T : ℝ)) (T : ℝ))
    (hW_sep : ∀ᶠ T : ℕ in atTop, ∀ x ∈ W T, ∀ y ∈ W T, x ≠ y → 1 ≤ |x - y|)
    (hW_cluster : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T,
      ∃ (s : Finset Zeta23.zetaZeroConfig.carrier) (ρ : Zeta23.zetaZeroConfig.carrier),
        s.card ≤ N ∧
        (∀ ρ' ∈ s, |(ρ' : ℂ).im + ω| ≤ 1) ∧
        ρ ∈ s ∧
        1 - α ≤ (ρ : ℂ).re ∧
        (∀ ν : ℕ,
          overLengthTuranStart θ T + 1 ≤ ν →
          ν ≤ overLengthTuranStart θ T + N →
          ∀ F : Finset Zeta23.zetaZeroConfig.carrier, Disjoint F s →
            (∑ ρ' ∈ F,
              (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
                (((16 ^ ν : ℕ) : ℝ) ^ ((ρ' : ℂ).re - 2 * σ) *
                  ‖smoothDyadicMellinSymbol
                    ((ρ' : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)) ≤
              (1 / 2 : ℝ) * stripSectorFloor *
                GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N
                  (overLengthTuranStart θ T) *
                ((16 ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ => ((W T).card : ℝ) / (T : ℝ) ^ (l2MultExponent α + ε)) atTop (𝓝 0) := by
  set δ_α : ℝ := min ((1 / 2 - α) / 2) (ε / 16)
  have hδα_pos : 0 < δ_α := lt_min (by linarith) (by positivity)
  set α' : ℝ := α + δ_α
  have hα_lt_α' : α < α' := by dsimp only [α']; linarith
  have hα'12 : α' < 1 / 2 := by
    have : δ_α ≤ (1 / 2 - α) / 2 := min_le_left _ _
    dsimp only [α']; linarith
  have hα'0 : 0 < α' := lt_trans hα0 hα_lt_α'
  have hl2_lip := (l2MultExponent_mono_lipschitz hα0.le hα_lt_α'.le).2
  have hl2_pos : 0 < l2MultExponent α' := by
    unfold l2MultExponent; exact div_pos (by linarith) (by linarith)
  set ε_s : ℝ := θ * (ε / 4)
  have hεs_pos : 0 < ε_s := by dsimp only [ε_s]; positivity
  have hE_lt : l2MultExponent α' + ε_s / θ < l2MultExponent α + ε := by
    have h1 : ε_s / θ = ε / 4 := by dsimp only [ε_s]; field_simp [hθ0.ne']
    have h2 : α' - α ≤ ε / 16 := by
      have : δ_α ≤ ε / 16 := min_le_right _ _
      dsimp only [α']; linarith
    linarith
  exact overLength_turanCluster_reduces_to_largeValues
    hσ0 hσ12 hα0 hα_lt_α' hα'12 hθ0 hθ1 hN1 hl2_pos.le hεs_pos hE_lt
    (fun S hSb hSs hSl =>
      (tendsto_zero_smoothedDyadic_largeValues_multiplicative_L2
        hσ0 hσ12 hα'0 hα'12 hθ0 hθ1 zero_lt_one S hSb hSs hSl).1 hεs_pos)
    W hW_band hW_sep hW_cluster

/-- **Theorem 3b (Over-Length Multi-Scale Turán + Multiplicative Guth–Maynard Zero-Cluster
Density):**
for every `0 < σ < 1 / 2`, `0 < α < 1 / 2`, every over-length bandwidth exponent `0 < θ ≤ 1`,
and every cluster-size cap `N ≥ 1`, any `1`-separated ordinate family `W(T) ⊆ [-T, T]` carrying
unit-window zero clusters of size `≤ N` and depth `≥ 1 / 2 - α` with dominated exterior zero mass
across `X_ν = 16^ν` (`ν ∈ [overLengthTuranStart θ T + 1, overLengthTuranStart θ T + N]`) satisfies
`|W(T)| / T^{gmMultExponent α + ε} → 0` for every `ε > 0` (and in particular
`|W(T)| / T^{(5 / 2) α + ε} → 0` on `0 < α ≤ 1 / 5`), uniformly across every `0 < θ ≤ 1`. -/
theorem tendsto_zero_overLength_turanClustered_ordinates_guthMaynard
    {σ α θ : ℝ} {N : ℕ}
    (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hN1 : 1 ≤ N)
    (W : ℕ → Finset ℝ)
    (hW_band : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T, ω ∈ Set.Icc (-(T : ℝ)) (T : ℝ))
    (hW_sep : ∀ᶠ T : ℕ in atTop, ∀ x ∈ W T, ∀ y ∈ W T, x ≠ y → 1 ≤ |x - y|)
    (hW_cluster : ∀ᶠ T : ℕ in atTop, ∀ ω ∈ W T,
      ∃ (s : Finset Zeta23.zetaZeroConfig.carrier) (ρ : Zeta23.zetaZeroConfig.carrier),
        s.card ≤ N ∧
        (∀ ρ' ∈ s, |(ρ' : ℂ).im + ω| ≤ 1) ∧
        ρ ∈ s ∧
        1 - α ≤ (ρ : ℂ).re ∧
        (∀ ν : ℕ,
          overLengthTuranStart θ T + 1 ≤ ν →
          ν ≤ overLengthTuranStart θ T + N →
          ∀ F : Finset Zeta23.zetaZeroConfig.carrier, Disjoint F s →
            (∑ ρ' ∈ F,
              (Zeta23.zetaZeroConfig.mult ρ' : ℝ) *
                (((16 ^ ν : ℕ) : ℝ) ^ ((ρ' : ℂ).re - 2 * σ) *
                  ‖smoothDyadicMellinSymbol
                    ((ρ' : ℂ) - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖)) ≤
              (1 / 2 : ℝ) * stripSectorFloor *
                GaloisForLFunctions.MultiscaleMollifiedZetaField.turanConstant N
                  (overLengthTuranStart θ T) *
                ((16 ^ ν : ℕ) : ℝ) ^ ((ρ : ℂ).re - 2 * σ))) :
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun T : ℕ => ((W T).card : ℝ) / (T : ℝ) ^ (gmMultExponent α + ε)) atTop (𝓝 0)) ∧
    (α ≤ 1 / 5 → ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun T : ℕ => ((W T).card : ℝ) / (T : ℝ) ^ ((5 / 2 : ℝ) * α + ε)) atTop (𝓝 0)) := by
  have hmain : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun T : ℕ => ((W T).card : ℝ) / (T : ℝ) ^ (gmMultExponent α + ε)) atTop (𝓝 0) := by
    intro ε hε
    set δ_α : ℝ := min ((1 / 2 - α) / 2) (ε / 16)
    have hδα_pos : 0 < δ_α := lt_min (by linarith) (by positivity)
    set α' : ℝ := α + δ_α
    have hα_lt_α' : α < α' := by dsimp only [α']; linarith
    have hα'12 : α' < 1 / 2 := by
      have : δ_α ≤ (1 / 2 - α) / 2 := min_le_left _ _
      dsimp only [α']; linarith
    have hα'0 : 0 < α' := lt_trans hα0 hα_lt_α'
    have hgm_lip := (gmMultExponent_mono_lipschitz hα0.le hα_lt_α'.le).2
    have hgm_pos : 0 < gmMultExponent α' :=
      (dyadicPowerRaising_guthMaynard_crossover_dominance hα'0 hα'12).1
    set ε_s : ℝ := θ * (ε / 4)
    have hεs_pos : 0 < ε_s := by dsimp only [ε_s]; positivity
    have hE_lt : gmMultExponent α' + ε_s / θ < gmMultExponent α + ε := by
      have h1 : ε_s / θ = ε / 4 := by dsimp only [ε_s]; field_simp [hθ0.ne']
      have h2 : α' - α ≤ ε / 16 := by
        have : δ_α ≤ ε / 16 := min_le_right _ _
        dsimp only [α']; linarith
      linarith
    exact overLength_turanCluster_reduces_to_largeValues
      hσ0 hσ12 hα0 hα_lt_α' hα'12 hθ0 hθ1 hN1 hgm_pos.le hεs_pos hE_lt
      (fun S hSb hSs hSl =>
        (tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard
          hσ0 hσ12 hα'0 hα'12 hθ0 hθ1 zero_lt_one S hSb hSs hSl).1 hεs_pos)
      W hW_band hW_sep hW_cluster
  refine ⟨hmain, fun h15 {ε} hε => ?_⟩
  have hgm_eq : gmMultExponent α = (5 / 2 : ℝ) * α := by
    unfold gmMultExponent; rw [if_pos h15]
  simpa only [hgm_eq] using hmain hε

#print axioms paperFT_smoothedDyadicTest_eq
#print axioms smoothedDyadicMode_poleCancelled_weilExplicitFormula
#print axioms exists_norm_smoothedDyadicMode_add_zeroField_le
#print axioms stripSectorFloor_pos_and_re_ge
#print axioms exists_geometricScale_smoothedDyadicZeroField_ge_of_cluster
#print axioms exists_geometricScale_smoothedDyadicMode_ge_of_cluster
#print axioms tendsto_zero_overLength_turanClustered_ordinates_L2
#print axioms tendsto_zero_overLength_turanClustered_ordinates_guthMaynard

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan


