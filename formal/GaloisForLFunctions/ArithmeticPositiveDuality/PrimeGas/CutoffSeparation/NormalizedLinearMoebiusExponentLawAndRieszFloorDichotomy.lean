import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.JetClearedFloorSeriesExponentLawAndPoissonCrossCorrelation
import GaloisForLFunctions.RHTower.ChronologicalRiemannEquivalence

/-!
# Normalized Pole-Cleared Linear Möbius Exponent Law, Dyadic Boundedness Criterion, and the Coefficient-Bounded Riesz Floor-Quotient Gap Dichotomy

This module completes the classification of `μ`-modulated tapers on the pole-and-slope-cleared
hyperplane of `poleClearedFloorSeries`:

1. **Normalized pole-cleared linear Möbius weight, mutual `L²` equivalence with `linearDefect`,
   and dyadic boundedness criterion
   (`eventually_normalizedPoleClearedLinearMoebius_mem_and_bounded`,
   `normalizedLinear_floorSeries_and_linearDefect_comparison`,
   `riemannHypothesis_of_dyadic_normalizedLinear_floorSeries_bounded`)**:
   - Dividing `poleClearedLinearMoebius y` by its logarithmic slope `poleClearedLinearLogSlope y → 1`
     defines `normalizedPoleClearedLinearMoebius y`, which eventually lies in
     `poleClearedFloorValueSet` with `normalizedPoleClearedLinearMoebius y 1 → 1` and
     `|normalizedPoleClearedLinearMoebius y d| ≤ 1 + ε` uniformly in `d`.
   - `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1` and `linearDefect y`
     control one another up to unconditionally vanishing `O((log y)⁻²)` and slope-normalization
     remainders; in particular, mere dyadic boundedness of
     `k ↦ poleClearedFloorSeries (2 ^ k) (normalizedPoleClearedLinearMoebius (2 ^ k))` forces
     `RiemannHypothesis`.

2. **Exact two-way zero-width exponent law and unconditional `O(y^{3 / 4})` bound for
   `linearDefect y` and `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`
   (`linearDefect_and_normalizedFloorSeries_exponent_equivalences`,
   `unconditional_linearDefect_and_normalizedFloorSeries_sub_three_quarters`)**:
   - Summation by parts against the height-subpolynomial critical-line sharp Möbius bound closes
     the converse to `xiZeroHalfPlaneBound_of_linearDefectRate` across all `0 ≤ β < 1 / 2`,
     yielding `linearDefect y ≤ C y^{3 / 4}` and
     `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤ C y^{3 / 4}`
     unconditionally.

3. **Explicit unit-envelope Riesz–Möbius closure to `1` and the universal no-escape floor-quotient
   gap dichotomy
   (`exists_poleClearedRieszMoebius_floorSeries_lt_of_rh`,
   `poleClearedFloorSeries_universal_gap_dichotomy`)**:
   - Under `RiemannHypothesis`, the explicit pole-and-slope-cleared Riesz–Möbius weights
     `poleClearedRieszMoebius N δ` satisfy `|c(1) - 1| < ε`, `∀ d, |c(d)| ≤ 1 + ε`, and
     `poleClearedFloorSeries N c - 1 < ε`.
   - Unconditionally, either `RiemannHypothesis` holds and unit-envelope Riesz–Möbius weights drive
     `poleClearedFloorSeries N c - 1` arbitrarily close to `0`, or `¬ RiemannHypothesis` holds and
     `Δ_* = exp(2 · innerField 1) - 1 > 0` is a universal lower floor on
     `poleClearedFloorSeries D c - 1` across all finite horizons `D ≥ 1` and all real weights `c`
     of arbitrary magnitude on the pole-and-slope-cleared hyperplane.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Normalized Pole-Cleared Linear Möbius Weight, Mutual `L²` Comparison with `linearDefect`, and Dyadic Boundedness Criterion -/

/-- Logarithmic slope `-∑_{1 ≤ d ≤ y} poleClearedLinearMoebius y d * (log d) / d` of the
pole-cleared linear Möbius weight. -/
def poleClearedLinearLogSlope (y : ℕ) : ℝ :=
  -(∑ d ∈ Finset.Icc 1 y, poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ))

/-- Pole-and-slope-normalized deterministic linear Möbius weight
`ā_y(d) = poleClearedLinearMoebius y d / poleClearedLinearLogSlope y`. -/
def normalizedPoleClearedLinearMoebius (y d : ℕ) : ℝ :=
  poleClearedLinearMoebius y d / poleClearedLinearLogSlope y

private lemma tendsto_linearValueAtOne_zero :
    Tendsto
      (fun y : ℕ =>
        GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y))
      atTop (𝓝 0) := by
  have hharm0 : Tendsto _root_.RHTower.deningerHarmonicPartial atTop (𝓝 0) := by
    rw [← _root_.RHTower.deningerHarmonicLimit_eq_zero]
    exact _root_.RHTower.deningerHarmonicPartial_tendsto
  have hlog_div0 :
      Tendsto
        (fun y : ℕ => _root_.RHTower.Sieve.moebiusLogHarmonicPartial y / Real.log (y : ℝ))
        atTop (𝓝 0) :=
    _root_.RHTower.Sieve.tendsto_moebiusLogHarmonicPartial_one.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum0 := hharm0.add hlog_div0
  rw [add_zero] at hsum0
  refine hsum0.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with y hy2
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hharm_eq : _root_.RHTower.deningerHarmonicPartial y =
      ∑ d ∈ Finset.Icc 1 y, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) := by
    unfold _root_.RHTower.deningerHarmonicPartial
    have hsplit : Finset.range (y + 1) = insert 0 (Finset.Icc 1 y) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have hB_eq : _root_.RHTower.Sieve.moebiusLogHarmonicPartial y =
      -(∑ d ∈ Finset.Icc 1 y,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) / (d : ℝ)) := by
    unfold _root_.RHTower.Sieve.moebiusLogHarmonicPartial
    rw [Finset.sum_range_succ', _root_.RHTower.Sieve.moebiusLogHarmonicTerm_zero, add_zero,
      _root_.RHTower.sum_range_succ_eq_sum_Icc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    unfold _root_.RHTower.Sieve.moebiusLogHarmonicTerm
    rw [Real.rpow_neg_one]; field_simp [hd_pos.ne']
  rw [hharm_eq, hB_eq, neg_div, ← sub_eq_add_neg, Finset.sum_div, ← Finset.sum_sub_distrib]
  unfold GaloisForLFunctions.ArithmeticProduction.valueAtOne
    GaloisForLFunctions.ArithmeticProduction.linearCoeff
  exact Finset.sum_congr rfl fun d _ => by ring

private lemma poleClearedLinearMoebius_one_eq {y : ℕ} (hy : 2 ≤ y) :
    poleClearedLinearMoebius y 1 =
      1 - GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) := by
  have hsplit : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  unfold GaloisForLFunctions.ArithmeticProduction.valueAtOne
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  have hlin1 : GaloisForLFunctions.ArithmeticProduction.linearCoeff y 1 = 1 := by
    unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff; simp
  have ha1 : poleClearedLinearMoebius y 1 =
      -(∑ n ∈ Finset.Icc 2 y,
          GaloisForLFunctions.ArithmeticProduction.linearCoeff y n / (n : ℝ)) := by
    unfold poleClearedLinearMoebius GaloisForLFunctions.ArithmeticProduction.linearCoeff
    simp
  rw [hlin1, ha1]; ring

/-- **Eventual feasible membership and unit coefficient envelope of
`normalizedPoleClearedLinearMoebius`:**
`normalizedPoleClearedLinearMoebius y 1 → 1` as `y → ∞`, and for every `ε > 0`, eventually in `y`:
`∑_{1 ≤ d ≤ y} ā_y(d) / d = 0`, `-∑_{1 ≤ d ≤ y} ā_y(d) (log d) / d = 1`,
`poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) ∈ poleClearedFloorValueSet`,
and `|normalizedPoleClearedLinearMoebius y d| ≤ 1 + ε` for every `d : ℕ`. -/
theorem eventually_normalizedPoleClearedLinearMoebius_mem_and_bounded :
    Tendsto (fun y : ℕ => normalizedPoleClearedLinearMoebius y 1) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y : ℕ in atTop,
        (∑ d ∈ Finset.Icc 1 y, normalizedPoleClearedLinearMoebius y d / (d : ℝ)) = 0 ∧
        -(∑ d ∈ Finset.Icc 1 y,
            normalizedPoleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) = 1 ∧
        poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) ∈
          poleClearedFloorValueSet ∧
        ∀ d : ℕ, |normalizedPoleClearedLinearMoebius y d| ≤ 1 + ε := by
  have hL_tend : Tendsto poleClearedLinearLogSlope atTop (𝓝 1) :=
    tendsto_poleClearedLinearMoebius_logSlope_one
  have ha1_tend : Tendsto (fun y : ℕ => poleClearedLinearMoebius y 1) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_linearValueAtOne_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y hy2
    exact (poleClearedLinearMoebius_one_eq hy2).symm
  have hbar1_tend : Tendsto (fun y : ℕ => normalizedPoleClearedLinearMoebius y 1) atTop (𝓝 1) := by
    have hdiv := ha1_tend.div hL_tend one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine ⟨hbar1_tend, fun ε hε => ?_⟩
  have hinv_tend : Tendsto (fun y : ℕ => (poleClearedLinearLogSlope y)⁻¹) atTop (𝓝 1) := by
    simpa using hL_tend.inv₀ one_ne_zero
  have hev_L : ∀ᶠ y : ℕ in atTop, 1 / 2 < poleClearedLinearLogSlope y :=
    hL_tend.eventually (lt_mem_nhds (by norm_num))
  have hev_inv : ∀ᶠ y : ℕ in atTop, (poleClearedLinearLogSlope y)⁻¹ < 1 + ε :=
    hinv_tend.eventually (gt_mem_nhds (by linarith))
  have hev_d1 : ∀ᶠ y : ℕ in atTop, |normalizedPoleClearedLinearMoebius y 1| < 1 + ε :=
    hbar1_tend.abs.eventually (by rw [abs_one]; exact gt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 2, hev_L, hev_inv, hev_d1] with y hy2 hL_pos hL_inv hd1_lt
  have hL_ne : poleClearedLinearLogSlope y ≠ 0 := by linarith
  have hpole_raw := (poleClearedLinearMoebius_pole_and_prefix_eq hy2).1
  have hpole_norm :
      (∑ d ∈ Finset.Icc 1 y, normalizedPoleClearedLinearMoebius y d / (d : ℝ)) = 0 := by
    unfold normalizedPoleClearedLinearMoebius
    have hc : ∀ d ∈ Finset.Icc 1 y,
        poleClearedLinearMoebius y d / poleClearedLinearLogSlope y / (d : ℝ) =
          (poleClearedLinearMoebius y d / (d : ℝ)) / poleClearedLinearLogSlope y :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div, hpole_raw, zero_div]
  have hslope_norm :
      -(∑ d ∈ Finset.Icc 1 y,
          normalizedPoleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
    unfold normalizedPoleClearedLinearMoebius
    have hc : ∀ d ∈ Finset.Icc 1 y,
        poleClearedLinearMoebius y d / poleClearedLinearLogSlope y *
            Real.log (d : ℝ) / (d : ℝ) =
          (poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) /
            poleClearedLinearLogSlope y :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div, ← neg_div]
    exact div_self hL_ne
  have hmem : poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) ∈
      poleClearedFloorValueSet :=
    ⟨y, normalizedPoleClearedLinearMoebius y, by omega, hpole_norm, hslope_norm, rfl⟩
  refine ⟨hpole_norm, hslope_norm, hmem, fun d => ?_⟩
  by_cases hd1 : d = 1
  · subst hd1; exact hd1_lt.le
  · unfold normalizedPoleClearedLinearMoebius
    rw [abs_div, abs_of_pos (by linarith : 0 < poleClearedLinearLogSlope y)]
    have hnum_le1 : |poleClearedLinearMoebius y d| ≤ 1 := by
      unfold poleClearedLinearMoebius
      rw [if_neg hd1]
      by_cases hdy : 2 ≤ d ∧ d ≤ y
      · rw [if_pos hdy, abs_mul]
        have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
        have hlogd_le : Real.log (d : ℝ) ≤ Real.log (y : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hdy.2)
        have h1_sub_nn : 0 ≤ 1 - Real.log (d : ℝ) / Real.log (y : ℝ) := by
          rw [sub_nonneg, div_le_one hlogy]; exact hlogd_le
        have h1_sub_le1 : 1 - Real.log (d : ℝ) / Real.log (y : ℝ) ≤ 1 := by
          have : 0 ≤ Real.log (d : ℝ) / Real.log (y : ℝ) := div_nonneg hlogd_nn hlogy.le
          linarith
        have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        rw [abs_of_nonneg h1_sub_nn]
        calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
              (1 - Real.log (d : ℝ) / Real.log (y : ℝ))
            ≤ 1 * 1 := mul_le_mul hμ h1_sub_le1 h1_sub_nn zero_le_one
          _ = 1 := one_mul 1
      · rw [if_neg hdy, abs_zero]; exact zero_le_one
    calc |poleClearedLinearMoebius y d| / poleClearedLinearLogSlope y
        ≤ 1 / poleClearedLinearLogSlope y :=
          div_le_div_of_nonneg_right hnum_le1 (by linarith)
      _ = (poleClearedLinearLogSlope y)⁻¹ := one_div _
      _ ≤ 1 + ε := hL_inv.le

/-- **Exact mutual `L²` equivalence between `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`
and `linearDefect y` (`y ≥ 2`, `poleClearedLinearLogSlope y ≠ 0`):**
the two critical-line errors control one another up to `valueAtOne (Icc 1 y) (linearCoeff y) → 0`
and `1 - poleClearedLinearLogSlope y → 0`. -/
theorem normalizedLinear_floorSeries_and_linearDefect_comparison :
    Tendsto
      (fun y : ℕ =>
        GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y))
      atTop (𝓝 0) ∧
    Tendsto poleClearedLinearLogSlope atTop (𝓝 1) ∧
    ∀ {y : ℕ}, 2 ≤ y → poleClearedLinearLogSlope y ≠ 0 →
      let v_y := GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
      let L_y := poleClearedLinearLogSlope y
      let γ_ζ := Real.log (2 * Real.pi) - eulerMascheroniConstant
      poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤
        (4 / L_y ^ 2) *
          (GaloisForLFunctions.ArithmeticProduction.linearDefect y + γ_ζ * v_y ^ 2) +
        2 * (1 - L_y⁻¹) ^ 2 ∧
      GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
        4 * L_y ^ 2 *
          (poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1) +
        4 * (1 - L_y) ^ 2 + 2 * γ_ζ * v_y ^ 2 := by
  refine ⟨tendsto_linearValueAtOne_zero, tendsto_poleClearedLinearMoebius_logSlope_one,
    fun {y} hy2 hLy_ne => ?_⟩
  dsimp only
  set S : Finset ℕ := Finset.Icc 1 y
  have hS : ∀ d ∈ S, 1 ≤ d := fun _ hd => (Finset.mem_Icc.mp hd).1
  set v_y : ℝ := GaloisForLFunctions.ArithmeticProduction.valueAtOne S
    (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
  set L_y : ℝ := poleClearedLinearLogSlope y
  set γ_ζ : ℝ := Real.log (2 * Real.pi) - eulerMascheroniConstant
  obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
  obtain ⟨hζ_int, hζ_val⟩ := _root_.RHTower.integrable_and_integral_norm_sq_zeta_criticalLine
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  -- Dirichlet polynomial relations `D_tilde = D_lin - v_y` and `D_bar = L_y⁻¹ * D_tilde`.
  have hpoly_tilde : ∀ s : ℂ,
      _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s =
        _root_.RHTower.realDirichletPoly S
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s - (v_y : ℂ) := by
    intro s
    have hsplit : S = insert 1 (Finset.Icc 2 y) := by
      ext d; simp only [S, Finset.mem_Icc, Finset.mem_insert]; omega
    unfold _root_.RHTower.realDirichletPoly
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Nat.cast_one, Complex.one_cpow, mul_one, mul_one]
    have hlin1 : GaloisForLFunctions.ArithmeticProduction.linearCoeff y 1 = 1 := by
      unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff; simp
    have htail :
        (∑ n ∈ Finset.Icc 2 y, (poleClearedLinearMoebius y n : ℂ) * (n : ℂ) ^ (-s)) =
          ∑ n ∈ Finset.Icc 2 y,
            (GaloisForLFunctions.ArithmeticProduction.linearCoeff y n : ℂ) * (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn2, hny⟩ := Finset.mem_Icc.mp hn
      unfold poleClearedLinearMoebius GaloisForLFunctions.ArithmeticProduction.linearCoeff
      rw [if_neg (by omega), if_pos ⟨hn2, hny⟩]
    rw [poleClearedLinearMoebius_one_eq hy2, hlin1, htail]
    push_cast; ring
  have hpoly_bar : ∀ s : ℂ,
      _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s =
        ((L_y⁻¹ : ℝ) : ℂ) *
          _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s := by
    intro s
    unfold _root_.RHTower.realDirichletPoly normalizedPoleClearedLinearMoebius
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  -- Identify `mollifierDefect S (normalizedPoleClearedLinearMoebius y) = poleClearedFloorSeries y _ - 1`.
  have hpole_raw := (poleClearedLinearMoebius_pole_and_prefix_eq hy2).1
  have hpole_bar : (∑ d ∈ S, normalizedPoleClearedLinearMoebius y d / (d : ℝ)) = 0 := by
    unfold normalizedPoleClearedLinearMoebius
    have hc : ∀ d ∈ S,
        poleClearedLinearMoebius y d / L_y / (d : ℝ) =
          (poleClearedLinearMoebius y d / (d : ℝ)) / L_y := fun _ _ => by ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div, hpole_raw, zero_div]
  have hslope_bar :
      -(∑ d ∈ S, normalizedPoleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
    unfold normalizedPoleClearedLinearMoebius
    have hc : ∀ d ∈ S,
        poleClearedLinearMoebius y d / L_y * Real.log (d : ℝ) / (d : ℝ) =
          (poleClearedLinearMoebius y d * Real.log (d : ℝ) / (d : ℝ)) / L_y :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div, ← neg_div]
    exact div_self hLy_ne
  have hbar_def_eq :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
          (normalizedPoleClearedLinearMoebius y) =
        poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 := by
    have h1 := (poleCleared_mollifierDefect_and_crossCorrelation_eq (D := y) (by omega) hpole_bar).2.1
    rw [hslope_bar] at h1
    linarith
  -- Step A: Compare `mollifierDefect S (poleClearedLinearMoebius y)` and `linearDefect y`.
  have hnorm_add_sq : ∀ u w : ℂ, ‖u + w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun u w => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u w) 2
    nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have htilde_le_lin :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S (poleClearedLinearMoebius y) ≤
        2 * GaloisForLFunctions.ArithmeticProduction.linearDefect y + 2 * γ_ζ * v_y ^ 2 := by
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (poleClearedLinearMoebius y)
    have hlin_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
    have hpt : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          2 * (‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S
                  (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
            (2 * v_y ^ 2) *
              (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) := by
      intro t
      set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      rw [hpoly_tilde s]
      have hsplit_c :
          1 - riemannZeta s *
              (_root_.RHTower.realDirichletPoly S
                (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s - (v_y : ℂ)) =
            (1 - riemannZeta s *
                _root_.RHTower.realDirichletPoly S
                  (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s) +
              (v_y : ℂ) * riemannZeta s := by ring
      rw [hsplit_c]
      have hsq := hnorm_add_sq
        (1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s)
        ((v_y : ℂ) * riemannZeta s)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
      calc ‖(1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s) +
            (v_y : ℂ) * riemannZeta s‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 * ‖1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s‖ ^ 2 +
            2 * (v_y ^ 2 * ‖riemannZeta s‖ ^ 2)) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    have hm := MeasureTheory.integral_mono hlhs_int
      ((hlin_int.const_mul 2).add (hζ_int.const_mul (2 * v_y ^ 2))) hpt
    rw [MeasureTheory.integral_add (hlin_int.const_mul 2) (hζ_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    have hm_pi := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hlin_eq :
        (2 * Real.pi)⁻¹ *
          (∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S
                (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) =
          GaloisForLFunctions.ArithmeticProduction.linearDefect y :=
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS _
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ 2 * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S
                  (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          2 * v_y ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) := by
          linarith
      _ = 2 * GaloisForLFunctions.ArithmeticProduction.linearDefect y + 2 * γ_ζ * v_y ^ 2 := by
          rw [hlin_eq, hζ_val]; dsimp only [γ_ζ]; ring
  have hlin_le_tilde :
      GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
        2 * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
          (poleClearedLinearMoebius y) + 2 * γ_ζ * v_y ^ 2 := by
    unfold GaloisForLFunctions.ArithmeticProduction.linearDefect
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
    have htilde_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (poleClearedLinearMoebius y)
    have hpt : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly S
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          2 * (‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
            (2 * v_y ^ 2) *
              (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) := by
      intro t
      set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      have hsplit_c :
          1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s =
            (1 - riemannZeta s *
                _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s) +
              (-(v_y : ℂ) * riemannZeta s) := by
        rw [hpoly_tilde s]; ring
      rw [hsplit_c]
      have hsq := hnorm_add_sq
        (1 - riemannZeta s * _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s)
        (-(v_y : ℂ) * riemannZeta s)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
      calc ‖(1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
              (poleClearedLinearMoebius y) s) +
            (-(v_y : ℂ) * riemannZeta s)‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 * ‖1 - riemannZeta s * _root_.RHTower.realDirichletPoly S
              (poleClearedLinearMoebius y) s‖ ^ 2 +
            2 * (v_y ^ 2 * ‖riemannZeta s‖ ^ 2)) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    have hm := MeasureTheory.integral_mono hlhs_int
      ((htilde_int.const_mul 2).add (hζ_int.const_mul (2 * v_y ^ 2))) hpt
    rw [MeasureTheory.integral_add (htilde_int.const_mul 2) (hζ_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    have hm_pi := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have htilde_eq :=
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS (poleClearedLinearMoebius y)
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S
                (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ 2 * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          2 * v_y ^ 2 * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) := by
          linarith
      _ = 2 * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
            (poleClearedLinearMoebius y) + 2 * γ_ζ * v_y ^ 2 := by
          rw [htilde_eq, hζ_val]; dsimp only [γ_ζ]; ring
  -- Step B: Compare `mollifierDefect S (normalizedPoleClearedLinearMoebius y)` and `mollifierDefect S (poleClearedLinearMoebius y)`.
  have hbar_le_tilde :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
          (normalizedPoleClearedLinearMoebius y) ≤
        (2 / L_y ^ 2) * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
          (poleClearedLinearMoebius y) + 2 * (1 - L_y⁻¹) ^ 2 := by
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (normalizedPoleClearedLinearMoebius y)
    have htilde_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (poleClearedLinearMoebius y)
    have hpt : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          (2 / L_y ^ 2) *
            (‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          (2 * (1 - L_y⁻¹) ^ 2) * (1 / (1 / 4 + t ^ 2)) := by
      intro t
      set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      rw [hpoly_bar s]
      have hsplit_c :
          1 - riemannZeta s * (((L_y⁻¹ : ℝ) : ℂ) *
              _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s) =
            ((L_y⁻¹ : ℝ) : ℂ) *
                (1 - riemannZeta s *
                  _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s) +
              (((1 - L_y⁻¹ : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hsplit_c]
      have hsq := hnorm_add_sq
        (((L_y⁻¹ : ℝ) : ℂ) *
          (1 - riemannZeta s * _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s))
        (((1 - L_y⁻¹ : ℝ)) : ℂ)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs, inv_pow] at hsq
      calc ‖((L_y⁻¹ : ℝ) : ℂ) * (1 - riemannZeta s *
              _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s) +
            (((1 - L_y⁻¹ : ℝ)) : ℂ)‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 * ((L_y ^ 2)⁻¹ * ‖1 - riemannZeta s *
              _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s‖ ^ 2) +
            2 * (1 - L_y⁻¹) ^ 2) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    have hm := MeasureTheory.integral_mono hlhs_int
      ((htilde_int.const_mul (2 / L_y ^ 2)).add (hw_int.const_mul (2 * (1 - L_y⁻¹) ^ 2))) hpt
    rw [MeasureTheory.integral_add (htilde_int.const_mul _) (hw_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hm
    have hm_pi := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have htilde_eq :=
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS (poleClearedLinearMoebius y)
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ (2 / L_y ^ 2) * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          2 * (1 - L_y⁻¹) ^ 2 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) := by linarith
      _ = (2 / L_y ^ 2) * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
            (poleClearedLinearMoebius y) + 2 * (1 - L_y⁻¹) ^ 2 := by
          rw [htilde_eq, inv_mul_cancel₀ hpi_pos.ne']; ring
  have htilde_le_bar :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S (poleClearedLinearMoebius y) ≤
        2 * L_y ^ 2 * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
          (normalizedPoleClearedLinearMoebius y) + 2 * (1 - L_y) ^ 2 := by
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (poleClearedLinearMoebius y)
    have hbar_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (normalizedPoleClearedLinearMoebius y)
    have hLy_c : (L_y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLy_ne
    have hpt : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          (2 * L_y ^ 2) *
            (‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          (2 * (1 - L_y) ^ 2) * (1 / (1 / 4 + t ^ 2)) := by
      intro t
      set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      have htilde_from_bar :
          _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s =
            (L_y : ℂ) *
              _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s := by
        rw [hpoly_bar s, ← mul_assoc]
        have hmul1 : (L_y : ℂ) * ((L_y⁻¹ : ℝ) : ℂ) = 1 := by
          push_cast; exact mul_inv_cancel₀ hLy_ne
        rw [hmul1, one_mul]
      have hsplit_c :
          1 - riemannZeta s * _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y) s =
            (L_y : ℂ) *
                (1 - riemannZeta s *
                  _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s) +
              (((1 - L_y : ℝ)) : ℂ) := by
        rw [htilde_from_bar]; push_cast; ring
      rw [hsplit_c]
      have hsq := hnorm_add_sq
        ((L_y : ℂ) * (1 - riemannZeta s *
          _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s))
        (((1 - L_y : ℝ)) : ℂ)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, sq_abs, sq_abs] at hsq
      calc ‖(L_y : ℂ) * (1 - riemannZeta s *
              _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s) +
            (((1 - L_y : ℝ)) : ℂ)‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 * (L_y ^ 2 * ‖1 - riemannZeta s *
              _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y) s‖ ^ 2) +
            2 * (1 - L_y) ^ 2) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    have hm := MeasureTheory.integral_mono hlhs_int
      ((hbar_int.const_mul (2 * L_y ^ 2)).add (hw_int.const_mul (2 * (1 - L_y) ^ 2))) hpt
    rw [MeasureTheory.integral_add (hbar_int.const_mul _) (hw_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hm
    have hm_pi := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hbar_eq :=
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS
        (normalizedPoleClearedLinearMoebius y)
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S (poleClearedLinearMoebius y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ (2 * L_y ^ 2) * ((2 * Real.pi)⁻¹ *
            ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly S (normalizedPoleClearedLinearMoebius y)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          2 * (1 - L_y) ^ 2 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) := by linarith
      _ = 2 * L_y ^ 2 * GaloisForLFunctions.ArithmeticProduction.mollifierDefect S
            (normalizedPoleClearedLinearMoebius y) + 2 * (1 - L_y) ^ 2 := by
          rw [hbar_eq, inv_mul_cancel₀ hpi_pos.ne']; ring
  rw [hbar_def_eq] at hbar_le_tilde htilde_le_bar
  constructor
  · have h1 := mul_le_mul_of_nonneg_left htilde_le_lin (show 0 ≤ 2 / L_y ^ 2 by positivity)
    linarith
  · linarith

/-- **Dyadic boundedness criterion for `normalizedPoleClearedLinearMoebius`:**
mere eventual boundedness of the deterministic integer floor-quotient sequence
`k ↦ poleClearedFloorSeries (2 ^ k) (normalizedPoleClearedLinearMoebius (2 ^ k))` unconditionally
forces `RiemannHypothesis`. -/
theorem riemannHypothesis_of_dyadic_normalizedLinear_floorSeries_bounded
    (h : ∃ B : ℝ, ∀ᶠ k : ℕ in atTop,
      poleClearedFloorSeries (2 ^ k) (normalizedPoleClearedLinearMoebius (2 ^ k)) ≤ B) :
    RiemannHypothesis := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨hv_tend, hL_tend, hcomp⟩ := normalizedLinear_floorSeries_and_linearDefect_comparison
  have hpow2_atTop : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    Nat.tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev_L : ∀ᶠ k : ℕ in atTop,
      1 / 2 < poleClearedLinearLogSlope (2 ^ k) ∧ poleClearedLinearLogSlope (2 ^ k) < 2 :=
    ((hL_tend.comp hpow2_atTop).eventually (lt_mem_nhds (by norm_num))).and
      ((hL_tend.comp hpow2_atTop).eventually (gt_mem_nhds (by norm_num)))
  have hev_v : ∀ᶠ k : ℕ in atTop,
      |GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 (2 ^ k))
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff (2 ^ k))| < 1 :=
    (hv_tend.comp hpow2_atTop).abs.eventually (by rw [abs_zero]; exact gt_mem_nhds zero_lt_one)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (hB.and (hev_L.and hev_v)))
  set γ_ζ : ℝ := Real.log (2 * Real.pi) - eulerMascheroniConstant
  have hγ_pos : 0 < γ_ζ := _root_.RHTower.log_two_pi_sub_eulerMascheroni_pos
  set M_tail : ℝ := 16 * (max B 1) + 4 + 2 * γ_ζ
  set M_head : ℝ := ∑ j ∈ Finset.Icc 1 K₀,
    |GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ j)|
  refine GaloisForLFunctions.ArithmeticProduction.riemannHypothesis_of_linearDefect_bounded
    ⟨M_head + M_tail, by
      have : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : 0 ≤ max B 1 := le_max_right B 1
      dsimp only [M_tail]; positivity,
     fun k hk1 => ?_⟩
  by_cases hk_hi : K₀ ≤ k
  · obtain ⟨_, hBk, ⟨hL_lo, hL_hi⟩, hv_lt⟩ := hK₀ k hk_hi
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have hL_ne : poleClearedLinearLogSlope (2 ^ k) ≠ 0 := by linarith
    have hlin_le := (hcomp h2k_ge2 hL_ne).2
    have hL_sq : poleClearedLinearLogSlope (2 ^ k) ^ 2 ≤ 4 := by nlinarith
    have h1mL_sq : (1 - poleClearedLinearLogSlope (2 ^ k)) ^ 2 ≤ 1 := by nlinarith
    have hv_sq : GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 (2 ^ k))
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff (2 ^ k)) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hv_lt.le 2
      rwa [sq_abs, one_pow] at this
    have hF_nn : 0 ≤ poleClearedFloorSeries (2 ^ k)
        (normalizedPoleClearedLinearMoebius (2 ^ k)) - 1 := by
      have hpole_raw := (poleClearedLinearMoebius_pole_and_prefix_eq h2k_ge2).1
      have hpole_bar :
          (∑ d ∈ Finset.Icc 1 (2 ^ k),
              normalizedPoleClearedLinearMoebius (2 ^ k) d / (d : ℝ)) = 0 := by
        unfold normalizedPoleClearedLinearMoebius
        have hc : ∀ d ∈ Finset.Icc 1 (2 ^ k),
            poleClearedLinearMoebius (2 ^ k) d / poleClearedLinearLogSlope (2 ^ k) / (d : ℝ) =
              (poleClearedLinearMoebius (2 ^ k) d / (d : ℝ)) /
                poleClearedLinearLogSlope (2 ^ k) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hc, ← Finset.sum_div, hpole_raw, zero_div]
      have hslope_bar :
          -(∑ d ∈ Finset.Icc 1 (2 ^ k),
              normalizedPoleClearedLinearMoebius (2 ^ k) d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
        unfold normalizedPoleClearedLinearMoebius
        have hc : ∀ d ∈ Finset.Icc 1 (2 ^ k),
            poleClearedLinearMoebius (2 ^ k) d / poleClearedLinearLogSlope (2 ^ k) *
                Real.log (d : ℝ) / (d : ℝ) =
              (poleClearedLinearMoebius (2 ^ k) d * Real.log (d : ℝ) / (d : ℝ)) /
                poleClearedLinearLogSlope (2 ^ k) := fun _ _ => by ring
        rw [Finset.sum_congr rfl hc, ← Finset.sum_div, ← neg_div]
        exact div_self hL_ne
      rw [← (poleCleared_mollifierDefect_and_crossCorrelation_eq (D := 2 ^ k)
          (by omega) hpole_bar).2.1, hslope_bar]
      have hdef_nn : 0 ≤ GaloisForLFunctions.ArithmeticProduction.mollifierDefect
          (Finset.Icc 1 (2 ^ k)) (normalizedPoleClearedLinearMoebius (2 ^ k)) :=
        MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      linarith
    have hF_le : poleClearedFloorSeries (2 ^ k)
        (normalizedPoleClearedLinearMoebius (2 ^ k)) - 1 ≤ max B 1 := by
      have : B - 1 ≤ max B 1 := le_trans (by linarith) (le_max_left B 1)
      linarith
    have hhead_nn : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have htail_bd : GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ k) ≤ M_tail := by
      dsimp only [M_tail, γ_ζ] at hlin_le ⊢
      nlinarith
    linarith
  · have hk_mem : k ∈ Finset.Icc 1 K₀ := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
    have hle_head : GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ k) ≤ M_head :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun j =>
          |GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ j)|)
          (fun _ _ => abs_nonneg _) hk_mem)
    have htail_nn : 0 ≤ M_tail := by
      have : 0 ≤ max B 1 := le_max_right B 1
      dsimp only [M_tail]; positivity
    linarith

/-! ### Part 2: Exact Two-Way Zero-Width Exponent Law and Unconditional `O(y^{3 / 4})` Bound for `linearDefect` and Normalized Linear `poleClearedFloorSeries` -/

private lemma sum_Icc_inv_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ u ∈ Finset.Icc 1 K, (1 / (u : ℝ))) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have halg : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      rw [halg] at h1
      linarith
    linarith

private lemma realDirichletPoly_linearCoeff_eq_abel
    {y : ℕ} (hy : 2 ≤ y) (s : ℂ) :
    _root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) s =
      ((1 / Real.log (y : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ Finset.Icc 1 (y - 1),
          _root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff s *
            (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ) := by
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have htel : ∀ d : ℕ, 1 ≤ d → d ≤ y - 1 →
      (∑ u ∈ Finset.Icc d (y - 1),
          (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ))) =
        Real.log (y : ℝ) - Real.log (d : ℝ) := by
    intro d hd1 hdy
    have haux : ∀ K : ℕ, d ≤ K →
        (∑ u ∈ Finset.Icc d K, (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ))) =
          Real.log ((K + 1 : ℕ) : ℝ) - Real.log (d : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]
      | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
    rw [haux (y - 1) hdy, show y - 1 + 1 = y by omega]
  -- Swap sums over `1 ≤ d ≤ u ≤ y - 1` via indicator of `d ≤ u`.
  have hrhs_swap :
      (∑ u ∈ Finset.Icc 1 (y - 1),
          _root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff s *
            (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ)) =
        ∑ d ∈ Finset.Icc 1 (y - 1),
          (GaloisForLFunctions.ArithmeticProduction.sharpCoeff d : ℂ) * (d : ℂ) ^ (-s) *
            (((Real.log (y : ℝ) - Real.log (d : ℝ) : ℝ)) : ℂ) := by
    have hexp_u : ∀ u ∈ Finset.Icc 1 (y - 1),
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff s *
          (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ) =
        ∑ d ∈ Finset.Icc 1 (y - 1),
          if d ≤ u then
            (GaloisForLFunctions.ArithmeticProduction.sharpCoeff d : ℂ) * (d : ℂ) ^ (-s) *
              (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ)
          else 0 := by
      intro u hu
      obtain ⟨_, huy⟩ := Finset.mem_Icc.mp hu
      unfold _root_.RHTower.realDirichletPoly
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hfil : (Finset.Icc 1 (y - 1)).filter (fun d => d ≤ u) = Finset.Icc 1 u := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfil]
    rw [Finset.sum_congr rfl hexp_u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdy⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.sum_filter]
    have hfil : (Finset.Icc 1 (y - 1)).filter (fun u => d ≤ u) = Finset.Icc d (y - 1) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, ← Finset.mul_sum, ← Complex.ofReal_sum, htel d hd1 hdy]
  rw [hrhs_swap, Finset.mul_sum]
  unfold _root_.RHTower.realDirichletPoly
  have hsplit_y : Finset.Icc 1 y = insert y (Finset.Icc 1 (y - 1)) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_y, Finset.sum_insert (by simp)]
  have hlast0 : (GaloisForLFunctions.ArithmeticProduction.linearCoeff y y : ℂ) * (y : ℂ) ^ (-s) = 0 := by
    have : GaloisForLFunctions.ArithmeticProduction.linearCoeff y y = 0 := by
      unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff
      rw [div_self hlogy.ne', sub_self, mul_zero]
    rw [this, Complex.ofReal_zero, zero_mul]
  rw [hlast0, zero_add]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold GaloisForLFunctions.ArithmeticProduction.linearCoeff
    GaloisForLFunctions.ArithmeticProduction.sharpCoeff
  have hlog_ne_c : ((Real.log (y : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogy.ne'
  push_cast
  field_simp [hlog_ne_c]
  ring

/-- **Exact three-way zero-width exponent law (`0 ≤ β < 1 / 2`) for `linearDefect` and
`poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`:**
`zetaZeroWidth ≤ β` is unconditionally equivalent both to `linearDefect y = O_η(y^{2 β + η})` and
to `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 = O_η(y^{2 β + η})`. -/
theorem linearDefect_and_normalizedFloorSeries_exponent_equivalences
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2) :
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, 2 ≤ y →
        GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
          C * (y : ℝ) ^ (2 * β + η)) ∧
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ y : ℕ in atTop,
          poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤
            C * (y : ℝ) ^ (2 * β + η)) := by
  have hzeta_int := integrable_criticalLine_zeta_normSq_mul_rpow
    (κ := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  set I_ζ : ℝ := ∫ t : ℝ,
    ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * (2 + |t|) ^ (2 * (1 / 8 : ℝ)) /
      (1 / 4 + t ^ 2)
  have hIζ_nn : 0 ≤ I_ζ := MeasureTheory.integral_nonneg fun _ => by positivity
  -- 1. `zetaZeroWidth ≤ β → linearDefect y ≤ C y^{2 β + η}`:
  have h_imp_lin :
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, 2 ≤ y →
          GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
            C * (y : ℝ) ^ (2 * β + η) := by
    intro hw η hη
    have hXi :=
      (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0).mp hw
    obtain ⟨C₁, hC₁_pos, hline⟩ :=
      exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound
        hβ0 hβ_half hXi (η := η / 2) (a := (1 / 8 : ℝ)) (half_pos hη) (by norm_num) (by norm_num)
    obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    set C₂ : ℝ := C₁ * (1 + 1 / Real.log 2)
    have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
    refine ⟨2 + 2 * (2 * Real.pi)⁻¹ * C₂ ^ 2 * I_ζ, by positivity, fun y hy2 => ?_⟩
    have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hy2)
    -- Pointwise bound on `D_{lin, y}(1 / 2 + t * I)` by summation by parts.
    have hD_lin_bd : ∀ t : ℝ,
        ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
            (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
            (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C₂ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ) := by
      intro t
      rw [realDirichletPoly_linearCoeff_eq_abel hy2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hlogy)]
      have hterm_u : ∀ u ∈ Finset.Icc 1 (y - 1),
          ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
              GaloisForLFunctions.ArithmeticProduction.sharpCoeff
              (1 / 2 + (t : ℂ) * Complex.I) *
            (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ)‖ ≤
            (C₁ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) * (1 / (u : ℝ)) := by
        intro u hu
        obtain ⟨hu1, huy⟩ := Finset.mem_Icc.mp hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
        have hdiff_nn : 0 ≤ Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hu_pos (by exact_mod_cast (Nat.le_succ u)))
        have hdiff_le : Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) ≤ 1 / (u : ℝ) := by
          rw [← Real.log_div (Nat.cast_pos.mpr (Nat.succ_pos u)).ne' hu_pos.ne']
          refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
          push_cast; field_simp [hu_pos.ne']; ring
        have hu_rpow : (u : ℝ) ^ (β + η / 2) ≤ (y : ℝ) ^ (β + η / 2) :=
          Real.rpow_le_rpow hu_pos.le (by exact_mod_cast (show u ≤ y by omega)) (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        calc ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
                GaloisForLFunctions.ArithmeticProduction.sharpCoeff
                (1 / 2 + (t : ℂ) * Complex.I)‖ *
              (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ))
            ≤ (C₁ * (u : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) * (1 / (u : ℝ)) :=
              mul_le_mul (hline u t hu1).1 hdiff_le hdiff_nn (by positivity)
          _ ≤ (C₁ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) * (1 / (u : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hu_rpow hC₁_pos.le) (by positivity))
                (by positivity)
      have hsum_u := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_u)
      rw [← Finset.mul_sum] at hsum_u
      have hharm := sum_Icc_inv_le_one_add_log (K := y - 1) (by omega)
      have hlog_sub : Real.log ((y - 1 : ℕ) : ℝ) ≤ Real.log (y : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show y - 1 ≤ y by omega))
      have hratio : (1 / Real.log (y : ℝ)) * (1 + Real.log (y : ℝ)) ≤ 1 + 1 / Real.log 2 := by
        have h1 : (1 / Real.log (y : ℝ)) * (1 + Real.log (y : ℝ)) =
            1 + 1 / Real.log (y : ℝ) := by field_simp [hlogy.ne']; ring
        rw [h1]
        linarith [one_div_le_one_div_of_le hlog2_pos hlogy_ge]
      calc (1 / Real.log (y : ℝ)) *
            ‖∑ u ∈ Finset.Icc 1 (y - 1),
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 u)
                GaloisForLFunctions.ArithmeticProduction.sharpCoeff
                (1 / 2 + (t : ℂ) * Complex.I) *
              (((Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) : ℝ)) : ℂ)‖
          ≤ (1 / Real.log (y : ℝ)) *
              ((C₁ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) *
                (1 + Real.log (y : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (hsum_u.trans (mul_le_mul_of_nonneg_left (hharm.trans (by linarith)) (by positivity)))
              (by positivity)
        _ = (C₁ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) *
              ((1 / Real.log (y : ℝ)) * (1 + Real.log (y : ℝ))) := by ring
        _ ≤ (C₁ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ)) *
              (1 + 1 / Real.log 2) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = C₂ * (y : ℝ) ^ (β + η / 2) * (2 + |t|) ^ (1 / 8 : ℝ) := by
            dsimp only [C₂]; ring
    -- Integrate `‖1 - ζ D_{lin, y}‖² / (1 / 4 + t²)` on `Re s = 1 / 2`.
    unfold GaloisForLFunctions.ArithmeticProduction.linearDefect
    have hS : ∀ n ∈ Finset.Icc 1 y, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
    have hpt_le : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          2 * (1 / (1 / 4 + t ^ 2)) +
            (2 * C₂ ^ 2 * (y : ℝ) ^ (2 * β + η)) *
              (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                (2 + |t|) ^ (2 * (1 / 8 : ℝ)) / (1 / 4 + t ^ 2)) := by
      intro t
      set z : ℂ := riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) (1 / 2 + (t : ℂ) * Complex.I)
      have h1mz : ‖1 - z‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2 := by
        have htri : ‖1 - z‖ ≤ 1 + ‖z‖ := by
          simpa only [norm_one] using norm_sub_le (1 : ℂ) z
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (1 - ‖z‖)]
      have hD_sq :
          ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 ≤
            C₂ ^ 2 * (y : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hD_lin_bd t) 2
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((y : ℝ) ^ (β + η / 2)) 2,
          ← Real.rpow_mul hy_pos.le, ← Real.rpow_natCast ((2 + |t|) ^ (1 / 8 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
      have hz_sq : ‖z‖ ^ 2 ≤
          C₂ ^ 2 * (y : ℝ) ^ (2 * β + η) *
            (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
              (2 + |t|) ^ (2 * (1 / 8 : ℝ))) := by
        dsimp only [z]; rw [norm_mul, mul_pow]
        calc ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
              ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
                (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
            ≤ ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                (C₂ ^ 2 * (y : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ))) :=
              mul_le_mul_of_nonneg_left hD_sq (sq_nonneg _)
          _ = _ := by ring
      calc ‖1 - z‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 + 2 * ‖z‖ ^ 2) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right h1mz (by positivity)
        _ = 2 * (1 / (1 / 4 + t ^ 2)) + 2 * (‖z‖ ^ 2 / (1 / 4 + t ^ 2)) := by ring
        _ ≤ 2 * (1 / (1 / 4 + t ^ 2)) +
              2 * ((C₂ ^ 2 * (y : ℝ) ^ (2 * β + η) *
                (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                  (2 + |t|) ^ (2 * (1 / 8 : ℝ)))) / (1 / 4 + t ^ 2)) :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hz_sq (by positivity)) zero_le_two) _
        _ = _ := by ring
    have hrhs_int :=
      (hw_int.const_mul 2).add (hzeta_int.const_mul (2 * C₂ ^ 2 * (y : ℝ) ^ (2 * β + η)))
    have hint_mono := MeasureTheory.integral_mono hlhs_int hrhs_int hpt_le
    rw [MeasureTheory.integral_add (hw_int.const_mul 2) (hzeta_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hint_mono
    have hmul_pi := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have h1_le_ypow : (1 : ℝ) ≤ (y : ℝ) ^ (2 * β + η) :=
      Real.one_le_rpow hy_ge1 (by linarith)
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 y)
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ (2 * Real.pi)⁻¹ * (2 * (2 * Real.pi) +
            2 * C₂ ^ 2 * (y : ℝ) ^ (2 * β + η) * I_ζ) := hmul_pi
      _ = 2 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) +
            2 * (2 * Real.pi)⁻¹ * C₂ ^ 2 * I_ζ * (y : ℝ) ^ (2 * β + η) := by ring
      _ = 2 * 1 + 2 * (2 * Real.pi)⁻¹ * C₂ ^ 2 * I_ζ * (y : ℝ) ^ (2 * β + η) := by
          rw [inv_mul_cancel₀ hpi_ne]
      _ ≤ 2 * (y : ℝ) ^ (2 * β + η) +
            2 * (2 * Real.pi)⁻¹ * C₂ ^ 2 * I_ζ * (y : ℝ) ^ (2 * β + η) := by linarith
      _ = (2 + 2 * (2 * Real.pi)⁻¹ * C₂ ^ 2 * I_ζ) * (y : ℝ) ^ (2 * β + η) := by ring
  -- 2. Transfer `linearDefect y ≤ C y^{2 β + η}` to `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`.
  obtain ⟨hv_tend, hL_tend, hcomp⟩ := normalizedLinear_floorSeries_and_linearDefect_comparison
  have h_lin_to_floor :
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℕ, 2 ≤ y →
        GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
          C * (y : ℝ) ^ (2 * β + η)) →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ y : ℕ in atTop,
          poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤
            C * (y : ℝ) ^ (2 * β + η) := by
    intro hlin η hη
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := hlin η hη
    set γ_ζ : ℝ := Real.log (2 * Real.pi) - eulerMascheroniConstant
    have hγ_pos : 0 < γ_ζ := _root_.RHTower.log_two_pi_sub_eulerMascheroni_pos
    refine ⟨16 * (C₀ + γ_ζ) + 2, by positivity, ?_⟩
    have hev_L : ∀ᶠ y : ℕ in atTop,
        1 / 2 < poleClearedLinearLogSlope y ∧ poleClearedLinearLogSlope y < 2 :=
      (hL_tend.eventually (lt_mem_nhds (by norm_num))).and
        (hL_tend.eventually (gt_mem_nhds (by norm_num)))
    have hev_v : ∀ᶠ y : ℕ in atTop,
        |GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff y)| < 1 :=
      hv_tend.abs.eventually (by rw [abs_zero]; exact gt_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop 2, hev_L, hev_v] with y hy2 ⟨hL_lo, hL_hi⟩ hv_lt
    have hL_ne : poleClearedLinearLogSlope y ≠ 0 := by linarith
    have h1 := (hcomp hy2 hL_ne).1
    have h4_div : 4 / poleClearedLinearLogSlope y ^ 2 ≤ 16 := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero hL_ne)]; nlinarith
    have h1m_inv : (1 - (poleClearedLinearLogSlope y)⁻¹) ^ 2 ≤ 1 := by
      have hlo : (1 / 2 : ℝ) ≤ (poleClearedLinearLogSlope y)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (by linarith)]; linarith
      have hhi : (poleClearedLinearLogSlope y)⁻¹ ≤ 2 := by
        rw [le_iff_lt_or_eq]; left
        have : (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
        rw [this]; exact inv_strictAnti₀ (by norm_num) hL_lo
      nlinarith
    have hv_sq : GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
        (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hv_lt.le 2
      rwa [sq_abs, one_pow] at this
    have hy_pow_ge1 : (1 : ℝ) ≤ (y : ℝ) ^ (2 * β + η) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by linarith)
    have hlin_nn : 0 ≤ GaloisForLFunctions.ArithmeticProduction.linearDefect y :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hlin_y := hC₀ y hy2
    dsimp only [γ_ζ] at h1 ⊢
    calc poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1
        ≤ 16 * (GaloisForLFunctions.ArithmeticProduction.linearDefect y +
            γ_ζ * GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 y)
              (GaloisForLFunctions.ArithmeticProduction.linearCoeff y) ^ 2) + 2 * 1 := by
          nlinarith
      _ ≤ 16 * (C₀ * (y : ℝ) ^ (2 * β + η) + γ_ζ * 1) + 2 := by nlinarith
      _ ≤ 16 * (C₀ * (y : ℝ) ^ (2 * β + η) + γ_ζ * (y : ℝ) ^ (2 * β + η)) +
            2 * (y : ℝ) ^ (2 * β + η) := by nlinarith
      _ = (16 * (C₀ + γ_ζ) + 2) * (y : ℝ) ^ (2 * β + η) := by ring
  -- 3. Reverse implication from eventual bound on `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`:
  have h_floor_to_width :
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ y : ℕ in atTop,
          poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤
            C * (y : ℝ) ^ (2 * β + η)) →
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β := by
    intro hfloor
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0]
    intro ρ hρ
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := min ε ((1 / 2 - β) / 2)
    have hδ_pos : 0 < δ := lt_min hε (by linarith)
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    have hβδ_lt : β + δ < 1 / 2 := by
      have : δ ≤ (1 / 2 - β) / 2 := min_le_right _ _; linarith
    obtain ⟨C₀, hC₀_nn, hev_floor⟩ := hfloor (2 * δ) (by positivity)
    have hpow2_atTop : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
      Nat.tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hev_L : ∀ᶠ k : ℕ in atTop,
        1 / 2 < poleClearedLinearLogSlope (2 ^ k) ∧ poleClearedLinearLogSlope (2 ^ k) < 2 :=
      ((hL_tend.comp hpow2_atTop).eventually (lt_mem_nhds (by norm_num))).and
        ((hL_tend.comp hpow2_atTop).eventually (gt_mem_nhds (by norm_num)))
    have hev_v : ∀ᶠ k : ℕ in atTop,
        |GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 (2 ^ k))
          (GaloisForLFunctions.ArithmeticProduction.linearCoeff (2 ^ k))| < 1 :=
      (hv_tend.comp hpow2_atTop).abs.eventually (by rw [abs_zero]; exact gt_mem_nhds zero_lt_one)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and ((hev_floor.comp hpow2_atTop).and (hev_L.and hev_v)))
    set γ_ζ : ℝ := Real.log (2 * Real.pi) - eulerMascheroniConstant
    have hγ_pos : 0 < γ_ζ := _root_.RHTower.log_two_pi_sub_eulerMascheroni_pos
    set M_tail : ℝ := 16 * C₀ + 4 + 2 * γ_ζ
    set M_head : ℝ := ∑ j ∈ Finset.Icc 1 K₀,
      |GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ j)|
    have hrate : GaloisForLFunctions.ArithmeticProduction.LinearDefectRate (β + δ) := by
      refine ⟨M_head + M_tail, by
        have : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp only [M_tail]; positivity,
       fun k hk1 => ?_⟩
      have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * (β + δ))) ^ k :=
        one_le_pow₀ (Real.one_le_rpow (by norm_num) (by linarith))
      by_cases hk_hi : K₀ ≤ k
      · obtain ⟨_, hFk, ⟨hL_lo, hL_hi⟩, hv_lt⟩ := hK₀ k hk_hi
        have h2k_ge2 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
        have hL_ne : poleClearedLinearLogSlope (2 ^ k) ≠ 0 := by linarith
        have hlin_le := (hcomp h2k_ge2 hL_ne).2
        have hL_sq : poleClearedLinearLogSlope (2 ^ k) ^ 2 ≤ 4 := by nlinarith
        have h1mL_sq : (1 - poleClearedLinearLogSlope (2 ^ k)) ^ 2 ≤ 1 := by nlinarith
        have hv_sq : GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 (2 ^ k))
            (GaloisForLFunctions.ArithmeticProduction.linearCoeff (2 ^ k)) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hv_lt.le 2
          rwa [sq_abs, one_pow] at this
        have hF_nn : 0 ≤ poleClearedFloorSeries (2 ^ k)
            (normalizedPoleClearedLinearMoebius (2 ^ k)) - 1 := by
          have hpole_raw := (poleClearedLinearMoebius_pole_and_prefix_eq h2k_ge2).1
          have hpole_bar :
              (∑ d ∈ Finset.Icc 1 (2 ^ k),
                  normalizedPoleClearedLinearMoebius (2 ^ k) d / (d : ℝ)) = 0 := by
            unfold normalizedPoleClearedLinearMoebius
            have hc : ∀ d ∈ Finset.Icc 1 (2 ^ k),
                poleClearedLinearMoebius (2 ^ k) d / poleClearedLinearLogSlope (2 ^ k) / (d : ℝ) =
                  (poleClearedLinearMoebius (2 ^ k) d / (d : ℝ)) /
                    poleClearedLinearLogSlope (2 ^ k) := fun _ _ => by ring
            rw [Finset.sum_congr rfl hc, ← Finset.sum_div, hpole_raw, zero_div]
          have hslope_bar :
              -(∑ d ∈ Finset.Icc 1 (2 ^ k),
                  normalizedPoleClearedLinearMoebius (2 ^ k) d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
            unfold normalizedPoleClearedLinearMoebius
            have hc : ∀ d ∈ Finset.Icc 1 (2 ^ k),
                poleClearedLinearMoebius (2 ^ k) d / poleClearedLinearLogSlope (2 ^ k) *
                    Real.log (d : ℝ) / (d : ℝ) =
                  (poleClearedLinearMoebius (2 ^ k) d * Real.log (d : ℝ) / (d : ℝ)) /
                    poleClearedLinearLogSlope (2 ^ k) := fun _ _ => by ring
            rw [Finset.sum_congr rfl hc, ← Finset.sum_div, ← neg_div]
            exact div_self hL_ne
          rw [← (poleCleared_mollifierDefect_and_crossCorrelation_eq (D := 2 ^ k)
              (by omega) hpole_bar).2.1, hslope_bar]
          have hdef_nn : 0 ≤ GaloisForLFunctions.ArithmeticProduction.mollifierDefect
              (Finset.Icc 1 (2 ^ k)) (normalizedPoleClearedLinearMoebius (2 ^ k)) :=
            MeasureTheory.integral_nonneg fun _ => sq_nonneg _
          linarith
        have hpow_eq : (((2 ^ k : ℕ) : ℝ) ^ (2 * β + 2 * δ)) =
            ((2 : ℝ) ^ (2 * (β + δ))) ^ k := by
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_lt_two.le,
            mul_comm (k : ℝ), show 2 * β + 2 * δ = 2 * (β + δ) by ring,
            Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
        change poleClearedFloorSeries (2 ^ k) (normalizedPoleClearedLinearMoebius (2 ^ k)) - 1 ≤
          C₀ * (((2 ^ k : ℕ) : ℝ) ^ (2 * β + 2 * δ)) at hFk
        rw [hpow_eq] at hFk
        have hhead_nn : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => abs_nonneg _
        dsimp only [M_tail, γ_ζ] at hlin_le ⊢
        nlinarith
      · have hk_mem : k ∈ Finset.Icc 1 K₀ := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
        have hle_head : GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ k) ≤ M_head :=
          (le_abs_self _).trans
            (Finset.single_le_sum (f := fun j =>
              |GaloisForLFunctions.ArithmeticProduction.linearDefect (2 ^ j)|)
              (fun _ _ => abs_nonneg _) hk_mem)
        have hhead_nn : 0 ≤ M_head := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have htail_nn : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
        nlinarith
    have hXi_δ :=
      GaloisForLFunctions.ArithmeticProduction.xiZeroHalfPlaneBound_of_linearDefectRate
        (by linarith : 0 ≤ β + δ) hβδ_lt hrate ρ hρ
    linarith
  exact ⟨⟨h_imp_lin, fun hlin => h_floor_to_width (h_lin_to_floor hlin)⟩,
    ⟨fun hw => h_lin_to_floor (h_imp_lin hw), h_floor_to_width⟩⟩

/-- **Unconditional sub-linear `O(y^{3 / 4})` bound for `linearDefect` and
`poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1`:**
there exists an unconditional constant `C > 0` such that `linearDefect y ≤ C * y^{3 / 4}` for all
`y ≥ 2`, and eventually `poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤ C * y^{3 / 4}`. -/
theorem unconditional_linearDefect_and_normalizedFloorSeries_sub_three_quarters :
    ∃ C : ℝ, 0 < C ∧
      (∀ y : ℕ, 2 ≤ y →
        GaloisForLFunctions.ArithmeticProduction.linearDefect y ≤
          C * (y : ℝ) ^ ((3 : ℝ) / 4)) ∧
      (∀ᶠ y : ℕ in atTop,
        poleClearedFloorSeries y (normalizedPoleClearedLinearMoebius y) - 1 ≤
          C * (y : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hw_le : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
        (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have hsup := ReflectedVaughan.zeroReSup_le_69993_div_80000
    linarith
  obtain ⟨h1, h2⟩ :=
    linearDefect_and_normalizedFloorSeries_exponent_equivalences
      (β := (29993 / 80000 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ := h1.mp hw_le (7 / 40000 : ℝ) (by norm_num)
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ := h2.mp hw_le (7 / 40000 : ℝ) (by norm_num)
  have hexp : 2 * (29993 / 80000 : ℝ) + (7 / 40000 : ℝ) = (3 : ℝ) / 4 := by norm_num
  refine ⟨C₁ + C₂ + 1, by positivity, fun y hy2 => ?_, ?_⟩
  · have h := hbd₁ y hy2
    rw [hexp] at h
    have hr_nn : 0 ≤ (y : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg y) _
    nlinarith
  · filter_upwards [hbd₂] with y hy
    rw [hexp] at hy
    have hr_nn : 0 ≤ (y : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg y) _
    nlinarith

/-! ### Part 3: Explicit Unit-Envelope Riesz–Möbius Closure to `1` and the Universal No-Escape Floor-Quotient Gap Dichotomy -/

/-- Logarithmic slope `∑_{1 ≤ n ≤ N} bdRieszCoeff N δ n * (log n / n)` of the Báez-Duarte
Riesz–Möbius coefficients. -/
def rieszLogSlope (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, _root_.RHTower.bdRieszCoeff N δ n * (Real.log (n : ℝ) / (n : ℝ))

/-- Explicit pole-and-slope-cleared Riesz–Möbius weight
`c_{N, δ}(d) = (1 / L_{N, δ}) μ(d) (1 - d / (N + 1 / 2)) d^{-δ}` on `2 ≤ d ≤ N`, with `c_{N, δ}(1)`
canceling the `s = 1` harmonic sum. -/
def poleClearedRieszMoebius (N : ℕ) (δ : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then
    (1 / rieszLogSlope N δ) * ∑ n ∈ Finset.Icc 2 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ)
  else if 2 ≤ d ∧ d ≤ N then
    -(_root_.RHTower.bdRieszCoeff N δ d / rieszLogSlope N δ)
  else 0

/-- **Explicit unit-envelope Riesz–Möbius convergence to `1` under `RiemannHypothesis`:**
under `RiemannHypothesis`, for every `ε > 0`, there exist `N ≥ 2` and `δ ∈ (0, 1 / 4)` such that
`c := poleClearedRieszMoebius N δ` satisfies `∑_{1 ≤ d ≤ N} c(d) / d = 0`,
`-∑_{1 ≤ d ≤ N} c(d) (log d) / d = 1`, `|c(1) - 1| < ε`, `∀ d, |c(d)| ≤ 1 + ε`, and
`poleClearedFloorSeries N c - 1 < ε`. -/
theorem exists_poleClearedRieszMoebius_floorSeries_lt_of_rh
    (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ),
      2 ≤ N ∧ 0 < δ ∧ δ < 1 / 4 ∧
      (∑ d ∈ Finset.Icc 1 N, poleClearedRieszMoebius N δ d / (d : ℝ)) = 0 ∧
      -(∑ d ∈ Finset.Icc 1 N,
          poleClearedRieszMoebius N δ d * Real.log (d : ℝ) / (d : ℝ)) = 1 ∧
      |poleClearedRieszMoebius N δ 1 - 1| < ε ∧
      (∀ d : ℕ, |poleClearedRieszMoebius N δ d| ≤ 1 + ε) ∧
      poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 1 < ε := by
  set η : ℝ := min (ε / 8) (1 / 20)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη_le20 : η ≤ 1 / 20 := min_le_right _ _
  have hη_le_ε : 8 * η ≤ ε := by have := min_le_left (ε / 8) (1 / 20); linarith
  -- Simultaneously make the Báez-Duarte residual `< η`, `‖Q_N(1 + δ)‖ < η`, and `(N + 1 / 2)⁻¹ < η`.
  obtain ⟨B₂, hB₂0, hB⟩ := _root_.RHTower.exists_norm_sq_bdTarget_sub_bdRiesz_le_of_rh hRH
  have hRlim : Tendsto
      (fun δ : ℝ =>
        (2 * Real.pi)⁻¹ * (3 * (_root_.RHTower.zetaShiftDefect δ +
          B₂ * ‖_root_.RHTower.invZetaCont (1 + δ)‖ ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hF := _root_.RHTower.tendsto_integral_one_sub_riemannZeta_ratio_of_rh hRH
    have hI := ((_root_.RHTower.tendsto_invZetaCont_one_add_of_rh hRH).norm.pow 2).const_mul B₂
    simpa using ((hF.add hI).const_mul 3).const_mul (2 * Real.pi)⁻¹
  have hI_norm0 : Tendsto (fun δ : ℝ => ‖_root_.RHTower.invZetaCont (1 + δ)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (_root_.RHTower.tendsto_invZetaCont_one_add_of_rh hRH).norm
  obtain ⟨δ, ⟨hδR, hδQ⟩, hδ0, hδ1⟩ :=
    (((hRlim.eventually (gt_mem_nhds (pow_pos hη0 2))).and
        (hI_norm0.eventually (gt_mem_nhds hη0))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨B₁, hB₁⟩ := hB δ hδ0 hδ1.le
  have hG : Tendsto
      (fun N : ℕ =>
        (2 * Real.pi)⁻¹ * (3 * (_root_.RHTower.zetaShiftDefect δ +
          B₁ * _root_.RHTower.perronLength N ^ (-δ) +
          B₂ * ‖_root_.RHTower.moebiusRieszPoly N (1 + δ)‖ ^ 2)))
      atTop
      (𝓝 ((2 * Real.pi)⁻¹ * (3 * (_root_.RHTower.zetaShiftDefect δ +
        B₂ * ‖_root_.RHTower.invZetaCont (1 + δ)‖ ^ 2)))) := by
    have h1 := (_root_.RHTower.tendsto_perronLength_rpow_neg hδ0).const_mul B₁
    have h2 := ((_root_.RHTower.tendsto_moebiusRieszPoly_one_add_of_rh hRH hδ0
      (by linarith)).norm.pow 2).const_mul B₂
    simpa using (((tendsto_const_nhds (x := _root_.RHTower.zetaShiftDefect δ)).add h1).add
      h2).const_mul 3 |>.const_mul (2 * Real.pi)⁻¹
  have hQ_lim : Tendsto (fun N : ℕ => ‖_root_.RHTower.moebiusRieszPoly N (1 + δ)‖) atTop
      (𝓝 ‖_root_.RHTower.invZetaCont (1 + δ)‖) :=
    (_root_.RHTower.tendsto_moebiusRieszPoly_one_add_of_rh hRH hδ0 (by linarith)).norm
  have hX_inv0 : Tendsto (fun N : ℕ => 1 / _root_.RHTower.perronLength N) atTop (𝓝 0) := by
    unfold _root_.RHTower.perronLength
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (1 / 2 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN2, hN_bd, hN_Q, hN_X⟩ :=
    ((eventually_ge_atTop 2).and
      ((hG.eventually (gt_mem_nhds hδR)).and
        ((hQ_lim.eventually (gt_mem_nhds hδQ)).and
          (hX_inv0.eventually (gt_mem_nhds hη0))))).exists
  refine ⟨N, δ, hN2, hδ0, hδ1, ?_⟩
  have hS_N : ∀ n ∈ Finset.Icc 1 N, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
  set d_norm : ℝ := ‖_root_.RHTower.bdTarget -
    ∑ n ∈ Finset.Icc 1 N,
      (_root_.RHTower.bdRieszCoeff N δ n : ℂ) • _root_.RHTower.bdGen ((n : ℝ)⁻¹)‖
  have hd_lt : d_norm < η := by
    have hsq : d_norm ^ 2 < η ^ 2 := by
      obtain ⟨_, heq_bd⟩ :=
        _root_.RHTower.integrable_and_norm_sq_bdTarget_sub_sum_bdGen hS_N
          (_root_.RHTower.bdRieszCoeff N δ)
      dsimp only [d_norm]
      rw [← heq_bd]
      exact (hB₁ N).trans_lt hN_bd
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hη0.le two_ne_zero).mp hsq
  have hd_nn : 0 ≤ d_norm := norm_nonneg _
  set L_a : ℝ := rieszLogSlope N δ
  have hM1_dist : |1 - L_a| ≤ d_norm := by
    have hM1_eq : _root_.RHTower.bdMollifier (Finset.Icc 1 N)
        (_root_.RHTower.bdRieszCoeff N δ) 1 = (L_a : ℂ) :=
      _root_.RHTower.bdMollifier_one hS_N (_root_.RHTower.bdRieszCoeff N δ)
    have h1 : ‖(1 : ℂ) - _root_.RHTower.bdMollifier (Finset.Icc 1 N)
        (_root_.RHTower.bdRieszCoeff N δ) 1‖ ≤ d_norm := by
      rw [← _root_.RHTower.inner_bdTarget_residual hS_N (_root_.RHTower.bdRieszCoeff N δ)]
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
      rw [_root_.RHTower.norm_bdTarget, one_mul]
    rw [hM1_eq, show (1 : ℂ) - (L_a : ℂ) = ((1 - L_a : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  have hLa_lo : 1 - η < L_a := by have := (abs_le.mp hM1_dist).2; linarith
  have hLa_hi : L_a < 1 + η := by have := (abs_le.mp hM1_dist).1; linarith
  have hLa_pos : 0 < L_a := by linarith
  have hsplit_1N : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  -- 1. Pole and slope normalization:
  have hpole_c : (∑ d ∈ Finset.Icc 1 N, poleClearedRieszMoebius N δ d / (d : ℝ)) = 0 := by
    rw [hsplit_1N, Finset.sum_insert hnot_1, Nat.cast_one, div_one]
    have hc1 : poleClearedRieszMoebius N δ 1 =
        (1 / L_a) * ∑ n ∈ Finset.Icc 2 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ) := if_pos rfl
    have hc2 : ∀ d ∈ Finset.Icc 2 N,
        poleClearedRieszMoebius N δ d / (d : ℝ) =
          -(1 / L_a) * (_root_.RHTower.bdRieszCoeff N δ d / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd2, hdN⟩ := Finset.mem_Icc.mp hd
      unfold poleClearedRieszMoebius
      rw [if_neg (by omega), if_pos ⟨hd2, hdN⟩]; dsimp only [L_a]; ring
    rw [hc1, Finset.sum_congr rfl hc2, ← Finset.mul_sum]; ring
  have hslope_c :
      -(∑ d ∈ Finset.Icc 1 N,
          poleClearedRieszMoebius N δ d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
    have hLa_split : L_a =
        ∑ d ∈ Finset.Icc 2 N,
          _root_.RHTower.bdRieszCoeff N δ d * (Real.log (d : ℝ) / (d : ℝ)) := by
      dsimp only [L_a]; unfold rieszLogSlope
      rw [hsplit_1N, Finset.sum_insert hnot_1, Nat.cast_one, Real.log_one, zero_div,
        mul_zero, zero_add]
    rw [hsplit_1N, Finset.sum_insert hnot_1, Nat.cast_one, Real.log_one, mul_zero,
      zero_div, zero_add]
    have hc2 : ∀ d ∈ Finset.Icc 2 N,
        poleClearedRieszMoebius N δ d * Real.log (d : ℝ) / (d : ℝ) =
          -(1 / L_a) * (_root_.RHTower.bdRieszCoeff N δ d * (Real.log (d : ℝ) / (d : ℝ))) := by
      intro d hd
      obtain ⟨hd2, hdN⟩ := Finset.mem_Icc.mp hd
      unfold poleClearedRieszMoebius
      rw [if_neg (by omega), if_pos ⟨hd2, hdN⟩]; dsimp only [L_a]; ring
    rw [Finset.sum_congr rfl hc2, ← Finset.mul_sum, ← hLa_split]
    field_simp [hLa_pos.ne']
  -- 2. Coefficient bounds `|c(1) - 1| < ε` and `∀ d, |c(d)| ≤ 1 + ε`:
  have hc1_dist : |poleClearedRieszMoebius N δ 1 - 1| < ε := by
    have hsum_div_re :
        (∑ n ∈ Finset.Icc 1 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ)) =
          -(_root_.RHTower.moebiusRieszPoly N (1 + δ)).re := by
      have hc := congrArg Complex.re (_root_.RHTower.sum_bdRieszCoeff_div N δ)
      have hlhs_re :
          (∑ n ∈ Finset.Icc 1 N,
              (_root_.RHTower.bdRieszCoeff N δ n : ℂ) * (n : ℂ)⁻¹).re =
            ∑ n ∈ Finset.Icc 1 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ) := by
        rw [← Complex.ofReal_sum (Finset.Icc 1 N)
          (fun n => _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ)) |> fun h => by
            have hcongr : (∑ n ∈ Finset.Icc 1 N,
                (_root_.RHTower.bdRieszCoeff N δ n : ℂ) * (n : ℂ)⁻¹) =
              (((∑ n ∈ Finset.Icc 1 N,
                _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ)) : ℝ) : ℂ) := by
              push_cast
              exact Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]
            exact congrArg Complex.re hcongr]
        exact Complex.ofReal_re _
      rw [← hlhs_re, hc, Complex.neg_re]
    have hbd1 : _root_.RHTower.bdRieszCoeff N δ 1 / (1 : ℝ) =
        -(1 - 1 / _root_.RHTower.perronLength N) := by
      unfold _root_.RHTower.bdRieszCoeff
      rw [ArithmeticFunction.moebius_apply_one, Nat.cast_one, Real.one_rpow]
      push_cast; ring
    have hsum2_eq :
        (∑ n ∈ Finset.Icc 2 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ)) =
          (1 - 1 / _root_.RHTower.perronLength N) -
            (_root_.RHTower.moebiusRieszPoly N (1 + δ)).re := by
      rw [hsplit_1N, Finset.sum_insert hnot_1, hbd1] at hsum_div_re
      linarith
    have hc1_val : poleClearedRieszMoebius N δ 1 =
        (1 / L_a) * ((1 - 1 / _root_.RHTower.perronLength N) -
          (_root_.RHTower.moebiusRieszPoly N (1 + δ)).re) := by
      rw [show poleClearedRieszMoebius N δ 1 = _ from if_pos rfl, hsum2_eq]; rfl
    have hQ_re_abs : |(_root_.RHTower.moebiusRieszPoly N (1 + δ)).re| < η :=
      (Complex.abs_re_le_norm _).trans_lt hN_Q
    have hX_pos : 0 < 1 / _root_.RHTower.perronLength N :=
      one_div_pos.mpr (_root_.RHTower.perronLength_pos N)
    rw [hc1_val]
    have hdiff_eq :
        (1 / L_a) * ((1 - 1 / _root_.RHTower.perronLength N) -
            (_root_.RHTower.moebiusRieszPoly N (1 + δ)).re) - 1 =
          ((1 - L_a) - 1 / _root_.RHTower.perronLength N -
            (_root_.RHTower.moebiusRieszPoly N (1 + δ)).re) / L_a := by
      field_simp [hLa_pos.ne']; ring
    rw [hdiff_eq, abs_div, abs_of_pos hLa_pos, div_lt_iff₀ hLa_pos]
    have hLa_ge_half : (1 / 2 : ℝ) ≤ L_a := by linarith
    have hnum_lt :
        |(1 - L_a) - 1 / _root_.RHTower.perronLength N -
          (_root_.RHTower.moebiusRieszPoly N (1 + δ)).re| < 3 * η := by
      have h1 := abs_sub ((1 - L_a) - 1 / _root_.RHTower.perronLength N)
        ((_root_.RHTower.moebiusRieszPoly N (1 + δ)).re)
      have h2 := abs_sub (1 - L_a) (1 / _root_.RHTower.perronLength N)
      rw [abs_of_pos hX_pos] at h2
      have h3 : |1 - L_a| < η := hM1_dist.trans_lt hd_lt
      linarith
    linarith
  have hcoeff_all : ∀ d : ℕ, |poleClearedRieszMoebius N δ d| ≤ 1 + ε := by
    intro d
    by_cases hd1 : d = 1
    · subst hd1
      have := (abs_lt.mp hc1_dist).2
      have hneg := (abs_lt.mp hc1_dist).1
      rw [abs_le]; constructor <;> linarith
    · unfold poleClearedRieszMoebius
      rw [if_neg hd1]
      by_cases hdN : 2 ≤ d ∧ d ≤ N
      · rw [if_pos hdN, ← neg_div, abs_div, abs_of_pos hLa_pos]
        have hbd_le1 : |-_root_.RHTower.bdRieszCoeff N δ d| ≤ 1 :=
          _root_.RHTower.abs_neg_bdRieszCoeff_le_one hδ0.le
            (Finset.mem_Ioc.mpr ⟨by omega, hdN.2⟩)
        have hinv_La : 1 / L_a ≤ 1 + 2 * η := by
          rw [div_le_iff₀ hLa_pos]; nlinarith
        calc |-_root_.RHTower.bdRieszCoeff N δ d| / L_a
            ≤ 1 / L_a := div_le_div_of_nonneg_right hbd_le1 hLa_pos.le
          _ ≤ 1 + 2 * η := hinv_La
          _ ≤ 1 + ε := by linarith
      · rw [if_neg hdN, abs_zero]; linarith
  -- 3. Bound `poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 1 < ε`.
  have hpoly_eq : ∀ s : ℂ,
      _root_.RHTower.realDirichletPoly (Finset.Icc 1 N) (poleClearedRieszMoebius N δ) s =
        -((1 / L_a : ℝ) : ℂ) *
          _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s := by
    intro s
    unfold _root_.RHTower.realDirichletPoly _root_.RHTower.bdMollPoly
    rw [hsplit_1N, Finset.sum_insert hnot_1, Finset.sum_insert hnot_1,
      Nat.cast_one, Complex.one_cpow, inv_one, sub_self, mul_zero, zero_add, mul_one]
    have hc1 : (poleClearedRieszMoebius N δ 1 : ℂ) =
        ((1 / L_a : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 2 N,
            ((_root_.RHTower.bdRieszCoeff N δ n / (n : ℝ) : ℝ) : ℂ) := by
      have : poleClearedRieszMoebius N δ 1 =
          (1 / L_a) * ∑ n ∈ Finset.Icc 2 N, _root_.RHTower.bdRieszCoeff N δ n / (n : ℝ) :=
        if_pos rfl
      rw [this]; push_cast; rfl
    have hc2 : ∀ d ∈ Finset.Icc 2 N,
        (poleClearedRieszMoebius N δ d : ℂ) * (d : ℂ) ^ (-s) =
          -((1 / L_a : ℝ) : ℂ) * ((_root_.RHTower.bdRieszCoeff N δ d : ℂ) * (d : ℂ) ^ (-s)) := by
      intro d hd
      obtain ⟨hd2, hdN⟩ := Finset.mem_Icc.mp hd
      have : poleClearedRieszMoebius N δ d = -(_root_.RHTower.bdRieszCoeff N δ d / L_a) := by
        unfold poleClearedRieszMoebius
        rw [if_neg (by omega), if_pos ⟨hd2, hdN⟩]
      rw [this]; push_cast; ring
    rw [hc1, Finset.mul_sum, Finset.sum_congr rfl hc2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; rw [div_eq_mul_inv]; ring
  obtain ⟨hint_res, heq_res⟩ :=
    _root_.RHTower.integrable_and_norm_sq_bdTarget_sub_sum_bdGen hS_N
      (_root_.RHTower.bdRieszCoeff N δ)
  have hfloor_lt :
      poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 1 < ε := by
    rw [← (poleCleared_mollifierDefect_and_crossCorrelation_eq (D := N) (by omega) hpole_c).2.1,
      hslope_c, show poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 2 * 1 + 1 =
        poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 1 by ring]
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS_N]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS_N
        (poleClearedRieszMoebius N δ)
    obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
    have hpt : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 N) (poleClearedRieszMoebius N δ)
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          (2 / L_a ^ 2) *
            (‖1 + riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ)
                  (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
          (2 * (1 - 1 / L_a) ^ 2) * (1 / (1 / 4 + t ^ 2)) := by
      intro t
      set s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      rw [hpoly_eq s]
      have hsplit_c :
          1 - riemannZeta s * (-((1 / L_a : ℝ) : ℂ) *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s) =
            ((1 / L_a : ℝ) : ℂ) *
                (1 + riemannZeta s *
                  _root_.RHTower.bdMollPoly (Finset.Icc 1 N)
                    (_root_.RHTower.bdRieszCoeff N δ) s) +
              (((1 - 1 / L_a : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hsplit_c]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le
          (((1 / L_a : ℝ) : ℂ) * (1 + riemannZeta s *
            _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s))
          (((1 - 1 / L_a : ℝ)) : ℂ)) 2
      have hsq :
          ‖((1 / L_a : ℝ) : ℂ) * (1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s) +
            (((1 - 1 / L_a : ℝ)) : ℂ)‖ ^ 2 ≤
          2 * ((1 / L_a ^ 2) * ‖1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖ ^ 2) +
            2 * (1 - 1 / L_a) ^ 2 := by
        have h2 : ‖((1 / L_a : ℝ) : ℂ) * (1 + riemannZeta s *
            _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s)‖ =
            (1 / L_a) * ‖1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h3 : ‖(((1 - 1 / L_a : ℝ)) : ℂ)‖ = |1 - 1 / L_a| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h2, h3] at h1
        have h4 : ((1 / L_a) * ‖1 + riemannZeta s *
            _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖) ^ 2 =
            (1 / L_a ^ 2) * ‖1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖ ^ 2 := by
          ring
        have h5 : |1 - 1 / L_a| ^ 2 = (1 - 1 / L_a) ^ 2 := sq_abs _
        nlinarith [sq_nonneg ((1 / L_a) * ‖1 + riemannZeta s *
          _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖ -
          |1 - 1 / L_a|)]
      calc ‖((1 / L_a : ℝ) : ℂ) * (1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s) +
            (((1 - 1 / L_a : ℝ)) : ℂ)‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 * ((1 / L_a ^ 2) * ‖1 + riemannZeta s *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ) s‖ ^ 2) +
            2 * (1 - 1 / L_a) ^ 2) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    have hm := MeasureTheory.integral_mono hlhs_int
      ((hint_res.const_mul (2 / L_a ^ 2)).add (hw_int.const_mul (2 * (1 - 1 / L_a) ^ 2))) hpt
    rw [MeasureTheory.integral_add (hint_res.const_mul _) (hw_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hm
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hm_pi := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have hres_eq :
        (2 * Real.pi)⁻¹ *
          (∫ t : ℝ, ‖1 + riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.bdMollPoly (Finset.Icc 1 N) (_root_.RHTower.bdRieszCoeff N δ)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) = d_norm ^ 2 :=
      heq_res.symm
    have hLa_sq_ge : (1 / 2 : ℝ) ≤ L_a ^ 2 := by nlinarith
    have h1m_inv_sq : (1 - 1 / L_a) ^ 2 ≤ 4 * η ^ 2 := by
      have h1 : 1 - 1 / L_a = (L_a - 1) / L_a := by field_simp [hLa_pos.ne']
      rw [h1, div_pow, div_le_iff₀ (sq_pos_of_ne_zero hLa_pos.ne')]
      have h2 : (L_a - 1) ^ 2 ≤ η ^ 2 := by
        have : |L_a - 1| ≤ η := by rw [abs_sub_comm]; exact hM1_dist.trans hd_lt.le
        have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs] at hsq
      nlinarith
    have hd_sq_le : d_norm ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hd_nn hd_lt.le 2
    have h2_div : 2 / L_a ^ 2 ≤ 4 := by rw [div_le_iff₀ (sq_pos_of_ne_zero hLa_pos.ne')]; nlinarith
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 N) (poleClearedRieszMoebius N δ)
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ (2 / L_a ^ 2) * d_norm ^ 2 + 2 * (1 - 1 / L_a) ^ 2 * 1 := by
          have h1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_pos.ne'
          calc (2 * Real.pi)⁻¹ *
                ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                    _root_.RHTower.realDirichletPoly (Finset.Icc 1 N)
                      (poleClearedRieszMoebius N δ) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 /
                  (1 / 4 + t ^ 2)
              ≤ (2 / L_a ^ 2) * ((2 * Real.pi)⁻¹ *
                  ∫ t : ℝ, ‖1 + riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
                      _root_.RHTower.bdMollPoly (Finset.Icc 1 N)
                        (_root_.RHTower.bdRieszCoeff N δ)
                        (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) +
                2 * (1 - 1 / L_a) ^ 2 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) := by linarith
            _ = _ := by rw [hres_eq, h1]
      _ ≤ 4 * η ^ 2 + 8 * η ^ 2 := by nlinarith
      _ < ε := by nlinarith
  exact ⟨hpole_c, hslope_c, hc1_dist, hcoeff_all, hfloor_lt⟩

/-- **Sharp universal no-escape floor-quotient gap dichotomy:**
either `RiemannHypothesis` holds and unit-envelope explicit Riesz–Möbius weights
(`|c(d)| ≤ 1 + ε`, `|c(1) - 1| < ε`) drive `poleClearedFloorSeries N c - 1 < ε` for every `ε > 0`;
or `¬ RiemannHypothesis` holds and `Δ_* = exp(2 · innerField 1) - 1 > 0` is a universal lower floor
on `poleClearedFloorSeries D c - 1` across **every** finite horizon `D ≥ 1` and **every** real
weight `c : ℕ → ℝ` of arbitrary, unrestricted coefficient magnitude satisfying
`∑_{1 ≤ d ≤ D} c(d) / d = 0` and `-∑_{1 ≤ d ≤ D} c(d) (log d) / d = 1`. -/
theorem poleClearedFloorSeries_universal_gap_dichotomy :
    (RiemannHypothesis ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ (N : ℕ) (δ : ℝ),
          2 ≤ N ∧ 0 < δ ∧ δ < 1 / 4 ∧
          (∑ d ∈ Finset.Icc 1 N, poleClearedRieszMoebius N δ d / (d : ℝ)) = 0 ∧
          -(∑ d ∈ Finset.Icc 1 N,
              poleClearedRieszMoebius N δ d * Real.log (d : ℝ) / (d : ℝ)) = 1 ∧
          |poleClearedRieszMoebius N δ 1 - 1| < ε ∧
          (∀ d : ℕ, |poleClearedRieszMoebius N δ d| ≤ 1 + ε) ∧
          poleClearedFloorSeries N (poleClearedRieszMoebius N δ) - 1 < ε) ∨
    (¬ RiemannHypothesis ∧
      0 < Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) - 1 ∧
      ∀ (D : ℕ) (c : ℕ → ℝ),
        1 ≤ D →
        (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 →
        -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1 →
        Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) - 1 ≤
          poleClearedFloorSeries D c - 1) := by
  by_cases hRH : RiemannHypothesis
  · exact Or.inl ⟨hRH, fun _ hε => exists_poleClearedRieszMoebius_floorSeries_lt_of_rh hRH hε⟩
  · refine Or.inr ⟨hRH, ?_, fun D c hD hpole hslope => ?_⟩
    · have hI_nn := GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField_nonneg
        (w := 1) (by norm_num)
        GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero
      have hI_ne : GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1 ≠ 0 := by
        intro h0
        exact hRH ((GaloisForLFunctions.ArithmeticInnerFunctionTheory.riemannHypothesis_iff_innerField_eq_zero
          (w := 1) (by norm_num)
          GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero).mpr h0)
      have hI_pos : 0 < GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1 :=
        lt_of_le_of_ne hI_nn (Ne.symm hI_ne)
      have h1_lt : 1 < Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) :=
        Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    · have hfloor := exp_two_innerField_mul_sq_le_poleClearedFloorSeries hD hpole
      have hL_sq : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) ^ 2 = 1 := by
        have : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = -1 := by
          linarith [hslope]
        rw [this]; norm_num
      rw [hL_sq, one_mul] at hfloor
      linarith

#print axioms eventually_normalizedPoleClearedLinearMoebius_mem_and_bounded
#print axioms normalizedLinear_floorSeries_and_linearDefect_comparison
#print axioms riemannHypothesis_of_dyadic_normalizedLinear_floorSeries_bounded
#print axioms linearDefect_and_normalizedFloorSeries_exponent_equivalences
#print axioms unconditional_linearDefect_and_normalizedFloorSeries_sub_three_quarters
#print axioms exists_poleClearedRieszMoebius_floorSeries_lt_of_rh
#print axioms poleClearedFloorSeries_universal_gap_dichotomy

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
