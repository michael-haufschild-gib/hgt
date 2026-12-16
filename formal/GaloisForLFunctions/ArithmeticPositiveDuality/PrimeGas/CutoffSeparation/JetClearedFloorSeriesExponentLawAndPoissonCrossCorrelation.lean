import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.PoleClearedExcessAndConstantOctaveFloorObstruction
import GaloisForLFunctions.ArithmeticProduction.PrefixCancellationAmplifiesTheZeroFloor
import GaloisForLFunctions.RHTower.MobiusMertensAbscissaLittlewood
import GaloisForLFunctions.RHTower.ZetaVerticalMeanSquare
import GaloisForLFunctions.RHTower.Sieve.MoebiusHarmonicTailIdentity
import GaloisForLFunctions.SquareRootThreshold.TheWallsMeasureOneZeroWidth
import GaloisForLFunctions.HTGeometry.SmoothWeightWindow
import GaloisForLFunctions.HTGeometry.SmoothWeightPerron
import GaloisForLFunctions.HTGeometry.SmoothWeightShift

/-!
# Pole-Cleared Poisson Cross-Correlation, Undiluted Off-Line Zero Floor, and the Two-Way Exponent Law for the Jet-Cleared Integer Floor-Quotient Excess

This module determines the exact critical-line Poisson cross-correlation law on the pole-cleared
hyperplane and establishes the two-way zero-width exponent law for the explicit `ζ`-free integer
floor-quotient excess `poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1`:

1. **Exact pole-cleared sawtooth-defect collapse, critical-line Poisson cross-correlation law, and
   undiluted off-line zero floor
   (`poleCleared_mollifierDefect_and_crossCorrelation_eq`,
   `poleCleared_moebiusPrefix_offLine_zero_floor`)**:
   - Whenever `D ≥ 1` and `∑_{1 ≤ d ≤ D} c(d) / d = 0`, with logarithmic slope
     `L(c) := -∑_{1 ≤ d ≤ D} c(d) (log d) / d`, the sawtooth defect vanishes on `(0, 1)` and takes
     constant value `1 - S_{k + 1}(c)` on `[k + 1, k + 2)`, collapsing `mollifierDefect (Icc 1 D) c`
     identically to `∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) (S_{k + 1}(c) - 1)² = poleClearedFloorSeries D c - 2 L(c) + 1`,
     and evaluating the critical-line Poisson cross-correlation
     `∫_ℝ Re(ζ(1 / 2 + i τ) D_c(1 / 2 + i τ)) P₁(τ) dτ = L(c)` unconditionally.
   - Whenever additionally `c(d) = μ(d)` on `1 ≤ d ≤ V` (`1 ≤ V ≤ D`), `valueAtOne = 0` eliminates
     the `‖1 - ρ‖² / ‖ρ‖⁴` minimization dilution in `mollifierDefect_ge_laplace_of_prefix_cancel`,
     yielding `((2 Re ρ - 1) / ‖ρ‖²) V^{2 Re ρ - 1} ≤ poleClearedFloorSeries D c - 2 L(c) + 1` for
     every zero `ρ` of `riemannZeta` in `1 / 2 < Re ρ < 1`.

2. **Unconditional sub-half height-weighted critical-line zeta second moment and shifted
   smooth-Perron critical-line bounds under `XiZeroHalfPlaneBound β`
   (`integrable_criticalLine_zeta_normSq_mul_rpow`,
   `exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound`)**:
   - Dyadic summation of the symmetric critical-line second moment proves global integrability of
     `t ↦ ‖ζ(1 / 2 + i t)‖² (2 + |t|)^{2 κ} / (1 / 4 + t²)` for every `0 ≤ κ < 1 / 2`.
   - Under `XiZeroHalfPlaneBound β` (`0 ≤ β < 1 / 2`), smooth-Perron contour shifting at transition
     width `H = V^{1 / 2 + β}` together with Mertens Abel-tail bounds on the two jet-clearing
     octaves bounds both `∑_{1 ≤ d ≤ V} μ(d) d^{-(1 / 2 + i t)}` and
     `∑_{1 ≤ d ≤ 32 V} μ̂_V(d) d^{-(1 / 2 + i t)}` uniformly by `C V^{β + η} (2 + |t|)^a` for every
     `η > 0` and `0 < a < 1 / 2`.

3. **Exact two-way zero-width exponent law, unconditional `O(V^{3 / 4})` excess bound, and pure
   integer floor-quotient `RiemannHypothesis` equivalence
   (`jetClearedMoebius_floorSeries_exponent_equivalences`,
   `unconditional_jetClearedMoebius_floorSeries_sub_three_quarters`,
   `riemannHypothesis_iff_jetClearedMoebius_floorSeries_subpolynomial`)**:
   - Across all `0 ≤ β < 1 / 2`, `zetaZeroWidth ≤ β` is unconditionally equivalent to
     `poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1 = O_η(V^{2 β + η})` (both for all
     `V ≥ 1` and cofinally along `∃ᶠ V in atTop`), as well as to
     `mollifierDefect (Icc 1 V) sharpCoeff = O_η(V^{2 β + η})`.
   - Unconditionally (`β = 29993 / 80000`), `poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1 ≤ C V^{3 / 4}`,
     and `RiemannHypothesis` holds if and only if this explicit integer floor-quotient excess is
     subpolynomial `O_η(V^η)`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Pole-Cleared Sawtooth-Defect Collapse, Critical-Line Poisson Cross-Correlation Law, and Undiluted Off-Line Zero Floor -/

private lemma summable_and_tsum_inv_diff :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) ∧
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) = 1 := by
  let w : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k =>
    sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos k))
      (by exact_mod_cast (Nat.le_succ _)))
  have htel : ∀ N : ℕ, (∑ k ∈ Finset.range N, w k) = 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
    intro N
    induction N with
    | zero => simp [w]
    | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp only [w]; ring
  have hsum : Summable w :=
    summable_of_sum_range_le hw_nn (c := 1) fun N => by
      rw [htel N]
      have : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, w k) atTop (𝓝 1) := by
    have hinv0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv0
    rw [sub_zero] at h1
    exact h1.congr fun N => (htel N).symm
  exact ⟨hsum, tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend⟩

/-- **Exact pole-cleared sawtooth-defect collapse and critical-line Poisson cross-correlation law
(`D ≥ 1`, `∑_{1 ≤ d ≤ D} c(d) / d = 0`):**
on the pole-cleared hyperplane, `mollifierDefect (Finset.Icc 1 D) c` collapses to the integer
floor-quotient square series `∑'_{k : ℕ} ((k + 1)⁻¹ - (k + 2)⁻¹) (S_{k + 1}(c) - 1)² = poleClearedFloorSeries D c - 2 L(c) + 1`,
and the critical-line Poisson cross-correlation of `riemannZeta` against `realDirichletPoly (Icc 1 D) c`
evaluates unconditionally to the logarithmic slope `L(c) = -∑_{1 ≤ d ≤ D} c(d) (log d) / d`. -/
theorem poleCleared_mollifierDefect_and_crossCorrelation_eq
    {D : ℕ} (hD : 1 ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    GaloisForLFunctions.ArithmeticProduction.mollifierDefect (Finset.Icc 1 D) c =
      (∑' k : ℕ,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2) ∧
    GaloisForLFunctions.ArithmeticProduction.mollifierDefect (Finset.Icc 1 D) c =
      poleClearedFloorSeries D c -
        2 * (-(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ))) + 1 ∧
    Integrable (fun τ : ℝ =>
      (riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
          _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)).re *
        _root_.RHTower.halfPlanePoissonKernel 1 τ) ∧
    (∫ τ : ℝ,
      (riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
          _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)).re *
        _root_.RHTower.halfPlanePoissonKernel 1 τ) =
      -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) := by
  set S : Finset ℕ := Finset.Icc 1 D
  have hS : ∀ d ∈ S, 1 ≤ d := fun _ hd => (Finset.mem_Icc.mp hd).1
  have hval0 : GaloisForLFunctions.ArithmeticProduction.valueAtOne S c = 0 := hpole
  -- 1. Evaluate `mollifierDefect S c = ∫ u : ℝ, ‖defectPull S c u‖ ^ 2` by partitioning `ℝ = Iio 0 ∪ Ici 0`.
  let g : ℝ → ℝ := fun u => ‖GaloisForLFunctions.ArithmeticProduction.defectPull S c u‖ ^ 2
  have hg_int : Integrable g :=
    GaloisForLFunctions.ArithmeticProduction.integrable_norm_sq_defectPull hS c
  have hsplit_univ : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ici 0 := by
    ext u; simp [lt_or_ge]
  have hdisj_0 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := by
    rw [Set.disjoint_left]; intro u h1 h2
    exact absurd (show (0 : ℝ) ≤ u from h2) (not_le.mpr h1)
  have hneg_zero : (∫ u in Set.Iio (0 : ℝ), g u) = 0 := by
    have hpt0 : ∀ u ∈ Set.Iio (0 : ℝ), g u = 0 := by
      intro u hu
      have hu_lt : u < 0 := hu
      have hexp_lt1 : Real.exp u < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hu_lt
      dsimp only [g]
      rw [GaloisForLFunctions.ArithmeticProduction.norm_sq_defectPull,
        GaloisForLFunctions.ArithmeticProduction.sawtoothDefect_of_lt_one hS c
          (Real.exp_pos u).le hexp_lt1,
        hval0, mul_zero, zero_pow two_ne_zero, mul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio hpt0, MeasureTheory.integral_zero]
  -- Partition `Ici 0 = ⋃ k : ℕ, Ico (log (k + 1)) (log (k + 2))`.
  let u_k : ℕ → Set ℝ := fun k =>
    Set.Ico (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ))
  have hUnion_eq : (⋃ k : ℕ, u_k k) = Set.Ici (0 : ℝ) := by
    ext u
    simp only [Set.mem_iUnion, u_k, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨k, hlo, _⟩
      have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos k))
      linarith
    · intro hu0
      have hexp1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu0
      have hfl1 : 1 ≤ ⌊Real.exp u⌋₊ := (Nat.one_le_floor_iff (Real.exp u)).mpr hexp1
      refine ⟨⌊Real.exp u⌋₊ - 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hfl1]
        have h1 : ((⌊Real.exp u⌋₊ : ℕ) : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
        have hpos : (0 : ℝ) < ((⌊Real.exp u⌋₊ : ℕ) : ℝ) := Nat.cast_pos.mpr hfl1
        have hlog := Real.log_le_log hpos h1
        rwa [Real.log_exp] at hlog
      · rw [show ⌊Real.exp u⌋₊ - 1 + 2 = ⌊Real.exp u⌋₊ + 1 by omega]
        have h2 : Real.exp u < ((⌊Real.exp u⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (Real.exp u)
        have hlog := Real.log_lt_log (Real.exp_pos u) h2
        rwa [Real.log_exp] at hlog
  have hdisj_k : Pairwise (Function.onFun Disjoint u_k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    dsimp only [u_k] at hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : Real.log ((i + 2 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (show i + 2 ≤ j + 1 by omega))
      linarith [hui.2, huj.1]
    · have hle : Real.log ((j + 2 : ℕ) : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast (show j + 2 ≤ i + 1 by omega))
      linarith [huj.2, hui.1]
  have hblock_eval : ∀ k : ℕ,
      (∫ u in u_k k, g u) =
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix D c (k + 1) - 1) ^ 2 := by
    intro k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconst_on : ∀ u ∈ u_k k,
        g u = (floorQuotientPrefix D c (k + 1) - 1) ^ 2 * Real.exp (-u) := by
      intro u hu
      dsimp only [u_k] at hu
      have hexp_lo : ((k + 1 : ℕ) : ℝ) ≤ Real.exp u := by
        rw [← Real.exp_log hk1_pos]; exact Real.exp_le_exp.mpr hu.1
      have hexp_hi : Real.exp u < ((k + 2 : ℕ) : ℝ) := by
        rw [← Real.exp_log hk2_pos]; exact Real.exp_lt_exp.mpr hu.2
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp u :=
        le_trans (Nat.one_le_cast.mpr (Nat.succ_pos k)) hexp_lo
      have hfl_eq : ⌊Real.exp u⌋₊ = k + 1 := by
        rw [Nat.floor_eq_iff (Real.exp_pos u).le]
        exact ⟨hexp_lo, by simpa only [Nat.cast_add, Nat.cast_one] using hexp_hi⟩
      dsimp only [g]
      rw [GaloisForLFunctions.ArithmeticProduction.norm_sq_defectPull]
      unfold GaloisForLFunctions.ArithmeticProduction.sawtoothDefect
      rw [if_pos hexp_ge1,
        GaloisForLFunctions.ArithmeticProduction.sum_mul_fract_eq_of_support S c
          (Real.exp_pos u).le,
        hval0, mul_zero, zero_sub, hfl_eq]
      unfold floorQuotientPrefix
      dsimp only [S]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hconst_on]
    set a_lo : ℝ := Real.log ((k + 1 : ℕ) : ℝ)
    set b_hi : ℝ := Real.log ((k + 2 : ℕ) : ℝ)
    have hab : a_lo ≤ b_hi :=
      Real.log_le_log hk1_pos (by exact_mod_cast (Nat.le_succ (k + 1)))
    change (∫ u in Set.Ico a_lo b_hi,
        (floorQuotientPrefix D c (k + 1) - 1) ^ 2 * Real.exp (-u)) = _
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun u : ℝ => Real.exp (-u)) volume a_lo b_hi :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable a_lo b_hi
    have hd_u : ∀ u ∈ Set.uIcc a_lo b_hi,
        HasDerivAt (fun v : ℝ => -Real.exp (-v)) (Real.exp (-u)) u := fun u _ => by
      have h1 := ((hasDerivAt_id u).neg.exp).neg
      simpa using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u hci]
    have hexp_a : Real.exp (-a_lo) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [a_lo]; rw [Real.exp_neg, Real.exp_log hk1_pos]
    have hexp_b : Real.exp (-b_hi) = ((k + 2 : ℕ) : ℝ)⁻¹ := by
      dsimp only [b_hi]; rw [Real.exp_neg, Real.exp_log hk2_pos]
    rw [hexp_a, hexp_b]
    ring
  have hdef_tsum :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S c =
        ∑' k : ℕ,
          (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
            (floorQuotientPrefix D c (k + 1) - 1) ^ 2 := by
    unfold GaloisForLFunctions.ArithmeticProduction.mollifierDefect
    change (∫ u : ℝ, g u) = _
    rw [← MeasureTheory.setIntegral_univ, hsplit_univ,
      MeasureTheory.setIntegral_union hdisj_0 measurableSet_Ici hg_int.integrableOn
        hg_int.integrableOn,
      hneg_zero, zero_add, ← hUnion_eq]
    have hhas : HasSum (fun k => ∫ u in u_k k, g u) (∫ u in ⋃ k, u_k k, g u) :=
      MeasureTheory.hasSum_integral_iUnion (fun _ => measurableSet_Ico) hdisj_k
        (by rw [hUnion_eq]; exact hg_int.integrableOn)
    rw [← hhas.tsum_eq]
    exact tsum_congr hblock_eval
  -- 2. Expand `(floorQuotientPrefix D c (k + 1) - 1) ^ 2` into `poleClearedFloorSeries D c - 2 L(c) + 1`.
  obtain ⟨hsum_sq_abel, _, _⟩ := tendsto_poissonAbelEnergy_of_poleSum_eq_zero D hpole le_rfl
  have hf2 : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2) :=
    hsum_sq_abel.congr fun k => by rw [abelPrefixSum_zero_eq_floorQuotientPrefix]
  obtain ⟨hw, hw_eq⟩ := summable_and_tsum_inv_diff
  have hf1 : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1)) := by
    set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
    refine Summable.of_norm_bounded (hw.mul_right B_c) fun k => ?_
    have hw_nn : 0 ≤ (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) :=
      sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos k))
        (by exact_mod_cast (Nat.le_succ _)))
    have hS_le : |floorQuotientPrefix D c (k + 1)| ≤ B_c := by
      rw [← abelPrefixSum_zero_eq_floorQuotientPrefix]
      exact (abs_abelPrefixSum_le_of_poleSum_eq_zero D hpole).2 0 le_rfl (k + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_left hS_le hw_nn
  have hdef_alg :
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S c =
        poleClearedFloorSeries D c -
          2 * (-(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ))) + 1 := by
    rw [hdef_tsum]
    have hpt : ∀ k : ℕ,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
            (floorQuotientPrefix D c (k + 1) - 1) ^ 2 =
          ((((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2 -
            2 * ((((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * floorQuotientPrefix D c (k + 1))) +
          (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) := fun _ => by ring
    simp_rw [hpt]
    rw [(hf2.sub (hf1.mul_left 2)).tsum_add hw, hf2.tsum_sub (hf1.mul_left 2),
      tsum_mul_left, tsum_floorQuotientPrefix_eq_neg_logSum D hpole, hw_eq]
    unfold poleClearedFloorSeries
    ring
  -- 3. Deduce integrability and evaluation of the critical-line Poisson cross-correlation by polarization.
  obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
  obtain ⟨hfg_int, _⟩ := _root_.RHTower.integrable_and_meanSquare_eq_fractGram hS c
  have hdef_line_int := GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS c
  let P1 : ℝ → ℝ := _root_.RHTower.halfPlanePoissonKernel 1
  let Z : ℝ → ℂ := fun τ =>
    riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
      _root_.RHTower.realDirichletPoly S c (1 / 2 + (τ : ℂ) * Complex.I)
  have hP1_int : Integrable P1 := by
    refine (hw_int.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun τ => ?_)
    dsimp only [P1]
    rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]
  have hP1_val : (∫ τ : ℝ, P1 τ) = 1 := by
    have hpt : ∀ τ : ℝ, P1 τ = (2 * Real.pi)⁻¹ * (1 / (1 / 4 + τ ^ 2)) := fun τ =>
      GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one τ
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, hw_val, inv_mul_cancel₀ (by positivity)]
  have hZ2_int : Integrable (fun τ : ℝ => ‖Z τ‖ ^ 2 * P1 τ) := by
    refine (hfg_int.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun τ => ?_)
    dsimp only [Z, P1]
    rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
  have hZ2_val : (∫ τ : ℝ, ‖Z τ‖ ^ 2 * P1 τ) = poleClearedFloorSeries D c :=
    (poleCleared_criticalLine_meanSquare_eq_floorSeries hD hpole).1
  have h1mZ_int : Integrable (fun τ : ℝ => ‖1 - Z τ‖ ^ 2 * P1 τ) := by
    refine (hdef_line_int.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun τ => ?_)
    dsimp only [Z, P1]
    rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
  have h1mZ_val : (∫ τ : ℝ, ‖1 - Z τ‖ ^ 2 * P1 τ) =
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect S c := by
    have hpt : ∀ τ : ℝ, ‖1 - Z τ‖ ^ 2 * P1 τ =
        (2 * Real.pi)⁻¹ * (‖1 - Z τ‖ ^ 2 / (1 / 4 + τ ^ 2)) := fun τ => by
      dsimp only [P1]
      rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
    exact GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS c
  have hpolar : ∀ τ : ℝ,
      (Z τ).re * P1 τ =
        (1 / 2 : ℝ) * ((P1 τ + ‖Z τ‖ ^ 2 * P1 τ) - ‖1 - Z τ‖ ^ 2 * P1 τ) := by
    intro τ
    have hnorm : ‖(1 : ℂ) - Z τ‖ ^ 2 = 1 - 2 * (Z τ).re + ‖Z τ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    rw [hnorm]; ring
  have hre_int : Integrable (fun τ : ℝ => (Z τ).re * P1 τ) :=
    (((hP1_int.add hZ2_int).sub h1mZ_int).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun τ => (hpolar τ).symm)
  have hre_val :
      (∫ τ : ℝ, (Z τ).re * P1 τ) =
        -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) := by
    simp_rw [hpolar]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hP1_int.add hZ2_int) h1mZ_int,
      MeasureTheory.integral_add hP1_int hZ2_int,
      hP1_val, hZ2_val, h1mZ_val, hdef_alg]
    ring
  exact ⟨hdef_tsum, hdef_alg, hre_int, hre_val⟩

/-- **Undiluted off-line zero floor for pole-cleared `[1, V]` Möbius completions (`1 ≤ V ≤ D`):**
whenever `∑_{1 ≤ d ≤ D} c(d) / d = 0` and `c(d) = μ(d)` for all `1 ≤ d ≤ V`, every zero `ρ` of
`riemannZeta` in `1 / 2 < Re ρ < 1` forces
`((2 Re ρ - 1) / ‖ρ‖²) V^{2 Re ρ - 1} ≤ mollifierDefect (Icc 1 D) c = poleClearedFloorSeries D c - 2 L(c) + 1`,
and in particular `((2 Re ρ - 1) / ‖ρ‖²) V^{2 Re ρ - 1} ≤ poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1`. -/
theorem poleCleared_moebiusPrefix_offLine_zero_floor
    {V D : ℕ} (hV : 1 ≤ V) (hVD : V ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    (hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ))
    {ρ : ℂ} (hρ0 : 1 / 2 < ρ.re) (hρ1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) * (V : ℝ) ^ (2 * ρ.re - 1) ≤
      poleClearedFloorSeries D c -
        2 * (-(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ))) + 1 ∧
    ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) * (V : ℝ) ^ (2 * ρ.re - 1) ≤
      poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 := by
  have hgeneral :
      ∀ {D' : ℕ} (_hVD' : V ≤ D') {c' : ℕ → ℝ}
        (_hpole' : (∑ d ∈ Finset.Icc 1 D', c' d / (d : ℝ)) = 0)
        (_hmoeb' : ∀ d : ℕ, 1 ≤ d → d ≤ V → c' d = (ArithmeticFunction.moebius d : ℝ)),
        ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) * (V : ℝ) ^ (2 * ρ.re - 1) ≤
          poleClearedFloorSeries D' c' -
            2 * (-(∑ d ∈ Finset.Icc 1 D', c' d * Real.log (d : ℝ) / (d : ℝ))) + 1 := by
    intro D' hVD' c' hpole' hmoeb'
    have hD'1 : 1 ≤ D' := le_trans hV hVD'
    have hS : ∀ d ∈ Finset.Icc 1 D', 1 ≤ d := fun _ hd => (Finset.mem_Icc.mp hd).1
    have hcancel : ∀ n ∈ Finset.Icc 1 V,
        GaloisForLFunctions.BiScaleUncertainty.ChebyshevGauge.divisorSum
          (Finset.Icc 1 D') c' n = if n = 1 then 1 else 0 := by
      intro n hn
      obtain ⟨hn1, hnV⟩ := Finset.mem_Icc.mp hn
      have hfil : (Finset.Icc 1 D').filter (· ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ => ⟨hd, by omega⟩,
          fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn1,
            (Nat.le_of_dvd hn1 hd).trans (le_trans hnV hVD')⟩, hd⟩⟩
      unfold GaloisForLFunctions.BiScaleUncertainty.ChebyshevGauge.divisorSum
      rw [hfil]
      have hcongr : ∀ d ∈ n.divisors,
          c' d = GaloisForLFunctions.ArithmeticProduction.sharpCoeff d := by
        intro d hd
        obtain ⟨hd_n, _⟩ := Nat.mem_divisors.mp hd
        rw [hmoeb' d (Nat.pos_of_dvd_of_pos hd_n hn1) ((Nat.le_of_dvd hn1 hd_n).trans hnV)]
        rfl
      rw [Finset.sum_congr rfl hcongr,
        GaloisForLFunctions.ArithmeticProduction.sum_divisors_sharpCoeff]
    have hlap :=
      GaloisForLFunctions.ArithmeticProduction.mollifierDefect_ge_laplace_of_prefix_cancel
        hS hV hcancel hρ0 hρ1 hz
    have hval0 : GaloisForLFunctions.ArithmeticProduction.valueAtOne (Finset.Icc 1 D') c' = 0 :=
      hpole'
    rw [hval0, zero_pow two_ne_zero, mul_zero, zero_add, Complex.ofReal_zero, zero_mul, zero_div,
      sub_zero, norm_div, norm_one, div_pow, one_pow,
      (poleCleared_mollifierDefect_and_crossCorrelation_eq hD'1 hpole').2.1] at hlap
    exact (le_of_eq (by ring)).trans hlap
  refine ⟨hgeneral hVD hpole hmoeb, ?_⟩
  obtain ⟨hpole_jet, hslope_jet⟩ := ReflectedVaughan.jetClearedMoebius_doubleJet_annihilation hV
  have hmoeb_jet : ∀ d : ℕ, 1 ≤ d → d ≤ V →
      ReflectedVaughan.jetClearedMoebius V d = (ArithmeticFunction.moebius d : ℝ) := by
    intro d hd1 hdV
    change (if d = 0 then 0 else if d ≤ V then (ArithmeticFunction.moebius d : ℝ) else _) = _
    rw [if_neg (by omega), if_pos hdV]
  have hjet := hgeneral (show V ≤ 32 * V by omega) hpole_jet hmoeb_jet
  rw [hslope_jet] at hjet
  linarith

/-! ### Part 2: Sub-Half Weighted Critical-Line Zeta Second Moment and Shifted Smooth-Perron Bounds Under `XiZeroHalfPlaneBound β` -/

private lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hxε : 0 < x ^ ε := Real.rpow_pos_of_pos hx ε
  have h1 : ε * Real.log x = Real.log (x ^ ε) := by
    rw [Real.log_rpow hx]
  have h2 : Real.log (x ^ ε) ≤ x ^ ε := by
    linarith [Real.log_le_sub_one_of_pos hxε]
  rw [le_div_iff₀ hε]
  linarith

/-- **Unconditional sub-half height-weighted critical-line zeta second moment (`0 ≤ κ < 1 / 2`):**
`t ↦ ‖riemannZeta (1 / 2 + t * I)‖² * (2 + |t|)^{2 κ} / (1 / 4 + t²)` is globally integrable on `ℝ`. -/
theorem integrable_criticalLine_zeta_normSq_mul_rpow
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ_half : κ < 1 / 2) :
    Integrable (fun t : ℝ =>
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * (2 + |t|) ^ (2 * κ) /
        (1 / 4 + t ^ 2)) := by
  let f : ℝ → ℝ := fun t =>
    ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * (2 + |t|) ^ (2 * κ) / (1 / 4 + t ^ 2)
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun t => by
    dsimp only [f]; positivity
  have hf_cont : Continuous f := by
    have hcζ : Continuous (fun t : ℝ => riemannZeta (1 / 2 + (t : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hne : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; norm_num at this
      exact ContinuousAt.comp (g := riemannZeta)
        (f := fun t : ℝ => 1 / 2 + (t : ℂ) * Complex.I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    have hcr : Continuous (fun t : ℝ => (2 + |t|) ^ (2 * κ)) :=
      (continuous_const.add continuous_abs).rpow_const fun t =>
        Or.inl (by linarith [abs_nonneg t])
    exact ((hcζ.norm.pow 2).mul hcr).div (by fun_prop) fun t => by positivity
  -- Cover `ℝ` by compact dyadic shells `s 0 = [-4, 4]` and `s (k + 1) = {t | 2^(k+2) ≤ |t| ≤ 2^(k+3)}`.
  let s : ℕ → Set ℝ := fun m =>
    match m with
    | 0 => Set.Icc (-4 : ℝ) 4
    | k + 1 => {t : ℝ | ((2 ^ (k + 2) : ℕ) : ℝ) ≤ |t| ∧ |t| ≤ ((2 ^ (k + 3) : ℕ) : ℝ)}
  have hs_sub : ∀ m : ℕ,
      s m ⊆ Set.Icc (-((2 ^ (m + 2) : ℕ) : ℝ)) ((2 ^ (m + 2) : ℕ) : ℝ) := by
    intro m
    cases m with
    | zero =>
      intro t ht; simpa [s] using ht
    | succ k =>
      intro t ht
      exact abs_le.mp ht.2
  have hs_closed : ∀ m : ℕ, IsClosed (s m) := by
    intro m
    cases m with
    | zero => exact isClosed_Icc
    | succ k =>
      exact (isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)
  have hs_compact : ∀ m : ℕ, IsCompact (s m) := fun m =>
    IsCompact.of_isClosed_subset isCompact_Icc (hs_closed m) (hs_sub m)
  have hs_int : ∀ m : ℕ, IntegrableOn f (s m) := fun m =>
    hf_cont.continuousOn.integrableOn_compact (hs_compact m)
  have hUnion_univ : (⋃ m : ℕ, s m) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases ht4 : |t| ≤ 4
    · exact ⟨0, abs_le.mp ht4⟩
    · push Not at ht4
      have hex : ∃ k : ℕ, |t| ≤ ((2 ^ (k + 3) : ℕ) : ℝ) := by
        refine ⟨⌈|t|⌉₊, ?_⟩
        have h1 : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil |t|
        have h2 : ⌈|t|⌉₊ ≤ 2 ^ (⌈|t|⌉₊ + 3) :=
          le_trans (Nat.le_add_right _ 3) (Nat.lt_two_pow_self).le
        exact h1.trans (by exact_mod_cast h2)
      classical
      set k₀ : ℕ := Nat.find hex
      have hk₀_hi : |t| ≤ ((2 ^ (k₀ + 3) : ℕ) : ℝ) := Nat.find_spec hex
      cases hcases : k₀ with
      | zero =>
        rw [hcases] at hk₀_hi
        exact ⟨1, ⟨by norm_num; linarith, hk₀_hi⟩⟩
      | succ j =>
        have hnot : ¬ |t| ≤ ((2 ^ (j + 3) : ℕ) : ℝ) :=
          Nat.find_min hex (by omega : j < k₀)
        push Not at hnot
        rw [hcases] at hk₀_hi
        exact ⟨j + 2, ⟨hnot.le, hk₀_hi⟩⟩
  -- Bound `∫ t in s (k + 1), ‖f t‖` by a convergent geometric series using `exists_integral_normSq_zeta_critical_le`.
  obtain ⟨D_ζ, hD_nn, hζ_mean⟩ := _root_.RHTower.exists_integral_normSq_zeta_critical_le
  set η : ℝ := (1 - 2 * κ) / 4
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  set r : ℝ := (2 : ℝ) ^ (-(2 * η))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C_shell : ℝ := 4 ^ (2 * κ + 1) * (D_ζ + 1) * (1 + 1 / η) ^ 2
  have hshell_le : ∀ k : ℕ,
      (∫ t in s (k + 1), ‖f t‖) ≤ C_shell * r ^ (k + 3) := by
    intro k
    set N : ℕ := 2 ^ (k + 3)
    have hN8 : 8 ≤ N := by
      dsimp only [N]
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN4 : 4 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ (k + 3) := by dsimp only [N]; push_cast; rfl
    have hhalf_eq : ((2 ^ (k + 2) : ℕ) : ℝ) = (N : ℝ) / 2 := by
      dsimp only [N]; rw [pow_succ]; push_cast; ring
    have hweight_le : ∀ t ∈ s (k + 1),
        (2 + |t|) ^ (2 * κ) / (1 / 4 + t ^ 2) ≤
          4 ^ (2 * κ + 1) * ((N : ℝ) ^ (2 * κ - 2)) := by
      intro t ht
      have ht_lo : (N : ℝ) / 2 ≤ |t| := by rw [← hhalf_eq]; exact ht.1
      have ht_hi : |t| ≤ (N : ℝ) := ht.2
      have h2t_le : 2 + |t| ≤ 4 * (N : ℝ) := by
        have : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
        linarith
      have hnum : (2 + |t|) ^ (2 * κ) ≤ 4 ^ (2 * κ) * (N : ℝ) ^ (2 * κ) := by
        calc (2 + |t|) ^ (2 * κ)
            ≤ (4 * (N : ℝ)) ^ (2 * κ) :=
              Real.rpow_le_rpow (by positivity) h2t_le (by linarith)
          _ = 4 ^ (2 * κ) * (N : ℝ) ^ (2 * κ) :=
              Real.mul_rpow (by norm_num) hN_pos.le
      have hden_lo : ((N : ℝ) / 2) ^ 2 ≤ 1 / 4 + t ^ 2 := by
        have hsq : ((N : ℝ) / 2) ^ 2 ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (by positivity) ht_lo 2
        rw [sq_abs] at hsq
        linarith
      have hden_pos : 0 < ((N : ℝ) / 2) ^ 2 := by positivity
      calc (2 + |t|) ^ (2 * κ) / (1 / 4 + t ^ 2)
          ≤ (4 ^ (2 * κ) * (N : ℝ) ^ (2 * κ)) / ((N : ℝ) / 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum hden_pos hden_lo
        _ = 4 ^ (2 * κ + 1) * ((N : ℝ) ^ (2 * κ) / (N : ℝ) ^ (2 : ℝ)) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one, Real.rpow_two]
            field_simp [hN_pos.ne']; ring
        _ = 4 ^ (2 * κ + 1) * (N : ℝ) ^ (2 * κ - 2) := by
            rw [← Real.rpow_sub hN_pos]
    let gζ : ℝ → ℝ := fun t => ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
    have hgζ_cont : Continuous gζ := by
      have hcζ : Continuous (fun t : ℝ => riemannZeta (1 / 2 + (t : ℂ) * Complex.I)) := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have hne : (1 / 2 + (t : ℂ) * Complex.I) ≠ 1 := by
          intro h; have := congrArg Complex.re h; norm_num at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => 1 / 2 + (t : ℂ) * Complex.I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
      exact hcζ.norm.pow 2
    have hgζ_Icc_int : IntegrableOn gζ (Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      hgζ_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hint_s_le :
        (∫ t in s (k + 1), ‖f t‖) ≤
          4 ^ (2 * κ + 1) * (N : ℝ) ^ (2 * κ - 2) *
            ∫ t in (-(N : ℝ))..(N : ℝ),
              ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      have hpt : ∀ t ∈ s (k + 1),
          ‖f t‖ ≤ (4 ^ (2 * κ + 1) * (N : ℝ) ^ (2 * κ - 2)) * gζ t := by
        intro t ht
        rw [Real.norm_of_nonneg (hf_nn t)]
        dsimp only [f, gζ]
        rw [mul_div_assoc]
        have h1 := mul_le_mul_of_nonneg_left (hweight_le t ht) (sq_nonneg _)
        linarith
      have hsub_N : s (k + 1) ⊆ Set.Icc (-(N : ℝ)) (N : ℝ) := hs_sub (k + 1)
      have hm1 := MeasureTheory.setIntegral_mono_on (hs_int (k + 1)).norm
        ((hgζ_Icc_int.mono_set hsub_N).const_mul _) (hs_closed (k + 1)).measurableSet hpt
      rw [MeasureTheory.integral_const_mul] at hm1
      have hm2 : (∫ t in s (k + 1), gζ t) ≤ ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ), gζ t :=
        MeasureTheory.setIntegral_mono_set hgζ_Icc_int
          (Eventually.of_forall fun _ => sq_nonneg _) hsub_N.eventuallyLE
      have hIcc_eq :
          (∫ t in Set.Icc (-(N : ℝ)) (N : ℝ), gζ t) =
            ∫ t in (-(N : ℝ))..(N : ℝ),
              ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        dsimp only [gζ]
        push_cast; rfl
      rw [← hIcc_eq]
      exact hm1.trans (mul_le_mul_of_nonneg_left hm2 (by positivity))
    have hlog_N : 1 + Real.log (N : ℝ) ≤ (1 + 1 / η) * (N : ℝ) ^ η := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ η :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hη_pos.le
      have h2 : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
        have := log_le_rpow_div hN_pos hη_pos
        rwa [div_eq_inv_mul, ← one_div] at this
      linarith
    have hlog_sq : (1 + Real.log (N : ℝ)) ^ 2 ≤ (1 + 1 / η) ^ 2 * (N : ℝ) ^ (2 * η) := by
      have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
        linarith
      calc (1 + Real.log (N : ℝ)) ^ 2
          ≤ ((1 + 1 / η) * (N : ℝ) ^ η) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_N 2
        _ = (1 + 1 / η) ^ 2 * ((N : ℝ) ^ η) ^ (2 : ℕ) := mul_pow _ _ 2
        _ = (1 + 1 / η) ^ 2 * (N : ℝ) ^ (2 * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 2, ← Real.rpow_mul hN_pos.le]
            push_cast; ring_nf
    have hmean := hζ_mean hN4
    have hD_le : D_ζ * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤
        (D_ζ + 1) * (1 + 1 / η) ^ 2 * (N : ℝ) ^ (1 + 2 * η) := by
      have h1 : D_ζ ≤ D_ζ + 1 := by linarith
      calc D_ζ * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2
          ≤ (D_ζ + 1) * (N : ℝ) * ((1 + 1 / η) ^ 2 * (N : ℝ) ^ (2 * η)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right h1 hN_pos.le)
              hlog_sq (sq_nonneg _) (by positivity)
        _ = (D_ζ + 1) * (1 + 1 / η) ^ 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 * η)) := by
            rw [Real.rpow_one]; ring
        _ = (D_ζ + 1) * (1 + 1 / η) ^ 2 * (N : ℝ) ^ (1 + 2 * η) := by
            rw [← Real.rpow_add hN_pos]
    have hNr_eq : (N : ℝ) ^ (2 * κ - 2) * (N : ℝ) ^ (1 + 2 * η) = r ^ (k + 3) := by
      rw [← Real.rpow_add hN_pos]
      have hexp : (2 * κ - 2) + (1 + 2 * η) = -(2 * η) := by dsimp only [η]; ring
      rw [hexp, hN_eq, ← Real.rpow_natCast (2 : ℝ) (k + 3),
        ← Real.rpow_mul zero_lt_two.le, mul_comm ((k + 3 : ℕ) : ℝ) (-(2 * η)),
        Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
    calc (∫ t in s (k + 1), ‖f t‖)
        ≤ 4 ^ (2 * κ + 1) * (N : ℝ) ^ (2 * κ - 2) *
            ((D_ζ + 1) * (1 + 1 / η) ^ 2 * (N : ℝ) ^ (1 + 2 * η)) :=
          hint_s_le.trans
            (mul_le_mul_of_nonneg_left (hmean.trans hD_le) (by positivity))
      _ = C_shell * ((N : ℝ) ^ (2 * κ - 2) * (N : ℝ) ^ (1 + 2 * η)) := by
          dsimp only [C_shell]; ring
      _ = C_shell * r ^ (k + 3) := by rw [hNr_eq]
  have hsum_shells : Summable (fun m : ℕ => ∫ t in s m, ‖f t‖) := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ => C_shell * r ^ 3 * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (C_shell * r ^ 3)
    refine Summable.of_nonneg_of_le
      (fun k => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) hgeom
    simpa only [Nat.add_comm, pow_add, mul_assoc] using hshell_le k
  have hint_univ : IntegrableOn f Set.univ := by
    rw [← hUnion_univ]
    exact MeasureTheory.integrableOn_iUnion_of_summable_integral_norm hs_int hsum_shells
  exact MeasureTheory.integrableOn_univ.mp hint_univ

private lemma tsum_rpow_neg_one_sub_le
    {V : ℕ} (hV : 1 ≤ V) {p : ℝ} (hp : 0 < p) :
    Summable (fun i : ℕ => ((i + V : ℕ) : ℝ) ^ (-(1 + p))) ∧
    (∑' i : ℕ, ((i + V : ℕ) : ℝ) ^ (-(1 + p))) ≤
      (2 ^ (1 + p) / p) * (V : ℝ) ^ (-p) := by
  have hnn : ∀ i : ℕ, 0 ≤ ((i + V : ℕ) : ℝ) ^ (-(1 + p)) := fun i =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrange_le : ∀ M : ℕ,
      (∑ i ∈ Finset.range M, ((i + V : ℕ) : ℝ) ^ (-(1 + p))) ≤
        (2 ^ (1 + p) / p) * (V : ℝ) ^ (-p) := by
    intro M
    have hterm : ∀ i : ℕ,
        ((i + V : ℕ) : ℝ) ^ (-(1 + p)) ≤
          (2 ^ (1 + p) / p) *
            (((V + i : ℕ) : ℝ) ^ (-p) - ((V + (i + 1) : ℕ) : ℝ) ^ (-p)) := by
      intro i
      set a : ℝ := ((V + i : ℕ) : ℝ)
      have ha1 : 1 ≤ a := Nat.one_le_cast.mpr (by omega)
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
      have ha_eq : ((i + V : ℕ) : ℝ) = a := by dsimp only [a]; rw [Nat.add_comm]
      have ha1_eq : ((V + (i + 1) : ℕ) : ℝ) = a + 1 := by
        dsimp only [a]; push_cast; ring
      rw [ha_eq, ha1_eq]
      have h2a : a ^ (-(1 + p)) ≤ 2 ^ (1 + p) * (a + 1) ^ (-(1 + p)) := by
        have hle : a + 1 ≤ 2 * a := by linarith
        have hp_neg := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < a + 1) hle
          (by linarith : -(1 + p) ≤ 0)
        rw [Real.mul_rpow (by norm_num) ha0.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hp_neg
        have h2pos : (0 : ℝ) < 2 ^ (1 + p) := by positivity
        calc a ^ (-(1 + p))
            = 2 ^ (1 + p) * ((2 ^ (1 + p))⁻¹ * a ^ (-(1 + p))) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
          _ ≤ 2 ^ (1 + p) * (a + 1) ^ (-(1 + p)) :=
              mul_le_mul_of_nonneg_left hp_neg h2pos.le
      have hci : IntervalIntegrable (fun x : ℝ => (-p) * x ^ (-p - 1)) volume a (a + 1) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
          fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0))).intervalIntegrable_of_Icc
          (by linarith)
      have hci_pos : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + p))) volume a (a + 1) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
          fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0)).intervalIntegrable_of_Icc
          (by linarith)
      have hd : ∀ x ∈ Set.uIcc a (a + 1),
          HasDerivAt (fun y : ℝ => y ^ (-p)) ((-p) * x ^ (-p - 1)) x := by
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
        exact Real.hasDerivAt_rpow_const (x := x) (p := -p) (Or.inl hx0.ne')
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
      rw [intervalIntegral.integral_const_mul,
        show (-p - 1 : ℝ) = -(1 + p) by ring] at hftc
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
        (intervalIntegrable_const (c := (a + 1) ^ (-(1 + p)))) hci_pos fun x hx =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0 hx.1) hx.2 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
      have hint_val : (a + 1) ^ (-(1 + p)) ≤ (a ^ (-p) - (a + 1) ^ (-p)) / p := by
        rw [le_div_iff₀ hp]; nlinarith [hftc, hmono]
      calc a ^ (-(1 + p))
          ≤ 2 ^ (1 + p) * ((a ^ (-p) - (a + 1) ^ (-p)) / p) :=
            h2a.trans (mul_le_mul_of_nonneg_left hint_val (by positivity))
        _ = (2 ^ (1 + p) / p) * (a ^ (-p) - (a + 1) ^ (-p)) := by ring
    calc (∑ i ∈ Finset.range M, ((i + V : ℕ) : ℝ) ^ (-(1 + p)))
        ≤ ∑ i ∈ Finset.range M,
            (2 ^ (1 + p) / p) *
              (((V + i : ℕ) : ℝ) ^ (-p) - ((V + (i + 1) : ℕ) : ℝ) ^ (-p)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (2 ^ (1 + p) / p) *
            ∑ i ∈ Finset.range M,
              (((V + i : ℕ) : ℝ) ^ (-p) - ((V + (i + 1) : ℕ) : ℝ) ^ (-p)) := by
          rw [← Finset.mul_sum]
      _ = (2 ^ (1 + p) / p) *
            (((V : ℝ) ^ (-p) - ((V + M : ℕ) : ℝ) ^ (-p))) := by
          congr 1
          have hsub := Finset.sum_range_sub' (fun i : ℕ => ((V + i : ℕ) : ℝ) ^ (-p)) M
          simpa only [Nat.add_zero] using hsub
      _ ≤ (2 ^ (1 + p) / p) * (V : ℝ) ^ (-p) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (V + M)) (-p)])
            (by positivity)
  have hsum : Summable (fun i : ℕ => ((i + V : ℕ) : ℝ) ^ (-(1 + p))) :=
    summable_of_sum_range_le hnn (c := (2 ^ (1 + p) / p) * (V : ℝ) ^ (-p)) hrange_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange_le⟩

private lemma exists_jetClearedOctaveCoeffs_le_of_zeroFree
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hzf : ∀ z : ℂ, 1 / 2 + β < z.re → riemannZeta z ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℕ, 1 ≤ V →
      |ReflectedVaughan.jetClearedCoeffLower V| ≤ C * (V : ℝ) ^ (β - 1 / 2 + η) ∧
      |ReflectedVaughan.jetClearedCoeffUpper V| ≤ C * (V : ℝ) ^ (β - 1 / 2 + η) := by
  set Θ : ℝ := 1 / 2 + β
  have hΘ_lo : (1 / 2 : ℝ) ≤ Θ := by dsimp only [Θ]; linarith
  have hΘ_lt1 : Θ < 1 := by dsimp only [Θ]; linarith
  set δ : ℝ := min (η / 4) ((1 - Θ) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h3δ_le : 3 * δ ≤ η := by
    have : δ ≤ η / 4 := min_le_left _ _; linarith
  set p : ℝ := 1 - (Θ + δ)
  have hp_pos : 0 < p := by
    have : δ ≤ (1 - Θ) / 4 := min_le_right _ _
    dsimp only [p]; linarith
  have h_neg_p : -p = β - 1 / 2 + δ := by dsimp only [p, Θ]; ring
  obtain ⟨C_M, hCM_nn, hM_bd⟩ :=
    _root_.RHTower.mobiusMertens_subpower_of_zeroFree hΘ_lo hΘ_lt1.le hzf δ hδ
  have hmertens_eq : ∀ n : ℕ,
      |_root_.RHTower.Sieve.mertensM n| = ‖_root_.RHTower.mobiusMertensPartialSum n‖ := by
    intro n
    have hcast : ((_root_.RHTower.Sieve.mertensM n : ℝ) : ℂ) =
        _root_.RHTower.mobiusMertensPartialSum n := by
      unfold _root_.RHTower.Sieve.mertensM _root_.RHTower.mobiusMertensPartialSum
        _root_.RHTower.mobiusComplexCoefficient
      push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  -- 1. Bound `|deningerHarmonicPartial N| ≤ C_h * N^{-p}` for all `N ≥ 1`.
  set C_M' : ℝ := (C_M + 1) * 2 ^ (Θ + δ)
  have hCM'_pos : 0 < C_M' := by dsimp only [C_M']; positivity
  have hmert_ge1 : ∀ n : ℕ, 1 ≤ n →
      |_root_.RHTower.Sieve.mertensM n| ≤ C_M' * (n : ℝ) ^ (Θ + δ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      linarith
    rw [hmertens_eq]
    calc ‖_root_.RHTower.mobiusMertensPartialSum n‖
        ≤ C_M * ((n : ℝ) + 1) ^ (Θ + δ) := hM_bd n
      _ ≤ (C_M + 1) * (2 * (n : ℝ)) ^ (Θ + δ) := by
          refine mul_le_mul (by linarith)
            (Real.rpow_le_rpow (by positivity) h2n (by linarith))
            (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = C_M' * (n : ℝ) ^ (Θ + δ) := by
          dsimp only [C_M']
          rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
  set C_h : ℝ := C_M' * (1 + 2 ^ (1 + p) / p)
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; positivity
  have hden_bd : ∀ N : ℕ, 1 ≤ N →
      |_root_.RHTower.deningerHarmonicPartial N| ≤ C_h * (N : ℝ) ^ (-p) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [_root_.RHTower.Sieve.deningerHarmonicPartial_eq_mertens_boundary_sub_tail N]
    obtain ⟨hsum_p, htsum_p⟩ := tsum_rpow_neg_one_sub_le hN1 hp_pos
    have hterm_le : ∀ i : ℕ,
        ‖_root_.RHTower.Sieve.mertensM (i + N) /
            (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))‖ ≤
          C_M' * ((i + N : ℕ) : ℝ) ^ (-(1 + p)) := by
      intro i
      have hiN1 : 1 ≤ i + N := by omega
      have hiN_pos : (0 : ℝ) < ((i + N : ℕ) : ℝ) := Nat.cast_pos.mpr hiN1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity)]
      have hden_ge : ((i + N : ℕ) : ℝ) ^ (2 : ℝ) ≤
          ((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1) := by
        rw [Real.rpow_two]; nlinarith [hiN_pos]
      calc |_root_.RHTower.Sieve.mertensM (i + N)| /
            (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))
          ≤ (C_M' * ((i + N : ℕ) : ℝ) ^ (Θ + δ)) / ((i + N : ℕ) : ℝ) ^ (2 : ℝ) :=
            div_le_div₀ (by positivity) (hmert_ge1 (i + N) hiN1)
              (by positivity) hden_ge
        _ = C_M' * (((i + N : ℕ) : ℝ) ^ (Θ + δ) / ((i + N : ℕ) : ℝ) ^ (2 : ℝ)) :=
            mul_div_assoc _ _ _
        _ = C_M' * ((i + N : ℕ) : ℝ) ^ (-(1 + p)) := by
            rw [← Real.rpow_sub hiN_pos]
            congr 2; dsimp only [p]; ring
    have hsum_tail : Summable (fun i : ℕ =>
        _root_.RHTower.Sieve.mertensM (i + N) /
          (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))) :=
      Summable.of_norm_bounded (hsum_p.mul_left C_M') hterm_le
    have htail_abs :
        |∑' i : ℕ, _root_.RHTower.Sieve.mertensM (i + N) /
            (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))| ≤
          C_M' * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p)) := by
      rw [← Real.norm_eq_abs]
      calc ‖∑' i : ℕ, _root_.RHTower.Sieve.mertensM (i + N) /
              (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))‖
          ≤ ∑' i : ℕ, ‖_root_.RHTower.Sieve.mertensM (i + N) /
              (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))‖ :=
            norm_tsum_le_tsum_norm hsum_tail.norm
        _ ≤ ∑' i : ℕ, C_M' * ((i + N : ℕ) : ℝ) ^ (-(1 + p)) :=
            Summable.tsum_le_tsum hterm_le hsum_tail.norm (hsum_p.mul_left C_M')
        _ = C_M' * ∑' i : ℕ, ((i + N : ℕ) : ℝ) ^ (-(1 + p)) := tsum_mul_left
        _ ≤ C_M' * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p)) :=
            mul_le_mul_of_nonneg_left htsum_p hCM'_pos.le
    have hbnd_abs :
        |_root_.RHTower.Sieve.mertensM N / (N : ℝ)| ≤ C_M' * (N : ℝ) ^ (-p) := by
      rw [abs_div, abs_of_pos hN_pos]
      calc |_root_.RHTower.Sieve.mertensM N| / (N : ℝ)
          ≤ (C_M' * (N : ℝ) ^ (Θ + δ)) / (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact div_le_div_of_nonneg_right (hmert_ge1 N hN1) hN_pos.le
        _ = C_M' * ((N : ℝ) ^ (Θ + δ) / (N : ℝ) ^ (1 : ℝ)) := mul_div_assoc _ _ _
        _ = C_M' * (N : ℝ) ^ (-p) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; dsimp only [p]; ring
    calc |_root_.RHTower.Sieve.mertensM N / (N : ℝ) -
            ∑' i : ℕ, _root_.RHTower.Sieve.mertensM (i + N) /
              (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))|
        ≤ |_root_.RHTower.Sieve.mertensM N / (N : ℝ)| +
            |∑' i : ℕ, _root_.RHTower.Sieve.mertensM (i + N) /
              (((i + N : ℕ) : ℝ) * (((i + N : ℕ) : ℝ) + 1))| := abs_sub _ _
      _ ≤ C_M' * (N : ℝ) ^ (-p) + C_M' * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p)) :=
          add_le_add hbnd_abs htail_abs
      _ = C_h * (N : ℝ) ^ (-p) := by dsimp only [C_h]; ring
  -- 2. Bound `|moebiusLogHarmonicPartial N - 1|` via Abel summation against `deningerHarmonicPartial`.
  let t_inc : ℕ → ℝ := fun n =>
    _root_.RHTower.deningerHarmonicPartial n * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
  have hab_log : ∀ N : ℕ,
      _root_.RHTower.Sieve.moebiusLogHarmonicPartial N =
        _root_.RHTower.deningerHarmonicPartial N * (-Real.log (N : ℝ)) +
          ∑ i ∈ Finset.range N, t_inc i := by
    intro N
    have habel := _root_.RHTower.deningerAbelSummation
      (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
      (fun n : ℕ => -Real.log (n : ℝ)) N
    have hpart : _root_.RHTower.deningerPartialSum
        (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) N =
        _root_.RHTower.deningerHarmonicPartial N := rfl
    rw [hpart] at habel
    have hlhs :
        (∑ n ∈ Finset.range (N + 1),
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * (-Real.log (n : ℝ))) =
          _root_.RHTower.Sieve.moebiusLogHarmonicPartial N := by
      unfold _root_.RHTower.Sieve.moebiusLogHarmonicPartial
        _root_.RHTower.Sieve.moebiusLogHarmonicTerm
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
        rw [Real.rpow_neg_one]; field_simp [hnr.ne']
    rw [← hlhs, habel]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [t_inc]; push_cast; ring
  have ht_norm : ∀ n : ℕ, 1 ≤ n → ‖t_inc n‖ ≤ C_h * (n : ℝ) ^ (-(1 + p)) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdiff_nn : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hn_pos (by linarith))
    have hdiff_le : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp [hn_pos.ne']; ring
    dsimp only [t_inc]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
    calc |_root_.RHTower.deningerHarmonicPartial n| *
          (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ (C_h * (n : ℝ) ^ (-p)) * (1 / (n : ℝ)) :=
          mul_le_mul (hden_bd n hn1) hdiff_le hdiff_nn (by positivity)
      _ = C_h * ((n : ℝ) ^ (-p) / (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = C_h * (n : ℝ) ^ (-(1 + p)) := by
          rw [← Real.rpow_sub hn_pos]; congr 2; ring
  have ht_summable : Summable t_inc := by
    rw [← summable_nat_add_iff 1]
    obtain ⟨hsp1, _⟩ := tsum_rpow_neg_one_sub_le (V := 1) le_rfl hp_pos
    exact Summable.of_norm_bounded (hsp1.mul_left C_h) fun i => ht_norm (i + 1) (by omega)
  have ht_tsum_one : (∑' n : ℕ, t_inc n) = 1 := by
    have hbnd0 : Tendsto
        (fun N : ℕ => _root_.RHTower.deningerHarmonicPartial N * (-Real.log (N : ℝ)))
        atTop (𝓝 0) := by
      simpa [mul_comm] using _root_.RHTower.Sieve.tendsto_log_mul_deningerHarmonicPartial_zero.neg
    have hlim := (hbnd0.add ht_summable.hasSum.tendsto_sum_nat).congr fun N => (hab_log N).symm
    rw [zero_add] at hlim
    exact tendsto_nhds_unique hlim _root_.RHTower.Sieve.tendsto_moebiusLogHarmonicPartial_one
  set C_L : ℝ := C_h * (1 / δ + 2 ^ (1 + p) / p)
  have hCL_pos : 0 < C_L := by dsimp only [C_L]; positivity
  have hlog_bd : ∀ N : ℕ, 1 ≤ N →
      |ReflectedVaughan.moebiusLogHarmonicPartial N - 1| ≤
        C_L * (N : ℝ) ^ (-p + δ) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have hsieve_eq :
        ReflectedVaughan.moebiusLogHarmonicPartial N =
          _root_.RHTower.Sieve.moebiusLogHarmonicPartial N := by
      unfold ReflectedVaughan.moebiusLogHarmonicPartial
        _root_.RHTower.Sieve.moebiusLogHarmonicPartial
        _root_.RHTower.Sieve.moebiusLogHarmonicTerm
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), ← Finset.sum_neg_distrib]
      simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Real.rpow_neg_one]; ring
    rw [hsieve_eq, hab_log N, ← ht_tsum_one, ← ht_summable.sum_add_tsum_nat_add N]
    have hsub_eq :
        _root_.RHTower.deningerHarmonicPartial N * (-Real.log (N : ℝ)) +
            ∑ i ∈ Finset.range N, t_inc i -
          ((∑ i ∈ Finset.range N, t_inc i) + ∑' i : ℕ, t_inc (i + N)) =
        -(_root_.RHTower.deningerHarmonicPartial N * Real.log (N : ℝ)) -
          ∑' i : ℕ, t_inc (i + N) := by ring
    rw [hsub_eq]
    obtain ⟨hspN, htspN⟩ := tsum_rpow_neg_one_sub_le hN1 hp_pos
    have htail_shift : Summable (fun i : ℕ => t_inc (i + N)) :=
      (summable_nat_add_iff N).mpr ht_summable
    have htail_le :
        |∑' i : ℕ, t_inc (i + N)| ≤ C_h * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p)) := by
      rw [← Real.norm_eq_abs]
      calc ‖∑' i : ℕ, t_inc (i + N)‖
          ≤ ∑' i : ℕ, ‖t_inc (i + N)‖ := norm_tsum_le_tsum_norm htail_shift.norm
        _ ≤ ∑' i : ℕ, C_h * ((i + N : ℕ) : ℝ) ^ (-(1 + p)) :=
            Summable.tsum_le_tsum (fun i => ht_norm (i + N) (by omega))
              htail_shift.norm (hspN.mul_left C_h)
        _ = C_h * ∑' i : ℕ, ((i + N : ℕ) : ℝ) ^ (-(1 + p)) := tsum_mul_left
        _ ≤ C_h * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p)) :=
            mul_le_mul_of_nonneg_left htspN hCh_pos.le
    have hbnd_le :
        |-(_root_.RHTower.deningerHarmonicPartial N * Real.log (N : ℝ))| ≤
          (C_h / δ) * (N : ℝ) ^ (-p + δ) := by
      rw [abs_neg, abs_mul, abs_of_nonneg (Real.log_nonneg hN_ge1)]
      calc |_root_.RHTower.deningerHarmonicPartial N| * Real.log (N : ℝ)
          ≤ (C_h * (N : ℝ) ^ (-p)) * ((N : ℝ) ^ δ / δ) :=
            mul_le_mul (hden_bd N hN1) (log_le_rpow_div hN_pos hδ)
              (Real.log_nonneg hN_ge1) (by positivity)
        _ = (C_h / δ) * ((N : ℝ) ^ (-p) * (N : ℝ) ^ δ) := by ring
        _ = (C_h / δ) * (N : ℝ) ^ (-p + δ) := by rw [← Real.rpow_add hN_pos]
    have hrpow_mono : (N : ℝ) ^ (-p) ≤ (N : ℝ) ^ (-p + δ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc |-(_root_.RHTower.deningerHarmonicPartial N * Real.log (N : ℝ)) -
            ∑' i : ℕ, t_inc (i + N)|
        ≤ |-(_root_.RHTower.deningerHarmonicPartial N * Real.log (N : ℝ))| +
            |∑' i : ℕ, t_inc (i + N)| := abs_sub _ _
      _ ≤ (C_h / δ) * (N : ℝ) ^ (-p + δ) +
            C_h * ((2 ^ (1 + p) / p) * (N : ℝ) ^ (-p + δ)) :=
          add_le_add hbnd_le
            (htail_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_mono (by positivity)) hCh_pos.le))
      _ = C_L * (N : ℝ) ^ (-p + δ) := by dsimp only [C_L]; ring
  -- 3. Deduce bounds on `jetClearedCoeffUpper V` and `jetClearedCoeffLower V`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_u : ℝ := (C_L + C_h * (4 ^ δ / δ)) / Real.log 2
  set C_tot : ℝ := C_h + C_u + 1
  refine ⟨C_tot, by dsimp only [C_tot, C_u]; positivity, fun V hV1 => ?_⟩
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV1
  obtain ⟨_, _, hL1_lo, hL1_hi, hgap⟩ := ReflectedVaughan.jetClearedOctaveSeparation hV1
  have hL1_nn : 0 ≤ ReflectedVaughan.lowerOctaveMeanLog V :=
    le_trans (Real.log_nonneg hV_ge1) hL1_lo
  have hL1_rpow : ReflectedVaughan.lowerOctaveMeanLog V ≤ (4 ^ δ / δ) * (V : ℝ) ^ δ := by
    calc ReflectedVaughan.lowerOctaveMeanLog V
        ≤ Real.log (4 * (V : ℝ)) := hL1_hi
      _ ≤ (4 * (V : ℝ)) ^ δ / δ := log_le_rpow_div (by positivity) hδ
      _ = (4 ^ δ / δ) * (V : ℝ) ^ δ := by
          rw [Real.mul_rpow (by norm_num) hV_pos.le]; ring
  have hharm_eq :
      ReflectedVaughan.harmonicMoebiusPartial V = _root_.RHTower.deningerHarmonicPartial V := by
    unfold ReflectedVaughan.harmonicMoebiusPartial _root_.RHTower.deningerHarmonicPartial
    have hsplit : Finset.range (V + 1) = insert 0 (Finset.Icc 1 V) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  have hharm_V : |ReflectedVaughan.harmonicMoebiusPartial V| ≤ C_h * (V : ℝ) ^ (-p) := by
    rw [hharm_eq]; exact hden_bd V hV1
  have hgap_pos : 0 < ReflectedVaughan.upperOctaveMeanLog V -
      ReflectedVaughan.lowerOctaveMeanLog V := lt_of_lt_of_le hlog2_pos hgap
  have hupper_le :
      |ReflectedVaughan.jetClearedCoeffUpper V| ≤ C_u * (V : ℝ) ^ (-p + δ) := by
    unfold ReflectedVaughan.jetClearedCoeffUpper
    rw [abs_div, abs_of_pos hgap_pos,
      show ReflectedVaughan.moebiusLogHarmonicPartial V +
          ReflectedVaughan.harmonicMoebiusPartial V *
            ReflectedVaughan.lowerOctaveMeanLog V - 1 =
        (ReflectedVaughan.moebiusLogHarmonicPartial V - 1) +
          ReflectedVaughan.harmonicMoebiusPartial V *
            ReflectedVaughan.lowerOctaveMeanLog V by ring]
    have hnum :
        |(ReflectedVaughan.moebiusLogHarmonicPartial V - 1) +
            ReflectedVaughan.harmonicMoebiusPartial V *
              ReflectedVaughan.lowerOctaveMeanLog V| ≤
          (C_L + C_h * (4 ^ δ / δ)) * (V : ℝ) ^ (-p + δ) := by
      calc |(ReflectedVaughan.moebiusLogHarmonicPartial V - 1) +
              ReflectedVaughan.harmonicMoebiusPartial V *
                ReflectedVaughan.lowerOctaveMeanLog V|
          ≤ |ReflectedVaughan.moebiusLogHarmonicPartial V - 1| +
              |ReflectedVaughan.harmonicMoebiusPartial V| *
                ReflectedVaughan.lowerOctaveMeanLog V := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hL1_nn]
        _ ≤ C_L * (V : ℝ) ^ (-p + δ) +
              (C_h * (V : ℝ) ^ (-p)) * ((4 ^ δ / δ) * (V : ℝ) ^ δ) :=
            add_le_add (hlog_bd V hV1)
              (mul_le_mul hharm_V hL1_rpow hL1_nn (by positivity))
        _ = C_L * (V : ℝ) ^ (-p + δ) +
              (C_h * (4 ^ δ / δ)) * ((V : ℝ) ^ (-p) * (V : ℝ) ^ δ) := by ring
        _ = (C_L + C_h * (4 ^ δ / δ)) * (V : ℝ) ^ (-p + δ) := by
            rw [← Real.rpow_add hV_pos]; ring
    calc |(ReflectedVaughan.moebiusLogHarmonicPartial V - 1) +
            ReflectedVaughan.harmonicMoebiusPartial V *
              ReflectedVaughan.lowerOctaveMeanLog V| /
          (ReflectedVaughan.upperOctaveMeanLog V - ReflectedVaughan.lowerOctaveMeanLog V)
        ≤ ((C_L + C_h * (4 ^ δ / δ)) * (V : ℝ) ^ (-p + δ)) / Real.log 2 :=
          div_le_div₀ (by positivity) hnum hlog2_pos hgap
      _ = C_u * (V : ℝ) ^ (-p + δ) := by dsimp only [C_u]; ring
  have hexp_le : -p + δ ≤ β - 1 / 2 + η := by
    rw [h_neg_p]; linarith
  have hrpow_up1 : (V : ℝ) ^ (-p) ≤ (V : ℝ) ^ (β - 1 / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith)
  have hrpow_up2 : (V : ℝ) ^ (-p + δ) ≤ (V : ℝ) ^ (β - 1 / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le hV_ge1 hexp_le
  have hlower_le :
      |ReflectedVaughan.jetClearedCoeffLower V| ≤ C_tot * (V : ℝ) ^ (β - 1 / 2 + η) := by
    unfold ReflectedVaughan.jetClearedCoeffLower
    have h1 : |-ReflectedVaughan.harmonicMoebiusPartial V -
        ReflectedVaughan.jetClearedCoeffUpper V| ≤
        |ReflectedVaughan.harmonicMoebiusPartial V| +
          |ReflectedVaughan.jetClearedCoeffUpper V| := by
      calc |-ReflectedVaughan.harmonicMoebiusPartial V -
              ReflectedVaughan.jetClearedCoeffUpper V|
          = |-(ReflectedVaughan.harmonicMoebiusPartial V +
              ReflectedVaughan.jetClearedCoeffUpper V)| := by ring_nf
        _ = |ReflectedVaughan.harmonicMoebiusPartial V +
              ReflectedVaughan.jetClearedCoeffUpper V| := abs_neg _
        _ ≤ _ := abs_add_le _ _
    calc |-ReflectedVaughan.harmonicMoebiusPartial V -
            ReflectedVaughan.jetClearedCoeffUpper V|
        ≤ C_h * (V : ℝ) ^ (-p) + C_u * (V : ℝ) ^ (-p + δ) :=
          h1.trans (add_le_add hharm_V hupper_le)
      _ ≤ C_h * (V : ℝ) ^ (β - 1 / 2 + η) + C_u * (V : ℝ) ^ (β - 1 / 2 + η) :=
          add_le_add (mul_le_mul_of_nonneg_left hrpow_up1 hCh_pos.le)
            (mul_le_mul_of_nonneg_left hrpow_up2 (by dsimp only [C_u]; positivity))
      _ ≤ C_tot * (V : ℝ) ^ (β - 1 / 2 + η) := by
          dsimp only [C_tot]
          nlinarith [Real.rpow_nonneg hV_pos.le (β - 1 / 2 + η)]
  refine ⟨hlower_le, ?_⟩
  calc |ReflectedVaughan.jetClearedCoeffUpper V|
      ≤ C_u * (V : ℝ) ^ (β - 1 / 2 + η) :=
        hupper_le.trans (mul_le_mul_of_nonneg_left hrpow_up2 (by dsimp only [C_u]; positivity))
    _ ≤ C_tot * (V : ℝ) ^ (β - 1 / 2 + η) := by
        dsimp only [C_tot]
        nlinarith [hCh_pos.le, Real.rpow_nonneg hV_pos.le (β - 1 / 2 + η)]

/-- **Uniform critical-line bounds on sharp and jet-cleared Möbius polynomials under
`XiZeroHalfPlaneBound β` (`0 ≤ β < 1 / 2`):**
for every `η > 0` and `0 < a < 1 / 2`, there exists `C > 0` such that for all `V ≥ 1` and all
`t ∈ ℝ`, both `‖∑_{1 ≤ d ≤ V} μ(d) d^{-(1/2 + i t)}‖` and
`‖∑_{1 ≤ d ≤ 32 V} μ̂_V(d) d^{-(1/2 + i t)}‖` are bounded by `C * V^{β + η} * (2 + |t|)^a`. -/
theorem exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hXi : _root_.RHTower.XiZeroHalfPlaneBound β)
    {η a : ℝ} (hη : 0 < η) (ha0 : 0 < a) (_ha_half : a < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : ℕ) (t : ℝ), 1 ≤ V →
      ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff
          (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a ∧
      ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
          (ReflectedVaughan.jetClearedMoebius V)
          (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        C * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
  have hw_le : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β :=
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0).mpr hXi
  have habs_le : _root_.RHTower.zetaZeroAbscissa ≤ 1 / 2 + β :=
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0).mp hw_le
  have hzf : ∀ z : ℂ, 1 / 2 + β < z.re → riemannZeta z ≠ 0 := fun z hz =>
    _root_.RHTower.riemannZeta_ne_zero_of_zetaZeroAbscissa_lt (lt_of_le_of_lt habs_le hz)
  -- Shrink parameters so `δ + q ≤ 3 η / 4 < η` and `a₁ ≤ a`, `q = 2 a₁ ≤ 1 / 2`.
  set Θ : ℝ := 1 / 2 + β
  have hΘ_lo : (1 / 2 : ℝ) ≤ Θ := by dsimp only [Θ]; linarith
  have hΘ_le1 : Θ ≤ 1 := by dsimp only [Θ]; linarith
  set δ : ℝ := min (η / 4) ((1 - Θ) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by dsimp only [Θ]; positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by dsimp only [Θ]; linarith)
  set a₁ : ℝ := min a (min (η / 4) (1 / 4))
  have ha₁ : 0 < a₁ := lt_min ha0 (lt_min (by positivity) (by norm_num))
  have ha₁_le_a : a₁ ≤ a := min_le_left _ _
  have ha₁_le_η : a₁ ≤ η / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ha₁_le_qtr : a₁ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set q : ℝ := 2 * a₁
  have ha₁_lt_q : a₁ < q := by dsimp only [q]; linarith
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith
  set c : ℝ := β + δ
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_le2 : c ≤ 2 := by dsimp only [c]; linarith
  have hc_add_q_le : c + q ≤ β + η := by
    have : δ ≤ η / 4 := min_le_left _ _
    dsimp only [c, q]; linarith
  obtain ⟨Kb, hKb, hIdiff, hIbd⟩ :=
    _root_.RHTower.exists_invZeta_shift_data_of_zeroFree hΘ_lo hΘ_le1 hzf hδ hδ1 ha₁ (5 / 2 : ℝ)
  obtain ⟨C₀, C₁, hC₀, hC₁, hmass⟩ :=
    GaloisForLFunctions.HTGeometry.exists_integral_norm_mul_mellin_smoothWeight_fractional_bound
  obtain ⟨C_oct, hCoct_pos, hoct_bd⟩ :=
    exists_jetClearedOctaveCoeffs_le_of_zeroFree hβ0 hβ_half hzf hη
  -- Assemble the uniform constant for the sharp Möbius polynomial and post-cutoff octaves.
  set P_q : ℝ := C₀ ^ (1 - q) * C₁ ^ q
  set E_mellin : ℝ :=
    (2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
      2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) / (2 * Real.pi) + 2
  set C_out : ℝ := E_mellin + 28 * C_oct + 1
  have hP_nn : 0 ≤ P_q := by
    dsimp only [P_q]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have hEm_pos : 0 < E_mellin := by
    dsimp only [E_mellin]
    have hqa : 0 < q - a₁ := sub_pos.mpr ha₁_lt_q
    positivity
  refine ⟨C_out, by dsimp only [C_out]; positivity, fun V t hV1 => ?_⟩
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV1
  have ht_ge1 : (1 : ℝ) ≤ 2 + |t| := by linarith [abs_nonneg t]
  -- 1. Sharp Möbius polynomial bound via shifted smooth Perron at `N = V`, `H = V^{1/2 + β}`.
  let b_t : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else (ArithmeticFunction.moebius n : ℂ) *
      (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  have hb0 : b_t 0 = 0 := if_pos rfl
  have hb_norm_eq : ∀ n : ℕ, 1 ≤ n →
      ‖b_t n‖ = |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn1
    dsimp only [b_t]
    rw [if_neg (by omega), norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ = |(ArithmeticFunction.moebius n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]; rfl
    have h2 : ‖(n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa using GaloisForLFunctions.HTGeometry.norm_natCast_cpow_neg_line
        (Nat.pos_of_ne_zero (by omega)) (1 / 2 : ℝ) t
    rw [h1, h2]
  have hb_le1 : ∀ n : ℕ, ‖b_t n‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb0]
    · rw [hb_norm_eq n hn]
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hr : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by norm_num)
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2 : ℝ))]
  set H : ℝ := (V : ℝ) ^ ((1 / 2 : ℝ) + β)
  have hH_ge1 : 1 ≤ H := Real.one_le_rpow hV_ge1 (by linarith)
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge1
  have hH_le_V : H ≤ (V : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith : (1 / 2 : ℝ) + β ≤ 1)
  have hpartial_eq :
      (∑ n ∈ Finset.range (⌊(V : ℝ)⌋₊ + 1), b_t n) =
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff
          (1 / 2 + (t : ℂ) * Complex.I) := by
    rw [Nat.floor_natCast, Finset.sum_range_succ', hb0, add_zero,
      _root_.RHTower.sum_range_succ_eq_sum_Icc]
    unfold _root_.RHTower.realDirichletPoly
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    dsimp only [b_t, GaloisForLFunctions.ArithmeticProduction.sharpCoeff]
    rw [if_neg (by omega)]; push_cast; rfl
  have hwin_err :
      ‖(∑' n : ℕ,
          b_t n * ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)) -
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff
          (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        2 * (V : ℝ) ^ β := by
    rw [← hpartial_eq]
    have h1 := GaloisForLFunctions.HTGeometry.norm_tsum_mul_smoothWeight_sub_partialSum_le_width
      (a := b_t) (N := (V : ℝ)) (H := H) (C := (V : ℝ) ^ (-(1 / 2 : ℝ)))
      hV_pos.le hH_pos (Real.rpow_nonneg hV_pos.le _) fun n hn_lo _ => by
        rw [Nat.floor_natCast] at hn_lo
        have hn1 : 1 ≤ n := by omega
        rw [hb_norm_eq n hn1]
        have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        have hr : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (V : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hV_pos (by exact_mod_cast hn_lo.le) (by norm_num)
        calc |(ArithmeticFunction.moebius n : ℝ)| * (n : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ 1 * (V : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul hμ hr (Real.rpow_nonneg (Nat.cast_nonneg n) _) zero_le_one
          _ = (V : ℝ) ^ (-(1 / 2 : ℝ)) := one_mul _
    refine h1.trans ?_
    have hH1 : H + 1 ≤ 2 * H := by linarith
    calc (H + 1) * (V : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (2 * H) * (V : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hH1 (Real.rpow_nonneg hV_pos.le _)
      _ = 2 * ((V : ℝ) ^ ((1 / 2 : ℝ) + β) * (V : ℝ) ^ (-(1 / 2 : ℝ))) := by
          dsimp only [H]; ring
      _ = 2 * (V : ℝ) ^ β := by
          rw [← Real.rpow_add hV_pos]; congr 2; ring
  -- Shifted smooth-Perron contour integral for `b_t` from `Re w = 2` to `Re w = c = β + δ`.
  let F_t : ℂ → ℂ := fun w => _root_.RHTower.invZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w)
  have hFt_mem : ∀ w ∈ GaloisForLFunctions.HTGeometry.verticalStrip c 2,
      ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) ∈
        GaloisForLFunctions.HTGeometry.verticalStrip (Θ + δ) (5 / 2) := by
    intro w hw
    constructor
    · simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero]
      dsimp only [Θ, c] at hw ⊢; linarith [hw.1]
    · simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero]
      linarith [hw.2]
  have hFt_diff : DifferentiableOn ℂ F_t (GaloisForLFunctions.HTGeometry.verticalStrip c 2) :=
    hIdiff.comp ((differentiableAt_const _).add differentiableAt_id |> fun _ =>
      (differentiable_const _).add differentiable_id |>.differentiableOn) hFt_mem
  set K_t : ℝ := Kb * (2 + |t|) ^ a₁
  have hKt_nn : 0 ≤ K_t := by dsimp only [K_t]; positivity
  have hFt_bd : ∀ w ∈ GaloisForLFunctions.HTGeometry.verticalStrip c 2,
      ‖F_t w‖ ≤ K_t * (2 + |w.im|) ^ a₁ := by
    intro w hw
    have hbase := hIbd _ (hFt_mem w hw)
    have him_eq : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w).im = t + w.im := by simp
    rw [him_eq] at hbase
    have hsub_mult : 2 + |t + w.im| ≤ (2 + |t|) * (2 + |w.im|) := by
      have htri : |t + w.im| ≤ |t| + |w.im| := abs_add_le t w.im
      nlinarith [abs_nonneg t, abs_nonneg w.im]
    calc ‖F_t w‖
        ≤ Kb * (2 + |t + w.im|) ^ a₁ := hbase
      _ ≤ Kb * ((2 + |t|) * (2 + |w.im|)) ^ a₁ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hsub_mult ha₁.le) hKb
      _ = K_t * (2 + |w.im|) ^ a₁ := by
          dsimp only [K_t]
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hperron_shift :
      (2 * Real.pi : ℝ) •
        (∑' n : ℕ,
          b_t n * ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)) =
        ∫ y : ℝ,
          F_t ((c : ℂ) + (y : ℝ) * Complex.I) *
            mellin (fun x : ℝ =>
              ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H x : ℝ) : ℂ))
              ((c : ℂ) + (y : ℝ) * Complex.I) := by
    rw [GaloisForLFunctions.HTGeometry.tsum_mul_smoothWeight_eq_integral
      hb_le1 hb0 hV_pos hH_pos (σ := 2) (by norm_num)]
    have hline2 : ∀ y : ℝ,
        (∑' n : ℕ, b_t n * (n : ℂ) ^ (-((2 : ℂ) + (y : ℝ) * Complex.I))) =
          F_t ((2 : ℂ) + (y : ℝ) * Complex.I) := by
      intro y
      set s_y : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℝ) * Complex.I)
      have hs_re : 1 < s_y.re := by simp [s_y]; norm_num
      dsimp only [F_t]
      rw [← _root_.RHTower.Sieve.tsum_moebius_cpow_eq_invZeta hs_re]
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hb0]
      · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        dsimp only [b_t, s_y]
        rw [if_neg hn.ne', mul_assoc, ← Complex.cpow_add _ _ hn0]
        congr 2; ring
    simp_rw [hline2]
    exact GaloisForLFunctions.HTGeometry.integral_mul_mellin_smoothWeight_shift
      hV_pos hH_pos hc_pos hc_le2 hFt_diff hKt_nn ha₁.le hFt_bd
  have hFt_line : ∀ y : ℝ,
      ‖F_t ((c : ℂ) + (y : ℝ) * Complex.I)‖ ≤ K_t * (2 + |y|) ^ a₁ := by
    intro y
    have h := hFt_bd ((c : ℂ) + (y : ℝ) * Complex.I)
      (GaloisForLFunctions.HTGeometry.line_mem_verticalStrip le_rfl hc_le2 y)
    simpa using h
  have hFt_int : Integrable (fun y : ℝ =>
      F_t ((c : ℂ) + (y : ℝ) * Complex.I) *
        mellin (fun x : ℝ =>
          ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H x : ℝ) : ℂ))
          ((c : ℂ) + (y : ℝ) * Complex.I)) :=
    GaloisForLFunctions.HTGeometry.integrable_mul_mellin_smoothWeight_line
      hV_pos hH_pos hc_pos hFt_diff.continuousOn hKt_nn ha₁.le hFt_bd le_rfl hc_le2
  have hmellin_bd := hmass (V : ℝ) H c a₁ q K_t hV_pos hH_pos hc_pos ha₁.le ha₁_lt_q hq_le1
    hKt_nn F_t hFt_line hFt_int
  have hVH_c : ((V : ℝ) + H) ^ c ≤ 2 ^ c * (V : ℝ) ^ (c + q) := by
    calc ((V : ℝ) + H) ^ c
        ≤ (2 * (V : ℝ)) ^ c :=
          Real.rpow_le_rpow (by positivity) (by linarith) hc_pos.le
      _ = 2 ^ c * (V : ℝ) ^ c := Real.mul_rpow (by norm_num) hV_pos.le
      _ ≤ 2 ^ c * (V : ℝ) ^ (c + q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith [ha₁.le, ha₁_lt_q.le]))
            (by positivity)
  have hVH_ratio : (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c ≤
      2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q) := by
    have hrat : ((V : ℝ) + H) / H ≤ 2 * (V : ℝ) ^ (1 / 2 - β) := by
      calc ((V : ℝ) + H) / H
          ≤ (2 * (V : ℝ)) / H := div_le_div_of_nonneg_right (by linarith) hH_pos.le
        _ = 2 * ((V : ℝ) ^ (1 : ℝ) / (V : ℝ) ^ ((1 / 2 : ℝ) + β)) := by
            dsimp only [H]; rw [Real.rpow_one]; ring
        _ = 2 * (V : ℝ) ^ (1 / 2 - β) := by
            rw [← Real.rpow_sub hV_pos]; congr 2; ring
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have hrat_q : (((V : ℝ) + H) / H) ^ q ≤ 2 ^ q * (V : ℝ) ^ q := by
      calc (((V : ℝ) + H) / H) ^ q
          ≤ (2 * (V : ℝ) ^ (1 / 2 - β)) ^ q :=
            Real.rpow_le_rpow (by positivity) hrat hq_nn
        _ = 2 ^ q * ((V : ℝ) ^ (1 / 2 - β)) ^ q :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hV_pos.le _)
        _ = 2 ^ q * (V : ℝ) ^ ((1 / 2 - β) * q) := by
            rw [← Real.rpow_mul hV_pos.le]
        _ ≤ 2 ^ q * (V : ℝ) ^ q :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hV_ge1 (by nlinarith))
              (by positivity)
    have hVc : ((V : ℝ) + H) ^ c ≤ 2 ^ c * (V : ℝ) ^ c := by
      calc ((V : ℝ) + H) ^ c
          ≤ (2 * (V : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) (by linarith) hc_pos.le
        _ = 2 ^ c * (V : ℝ) ^ c := Real.mul_rpow (by norm_num) hV_pos.le
    calc (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c
        ≤ (2 ^ q * (V : ℝ) ^ q) * (2 ^ c * (V : ℝ) ^ c) :=
          mul_le_mul hrat_q hVc (by positivity) (by positivity)
      _ = 2 ^ q * 2 ^ c * ((V : ℝ) ^ c * (V : ℝ) ^ q) := by ring
      _ = 2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q) := by rw [← Real.rpow_add hV_pos]
  have hsmooth_norm :
      ‖∑' n : ℕ,
          b_t n * ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ ≤
        ((2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
          2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) / (2 * Real.pi)) *
          (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hsmul_norm :
        (2 * Real.pi) *
          ‖∑' n : ℕ, b_t n *
            ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ ≤
          (2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) *
            (V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁ := by
      have h1 : (2 * Real.pi) *
          ‖∑' n : ℕ, b_t n *
            ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ =
          ‖(2 * Real.pi : ℝ) •
            (∑' n : ℕ, b_t n *
              ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hpi_pos.le]
      rw [h1, hperron_shift]
      refine (norm_integral_le_integral_norm _).trans (hmellin_bd.trans ?_)
      have hqa_pos : 0 < q - a₁ := sub_pos.mpr ha₁_lt_q
      have hterm1 :
          2 * (K_t * 3 ^ a₁ * (((V : ℝ) + H) ^ c / c)) ≤
            2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) * (V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁ := by
        have hdiv : ((V : ℝ) + H) ^ c / c ≤ (2 ^ c / c) * (V : ℝ) ^ (c + q) := by
          calc ((V : ℝ) + H) ^ c / c
              ≤ (2 ^ c * (V : ℝ) ^ (c + q)) / c :=
                div_le_div_of_nonneg_right hVH_c hc_pos.le
            _ = (2 ^ c / c) * (V : ℝ) ^ (c + q) := by ring
        dsimp only [K_t]
        calc 2 * (Kb * (2 + |t|) ^ a₁ * 3 ^ a₁ * (((V : ℝ) + H) ^ c / c))
            ≤ 2 * (Kb * (2 + |t|) ^ a₁ * 3 ^ a₁ * ((2 ^ c / c) * (V : ℝ) ^ (c + q))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiv (by positivity)) zero_le_two
          _ = 2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) * (V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁ := by ring
      have hterm2 :
          2 * (K_t * 3 ^ a₁ * (P_q * (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c)) *
              (1 / (q - a₁)) ≤
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁)) *
              (V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁ := by
        dsimp only [K_t]
        have hmul_P : P_q * (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c ≤
            P_q * 2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q) := by
          calc P_q * (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c
              = P_q * ((((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c) := by ring
            _ ≤ P_q * (2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q)) :=
                mul_le_mul_of_nonneg_left hVH_ratio hP_nn
            _ = P_q * 2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q) := by ring
        calc 2 * (Kb * (2 + |t|) ^ a₁ * 3 ^ a₁ *
                (P_q * (((V : ℝ) + H) / H) ^ q * ((V : ℝ) + H) ^ c)) * (1 / (q - a₁))
            ≤ 2 * (Kb * (2 + |t|) ^ a₁ * 3 ^ a₁ *
                (P_q * 2 ^ q * 2 ^ c * (V : ℝ) ^ (c + q))) * (1 / (q - a₁)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hmul_P (by positivity)) zero_le_two)
                (by positivity)
          _ = 2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁)) *
                (V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁ := by ring
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hpi_pos]
    have hV_up : (V : ℝ) ^ (c + q) ≤ (V : ℝ) ^ (β + η) :=
      Real.rpow_le_rpow_of_exponent_le hV_ge1 hc_add_q_le
    have ht_up : (2 + |t|) ^ a₁ ≤ (2 + |t|) ^ a :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 ha₁_le_a
    have hconst_nn : 0 ≤ 2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
        2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁)) := by
      have hqa : 0 < q - a₁ := sub_pos.mpr ha₁_lt_q
      positivity
    calc ‖∑' n : ℕ, b_t n *
            ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ *
            (2 * Real.pi)
        = (2 * Real.pi) * ‖∑' n : ℕ, b_t n *
            ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ :=
          mul_comm _ _
      _ ≤ (2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) *
            ((V : ℝ) ^ (c + q) * (2 + |t|) ^ a₁) := by linarith
      _ ≤ (2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) *
            ((V : ℝ) ^ (β + η) * (2 + |t|) ^ a) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hV_up ht_up (by positivity) (by positivity)) hconst_nn
      _ = (2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) *
            (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by ring
  have hsharp_bd :
      ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff
          (1 / 2 + (t : ℂ) * Complex.I)‖ ≤
        E_mellin * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
    set S_sm : ℂ := ∑' n : ℕ,
      b_t n * ((GaloisForLFunctions.HTGeometry.smoothWeight (V : ℝ) H (n : ℝ) : ℝ) : ℂ)
    set S_sh : ℂ := _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
      GaloisForLFunctions.ArithmeticProduction.sharpCoeff (1 / 2 + (t : ℂ) * Complex.I)
    have htri : ‖S_sh‖ ≤ ‖S_sm‖ + ‖S_sm - S_sh‖ := by
      have : S_sh = S_sm - (S_sm - S_sh) := by ring
      calc ‖S_sh‖ = ‖S_sm - (S_sm - S_sh)‖ := by rw [← this]
        _ ≤ ‖S_sm‖ + ‖S_sm - S_sh‖ := norm_sub_le _ _
    have hwin_up : 2 * (V : ℝ) ^ β ≤ 2 * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
      have h1 : (V : ℝ) ^ β ≤ (V : ℝ) ^ (β + η) :=
        Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith)
      have h2 : (1 : ℝ) ≤ (2 + |t|) ^ a := Real.one_le_rpow ht_ge1 ha0.le
      calc 2 * (V : ℝ) ^ β
          ≤ 2 * (V : ℝ) ^ (β + η) * 1 := by linarith
        _ ≤ 2 * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ‖S_sh‖
        ≤ ‖S_sm‖ + ‖S_sm - S_sh‖ := htri
      _ ≤ ((2 * (Kb * 3 ^ a₁ * (2 ^ c / c)) +
            2 * (Kb * 3 ^ a₁ * (P_q * 2 ^ q * 2 ^ c)) * (1 / (q - a₁))) / (2 * Real.pi)) *
            (V : ℝ) ^ (β + η) * (2 + |t|) ^ a +
          2 * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a :=
          add_le_add hsmooth_norm (hwin_err.trans hwin_up)
      _ = E_mellin * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by dsimp only [E_mellin]; ring
  -- 2. Add the two post-cutoff octaves `(V, 4 V]` and `(8 V, 32 V]` for `jetClearedMoebius V`.
  obtain ⟨hH1_ge1, hH2_ge1, _, _, _⟩ := ReflectedVaughan.jetClearedOctaveSeparation hV1
  obtain ⟨hc1_bd, hc2_bd⟩ := hoct_bd V hV1
  have hjet_split :
      _root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
          (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I) =
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff
            (1 / 2 + (t : ℂ) * Complex.I) +
          ∑ d ∈ Finset.Icc (V + 1) (32 * V),
            (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
              (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    unfold _root_.RHTower.realDirichletPoly
    have hu : Finset.Icc 1 (32 * V) = Finset.Icc 1 V ∪ Finset.Icc (V + 1) (32 * V) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 V) (Finset.Icc (V + 1) (32 * V)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
    have hμ : ReflectedVaughan.jetClearedMoebius V d =
        GaloisForLFunctions.ArithmeticProduction.sharpCoeff d := by
      change (if d = 0 then 0 else if d ≤ V then (ArithmeticFunction.moebius d : ℝ) else _) = _
      rw [if_neg (by omega), if_pos hdV]; rfl
    rw [hμ]
  have hoct_term_le : ∀ d ∈ Finset.Icc (V + 1) (32 * V),
      ‖(ReflectedVaughan.jetClearedMoebius V d : ℂ) *
          (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C_oct * (V : ℝ) ^ (β - 1 + η) := by
    intro d hd
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpow_d : ‖(d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (V : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : ‖(d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ =
          (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simpa using GaloisForLFunctions.HTGeometry.norm_natCast_cpow_neg_line
          hd_pos (1 / 2 : ℝ) t
      rw [h1]
      exact Real.rpow_le_rpow_of_nonpos hV_pos (by exact_mod_cast (show V ≤ d by omega))
        (by norm_num)
    have hcoeff_d : |ReflectedVaughan.jetClearedMoebius V d| ≤
        C_oct * (V : ℝ) ^ (β - 1 / 2 + η) := by
      change |if d = 0 then 0 else if d ≤ V then _ else if d ≤ 4 * V then _
        else if 8 * V < d ∧ d ≤ 32 * V then _ else 0| ≤ _
      rw [if_neg (by omega : d ≠ 0), if_neg (by omega : ¬ d ≤ V)]
      by_cases hd4 : d ≤ 4 * V
      · rw [if_pos hd4, abs_div, abs_of_pos (by linarith)]
        exact (div_le_self (abs_nonneg _) hH1_ge1).trans hc1_bd
      · rw [if_neg hd4]
        by_cases hd8 : 8 * V < d ∧ d ≤ 32 * V
        · rw [if_pos hd8, abs_div, abs_of_pos (by linarith)]
          exact (div_le_self (abs_nonneg _) hH2_ge1).trans hc2_bd
        · rw [if_neg hd8, abs_zero]
          positivity
    calc |ReflectedVaughan.jetClearedMoebius V d| *
          ‖(d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (C_oct * (V : ℝ) ^ (β - 1 / 2 + η)) * (V : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul hcoeff_d hpow_d (norm_nonneg _) (by positivity)
      _ = C_oct * ((V : ℝ) ^ (β - 1 / 2 + η) * (V : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = C_oct * (V : ℝ) ^ (β - 1 + η) := by
          rw [← Real.rpow_add hV_pos]; congr 2; ring
  have hoct_sum_le :
      ‖∑ d ∈ Finset.Icc (V + 1) (32 * V),
          (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (31 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hoct_term_le).trans ?_)
    rw [Finset.sum_const, Nat.card_Icc,
      show 32 * V + 1 - (V + 1) = 31 * V by omega, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hV_comb : (V : ℝ) * (V : ℝ) ^ (β - 1 + η) = (V : ℝ) ^ (β + η) := by
      nth_rw 1 [← Real.rpow_one (V : ℝ)]
      rw [← Real.rpow_add hV_pos]; congr 1; ring
    have ht_one : (1 : ℝ) ≤ (2 + |t|) ^ a := Real.one_le_rpow ht_ge1 ha0.le
    calc (31 : ℝ) * (V : ℝ) * (C_oct * (V : ℝ) ^ (β - 1 + η))
        = (31 * C_oct) * ((V : ℝ) * (V : ℝ) ^ (β - 1 + η)) * 1 := by ring
      _ = (31 * C_oct) * (V : ℝ) ^ (β + η) * 1 := by rw [hV_comb]
      _ ≤ (31 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a :=
          mul_le_mul_of_nonneg_left ht_one (by positivity)
  -- Adjust `C_out` comparison cleanly? Note `E_mellin + 28 * C_oct + 1` vs `31 * C_oct`: wait!
  -- Wait: `(V, 4 V]` has `3 V` terms and `(8 V, 32 V]` has `24 V` terms (`27 V` nonzero terms total)!
  -- Let's bound `(4 V, 8 V]` by `0` so the sum over `(V, 32 V]` is at most `27 * C_oct`!
  have hoct_sum_tight :
      ‖∑ d ∈ Finset.Icc (V + 1) (32 * V),
          (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
            (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (28 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
    have hu1 : Finset.Icc (V + 1) (32 * V) =
        Finset.Icc (V + 1) (4 * V) ∪ Finset.Icc (4 * V + 1) (32 * V) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hu2 : Finset.Icc (4 * V + 1) (32 * V) =
        Finset.Icc (4 * V + 1) (8 * V) ∪ Finset.Icc (8 * V + 1) (32 * V) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc (V + 1) (4 * V)) (Finset.Icc (4 * V + 1) (32 * V)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc (4 * V + 1) (8 * V)) (Finset.Icc (8 * V + 1) (32 * V)) := by
      rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_union hd2]
    have hmid0 : (∑ d ∈ Finset.Icc (4 * V + 1) (8 * V),
        (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
          (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      have hz0 : ReflectedVaughan.jetClearedMoebius V d = 0 := by
        change (if d = 0 then 0 else if d ≤ V then _ else if d ≤ 4 * V then _
          else if 8 * V < d ∧ d ≤ 32 * V then _ else 0) = 0
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hz0, Complex.ofReal_zero, zero_mul]
    rw [hmid0, zero_add]
    have hlo_le :
        ‖∑ d ∈ Finset.Icc (V + 1) (4 * V),
            (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
              (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          (3 * V : ℕ) • (C_oct * (V : ℝ) ^ (β - 1 + η)) := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : Finset.Icc (V + 1) (4 * V) ⊆ Finset.Icc (V + 1) (32 * V) :=
        Finset.Icc_subset_Icc_right (by omega)
      refine (Finset.sum_le_sum fun d hd => hoct_term_le d (hsub hd)).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show 4 * V + 1 - (V + 1) = 3 * V by omega]
    have hhi_le :
        ‖∑ d ∈ Finset.Icc (8 * V + 1) (32 * V),
            (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
              (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          (24 * V : ℕ) • (C_oct * (V : ℝ) ^ (β - 1 + η)) := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : Finset.Icc (8 * V + 1) (32 * V) ⊆ Finset.Icc (V + 1) (32 * V) :=
        Finset.Icc_subset_Icc_left (by omega)
      refine (Finset.sum_le_sum fun d hd => hoct_term_le d (hsub hd)).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, show 32 * V + 1 - (8 * V + 1) = 24 * V by omega]
    rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hlo_le hhi_le
    have hV_comb : (V : ℝ) * (V : ℝ) ^ (β - 1 + η) = (V : ℝ) ^ (β + η) := by
      nth_rw 1 [← Real.rpow_one (V : ℝ)]
      rw [← Real.rpow_add hV_pos]; congr 1; ring
    have ht_one : (1 : ℝ) ≤ (2 + |t|) ^ a := Real.one_le_rpow ht_ge1 ha0.le
    refine (norm_add_le _ _).trans ((add_le_add hlo_le hhi_le).trans ?_)
    calc (3 : ℝ) * (V : ℝ) * (C_oct * (V : ℝ) ^ (β - 1 + η)) +
          (24 : ℝ) * (V : ℝ) * (C_oct * (V : ℝ) ^ (β - 1 + η))
        = (27 * C_oct) * ((V : ℝ) * (V : ℝ) ^ (β - 1 + η)) * 1 := by ring
      _ = (27 * C_oct) * (V : ℝ) ^ (β + η) * 1 := by rw [hV_comb]
      _ ≤ (28 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
          have h27 : 27 * C_oct ≤ 28 * C_oct := by linarith
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right h27 (Real.rpow_nonneg hV_pos.le _))
            ht_one zero_le_one (by positivity)
  have hbase_nn : 0 ≤ (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by positivity
  refine ⟨?_, ?_⟩
  · calc ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff
            (1 / 2 + (t : ℂ) * Complex.I)‖
        ≤ E_mellin * ((V : ℝ) ^ (β + η) * (2 + |t|) ^ a) := by linarith [hsharp_bd]
      _ ≤ C_out * ((V : ℝ) ^ (β + η) * (2 + |t|) ^ a) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_out]; linarith) hbase_nn
      _ = C_out * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by ring
  · rw [hjet_split]
    calc ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff
            (1 / 2 + (t : ℂ) * Complex.I) +
          ∑ d ∈ Finset.Icc (V + 1) (32 * V),
            (ReflectedVaughan.jetClearedMoebius V d : ℂ) *
              (d : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ E_mellin * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a +
            (28 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a :=
          (norm_add_le _ _).trans (add_le_add hsharp_bd hoct_sum_tight)
      _ ≤ C_out * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by
          have : E_mellin + 28 * C_oct ≤ C_out := by dsimp only [C_out]; linarith
          calc E_mellin * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a +
                (28 * C_oct) * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a
              = (E_mellin + 28 * C_oct) * ((V : ℝ) ^ (β + η) * (2 + |t|) ^ a) := by ring
            _ ≤ C_out * ((V : ℝ) ^ (β + η) * (2 + |t|) ^ a) :=
                mul_le_mul_of_nonneg_right this hbase_nn
            _ = C_out * (V : ℝ) ^ (β + η) * (2 + |t|) ^ a := by ring

/-! ### Part 3: Exact Two-Way Exponent Law for `poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1`, Unconditional `O(V^{3 / 4})` Bound, and `RiemannHypothesis` Equivalence -/

/-- **Exact four-way zero-width equivalence (`0 ≤ β < 1 / 2`):**
`zetaZeroWidth ≤ β` is unconditionally equivalent to `O_η(V^{2 β + η})` bounds on the explicit
integer floor-quotient excess `poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1` (both
uniformly for all `V ≥ 1` and cofinally along `∃ᶠ V in atTop`), and to `O_η(V^{2 β + η})` bounds on
the sharp Möbius sawtooth defect `mollifierDefect (Finset.Icc 1 V) sharpCoeff`. -/
theorem jetClearedMoebius_floorSeries_exponent_equivalences
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2) :
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℕ, 1 ≤ V →
        poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
          C * (V : ℝ) ^ (2 * β + η)) ∧
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∃ᶠ V : ℕ in atTop,
          poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
            C * (V : ℝ) ^ (2 * β + η)) ∧
    (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℕ, 1 ≤ V →
        GaloisForLFunctions.ArithmeticProduction.mollifierDefect (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff ≤
          C * (V : ℝ) ^ (2 * β + η)) := by
  have hzeta_int := integrable_criticalLine_zeta_normSq_mul_rpow
    (κ := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  set I_ζ : ℝ := ∫ t : ℝ,
    ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 * (2 + |t|) ^ (2 * (1 / 8 : ℝ)) /
      (1 / 4 + t ^ 2)
  have hIζ_nn : 0 ≤ I_ζ := MeasureTheory.integral_nonneg fun _ => by positivity
  -- Forward implications from `zetaZeroWidth ≤ β`:
  have h_imp_jet :
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℕ, 1 ≤ V →
          poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
            C * (V : ℝ) ^ (2 * β + η) := by
    intro hw η hη
    have hXi :=
      (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0).mp hw
    obtain ⟨C₁, hC₁_pos, hline⟩ :=
      exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound
        hβ0 hβ_half hXi (η := η / 2) (a := (1 / 8 : ℝ)) (half_pos hη) (by norm_num) (by norm_num)
    refine ⟨(2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ, by positivity, fun V hV1 => ?_⟩
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
    obtain ⟨hpole, _⟩ := ReflectedVaughan.jetClearedMoebius_doubleJet_annihilation hV1
    have hmean_eq :=
      (poleCleared_criticalLine_meanSquare_eq_floorSeries (D := 32 * V) (by omega) hpole).1.symm
    have hS : ∀ n ∈ Finset.Icc 1 (32 * V), 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
    obtain ⟨hfg_int, _⟩ :=
      _root_.RHTower.integrable_and_meanSquare_eq_fractGram hS
        (ReflectedVaughan.jetClearedMoebius V)
    have hlhs_int : Integrable (fun t : ℝ =>
        ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
              (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
          _root_.RHTower.halfPlanePoissonKernel 1 t) := by
      refine (hfg_int.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
    have hpt_le : ∀ t : ℝ,
        ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
              (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
          _root_.RHTower.halfPlanePoissonKernel 1 t ≤
        ((2 * Real.pi)⁻¹ * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η)) *
          (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
            (2 + |t|) ^ (2 * (1 / 8 : ℝ)) / (1 / 4 + t ^ 2)) := by
      intro t
      rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one, norm_mul,
        mul_pow]
      have hD_sq :
          ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
              (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 ≤
            C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hline V t hV1).2 2
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((V : ℝ) ^ (β + η / 2)) 2,
          ← Real.rpow_mul hV_pos.le, ← Real.rpow_natCast ((2 + |t|) ^ (1 / 8 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
      have hmul := mul_le_mul_of_nonneg_left hD_sq
        (by positivity : 0 ≤ (2 * Real.pi)⁻¹ *
          ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2))
      calc (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
              ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
                (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2) *
            ((2 * Real.pi)⁻¹ * (1 / (1 / 4 + t ^ 2)))
          = ((2 * Real.pi)⁻¹ * ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 /
              (1 / 4 + t ^ 2)) *
              ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 (32 * V))
                (ReflectedVaughan.jetClearedMoebius V) (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
            ring
        _ ≤ ((2 * Real.pi)⁻¹ * ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 /
              (1 / 4 + t ^ 2)) *
              (C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ))) := hmul
        _ = ((2 * Real.pi)⁻¹ * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η)) *
              (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                (2 + |t|) ^ (2 * (1 / 8 : ℝ)) / (1 / 4 + t ^ 2)) := by ring
    have hint_mono := MeasureTheory.integral_mono hlhs_int
      (hzeta_int.const_mul ((2 * Real.pi)⁻¹ * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η))) hpt_le
    rw [MeasureTheory.integral_const_mul] at hint_mono
    have hseries_le :
        poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) ≤
          ((2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ) * (V : ℝ) ^ (2 * β + η) := by
      rw [hmean_eq]
      exact hint_mono.trans_eq (by dsimp only [I_ζ]; ring)
    linarith
  have h_imp_sharp :
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℕ, 1 ≤ V →
          GaloisForLFunctions.ArithmeticProduction.mollifierDefect (Finset.Icc 1 V)
            GaloisForLFunctions.ArithmeticProduction.sharpCoeff ≤
            C * (V : ℝ) ^ (2 * β + η) := by
    intro hw η hη
    have hXi :=
      (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0).mp hw
    obtain ⟨C₁, hC₁_pos, hline⟩ :=
      exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound
        hβ0 hβ_half hXi (η := η / 2) (a := (1 / 8 : ℝ)) (half_pos hη) (by norm_num) (by norm_num)
    obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
    refine ⟨2 + 2 * (2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ, by positivity, fun V hV1 => ?_⟩
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
    have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV1
    have hS : ∀ n ∈ Finset.Icc 1 V, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
    rw [← GaloisForLFunctions.ArithmeticProduction.mollifierDefect_eq hS]
    have hlhs_int :=
      GaloisForLFunctions.ArithmeticProduction.integrable_defectLineWeight hS
        GaloisForLFunctions.ArithmeticProduction.sharpCoeff
    have hpt_le : ∀ t : ℝ,
        ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
              GaloisForLFunctions.ArithmeticProduction.sharpCoeff
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2) ≤
          2 * (1 / (1 / 4 + t ^ 2)) +
            (2 * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η)) *
              (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                (2 + |t|) ^ (2 * (1 / 8 : ℝ)) / (1 / 4 + t ^ 2)) := by
      intro t
      set z : ℂ := riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
          GaloisForLFunctions.ArithmeticProduction.sharpCoeff (1 / 2 + (t : ℂ) * Complex.I)
      have h1mz : ‖1 - z‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2 := by
        have htri : ‖1 - z‖ ≤ 1 + ‖z‖ := by
          simpa only [norm_one] using norm_sub_le (1 : ℂ) z
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (1 - ‖z‖)]
      have hD_sq :
          ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
              GaloisForLFunctions.ArithmeticProduction.sharpCoeff
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 ≤
            C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hline V t hV1).1 2
        refine h1.trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((V : ℝ) ^ (β + η / 2)) 2,
          ← Real.rpow_mul hV_pos.le, ← Real.rpow_natCast ((2 + |t|) ^ (1 / 8 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
      have hz_sq : ‖z‖ ^ 2 ≤
          C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) *
            (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
              (2 + |t|) ^ (2 * (1 / 8 : ℝ))) := by
        dsimp only [z]; rw [norm_mul, mul_pow]
        calc ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
              ‖_root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
                GaloisForLFunctions.ArithmeticProduction.sharpCoeff
                (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2
            ≤ ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                (C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) * (2 + |t|) ^ (2 * (1 / 8 : ℝ))) :=
              mul_le_mul_of_nonneg_left hD_sq (sq_nonneg _)
          _ = _ := by ring
      calc ‖1 - z‖ ^ 2 / (1 / 4 + t ^ 2)
          ≤ (2 + 2 * ‖z‖ ^ 2) / (1 / 4 + t ^ 2) :=
            div_le_div_of_nonneg_right h1mz (by positivity)
        _ = 2 * (1 / (1 / 4 + t ^ 2)) + 2 * (‖z‖ ^ 2 / (1 / 4 + t ^ 2)) := by ring
        _ ≤ 2 * (1 / (1 / 4 + t ^ 2)) +
              2 * ((C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) *
                (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
                  (2 + |t|) ^ (2 * (1 / 8 : ℝ)))) / (1 / 4 + t ^ 2)) :=
            add_le_add_left
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hz_sq (by positivity)) zero_le_two) _
        _ = _ := by ring
    have hrhs_int :=
      (hw_int.const_mul 2).add (hzeta_int.const_mul (2 * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η)))
    have hint_mono := MeasureTheory.integral_mono hlhs_int hrhs_int hpt_le
    rw [MeasureTheory.integral_add (hw_int.const_mul 2) (hzeta_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hint_mono
    have hmul_pi := mul_le_mul_of_nonneg_left hint_mono (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    have h1_le_Vpow : (1 : ℝ) ≤ (V : ℝ) ^ (2 * β + η) :=
      Real.one_le_rpow hV_ge1 (by linarith)
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    calc (2 * Real.pi)⁻¹ *
          ∫ t : ℝ, ‖1 - riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 V)
              GaloisForLFunctions.ArithmeticProduction.sharpCoeff
              (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)
        ≤ (2 * Real.pi)⁻¹ * (2 * (2 * Real.pi) +
            2 * C₁ ^ 2 * (V : ℝ) ^ (2 * β + η) * I_ζ) := hmul_pi
      _ = 2 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) +
            2 * (2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ * (V : ℝ) ^ (2 * β + η) := by ring
      _ = 2 * 1 + 2 * (2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ * (V : ℝ) ^ (2 * β + η) := by
          rw [inv_mul_cancel₀ hpi_ne]
      _ ≤ 2 * (V : ℝ) ^ (2 * β + η) +
            2 * (2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ * (V : ℝ) ^ (2 * β + η) := by
          linarith
      _ = (2 + 2 * (2 * Real.pi)⁻¹ * C₁ ^ 2 * I_ζ) * (V : ℝ) ^ (2 * β + η) := by ring
  -- Reverse implication from sparse `∃ᶠ V in atTop` bound on `jetClearedMoebius`:
  have h_rev_jet :
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∃ᶠ V : ℕ in atTop,
          poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
            C * (V : ℝ) ^ (2 * β + η)) →
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ β := by
    intro hfreq_all
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0]
    intro ρ hρ
    by_contra hlt
    push Not at hlt
    have hz : riemannZeta ρ = 0 :=
      (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp hρ).1
    have hρ1 : ρ.re < 1 := by
      by_contra h1
      exact _root_.RHTower.xi_ne_zero_of_one_le_re (not_lt.mp h1) hρ
    have hρ0 : 1 / 2 < ρ.re := by linarith
    set η : ℝ := ρ.re - (1 / 2 + β)
    have hη0 : 0 < η := by dsimp only [η]; linarith
    obtain ⟨C, _, hfreq⟩ := hfreq_all η hη0
    have hρne : ρ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hρ0; norm_num at hρ0
    set c₀ : ℝ := (2 * ρ.re - 1) / ‖ρ‖ ^ 2
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      have : 0 < 2 * ρ.re - 1 := by linarith
      have : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
      positivity
    have hbig : ∀ᶠ V : ℕ in atTop, 1 ≤ V ∧ C < c₀ * (V : ℝ) ^ η := by
      refine (eventually_ge_atTop 1).and ?_
      have htend : Tendsto (fun V : ℕ => c₀ * (V : ℝ) ^ η) atTop atTop :=
        ((tendsto_rpow_atTop hη0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₀_pos
      exact htend.eventually_gt_atTop C
    obtain ⟨V, hV_ub, hV1, hV_gt⟩ := (hfreq.and_eventually hbig).exists
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV1
    obtain ⟨hpole, _⟩ := ReflectedVaughan.jetClearedMoebius_doubleJet_annihilation hV1
    have hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V →
        ReflectedVaughan.jetClearedMoebius V d = (ArithmeticFunction.moebius d : ℝ) := by
      intro d hd1 hdV
      change (if d = 0 then 0 else if d ≤ V then (ArithmeticFunction.moebius d : ℝ) else _) = _
      rw [if_neg (by omega), if_pos hdV]
    have hfl :=
      (poleCleared_moebiusPrefix_offLine_zero_floor hV1 (show V ≤ 32 * V by omega) hpole hmoeb
        hρ0 hρ1 hz).2
    have hexp_eq : 2 * ρ.re - 1 = (2 * β + η) + η := by dsimp only [η]; ring
    have hrpow : (V : ℝ) ^ (2 * ρ.re - 1) = (V : ℝ) ^ (2 * β + η) * (V : ℝ) ^ η := by
      rw [hexp_eq, Real.rpow_add hV_pos]
    have hbase_pos : 0 < (V : ℝ) ^ (2 * β + η) := Real.rpow_pos_of_pos hV_pos _
    have hcontra : C * (V : ℝ) ^ (2 * β + η) < c₀ * (V : ℝ) ^ (2 * ρ.re - 1) := by
      rw [hrpow,
        show c₀ * ((V : ℝ) ^ (2 * β + η) * (V : ℝ) ^ η) =
          (c₀ * (V : ℝ) ^ η) * (V : ℝ) ^ (2 * β + η) by ring]
      exact mul_lt_mul_of_pos_right hV_gt hbase_pos
    dsimp only [c₀] at hcontra
    linarith
  refine ⟨⟨h_imp_jet, fun hall => h_rev_jet fun η hη => ?_⟩,
    ⟨fun hw η hη => ?_, h_rev_jet⟩,
    ⟨h_imp_sharp, fun hsharp => ?_⟩⟩
  · obtain ⟨C, hC0, hC⟩ := hall η hη
    exact ⟨C, hC0, ((eventually_ge_atTop 1).mono hC).frequently⟩
  · obtain ⟨C, hC0, hC⟩ := h_imp_jet hw η hη
    exact ⟨C, hC0, ((eventually_ge_atTop 1).mono hC).frequently⟩
  · rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_xiZeroHalfPlaneBound hβ0]
    refine GaloisForLFunctions.ArithmeticProduction.xiZeroHalfPlaneBound_of_frequently_sharpDefect_le
      hβ0 fun η hη => ?_
    obtain ⟨C, hC0, hC⟩ := hsharp η hη
    exact ⟨C, hC0, ((eventually_ge_atTop 1).mono hC).frequently⟩

/-- **Unconditional sub-linear `O(V^{3 / 4})` floor-quotient excess bound:**
there exists an unconditional constant `C > 0` such that for every `V ≥ 1`,
`poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1 ≤ C * V^{3 / 4}`
(beating the trivial `O(V)` bound unconditionally by `V^{1 / 4}`). -/
theorem unconditional_jetClearedMoebius_floorSeries_sub_three_quarters :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℕ, 1 ≤ V →
      poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
        C * (V : ℝ) ^ ((3 : ℝ) / 4) := by
  have hw_le : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
        (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have hsup := ReflectedVaughan.zeroReSup_le_69993_div_80000
    linarith
  have hiff :=
    (jetClearedMoebius_floorSeries_exponent_equivalences
      (β := (29993 / 80000 : ℝ)) (by norm_num) (by norm_num)).1
  obtain ⟨C₀, hC₀_nn, hbd⟩ := hiff.mp hw_le (7 / 40000 : ℝ) (by norm_num)
  refine ⟨C₀ + 1, by positivity, fun V hV1 => ?_⟩
  have hexp : 2 * (29993 / 80000 : ℝ) + (7 / 40000 : ℝ) = (3 : ℝ) / 4 := by norm_num
  have h1 := hbd V hV1
  rw [hexp] at h1
  have hrpow_nn : 0 ≤ (V : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg V) _
  nlinarith

/-- **Pure explicit integer floor-quotient `RiemannHypothesis` equivalence:**
`RiemannHypothesis` holds if and only if the explicit `ζ`-free integer floor-quotient excess
`poleClearedFloorSeries (32 * V) (jetClearedMoebius V) - 1` grows subpolynomially `O_η(V^η)` for
every `η > 0` (either uniformly for all `V ≥ 1` or cofinally along a single sparse sequence
`∃ᶠ V in atTop`). -/
theorem riemannHypothesis_iff_jetClearedMoebius_floorSeries_subpolynomial :
    (RiemannHypothesis ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℕ, 1 ≤ V →
        poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
          C * (V : ℝ) ^ η) ∧
    (RiemannHypothesis ↔
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∃ᶠ V : ℕ in atTop,
          poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) - 1 ≤
            C * (V : ℝ) ^ η) := by
  have hw_nn := GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
  have hrh_iff : RiemannHypothesis ↔
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ 0 := by
    rw [GaloisForLFunctions.SquareRootThreshold.riemannHypothesis_iff_zetaZeroWidth_eq_zero]
    exact ⟨fun h => by linarith, fun h => le_antisymm h hw_nn⟩
  obtain ⟨h1, h2, _⟩ :=
    jetClearedMoebius_floorSeries_exponent_equivalences (β := 0) le_rfl (by norm_num)
  simp only [mul_zero, zero_add] at h1 h2
  exact ⟨hrh_iff.trans h1, hrh_iff.trans h2⟩

#print axioms poleCleared_mollifierDefect_and_crossCorrelation_eq
#print axioms poleCleared_moebiusPrefix_offLine_zero_floor
#print axioms integrable_criticalLine_zeta_normSq_mul_rpow
#print axioms exists_criticalLine_moebius_and_jetCleared_bound_of_xiZeroHalfPlaneBound
#print axioms jetClearedMoebius_floorSeries_exponent_equivalences
#print axioms unconditional_jetClearedMoebius_floorSeries_sub_three_quarters
#print axioms riemannHypothesis_iff_jetClearedMoebius_floorSeries_subpolynomial

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
