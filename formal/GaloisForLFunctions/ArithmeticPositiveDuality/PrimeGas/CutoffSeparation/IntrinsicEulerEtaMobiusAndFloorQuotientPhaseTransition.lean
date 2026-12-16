import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.MollifiedAlignedCutoffMargin
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.LiouvilleSquareSieveAndMultiScaleEuler
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation
import GaloisForLFunctions.MultiscaleMollifiedZetaField.TheZerosOfTheMollifierCondense

/-!
# Intrinsic Euler–Eta Möbius Hyperbola Sieve, Pure Dyadic-Rational Power Saving, and the All-Strip Floor-Quotient Phase Transition

This module couples pre-truncation Dirichlet convolution `dirichletSurgPoly D c` directly to the
pole-free dyadic-rational Euler–Knopp partial sums `eulerEtaPartialSum (X / d) M w` at arbitrary
integer cutoffs `X : ℕ`:

1. **Exact all-complex three-part decomposition, `[3, D]` sub-horizon annihilation, and dual
   floor-quotient hyperbola representations (`convolvedEulerEta`, `alternatingHighDivisorTail`,
   `eulerEtaBoundaryTaper`, `convolvedEulerEta_eq_sub_highDivisor_add_taper`,
   `sum_moebius_lowDivisors_altPartialSum_eq`, `norm_eulerEtaBoundaryTaper_le`,
   `alternatingHighDivisorTail_eq_quotient_prefix_and_blocks`)**:
   - Because `dqptAltPartialSum w N = ∑_{q=1}^N (-1)^{q-1} q^{-w}` is already pole-free at `w = 1`,
     `convolvedEulerEta D moebiusReal M X w` decomposes identically across all `w ∈ ℂ` (`2 ≤ D ≤ X`)
     into `(1 - 2^{1 - w}) - alternatingHighDivisorTail D X w + eulerEtaBoundaryTaper D M X w`,
     with no auxiliary radix alignment `X = C^{2K}`, no continuous pole term `N^{1 - w} / (w - 1)`,
     no Bernoulli boundary terms, and no `2^{M D}`-point `multiStrideEuler` horizon stretch.
   - On `1 ≤ n ≤ X`, every integer `3 ≤ n ≤ D` cancels identically (`a_D^{eta}(1) = 1`,
     `a_D^{eta}(2) = -2`, `a_D^{eta}(n) = 0` on `3 ≤ n ≤ D`), while `eulerEtaBoundaryTaper D M X w`
     is supported purely on `d (⌊X / d⌋ + r) > X` (`1 ≤ d ≤ D`, `1 ≤ r ≤ M`) and satisfies
     `‖eulerEtaBoundaryTaper D M X w‖ ≤ D · M · X^{-Re w}` across `Re w ≥ 0`, `X ≥ 1`.
   - `alternatingHighDivisorTail D X w` rewrites both as alternating quotient-prefix Möbius sums and
     as disjoint constant-quotient (`⌊X / d⌋ = q`) incomplete Möbius blocks over
     `1 ≤ q ≤ ⌊X / (D + 1)⌋`.

2. **`|ζ|`-free, `‖Q‖`-free arbitrary-order and oversampled linear-height exponential thresholds
   (`norm_convolvedEulerEta_sub_eta_mul_le`, `norm_convolvedEulerEta_le_zeroThreshold_of_zeta_eq_zero`,
   `convolvedEulerEtaZeroThreshold_le_rpow`, `convolvedEulerEtaZeroThreshold_oversampled_le`)**:
   - Without any `2 D ≤ X` restriction, Euclidean division `X / d < ⌊X / d⌋ + 1` bounds
     `convolvedEulerEtaZeroThreshold D c M X w` across `Re w > 0` (`X ≥ 1`, `|c| ≤ 1`, `M ≥ 1`) by
     `(3 / 2^{M + 1}) (∏_{m=0}^M ‖w + m‖) D^{M + 1} X^{-Re w - M}`.
   - Under oversampled linear-height scaling `K (2 M + 1) D ≤ X` (`K ≥ 1`, `M ≥ 10`, `|Im w| ≤ M`,
     `0 < Re w ≤ 1`), `convolvedEulerEtaZeroThreshold D c M X w ≤ 3 D / (K^M · 2^{M / 2})`.

3. **Master all-strip asymptotic and `0`-vs.-`(1 - 2^{1 - w})` phase transition of
   `alternatingHighDivisorTail` (`norm_alternatingHighDivisorTail_sub_mollifierDefect_le`,
   `tendsto_alternatingHighDivisorTail_of_zeta_eq_zero`,
   `tendsto_alternatingHighDivisorTail_zero_of_abscissa_lt`)**:
   - Along **every** schedule `2 ≤ D(X) ≤ X^α` with `α < Re w` across **all** `0 < Re w < 1`
     (left strip, critical line, and right strip alike), `ζ(w) = 0` forces
     `alternatingHighDivisorTail (D X) X w → 1 - 2^{1 - w} ≠ 0`, whereas right of
     `1 / 2 + zetaZeroWidth` (`D(X) → ∞`, `D(X) ≤ X^α`, `α < Re w < 1`),
     `alternatingHighDivisorTail (D X) X w → 0`.

4. **Pure dyadic-rational high-ordinate Möbius power saving and three-way Stage-3
   `RiemannHypothesis` equivalence (`moebius_powerSaving_quarterHeight_convolvedEulerEta_margin`,
   `rh_iff_eulerEtaMobius_and_floorQuotient_sub_69993_above_184`)**:
   - Across `1 / 2 < σ ≤ 69993 / 80000`, `U ≥ exp 100`, `[T₁, T₂] ⊂ (U / 4, U / 2)`,
     `D = ⌊U^{1 / 4}⌋₊`, `M = ⌈U / 2⌉₊`, outside `badSet`, every `σ`-independent integer cutoff
     `X ≥ 2 (2 M + 1) D` (`≍ 2 U^{5 / 4}`) achieves `Θ_EE ≤ 1 / 300` and
     `Θ_EE + 1 / 50 ≤ 1 / 30 ≤ ‖convolvedEulerEta D moebiusReal M X (σ + i t)‖`.
   - On `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`, `RiemannHypothesis` is unconditionally
     equivalent both to pointwise `convolvedEulerEta` domination and to parameter-free vanishing
     `alternatingHighDivisorTail (Nat.sqrt X) X w → 0` as `X → ∞`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Definitions and Exact All-Complex Three-Part Decomposition -/

/-- Pre-truncation Dirichlet convolution of `c(d) d^{-w}` (`1 ≤ d ≤ D`) against the pole-free
dyadic-rational Euler–Knopp partial sum `eulerEtaPartialSum (X / d) M w`. -/
def convolvedEulerEta (D : ℕ) (c : ℕ → ℝ) (M X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, (c d : ℂ) * (d : ℂ) ^ (-w) * eulerEtaPartialSum (X / d) M w

/-- Explicit `|ζ|`-free, `‖Q‖`-free zero threshold for `convolvedEulerEta`. -/
def convolvedEulerEtaZeroThreshold (D : ℕ) (c : ℕ → ℝ) (M X : ℕ) (w : ℂ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, |c d| * (d : ℝ) ^ (-w.re) * eulerEtaTailBound (X / d) M w

/-- Unaveraged alternating high-divisor hyperbola tail
`∑_{D < d ≤ X} μ(d) d^{-w} S_{⌊X / d⌋}(w)`. -/
def alternatingHighDivisorTail (D X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc (D + 1) X,
    (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)

/-- Boundary taper difference on `1 ≤ d ≤ D`, supported purely on frequencies
`d (⌊X / d⌋ + r) > X` (`1 ≤ r ≤ M`). -/
def eulerEtaBoundaryTaper (D M X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D,
    (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
      (eulerEtaPartialSum (X / d) M w - _root_.RHTower.DQPT.dqptAltPartialSum w (X / d))

/-- Truncated Möbius–eta Dirichlet coefficient `a_D^{eta}(n) = ∑_{d ∣ n, d ≤ D} μ(d) (-1)^{n/d - 1}`. -/
def etaMoebiusSurgWeight (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ D), moebiusReal d * (-1 : ℝ) ^ (n / d - 1)

private lemma abs_moebiusReal_le_one (d : ℕ) : |moebiusReal d| ≤ 1 := by
  unfold moebiusReal
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma ofReal_moebiusReal (d : ℕ) :
    (moebiusReal d : ℂ) = (ArithmeticFunction.moebius d : ℂ) := by
  unfold moebiusReal
  exact Complex.ofReal_intCast (ArithmeticFunction.moebius d)

/-- **Exact all-complex three-part decomposition of `convolvedEulerEta D moebiusReal M X w`:**
for every `X ≥ 2`, `D ≤ X`, `M : ℕ`, and `w ∈ ℂ` (no half-plane restriction),
`convolvedEulerEta D moebiusReal M X w` equals `(1 - 2^{1 - w}) - alternatingHighDivisorTail D X w + eulerEtaBoundaryTaper D M X w`. -/
theorem convolvedEulerEta_eq_sub_highDivisor_add_taper
    {D X : ℕ} (hX : 2 ≤ X) (hDX : D ≤ X) (M : ℕ) (w : ℂ) :
    convolvedEulerEta D moebiusReal M X w =
      (1 - (2 : ℂ) ^ (1 - w)) - alternatingHighDivisorTail D X w +
        eulerEtaBoundaryTaper D M X w := by
  have hfull := sum_moebius_mul_dqptAltPartialSum_eq_one_sub_two_cpow hX w
  have hunion : Finset.Icc 1 D ∪ Finset.Icc (D + 1) X = Finset.Icc 1 X := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) X) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have := (Finset.mem_Icc.mp hd1).2
    have := (Finset.mem_Icc.mp hd2).1
    omega
  have hcast :
      (∑ d ∈ Finset.Icc 1 X,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) =
        1 - (2 : ℂ) ^ (1 - w) := by
    simpa only [ofReal_moebiusReal] using hfull
  rw [← hunion, Finset.sum_union hdisj] at hcast
  unfold convolvedEulerEta alternatingHighDivisorTail eulerEtaBoundaryTaper
  have hlow :
      (∑ d ∈ Finset.Icc 1 D,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * eulerEtaPartialSum (X / d) M w) =
        (∑ d ∈ Finset.Icc 1 D,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) +
          ∑ d ∈ Finset.Icc 1 D,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              (eulerEtaPartialSum (X / d) M w -
                _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hlow]
  linear_combination hcast

/-! ### Part 2: Sub-Horizon `[3, D]` Annihilation, Boundary-Taper Bound, and Floor-Quotient Identities -/

private lemma dqptAltPartialSum_eq_Icc (N : ℕ) (w : ℂ) :
    _root_.RHTower.DQPT.dqptAltPartialSum w N =
      ∑ q ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (q - 1) * (q : ℂ) ^ (-w) := by
  unfold _root_.RHTower.DQPT.dqptAltPartialSum _root_.RHTower.DQPT.dqptRp
  refine Finset.sum_nbij' (fun k => k + 1) (fun q => q - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro q hq; obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq; exact Finset.mem_range.mpr (by omega)
  · intro _ _; omega
  · intro q hq; have := (Finset.mem_Icc.mp hq).1; omega
  · intro k _
    simp only [Nat.add_sub_cancel]
    congr 2; push_cast; ring

private lemma eulerEtaPartialSum_sub_dqptAltPartialSum (N M : ℕ) (w : ℂ) :
    eulerEtaPartialSum N M w - _root_.RHTower.DQPT.dqptAltPartialSum w N =
      ∑ r ∈ Finset.Icc 1 M,
        (eulerEtaSign N M (N + r) : ℂ) * ((N + r : ℕ) : ℂ) ^ (-w) := by
  unfold eulerEtaPartialSum
  have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + M) = Finset.Icc 1 (N + M) := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + M)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have := (Finset.mem_Icc.mp hn1).2
    have := (Finset.mem_Icc.mp hn2).1
    omega
  rw [← hunion, Finset.sum_union hdisj, dqptAltPartialSum_eq_Icc]
  have hhead :
      (∑ n ∈ Finset.Icc 1 N, (eulerEtaSign N M n : ℂ) * (n : ℂ) ^ (-w)) =
        ∑ q ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (q - 1) * (q : ℂ) ^ (-w) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
    rw [(eulerEtaSign_properties N M).1 q hq1 hqN]
    push_cast; rfl
  rw [hhead, add_sub_cancel_left]
  refine Finset.sum_nbij' (fun n => n - N) (fun r => N + r) ?_ ?_ ?_ ?_ ?_
  · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r hr; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro n hn; have := (Finset.mem_Icc.mp hn).1; omega
  · intro _ _; omega
  · intro n hn
    have hlo := (Finset.mem_Icc.mp hn).1
    rw [show N + (n - N) = n by omega]

/-- **Universal `D · M · X^{-Re w}` bound on `eulerEtaBoundaryTaper`:**
every summand of `eulerEtaBoundaryTaper D M X w` occurs at integer frequency `d (⌊X / d⌋ + r) > X`
(`1 ≤ d ≤ D`, `1 ≤ r ≤ M`), so `‖eulerEtaBoundaryTaper D M X w‖ ≤ D · M · X^{-Re w}` for all
`D, M : ℕ`, `1 ≤ X`, and `0 ≤ Re w`. -/
theorem norm_eulerEtaBoundaryTaper_le (D M : ℕ) {X : ℕ} (hX : 1 ≤ X)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖eulerEtaBoundaryTaper D M X w‖ ≤ (D : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  unfold eulerEtaBoundaryTaper
  refine (norm_sum_le _ _).trans ?_
  calc (∑ d ∈ Finset.Icc 1 D,
          ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            (eulerEtaPartialSum (X / d) M w -
              _root_.RHTower.DQPT.dqptAltPartialSum w (X / d))‖)
      ≤ ∑ _d ∈ Finset.Icc 1 D, (M : ℝ) * (X : ℝ) ^ (-w.re) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        rw [eulerEtaPartialSum_sub_dqptAltPartialSum, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        have hsum_r :
            ‖∑ r ∈ Finset.Icc 1 M,
                (eulerEtaSign (X / d) M (X / d + r) : ℂ) *
                  ((X / d + r : ℕ) : ℂ) ^ (-w)‖ ≤
              ∑ _r ∈ Finset.Icc 1 M, (d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have hqr_pos : (0 : ℝ) < ((X / d + r : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.add_pos_right (X / d) hr1)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show ((X / d + r : ℕ) : ℂ) = (((X / d + r : ℕ) : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hqr_pos, Complex.neg_re]
          have hgt : X < d * (X / d + r) := by
            have hdiv := Nat.div_add_mod X d
            have hmod : X % d < d := Nat.mod_lt X hd1
            have h1 : d * (X / d + 1) ≤ d * (X / d + r) :=
              Nat.mul_le_mul_left d (Nat.add_le_add_left hr1 (X / d))
            rw [Nat.mul_add, mul_one] at h1
            omega
          have hprod_ge : (X : ℝ) ≤ (d : ℝ) * ((X / d + r : ℕ) : ℝ) := by
            exact_mod_cast hgt.le
          have hrpow_le :
              ((d : ℝ) * ((X / d + r : ℕ) : ℝ)) ^ (-w.re) ≤ (X : ℝ) ^ (-w.re) :=
            Real.rpow_le_rpow_of_nonpos hX_pos hprod_ge (by linarith)
          rw [Real.mul_rpow hd_pos.le hqr_pos.le] at hrpow_le
          have hqr_le : ((X / d + r : ℕ) : ℝ) ^ (-w.re) ≤ (d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by
            calc ((X / d + r : ℕ) : ℝ) ^ (-w.re)
                = (d : ℝ) ^ w.re * ((d : ℝ) ^ (-w.re) * ((X / d + r : ℕ) : ℝ) ^ (-w.re)) := by
                  rw [← mul_assoc, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul]
              _ ≤ (d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) :=
                  mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hd_pos.le _)
          calc |eulerEtaSign (X / d) M (X / d + r)| * ((X / d + r : ℕ) : ℝ) ^ (-w.re)
              ≤ 1 * ((d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re)) :=
                mul_le_mul ((eulerEtaSign_properties (X / d) M).2.2 _) hqr_le
                  (Real.rpow_nonneg hqr_pos.le _) zero_le_one
            _ = (d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := one_mul _
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_r
        calc |moebiusReal d| * (d : ℝ) ^ (-w.re) *
              ‖∑ r ∈ Finset.Icc 1 M,
                  (eulerEtaSign (X / d) M (X / d + r) : ℂ) *
                    ((X / d + r : ℕ) : ℂ) ^ (-w)‖
            ≤ 1 * (d : ℝ) ^ (-w.re) * ((M : ℝ) * ((d : ℝ) ^ w.re * (X : ℝ) ^ (-w.re))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right (abs_moebiusReal_le_one d)
                  (Real.rpow_nonneg hd_pos.le _))
                hsum_r (norm_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le _))
          _ = (M : ℝ) * ((d : ℝ) ^ (-w.re) * (d : ℝ) ^ w.re) * (X : ℝ) ^ (-w.re) := by ring
          _ = (M : ℝ) * (X : ℝ) ^ (-w.re) := by
              rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = (D : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

/-- Exact sub-horizon evaluation of `etaMoebiusSurgWeight D n`: for `2 ≤ D`, `a_D^{eta}(1) = 1`,
`a_D^{eta}(2) = -2`, and `a_D^{eta}(n) = 0` for every `3 ≤ n ≤ D`. -/
theorem etaMoebiusSurgWeight_subhorizon {D : ℕ} (hD : 2 ≤ D) :
    etaMoebiusSurgWeight D 1 = 1 ∧
    etaMoebiusSurgWeight D 2 = -2 ∧
    ∀ {n : ℕ}, 3 ≤ n → n ≤ D → etaMoebiusSurgWeight D n = 0 := by
  have h1 : etaMoebiusSurgWeight D 1 = 1 := by
    unfold etaMoebiusSurgWeight
    have hf : (1 : ℕ).divisors.filter (· ≤ D) = {1} := by
      ext d; simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    rw [hf, Finset.sum_singleton]
    simp [moebiusReal]
  have h2 : etaMoebiusSurgWeight D 2 = -2 := by
    unfold etaMoebiusSurgWeight
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := Nat.Prime.divisors Nat.prime_two
    have hf : (2 : ℕ).divisors.filter (· ≤ D) = {1, 2} := by
      rw [hdiv2]
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> omega⟩⟩
    rw [hf, Finset.sum_pair (by decide)]
    have hm2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    unfold moebiusReal
    rw [ArithmeticFunction.moebius_apply_one, hm2]
    norm_num
  refine ⟨h1, h2, fun {n} hn3 hnD => ?_⟩
  unfold etaMoebiusSurgWeight
  have hfilt : n.divisors.filter (· ≤ D) = n.divisors :=
    Finset.filter_true_of_mem fun d hd => (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1).trans hnD
  rw [hfilt]
  -- Use `(-1)^{q - 1} = 1 - 2 · 1_{2 ∣ q}` for `q ≥ 1`.
  have hparity : ∀ d ∈ n.divisors,
      (-1 : ℝ) ^ (n / d - 1) = 1 - 2 * (if 2 ∣ (n / d) then (1 : ℝ) else 0) := by
    intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd)
      (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    rcases Nat.even_or_odd' (n / d) with ⟨k, hk | hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hdvd2 : 2 ∣ (n / d) := ⟨k, hk⟩
      rw [if_pos hdvd2, hk, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ,
        Even.neg_one_pow ⟨k - 1, by ring⟩]
      ring
    · have hndvd2 : ¬ (2 ∣ (n / d)) := by omega
      rw [if_neg hndvd2, hk, Nat.add_sub_cancel, Even.neg_one_pow ⟨k, by ring⟩]
      ring
  have hsplit :
      (∑ d ∈ n.divisors, moebiusReal d * (-1 : ℝ) ^ (n / d - 1)) =
        (∑ d ∈ n.divisors, moebiusReal d) -
          2 * ∑ d ∈ n.divisors.filter (fun d => 2 ∣ (n / d)), moebiusReal d := by
    rw [Finset.sum_congr rfl fun d hd => by rw [hparity d hd],
      Finset.sum_filter]
    have hlin : ∀ d ∈ n.divisors,
        moebiusReal d * (1 - 2 * if 2 ∣ n / d then (1 : ℝ) else 0) =
          moebiusReal d - 2 * (if 2 ∣ n / d then moebiusReal d else 0) := by
      intro d _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hlin, Finset.sum_sub_distrib, Finset.mul_sum]
  have hmoeb_n : (∑ d ∈ n.divisors, moebiusReal d) = 0 := by
    unfold moebiusReal
    have hm : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply, if_neg (by omega : n ≠ 1)]
    have h : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
    rw [h, hm, Int.cast_zero]
  have hmoeb_half : (∑ d ∈ n.divisors.filter (fun d => 2 ∣ (n / d)), moebiusReal d) = 0 := by
    by_cases h2n : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2n
      have hm2 : 2 ≤ m := by omega
      have hset : (2 * m).divisors.filter (fun d => 2 ∣ (2 * m / d)) = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨q, hq⟩, _⟩, ⟨k, hk⟩⟩
          have hd_pos : 0 < d := by
            by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hq; omega
          have hq_eq : 2 * m / d = q := by rw [hq, Nat.mul_div_right q hd_pos]
          rw [hq_eq] at hk
          refine ⟨⟨k, ?_⟩, by omega⟩
          have : 2 * m = 2 * (d * k) := by rw [hq, hk]; ring
          omega
        · rintro ⟨⟨k, hk⟩, _⟩
          have hd_pos : 0 < d := by
            by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hk; omega
          refine ⟨⟨⟨2 * k, by rw [hk]; ring⟩, by omega⟩, ⟨k, ?_⟩⟩
          rw [show 2 * m = d * (2 * k) by rw [hk]; ring, Nat.mul_div_right _ hd_pos]
      rw [hset]
      unfold moebiusReal
      have hm : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply, if_neg (by omega : m ≠ 1)]
      have h : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
          ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
      rw [h, hm, Int.cast_zero]
    · have hempty : n.divisors.filter (fun d => 2 ∣ (n / d)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd ⟨k, hk⟩
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        apply h2n
        refine ⟨d * k, ?_⟩
        have hmul := Nat.div_mul_cancel hd_dvd
        rw [hk] at hmul
        linarith
      rw [hempty, Finset.sum_empty]
  rw [hsplit, hmoeb_n, hmoeb_half]
  ring

/-- **Sub-horizon `[3, D]` Dirichlet annihilation of the untapered prefix (`2 ≤ D ≤ X`):**
collecting `∑_{1 ≤ d ≤ D} μ(d) d^{-w} S_{⌊X / d⌋}(w)` by `n = d q` annihilates every integer
frequency `3 ≤ n ≤ D`, leaving `(1 - 2^{1 - w}) + ∑_{D < n ≤ X} a_D^{eta}(n) n^{-w}`. -/
theorem sum_moebius_lowDivisors_altPartialSum_eq
    {D X : ℕ} (hD : 2 ≤ D) (hDX : D ≤ X) (w : ℂ) :
    (∑ d ∈ Finset.Icc 1 D,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) =
      (1 - (2 : ℂ) ^ (1 - w)) +
        ∑ n ∈ Finset.Icc (D + 1) X, (etaMoebiusSurgWeight D n : ℂ) * (n : ℂ) ^ (-w) := by
  have hexpand :
      (∑ d ∈ Finset.Icc 1 D,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) =
        ∑ p ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (X / d)),
          (moebiusReal p.1 : ℂ) * (-1 : ℂ) ^ (p.2 - 1) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dqptAltPartialSum_eq_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hpow : ((d * q : ℕ) : ℂ) ^ (-w) = (d : ℂ) ^ (-w) * (q : ℂ) ^ (-w) := by
      rw [show ((d * q : ℕ) : ℂ) = ((d : ℝ) : ℂ) * ((q : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg q)]
      norm_cast
    rw [hpow]
    ring
  have hbij :
      (∑ p ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (X / d)),
          (moebiusReal p.1 : ℂ) * (-1 : ℂ) ^ (p.2 - 1) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-w)) =
        ∑ r ∈ (Finset.Icc 1 X).sigma (fun n => n.divisors.filter (· ≤ D)),
          (moebiusReal r.2 : ℂ) * (-1 : ℂ) ^ (r.1 / r.2 - 1) * (r.1 : ℂ) ^ (-w) := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun r => ⟨r.2, r.1 / r.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, q⟩ hp
      obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hq1, hqX⟩ := Finset.mem_Icc.mp hq
      have hdq_le : d * q ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqX
      have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdq_pos, hdq_le⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_zero_of_lt hdq_pos⟩, hdD⟩⟩
    · rintro ⟨n, d⟩ hr
      obtain ⟨hn, hdf⟩ := Finset.mem_sigma.mp hr
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
      obtain ⟨hd_div, hdD⟩ := Finset.mem_filter.mp hdf
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd1
      have hq_le : n / d ≤ X / d := Nat.div_le_div_right hnX
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdD⟩, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩⟩
    · rintro ⟨d, q⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hd1))
    · rintro ⟨n, d⟩ hr
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hr).2).1).1
      exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
    · rintro ⟨d, q⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      dsimp
      rw [Nat.mul_div_right q hd1]
  rw [hexpand, hbij, Finset.sum_sigma]
  have hcoll : ∀ n ∈ Finset.Icc 1 X,
      (∑ d ∈ n.divisors.filter (· ≤ D),
          (moebiusReal d : ℂ) * (-1 : ℂ) ^ (n / d - 1) * (n : ℂ) ^ (-w)) =
        (etaMoebiusSurgWeight D n : ℂ) * (n : ℂ) ^ (-w) := by
    intro n _
    rw [← Finset.sum_mul]
    congr 1
    unfold etaMoebiusSurgWeight
    push_cast; rfl
  rw [Finset.sum_congr rfl hcoll]
  have hunion : Finset.Icc 1 D ∪ Finset.Icc (D + 1) X = Finset.Icc 1 X := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) X) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have := (Finset.mem_Icc.mp hn1).2; have := (Finset.mem_Icc.mp hn2).1; omega
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  obtain ⟨hw1, hw2, hw_zero⟩ := etaMoebiusSurgWeight_subhorizon hD
  have hsub12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 D := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_subset hsub12]
  · rw [Finset.sum_pair (by decide), hw1, hw2]
    have h2pow : (-2 : ℂ) * (2 : ℂ) ^ (-w) = -(2 : ℂ) ^ (1 - w) := by
      have h : (2 : ℂ) ^ (1 - w) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-w) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero]
      rw [h, Complex.cpow_one]
      ring
    simp only [Nat.cast_one, Complex.one_cpow, mul_one, Nat.cast_ofNat]
    push_cast
    rw [h2pow]
    ring
  · intro n hn hnot
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [hw_zero (by omega) hnD, Complex.ofReal_zero, zero_mul]

/-- **Dual floor-quotient prefix and constant-quotient incomplete-Möbius identities for
`alternatingHighDivisorTail`:**
for every `D ≤ X` and `w ∈ ℂ`, `alternatingHighDivisorTail D X w` equals both the alternating sum
over `1 ≤ q ≤ ⌊X / (D + 1)⌋` of `∑_{D < d ≤ ⌊X / q⌋} μ(d) d^{-w}` and the `dqptAltPartialSum w q`-weighted
sum of disjoint constant-quotient (`⌊X / d⌋ = q`) incomplete Möbius blocks. -/
theorem alternatingHighDivisorTail_eq_quotient_prefix_and_blocks
    {D X : ℕ} (hDX : D ≤ X) (w : ℂ) :
    alternatingHighDivisorTail D X w =
      (∑ q ∈ Finset.Icc 1 (X / (D + 1)),
        (-1 : ℂ) ^ (q - 1) * (q : ℂ) ^ (-w) *
          ∑ d ∈ Finset.Icc (D + 1) (X / q), (moebiusReal d : ℂ) * (d : ℂ) ^ (-w)) ∧
    alternatingHighDivisorTail D X w =
      ∑ q ∈ Finset.Icc 1 (X / (D + 1)),
        _root_.RHTower.DQPT.dqptAltPartialSum w q *
          ∑ d ∈ Finset.Icc (max (D + 1) (X / (q + 1) + 1)) (X / q),
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) := by
  constructor
  · unfold alternatingHighDivisorTail
    have hexp :
        (∑ d ∈ Finset.Icc (D + 1) X,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) =
          ∑ p ∈ (Finset.Icc (D + 1) X).sigma (fun d => Finset.Icc 1 (X / d)),
            (-1 : ℂ) ^ (p.2 - 1) * (p.2 : ℂ) ^ (-w) *
              ((moebiusReal p.1 : ℂ) * (p.1 : ℂ) ^ (-w)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [dqptAltPartialSum_eq_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    have hswap :
        (∑ p ∈ (Finset.Icc (D + 1) X).sigma (fun d => Finset.Icc 1 (X / d)),
            (-1 : ℂ) ^ (p.2 - 1) * (p.2 : ℂ) ^ (-w) *
              ((moebiusReal p.1 : ℂ) * (p.1 : ℂ) ^ (-w))) =
          ∑ r ∈ (Finset.Icc 1 (X / (D + 1))).sigma (fun q => Finset.Icc (D + 1) (X / q)),
            (-1 : ℂ) ^ (r.1 - 1) * (r.1 : ℂ) ^ (-w) *
              ((moebiusReal r.2 : ℂ) * (r.2 : ℂ) ^ (-w)) := by
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun r => ⟨r.2, r.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d, q⟩ hp
        obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hd_lo, _⟩ := Finset.mem_Icc.mp hd
        obtain ⟨hq1, hq_hi⟩ := Finset.mem_Icc.mp hq
        have hd_pos : 0 < d := Nat.lt_of_lt_of_le (Nat.succ_pos D) hd_lo
        have hqd : q * d ≤ X := (Nat.le_div_iff_mul_le hd_pos).mp hq_hi
        have hd_Xq : d ≤ X / q := (Nat.le_div_iff_mul_le hq1).mpr (by rwa [mul_comm])
        have hq_XD : q ≤ X / (D + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr
            (le_trans (Nat.mul_le_mul_left q hd_lo) hqd)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_XD⟩,
          Finset.mem_Icc.mpr ⟨hd_lo, hd_Xq⟩⟩
      · rintro ⟨q, d⟩ hr
        obtain ⟨hq, hd⟩ := Finset.mem_sigma.mp hr
        obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
        obtain ⟨hd_lo, hd_Xq⟩ := Finset.mem_Icc.mp hd
        have hd_pos : 0 < d := Nat.lt_of_lt_of_le (Nat.succ_pos D) hd_lo
        have hdq : d * q ≤ X := (Nat.le_div_iff_mul_le hq1).mp hd_Xq
        have hq_Xd : q ≤ X / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])
        have hdX : d ≤ X := hd_Xq.trans (Nat.div_le_self X q)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_lo, hdX⟩,
          Finset.mem_Icc.mpr ⟨hq1, hq_Xd⟩⟩
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨_, _⟩ _; rfl
    rw [hswap, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
  · unfold alternatingHighDivisorTail
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc (D + 1) X) (t := Finset.Icc 1 (X / (D + 1))) (g := fun d => X / d)
      (f := fun d => (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        _root_.RHTower.DQPT.dqptAltPartialSum w (X / d))
      (fun d hd => by
        obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
        have hd_pos : 0 < d := by omega
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos hd_hi hd_pos, Nat.div_le_div_left hd_lo (by omega)⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
    have hset :
        (Finset.Icc (D + 1) X).filter (fun d => X / d = q) =
          Finset.Icc (max (D + 1) (X / (q + 1) + 1)) (X / q) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
      constructor
      · rintro ⟨⟨hd_lo, _⟩, rfl⟩
        have hd_pos : 0 < d := by omega
        have hd_Xq : d ≤ X / (X / d) :=
          (Nat.le_div_iff_mul_le hq1).mpr (by rw [mul_comm]; exact Nat.div_mul_le_self X d)
        have hd_gt : X / (X / d + 1) < d := by
          by_contra hle
          have hmul : d * (X / d + 1) ≤ X :=
            (Nat.le_div_iff_mul_le (Nat.succ_pos (X / d))).mp (not_lt.mp hle)
          have hdiv := Nat.div_add_mod X d
          have hmod : X % d < d := Nat.mod_lt X hd_pos
          rw [Nat.mul_add, mul_one] at hmul
          omega
        exact ⟨⟨hd_lo, by omega⟩, hd_Xq⟩
      · rintro ⟨⟨hd_lo, hd_gt⟩, hd_Xq⟩
        have hd_pos : 0 < d := by omega
        have hdX : d ≤ X := hd_Xq.trans (Nat.div_le_self X q)
        have hq_le : q ≤ X / d :=
          (Nat.le_div_iff_mul_le hd_pos).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq1).mp hd_Xq)
        have hlt_succ : X / d < q + 1 := by
          by_contra hge
          have hmul : (q + 1) * d ≤ X :=
            (Nat.le_div_iff_mul_le hd_pos).mp (not_lt.mp hge)
          have hd_le_next : d ≤ X / (q + 1) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
          omega
        exact ⟨⟨hd_lo, hdX⟩, by omega⟩
    have hcongr :
        (∑ d ∈ (Finset.Icc (D + 1) X).filter (fun d => X / d = q),
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              _root_.RHTower.DQPT.dqptAltPartialSum w (X / d)) =
          ∑ d ∈ (Finset.Icc (D + 1) X).filter (fun d => X / d = q),
            _root_.RHTower.DQPT.dqptAltPartialSum w q *
              ((moebiusReal d : ℂ) * (d : ℂ) ^ (-w)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2, mul_comm]
    have _ := hDX
    rw [hcongr, hset, ← Finset.mul_sum]

/-! ### Part 3: `|ζ|`-Free Arbitrary-Order and Oversampled Linear-Height Exponential Thresholds -/

/-- **Unconditional `|ζ|`-free, `‖Q‖`-free approximation bound (`Re w > 0`, `w ≠ 1`, `M ≥ 1`):**
`convolvedEulerEta D c M X w` approximates `(1 - 2^{1 - w}) · dirichletSurgPoly D c w · ζ(w)`
within `convolvedEulerEtaZeroThreshold D c M X w`. -/
theorem norm_convolvedEulerEta_sub_eta_mul_le
    (D : ℕ) (c : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (X : ℕ)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) :
    ‖(1 - (2 : ℂ) ^ (1 - w)) * dirichletSurgPoly D c w * riemannZeta w -
        convolvedEulerEta D c M X w‖ ≤
      convolvedEulerEtaZeroThreshold D c M X w := by
  have hprod :
      (1 - (2 : ℂ) ^ (1 - w)) * dirichletSurgPoly D c w * riemannZeta w -
          convolvedEulerEta D c M X w =
        ∑ d ∈ Finset.Icc 1 D,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ((1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w -
              eulerEtaPartialSum (X / d) M w) := by
    unfold dirichletSurgPoly convolvedEulerEta
    rw [mul_comm (1 - (2 : ℂ) ^ (1 - w)) _, mul_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hprod]
  unfold convolvedEulerEtaZeroThreshold
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
  exact mul_le_mul_of_nonneg_left
    (norm_eta_sub_eulerEtaPartialSum_le hw0 hw1 (X / d) M hM)
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hd_pos.le _))

/-- At any hypothetical zero `ζ(w) = 0` (`Re w > 0`, `w ≠ 1`, `M ≥ 1`),
`‖convolvedEulerEta D c M X w‖ ≤ convolvedEulerEtaZeroThreshold D c M X w`. -/
theorem norm_convolvedEulerEta_le_zeroThreshold_of_zeta_eq_zero
    (D : ℕ) (c : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (X : ℕ)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) (hζ : riemannZeta w = 0) :
    ‖convolvedEulerEta D c M X w‖ ≤ convolvedEulerEtaZeroThreshold D c M X w := by
  have h := norm_convolvedEulerEta_sub_eta_mul_le D c hM X hw0 hw1
  rwa [hζ, mul_zero, zero_sub, norm_neg] at h

/-- **No-side-condition arbitrary-order power bound (`1 ≤ X`, `1 ≤ M`, `|c| ≤ 1`, `Re w > 0`):**
because `(X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1` holds for every `d ≥ 1` without any `2 D ≤ X`
hypothesis, `convolvedEulerEtaZeroThreshold D c M X w` is bounded by
`(3 / 2^{M + 1}) (∏_{m=0}^M ‖w + m‖) D^{M + 1} X^{-Re w - M}`. -/
theorem convolvedEulerEtaZeroThreshold_le_rpow
    (D : ℕ) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    {M X : ℕ} (_ : 1 ≤ M) (hX : 1 ≤ X) {w : ℂ} (hw0 : 0 < w.re) :
    convolvedEulerEtaZeroThreshold D c M X w ≤
      (3 / (2 : ℝ) ^ (M + 1)) *
        (∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖) *
          (D : ℝ) ^ (M + 1) * (X : ℝ) ^ (-w.re - (M : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set C_w : ℝ := (3 / (2 : ℝ) ^ (M + 1)) * ∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖
  have hCw_nn : 0 ≤ C_w :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  unfold convolvedEulerEtaZeroThreshold
  calc (∑ d ∈ Finset.Icc 1 D,
          |c d| * (d : ℝ) ^ (-w.re) * eulerEtaTailBound (X / d) M w)
      ≤ ∑ _d ∈ Finset.Icc 1 D, C_w * (D : ℝ) ^ M * (X : ℝ) ^ (-w.re - (M : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hdiv_le : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hd_pos]
          have hdiv := Nat.div_add_mod X d
          have hmod : X % d < d := Nat.mod_lt X hd1
          have hlt : X ≤ (X / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
          exact_mod_cast hlt
        have hrpow_le :
            (((X / d : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) ≤
              ((X : ℝ) / (d : ℝ)) ^ (-w.re - (M : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hX_pos hd_pos) hdiv_le
            (by linarith [Nat.cast_nonneg (α := ℝ) M])
        have hquot_pow :
            (d : ℝ) ^ (-w.re) * ((X : ℝ) / (d : ℝ)) ^ (-w.re - (M : ℝ)) =
              (d : ℝ) ^ M * (X : ℝ) ^ (-w.re - (M : ℝ)) := by
          rw [Real.div_rpow hX_pos.le hd_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hd_pos.le, mul_comm ((X : ℝ) ^ _) _, ← mul_assoc,
            ← Real.rpow_add hd_pos, show -w.re + -(-w.re - (M : ℝ)) = (M : ℝ) by ring,
            Real.rpow_natCast]
        have hdM_le : (d : ℝ) ^ M ≤ (D : ℝ) ^ M :=
          pow_le_pow_left₀ hd_pos.le (Nat.cast_le.mpr hdD) M
        unfold eulerEtaTailBound
        calc |c d| * (d : ℝ) ^ (-w.re) *
              ((3 / (2 : ℝ) ^ (M + 1)) * (∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖) *
                (((X / d : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)))
            ≤ 1 * (d : ℝ) ^ (-w.re) * (C_w * ((X : ℝ) / (d : ℝ)) ^ (-w.re - (M : ℝ))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_right (hc d) (Real.rpow_nonneg hd_pos.le _))
                (mul_le_mul_of_nonneg_left hrpow_le hCw_nn)
                (mul_nonneg hCw_nn (Real.rpow_nonneg (by positivity) _))
                (mul_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le _))
          _ = C_w * ((d : ℝ) ^ (-w.re) * ((X : ℝ) / (d : ℝ)) ^ (-w.re - (M : ℝ))) := by ring
          _ = C_w * ((d : ℝ) ^ M * (X : ℝ) ^ (-w.re - (M : ℝ))) := by rw [hquot_pow]
          _ ≤ C_w * ((D : ℝ) ^ M * (X : ℝ) ^ (-w.re - (M : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdM_le (Real.rpow_nonneg hX_pos.le _)) hCw_nn
          _ = C_w * (D : ℝ) ^ M * (X : ℝ) ^ (-w.re - (M : ℝ)) := by ring
    _ = C_w * (D : ℝ) ^ (M + 1) * (X : ℝ) ^ (-w.re - (M : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, pow_succ']
        ring

/-- **Oversampled linear-height exponential collapse (`K (2 M + 1) D ≤ X`, `K ≥ 1`, `M ≥ 10`):**
across `0 < Re w ≤ 1` with `|Im w| ≤ M` and `|c| ≤ 1`,
`convolvedEulerEtaZeroThreshold D c M X w ≤ 3 D / (K^M · 2^{M / 2})`. -/
theorem convolvedEulerEtaZeroThreshold_oversampled_le
    (D : ℕ) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    {K M X : ℕ} (hK : 1 ≤ K) (hM10 : 10 ≤ M) (hX : K * (2 * M + 1) * D ≤ X)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re ≤ 1) (him : |w.im| ≤ (M : ℝ)) :
    convolvedEulerEtaZeroThreshold D c M X w ≤
      3 * (D : ℝ) / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hbase_tail := eulerEtaTailBound_two_mul_le_three_div_two_pow_half hw0 hw1 hM10 him
  unfold convolvedEulerEtaZeroThreshold
  calc (∑ d ∈ Finset.Icc 1 D,
          |c d| * (d : ℝ) ^ (-w.re) * eulerEtaTailBound (X / d) M w)
      ≤ ∑ _d ∈ Finset.Icc 1 D, 3 / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        have hquot_ge : K * (2 * M + 1) ≤ X / d :=
          (Nat.le_div_iff_mul_le hd1).mpr
            (le_trans (Nat.mul_le_mul_left (K * (2 * M + 1)) hdD) hX)
        have hbase_ge :
            (K : ℝ) * (((2 * M : ℕ) : ℝ) + 1) ≤ ((X / d : ℕ) : ℝ) + 1 := by
          have hr : (((K * (2 * M + 1) : ℕ) : ℝ)) ≤ ((X / d : ℕ) : ℝ) :=
            Nat.cast_le.mpr hquot_ge
          push_cast at hr ⊢
          linarith
        have hB_pos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) + 1 := by positivity
        have hrpow_K :
            (((X / d : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) ≤
              ((K : ℝ) ^ M)⁻¹ * (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) := by
          calc (((X / d : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ))
              ≤ ((K : ℝ) * (((2 * M : ℕ) : ℝ) + 1)) ^ (-w.re - (M : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (mul_pos hK_pos hB_pos) hbase_ge
                  (by linarith [Nat.cast_nonneg (α := ℝ) M])
            _ = (K : ℝ) ^ (-w.re - (M : ℝ)) * (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) :=
                Real.mul_rpow hK_pos.le hB_pos.le
            _ ≤ (K : ℝ) ^ (-(M : ℝ)) * (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith))
                  (Real.rpow_nonneg hB_pos.le _)
            _ = ((K : ℝ) ^ M)⁻¹ * (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ)) := by
                rw [Real.rpow_neg hK_pos.le, Real.rpow_natCast]
        have htail_d :
            eulerEtaTailBound (X / d) M w ≤
              3 / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := by
          have h1 : eulerEtaTailBound (X / d) M w ≤
              ((K : ℝ) ^ M)⁻¹ * eulerEtaTailBound (2 * M) M w := by
            unfold eulerEtaTailBound
            have hC_nn : 0 ≤ (3 / (2 : ℝ) ^ (M + 1)) *
                ∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖ :=
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            calc (3 / (2 : ℝ) ^ (M + 1)) * (∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖) *
                    (((X / d : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ))
                ≤ (3 / (2 : ℝ) ^ (M + 1)) * (∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖) *
                    (((K : ℝ) ^ M)⁻¹ * (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ))) :=
                  mul_le_mul_of_nonneg_left hrpow_K hC_nn
              _ = ((K : ℝ) ^ M)⁻¹ *
                    ((3 / (2 : ℝ) ^ (M + 1)) * (∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖) *
                      (((2 * M : ℕ) : ℝ) + 1) ^ (-w.re - (M : ℝ))) := by ring
          calc eulerEtaTailBound (X / d) M w
              ≤ ((K : ℝ) ^ M)⁻¹ * (3 / (2 : ℝ) ^ (M / 2)) :=
                h1.trans (mul_le_mul_of_nonneg_left hbase_tail (by positivity))
            _ = 3 / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := by
                field_simp [hK_pos.ne']
        have hw_coef : |c d| * (d : ℝ) ^ (-w.re) ≤ 1 :=
          mul_le_one₀ (hc d) (Real.rpow_nonneg hd_pos.le _)
            (Real.rpow_le_one_of_one_le_of_nonpos hd_ge1 (by linarith))
        calc |c d| * (d : ℝ) ^ (-w.re) * eulerEtaTailBound (X / d) M w
            ≤ 1 * (3 / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2))) :=
              mul_le_mul hw_coef htail_d
                (by unfold eulerEtaTailBound
                    exact mul_nonneg
                      (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                      (Real.rpow_nonneg (by positivity) _))
                zero_le_one
          _ = 3 / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := one_mul _
    _ = 3 * (D : ℝ) / ((K : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc',
          mul_comm (D : ℝ) 3]

/-! ### Part 4: Master All-Strip Asymptotic and `0`-vs.-`(1 - 2^{1 - w})` Phase Transition -/

/-- **Master `|ζ|`-free error inequality for `alternatingHighDivisorTail D X w`:**
across `Re w > 0`, `w ≠ 1`, `M ≥ 1`, and `2 ≤ X`, `D ≤ X`,
`alternatingHighDivisorTail D X w` approximates `(1 - 2^{1 - w})(1 - Q_{D, μ}(w) ζ(w))` within
`convolvedEulerEtaZeroThreshold D moebiusReal M X w + D · M · X^{-Re w}`. -/
theorem norm_alternatingHighDivisorTail_sub_mollifierDefect_le
    {D M X : ℕ} (hM : 1 ≤ M) (hX : 2 ≤ X) (hDX : D ≤ X)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) :
    ‖alternatingHighDivisorTail D X w -
        (1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly D moebiusReal w * riemannZeta w)‖ ≤
      convolvedEulerEtaZeroThreshold D moebiusReal M X w +
        (D : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by
  have h3 := convolvedEulerEta_eq_sub_highDivisor_add_taper hX hDX M w
  have hid :
      alternatingHighDivisorTail D X w -
          (1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly D moebiusReal w * riemannZeta w) =
        ((1 - (2 : ℂ) ^ (1 - w)) * dirichletSurgPoly D moebiusReal w * riemannZeta w -
            convolvedEulerEta D moebiusReal M X w) +
          eulerEtaBoundaryTaper D M X w := by
    linear_combination h3
  rw [hid]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_convolvedEulerEta_sub_eta_mul_le D moebiusReal hM X hw0 hw1)
      (norm_eulerEtaBoundaryTaper_le D M (by omega) hw0.le))

private lemma log_two_mul_sub_le_norm_one_sub_two_cpow {w : ℂ} (hw1 : w.re ≤ 1) :
    (1 - w.re) * Real.log 2 ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ := by
  have hnorm2 : ‖(2 : ℂ) ^ (1 - w)‖ = (2 : ℝ) ^ (1 - w.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re]
  have htri : ‖(2 : ℂ) ^ (1 - w)‖ - 1 ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ := by
    have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - w)) 1
    rwa [norm_sub_rev, norm_one] at h
  have hexp : (1 - w.re) * Real.log 2 ≤ (2 : ℝ) ^ (1 - w.re) - 1 := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) (1 - w.re)]
    linarith [Real.add_one_le_exp ((1 - w.re) * Real.log 2)]
  have _ := hw1
  linarith [htri, hnorm2, hexp]

private lemma tendsto_highDivisor_error_zero_of_rpow_schedule
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1)
    {D : ℕ → ℕ} {α : ℝ} (hα : α < w.re)
    (hD : ∀ᶠ X : ℕ in atTop, (D X : ℝ) ≤ (X : ℝ) ^ α) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ D X ≤ X) ∧
      Tendsto (fun X : ℕ =>
        convolvedEulerEtaZeroThreshold (D X) moebiusReal M X w +
          (D X : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re)) atTop (𝓝 0) := by
  set α' : ℝ := max α 0
  have hα'_nn : 0 ≤ α' := le_max_right _ _
  have hα'_lt_w : α' < w.re := max_lt hα hw0
  have hα'_lt1 : α' < 1 := hα'_lt_w.trans hw1
  have h1_sub : 0 < 1 - α' := by linarith
  set M : ℕ := max 1 (Nat.ceil (α' / (1 - α')))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : α' / (1 - α') ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hMα' : ((M : ℝ) + 1) * α' ≤ (M : ℝ) := by
    have hmul := (div_le_iff₀ h1_sub).mp hM_ge
    linarith
  have hexp1_pos : 0 < w.re + (M : ℝ) - ((M : ℝ) + 1) * α' := by linarith
  have hexp2_pos : 0 < w.re - α' := by linarith
  -- Eventually `D X ≤ X` since `X^{α' - 1} ≤ 1` for `X ≥ 1`.
  have hev_DX : ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ (D X : ℝ) ≤ (X : ℝ) ^ α' ∧ D X ≤ X := by
    filter_upwards [eventually_ge_atTop 2, hD] with X hX2 hDX_α
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hDX_α' : (D X : ℝ) ≤ (X : ℝ) ^ α' :=
      hDX_α.trans (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left α 0))
    have hα'_le_X : (X : ℝ) ^ α' ≤ (X : ℝ) := by
      calc (X : ℝ) ^ α' ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 hα'_lt1.le
        _ = (X : ℝ) := Real.rpow_one _
    exact ⟨hX2, hDX_α', Nat.cast_le.mp (hDX_α'.trans hα'_le_X)⟩
  set C_w : ℝ := (3 / (2 : ℝ) ^ (M + 1)) * ∏ m ∈ Finset.range (M + 1), ‖w + (m : ℂ)‖
  have hCw_nn : 0 ≤ C_w :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hlim1 : Tendsto (fun X : ℕ =>
      C_w * (X : ℝ) ^ (-(w.re + (M : ℝ) - ((M : ℝ) + 1) * α'))) atTop (𝓝 0) := by
    simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hexp1_pos).const_mul C_w
  have hlim2 : Tendsto (fun X : ℕ =>
      (M : ℝ) * (X : ℝ) ^ (-(w.re - α'))) atTop (𝓝 0) := by
    simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hexp2_pos).const_mul (M : ℝ)
  have hlim_sum : Tendsto (fun X : ℕ =>
      C_w * (X : ℝ) ^ (-(w.re + (M : ℝ) - ((M : ℝ) + 1) * α')) +
        (M : ℝ) * (X : ℝ) ^ (-(w.re - α'))) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  refine ⟨M, hM1, hev_DX.mono fun _ h => ⟨h.1, h.2.2⟩,
    squeeze_zero_norm' ?_ hlim_sum⟩
  filter_upwards [hev_DX] with X ⟨hX2, hDX_α', _⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthr_nn : 0 ≤ convolvedEulerEtaZeroThreshold (D X) moebiusReal M X w := by
    unfold convolvedEulerEtaZeroThreshold eulerEtaTailBound
    refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (Real.rpow_nonneg (by positivity) _))
  have htap_nn : 0 ≤ (D X : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by positivity
  rw [Real.norm_of_nonneg (add_nonneg hthr_nn htap_nn)]
  have hD_pow : ((D X : ℝ) ^ (M + 1)) ≤ (X : ℝ) ^ (((M : ℝ) + 1) * α') := by
    rw [← Real.rpow_natCast (D X : ℝ) (M + 1), Nat.cast_add, Nat.cast_one]
    calc ((D X : ℝ) ^ ((M : ℝ) + 1))
        ≤ ((X : ℝ) ^ α') ^ ((M : ℝ) + 1) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hDX_α' (by positivity)
      _ = (X : ℝ) ^ (((M : ℝ) + 1) * α') := by
          rw [← Real.rpow_mul hX_pos.le, mul_comm]
  have hb1 : convolvedEulerEtaZeroThreshold (D X) moebiusReal M X w ≤
      C_w * (X : ℝ) ^ (-(w.re + (M : ℝ) - ((M : ℝ) + 1) * α')) := by
    refine (convolvedEulerEtaZeroThreshold_le_rpow (D X) abs_moebiusReal_le_one
      hM1 (by omega) hw0).trans ?_
    calc C_w * (D X : ℝ) ^ (M + 1) * (X : ℝ) ^ (-w.re - (M : ℝ))
        ≤ C_w * (X : ℝ) ^ (((M : ℝ) + 1) * α') * (X : ℝ) ^ (-w.re - (M : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_pow hCw_nn) (Real.rpow_nonneg hX_pos.le _)
      _ = C_w * ((X : ℝ) ^ (((M : ℝ) + 1) * α') * (X : ℝ) ^ (-w.re - (M : ℝ))) := by ring
      _ = C_w * (X : ℝ) ^ (-(w.re + (M : ℝ) - ((M : ℝ) + 1) * α')) := by
          rw [← Real.rpow_add hX_pos]
          congr 2; ring
  have hb2 : (D X : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re) ≤
      (M : ℝ) * (X : ℝ) ^ (-(w.re - α')) := by
    calc (D X : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re)
        ≤ (X : ℝ) ^ α' * (M : ℝ) * (X : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDX_α' (Nat.cast_nonneg M))
            (Real.rpow_nonneg hX_pos.le _)
      _ = (M : ℝ) * ((X : ℝ) ^ α' * (X : ℝ) ^ (-w.re)) := by ring
      _ = (M : ℝ) * (X : ℝ) ^ (-(w.re - α')) := by
          rw [← Real.rpow_add hX_pos]
          congr 2; ring
  exact add_le_add hb1 hb2

/-- **All-strip zero convergence of `alternatingHighDivisorTail` (`0 < Re w < 1`):**
at **every** strip zero `ζ(w) = 0` in `0 < Re w < 1` (left strip, critical line, or right strip)
and along **every** power-bounded schedule `D(X) ≤ X^α` (`α < Re w`),
`alternatingHighDivisorTail (D X) X w → 1 - 2^{1 - w} ≠ 0` as `X → ∞`. -/
theorem tendsto_alternatingHighDivisorTail_of_zeta_eq_zero
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) (hζ : riemannZeta w = 0)
    {D : ℕ → ℕ} {α : ℝ} (hα : α < w.re)
    (hD : ∀ᶠ X : ℕ in atTop, (D X : ℝ) ≤ (X : ℝ) ^ α) :
    1 - (2 : ℂ) ^ (1 - w) ≠ 0 ∧
      Tendsto (fun X : ℕ => alternatingHighDivisorTail (D X) X w)
        atTop (𝓝 (1 - (2 : ℂ) ^ (1 - w))) := by
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have h1_sub_ne : 1 - (2 : ℂ) ^ (1 - w) ≠ 0 := by
    have hpos : 0 < (1 - w.re) * Real.log 2 :=
      mul_pos (by linarith) (Real.log_pos one_lt_two)
    have hle := log_two_mul_sub_le_norm_one_sub_two_cpow hw1.le
    exact norm_pos_iff.mp (hpos.trans_le hle)
  obtain ⟨M, hM1, hev_X, herr_zero⟩ :=
    tendsto_highDivisor_error_zero_of_rpow_schedule hw0 hw1 hα hD
  refine ⟨h1_sub_ne, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ herr_zero
  filter_upwards [hev_X] with X ⟨hX2, hDX⟩
  have hm := norm_alternatingHighDivisorTail_sub_mollifierDefect_le hM1 hX2 hDX hw0 hw_ne1
  rwa [hζ, mul_zero, sub_zero, mul_one] at hm

/-- **Zero-free half-plane vanishing of `alternatingHighDivisorTail` (`1 / 2 + zetaZeroWidth < Re w < 1`):**
whenever `1 / 2 + zetaZeroWidth < Re w < 1` (unconditionally on `69993 / 80000 < Re w < 1`, and on
all `1 / 2 < Re w < 1` under `RiemannHypothesis`) and `D(X) → ∞` with `D(X) ≤ X^α` (`α < Re w`),
`alternatingHighDivisorTail (D X) X w → 0` as `X → ∞`. -/
theorem tendsto_alternatingHighDivisorTail_zero_of_abscissa_lt
    {w : ℂ} (habsc : 1 / 2 + zetaZeroWidth < w.re) (hw1 : w.re < 1)
    {D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop)
    {α : ℝ} (hα : α < w.re) (hD_pow : ∀ᶠ X : ℕ in atTop, (D X : ℝ) ≤ (X : ℝ) ^ α) :
    Tendsto (fun X : ℕ => alternatingHighDivisorTail (D X) X w) atTop (𝓝 0) := by
  have hw0 : 0 < w.re := by
    have := GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
    linarith
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  set σ_mid : ℝ := ((1 / 2 + zetaZeroWidth) + w.re) / 2
  have hσ_gt : 1 / 2 + zetaZeroWidth < ((σ_mid : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hσ_lt_w : ((σ_mid : ℝ) : ℂ).re < w.re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hconv_mid :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.moebius_convergesAt_of_abscissa_lt hσ_gt
  have hmul_one :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.dirichletSum_mul_zeta_of_convergesAt
      hconv_mid hσ_lt_w hw_ne1
  have hconv_w : GaloisForLFunctions.RHTower.DirichletConvergesAt _root_.RHTower.moebiusShift w :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_mid hσ_lt_w
  have hsurg_eq : ∀ N : ℕ,
      dirichletSurgPoly N moebiusReal w =
        GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift N w := by
    intro N
    unfold dirichletSurgPoly GaloisForLFunctions.RHTower.dirichletPartialSum
    refine Finset.sum_nbij' (fun d => d - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega)
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
    · intro _ _; omega
    · intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_cast : ((((d - 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = (d : ℂ) := by
        rw [Nat.cast_sub hd1]; push_cast; ring
      unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC
      rw [Nat.sub_add_cancel hd1, hd_cast, ofReal_moebiusReal]
  have hmoll_zero :
      Tendsto (fun N : ℕ =>
        (1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly N moebiusReal w * riemannZeta w))
        atTop (𝓝 0) := by
    have hQ_lim : Tendsto (fun N : ℕ => dirichletSurgPoly N moebiusReal w) atTop
        (𝓝 (GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift w)) :=
      (GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_w).congr fun N => (hsurg_eq N).symm
    have hprod_lim := (tendsto_const_nhds (x := (1 : ℂ))).sub
      (hQ_lim.mul (tendsto_const_nhds (x := riemannZeta w)))
    rw [hmul_one, sub_self] at hprod_lim
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 1 - (2 : ℂ) ^ (1 - w))).mul hprod_lim
  have hmoll_comp := (hmoll_zero.comp hD_top).norm
  obtain ⟨M, hM1, hev_X, herr_zero⟩ :=
    tendsto_highDivisor_error_zero_of_rpow_schedule hw0 hw1 hα hD_pow
  have htot_zero : Tendsto (fun X : ℕ =>
      ‖(1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly (D X) moebiusReal w * riemannZeta w)‖ +
        (convolvedEulerEtaZeroThreshold (D X) moebiusReal M X w +
          (D X : ℝ) * (M : ℝ) * (X : ℝ) ^ (-w.re))) atTop (𝓝 0) := by
    simpa using hmoll_comp.add herr_zero
  refine squeeze_zero_norm' ?_ htot_zero
  filter_upwards [hev_X] with X ⟨hX2, hDX⟩
  have hm := norm_alternatingHighDivisorTail_sub_mollifierDefect_le hM1 hX2 hDX hw0 hw_ne1
  have htri :
      ‖alternatingHighDivisorTail (D X) X w‖ ≤
        ‖(1 - (2 : ℂ) ^ (1 - w)) *
            (1 - dirichletSurgPoly (D X) moebiusReal w * riemannZeta w)‖ +
          ‖alternatingHighDivisorTail (D X) X w -
            (1 - (2 : ℂ) ^ (1 - w)) *
              (1 - dirichletSurgPoly (D X) moebiusReal w * riemannZeta w)‖ := by
    have h := norm_add_le
      ((1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly (D X) moebiusReal w * riemannZeta w))
      (alternatingHighDivisorTail (D X) X w -
        (1 - (2 : ℂ) ^ (1 - w)) * (1 - dirichletSurgPoly (D X) moebiusReal w * riemannZeta w))
    rwa [add_sub_cancel] at h
  exact htri.trans (add_le_add le_rfl hm)

/-! ### Part 5: Pure Dyadic-Rational High-Ordinate Power Saving and Three-Way Stage-3 `RH` Equivalence -/

/-- **Pure dyadic-rational high-ordinate Möbius power-saving margin (`X ≥ 2 (2 M + 1) D ≍ 2 U^{5 / 4}`):**
across `1 / 2 < σ ≤ 69993 / 80000`, `U ≥ exp 100`, `[T₁, T₂] ⊂ (U / 4, U / 2)`, `D = ⌊U^{1 / 4}⌋₊`,
and `M = ⌈U / 2⌉₊`, outside `badSet` of measure `≤ 4 B_mob (log U + 2)^5 U^{1 - (σ - 1 / 2) / 5}`,
every integer budget `X ≥ 2 (2 M + 1) D` (independent of `σ - 1 / 2`, using zero pole, Bernoulli,
Gamma, or Gaussian terms) simultaneously satisfies `Θ_EE ≤ 1 / 300` and
`Θ_EE + 1 / 50 ≤ 1 / 30 ≤ ‖convolvedEulerEta D moebiusReal M X (σ + i t)‖` for all
`t ∈ [T₁, T₂] \ badSet`. -/
theorem moebius_powerSaving_quarterHeight_convolvedEulerEta_margin :
    ∃ B_mob : ℝ, 0 < B_mob ∧
      ∀ {σ U T₁ T₂ : ℝ}, 1 / 2 < σ → σ ≤ 69993 / 80000 → Real.exp 100 ≤ U →
        U / 4 < T₁ → T₁ ≤ T₂ → T₂ < U / 2 →
        let D : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
        let M : ℕ := Nat.ceil (U / 2)
        let badSet : Set ℝ := {t ∈ Icc T₁ T₂ |
          (1 / 2 : ℝ) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
            dirichletSurgPoly D moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖}
        MeasurableSet badSet ∧
        (volume badSet).toReal ≤
          4 * B_mob * (Real.log U + 2) ^ 5 * U ^ (1 - (σ - 1 / 2) / 5) ∧
        ∀ {X : ℕ}, 2 * (2 * M + 1) * D ≤ X →
          ∀ t ∈ Icc T₁ T₂ \ badSet,
            let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
            convolvedEulerEtaZeroThreshold D moebiusReal M X w ≤ 1 / 300 ∧
            (1 / 30 : ℝ) ≤ ‖convolvedEulerEta D moebiusReal M X w‖ ∧
            convolvedEulerEtaZeroThreshold D moebiusReal M X w + 1 / 50 ≤
              ‖convolvedEulerEta D moebiusReal M X w‖ := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  refine ⟨B_mob, hB_pos, fun {σ U T₁ T₂} hσ hσ_hi hU hT₁ hT hT₂ => ?_⟩
  have hσ1 : σ ≤ 1 := by linarith
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ hσ1 hU hT₁ hT hT₂
  refine ⟨hmeas, hvol, fun {X} hX t ht => ?_⟩
  set D : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  set M : ℕ := Nat.ceil (U / 2)
  dsimp only
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hU100 : (100 : ℝ) ≤ U := by
    have he : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact he.trans hU
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith
  have hM20 : 20 ≤ M := by
    have h50 : (50 : ℝ) ≤ (M : ℝ) := by
      have hc : U / 2 ≤ (M : ℝ) := Nat.le_ceil (U / 2)
      linarith
    exact_mod_cast (by linarith : (20 : ℝ) ≤ (M : ℝ))
  have hM10 : 10 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hD_le_U : (D : ℝ) ≤ U := by
    have h1 : (D : ℝ) ≤ U ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h2 : U ^ (1 / 4 : ℝ) ≤ U ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have hD_le_two_pow : (D : ℝ) ≤ (2 : ℝ) ^ M := by
    have hU_le_2M : U ≤ 2 * (M : ℝ) := by
      have hc : U / 2 ≤ (M : ℝ) := Nat.le_ceil (U / 2)
      linarith
    have h2M_le_pow : 2 * (M : ℝ) ≤ (2 : ℝ) ^ M := by
      have hnat : 2 * M + 1 ≤ 2 ^ M := by
        have hhalf : 5 ≤ M / 2 := by omega
        have hbase : ∀ k : ℕ, 5 ≤ k → 4 * k + 3 ≤ 2 ^ k := by
          refine Nat.le_induction (by decide) fun k _ ih => ?_
          rw [pow_succ]; omega
        have hk := hbase (M / 2) hhalf
        have hp : 2 ^ (M / 2) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self M 2)
        omega
      have hr : (((2 * M + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ M := by exact_mod_cast hnat
      push_cast at hr
      linarith
    exact hD_le_U.trans (hU_le_2M.trans h2M_le_pow)
  have hw_re : w.re = σ := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hw0 : 0 < w.re := by rw [hw_re]; linarith
  have hw_le1 : w.re ≤ 1 := by rw [hw_re]; exact hσ1
  have ht_pos : 0 < t := by linarith [ht.1.1]
  have ht_hi : t < U / 2 := lt_of_le_of_lt ht.1.2 hT₂
  have hw_ne1 : w ≠ 1 := fun he => by
    have him := congrArg Complex.im he; rw [hw_im, Complex.one_im] at him; linarith
  have him_le_M : |w.im| ≤ (M : ℝ) := by
    rw [hw_im, abs_of_pos ht_pos]
    exact ht_hi.le.trans (Nat.le_ceil (U / 2))
  have hthr_le : convolvedEulerEtaZeroThreshold D moebiusReal M X w ≤ 1 / 300 := by
    have hover := convolvedEulerEtaZeroThreshold_oversampled_le D abs_moebiusReal_le_one
      (K := 2) (by norm_num) hM10 hX hw0 hw_le1 him_le_M
    have hM_half10 : 10 ≤ M / 2 := by omega
    have h2_1024 : (1024 : ℝ) ≤ (2 : ℝ) ^ (M / 2) := by
      have hp : (2 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (M / 2) :=
        pow_le_pow_right₀ one_le_two hM_half10
      norm_num at hp
      exact hp
    calc convolvedEulerEtaZeroThreshold D moebiusReal M X w
        ≤ 3 * (D : ℝ) / ((2 : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) := hover
      _ ≤ 3 * (2 : ℝ) ^ M / ((2 : ℝ) ^ M * (2 : ℝ) ^ (M / 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_le_two_pow (by norm_num)) (by positivity)
      _ = 3 / (2 : ℝ) ^ (M / 2) := by
          have hp0 : (2 : ℝ) ^ M ≠ 0 := by positivity
          field_simp [hp0]
      _ ≤ 3 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2_1024
      _ ≤ 1 / 300 := by norm_num
  have heta_ge : (1 / 12 : ℝ) ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ := by
    have h1 : (1 - w.re) * Real.log 2 ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ :=
      log_two_mul_sub_le_norm_one_sub_two_cpow hw_le1
    have hgap : (1 / 8 : ℝ) ≤ 1 - w.re := by rw [hw_re]; linarith
    have hlog : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hprod : (1 / 12 : ℝ) ≤ (1 - w.re) * Real.log 2 := by nlinarith
    exact hprod.trans h1
  have hnot_bad : ¬ ((1 / 2 : ℝ) <
      ‖riemannZeta w * dirichletSurgPoly D moebiusReal w - 1‖) := fun hgt =>
    ht.2 ⟨ht.1, hgt⟩
  have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly D moebiusReal w * riemannZeta w‖ := by
    have hclose : ‖dirichletSurgPoly D moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
      rw [mul_comm]; exact not_lt.mp hnot_bad
    have htri := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly D moebiusReal w * riemannZeta w)
    rw [norm_sub_rev, norm_one] at htri
    linarith
  have htarget_ge :
      (1 / 24 : ℝ) ≤
        ‖(1 - (2 : ℂ) ^ (1 - w)) * dirichletSurgPoly D moebiusReal w * riemannZeta w‖ := by
    rw [mul_assoc, norm_mul]
    calc (1 / 24 : ℝ) = (1 / 12 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ ‖1 - (2 : ℂ) ^ (1 - w)‖ * ‖dirichletSurgPoly D moebiusReal w * riemannZeta w‖ :=
          mul_le_mul heta_ge hmol_ge (by norm_num) (norm_nonneg _)
  have herr := norm_convolvedEulerEta_sub_eta_mul_le D moebiusReal hM1 X hw0 hw_ne1
  have hcarrier_ge : (1 / 30 : ℝ) ≤ ‖convolvedEulerEta D moebiusReal M X w‖ := by
    have htri := norm_sub_norm_le
      ((1 - (2 : ℂ) ^ (1 - w)) * dirichletSurgPoly D moebiusReal w * riemannZeta w)
      (convolvedEulerEta D moebiusReal M X w)
    linarith
  exact ⟨hthr_le, hcarrier_ge, by linarith⟩

/-- **Three-way Stage-3 `RiemannHypothesis` equivalence (`1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`):**
the following are unconditionally equivalent:
1. `RiemannHypothesis`;
2. pointwise domination `convolvedEulerEtaZeroThreshold D moebiusReal M X w < ‖convolvedEulerEta D moebiusReal M X w‖`
   by a pure dyadic-rational Euler–eta Möbius polynomial at every remaining right-strip point;
3. parameter-free asymptotic vanishing `alternatingHighDivisorTail (Nat.sqrt X) X w → 0` as `X → ∞`
   of the unaveraged alternating floor-quotient incomplete Möbius sum above `⌊√X⌋`. -/
theorem rh_iff_eulerEtaMobius_and_floorQuotient_sub_69993_above_184 :
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ D M X : ℕ, 1 ≤ D ∧ 1 ≤ M ∧
          convolvedEulerEtaZeroThreshold D moebiusReal M X w <
            ‖convolvedEulerEta D moebiusReal M X w‖) ∧
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        Tendsto (fun X : ℕ => alternatingHighDivisorTail (Nat.sqrt X) X w) atTop (𝓝 0)) := by
  have hclose :
      (∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w ≠ 0) →
        RiemannHypothesis := by
    intro hwin
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hlo hlt1 hζ
    by_cases hhi : (69993 / 80000 : ℝ) < w.re
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        hhi hζ
    · by_cases him : |w.im| ≤ 184
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hlt1 (by linarith) him).1 hζ
      · exact hwin w hlo (not_lt.mp hhi) (not_le.mp him) hζ
  have hsqrt_pow : ∀ᶠ X : ℕ in atTop, (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with X _
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun X hX => (Nat.le_sqrt).mpr hX⟩
  constructor
  · constructor
    · intro hRH w hlo hhi _
      have hw0 : 0 < w.re := by linarith
      have hw1 : w.re < 1 := by linarith
      have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
      have hζ : riemannZeta w ≠ 0 :=
        (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
          w hlo hw1
      have heta_ne : (1 - (2 : ℂ) ^ (1 - w)) ≠ 0 := by
        have hpos : 0 < (1 - w.re) * Real.log 2 :=
          mul_pos (by linarith) (Real.log_pos one_lt_two)
        exact norm_pos_iff.mp (hpos.trans_le (log_two_mul_sub_le_norm_one_sub_two_cpow hw1.le))
      have hQ1 : dirichletSurgPoly 1 moebiusReal w = 1 := by
        simp [dirichletSurgPoly, moebiusReal]
      have hpos : 0 < ‖(1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w‖ :=
        norm_pos_iff.mpr (mul_ne_zero heta_ne hζ)
      set C₁ : ℝ := (3 / (2 : ℝ) ^ (1 + 1)) * ∏ m ∈ Finset.range (1 + 1), ‖w + (m : ℂ)‖
      have hmaj0 : Tendsto (fun X : ℕ => C₁ * (X : ℝ) ^ (-(w.re + 1))) atTop (𝓝 0) := by
        simpa using
          (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop (by linarith : 0 < w.re + 1)).const_mul C₁
      obtain ⟨X₀, hX1, hlt⟩ :=
        ((eventually_ge_atTop 1).and (hmaj0.eventually (Iio_mem_nhds (half_pos hpos)))).exists
      have hthr_le :
          convolvedEulerEtaZeroThreshold 1 moebiusReal 1 X₀ w <
            ‖(1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w‖ / 2 := by
        have hb := convolvedEulerEtaZeroThreshold_le_rpow 1 abs_moebiusReal_le_one
          le_rfl hX1 hw0
        simp only [Nat.cast_one, one_pow, mul_one, show -w.re - (1 : ℝ) = -(w.re + 1) by ring] at hb
        exact hb.trans_lt hlt
      have herr := norm_convolvedEulerEta_sub_eta_mul_le 1 moebiusReal le_rfl X₀ hw0 hw_ne1
      rw [hQ1, mul_one] at herr
      have htri := norm_sub_norm_le
        ((1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w)
        (convolvedEulerEta 1 moebiusReal 1 X₀ w)
      exact ⟨1, 1, X₀, le_rfl, le_rfl, by linarith⟩
    · intro hdom
      refine hclose fun w hlo hhi him hζ => ?_
      obtain ⟨D, M, X, _, hM1, hgt⟩ := hdom w hlo hhi him
      have hw0 : 0 < w.re := by linarith
      have hw_ne1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hhi; norm_num at hhi
      exact (norm_convolvedEulerEta_le_zeroThreshold_of_zeta_eq_zero
        D moebiusReal hM1 X hw0 hw_ne1 hζ).not_gt hgt
  · constructor
    · intro hRH w hlo hhi _
      have hw0 : zetaZeroWidth = 0 :=
        riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH
      have habsc : 1 / 2 + zetaZeroWidth < w.re := by rw [hw0, add_zero]; exact hlo
      have hw1 : w.re < 1 := by linarith
      exact tendsto_alternatingHighDivisorTail_zero_of_abscissa_lt
        habsc hw1 hsqrt_top hlo hsqrt_pow
    · intro hlim
      refine hclose fun w hlo hhi him hζ => ?_
      have hw0 : 0 < w.re := by linarith
      have hw1 : w.re < 1 := by linarith
      obtain ⟨hne, hlim_one_sub⟩ :=
        tendsto_alternatingHighDivisorTail_of_zeta_eq_zero hw0 hw1 hζ hlo hsqrt_pow
      exact hne (tendsto_nhds_unique hlim_one_sub (hlim w hlo hhi him))

#print axioms convolvedEulerEta_eq_sub_highDivisor_add_taper
#print axioms norm_eulerEtaBoundaryTaper_le
#print axioms etaMoebiusSurgWeight_subhorizon
#print axioms sum_moebius_lowDivisors_altPartialSum_eq
#print axioms alternatingHighDivisorTail_eq_quotient_prefix_and_blocks
#print axioms norm_convolvedEulerEta_sub_eta_mul_le
#print axioms norm_convolvedEulerEta_le_zeroThreshold_of_zeta_eq_zero
#print axioms convolvedEulerEtaZeroThreshold_le_rpow
#print axioms convolvedEulerEtaZeroThreshold_oversampled_le
#print axioms norm_alternatingHighDivisorTail_sub_mollifierDefect_le
#print axioms tendsto_alternatingHighDivisorTail_of_zeta_eq_zero
#print axioms tendsto_alternatingHighDivisorTail_zero_of_abscissa_lt
#print axioms moebius_powerSaving_quarterHeight_convolvedEulerEta_margin
#print axioms rh_iff_eulerEtaMobius_and_floorQuotient_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
