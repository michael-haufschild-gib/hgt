import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.MollifiedAlignedCutoffMargin
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane
import GaloisForLFunctions.RHTower.ZetaEulerMaclaurinArbitraryOrder

/-!
# Arbitrary-Order Euler–Maclaurin Exponential Carrier, All-Exponent Sub-Horizon Möbius Annihilation, and Logarithmic Quotient Compression

This module couples `RHTower.zetaEulerMaclaurinMain` (arbitrary-order Euler–Maclaurin summation)
with Route RSD reflected Spira amplification and Route IMT / RMV pre-truncation Möbius Dirichlet
convolution:

1. **Half-height geometric decay and coupled exponential Euler–Maclaurin carrier
   (`abs_bernoulli_even_div_factorial_le`,
   `norm_riemannZeta_sub_zetaEulerMaclaurinMain_le_rpow_div_four_pow`,
   `expEMCarrier`, `norm_riemannZeta_sub_expEMCarrier_le`,
   `left_strict_witness_of_reflected_expEMCarrier_domination`,
   `rh_iff_reflected_and_antipodal_expEMCarrier_domination_sub_69993_above_184`)**:
   across `0 < Re z ≤ 1` (`z ≠ 1`), whenever `1 ≤ N`, `|Im z| ≤ 2 N`, and `2 m + 2 ≤ N`,
   `‖ζ(z) - zetaEulerMaclaurinMain m N z‖ ≤ N^{1 - Re z} / (4^m (Re z + 2 m + 1))`.
   Coupling `m = N / 2 - 1` (`expEMCarrier N z`) yields exponential accuracy
   `‖ζ(z) - expEMCarrier N z‖ ≤ 8 N^{1 - Re z} / 2^N` starting right at linear half-height
   `N = max 2 ⌈|Im z| / 2⌉₊`.

2. **All-exponent sub-horizon sharp-Möbius annihilation breaking `α < Re w`
   (`convolvedArbitraryEMCarrier`, `convolvedArbitraryEMZeroThreshold`,
   `convolvedArbitraryEMCarrier_moebius_eq`,
   `tendsto_convolvedArbitraryEMZeroThreshold_zero`,
   `exists_order_tendsto_convolvedArbitraryEMZeroThreshold_zero`)**:
   convolving `c(d) d^{-w}` (`1 ≤ d ≤ M`) against fixed-order `zetaEulerMaclaurinMain m (X / d) w`
   annihilates every `2 ≤ n ≤ M` identically for `c = moebiusReal` while decaying along every
   schedule `M(X) ≤ X^α` whenever `α < 1 - (1 - Re w) / (2 m + 2)`. As `m → ∞`, every power-law
   horizon `α ∈ (0, 1)` becomes admissible across the entire half-plane `Re w > 0` (`w ≠ 1`).

3. **Coupled exponential Möbius convolution, logarithmic quotient compression `M(X) ≍ X / log X`,
   and `σ`-independent `U^{5/4}` high-ordinate power saving
   (`convolvedExpEMCarrier`, `norm_convolvedExpEMCarrier_sub_mul_zeta_le`,
   `convolvedExpEMCarrier_moebius_eq`,
   `tendsto_convolvedExpEMZeroThreshold_log_quotient_zero`,
   `moebius_powerSaving_quarterHeight_convolvedExpEM_margin`)**:
   convolving `c(d) d^{-w}` against `expEMCarrier (X / d) w` bounds the `|ζ|`-free, `‖Q‖`-free
   zero threshold by `8 M X^{1 - Re w} / 2^{X / M}` whenever `M * max 2 ⌈|Im w| / 2⌉₊ ≤ X`,
   compressing the surviving Möbius hyperbola quotient range to logarithmic width `4 log X ≤ X / M(X)`
   and reducing the high-ordinate Möbius power-saving budget from `U^{5 / (4 σ)}` to the
   `σ`-independent integer `X = M * ⌈U / 4⌉₊ ≍ (1 / 4) U^{5/4}`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedDomination

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Half-Height Geometric Decay and Coupled Exponential Euler–Maclaurin Carrier -/

private lemma nat_cube_le_two_pow : ∀ {n : ℕ}, 10 ≤ n → n ^ 3 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have hk3 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by
          have : 0 ≤ k * k * (k - 4) + k * (k - 3) + (k - 1) := Nat.zero_le _
          nlinarith
        linarith [show (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) by ring]
      calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Uniform even-Bernoulli ratio bound `|B_{2m+2}| / (2m+2)! ≤ 4 / (2π)^{2m+2}` for all `m : ℕ`. -/
theorem abs_bernoulli_even_div_factorial_le (m : ℕ) :
    |((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) ≤
      4 / (2 * Real.pi) ^ (2 * m + 2) := by
  have hk : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
  have hb := (_root_.RHTower.DQPT.dqpt_abs_bernoulli_bounds hk).2
  have h4 := _root_.RHTower.DQPT.dqpt_four_le_two_pow hk
  rw [h2m] at hb h4
  have hfac : (0 : ℝ) < ((2 * m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 2) := by positivity
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / (2 : ℝ) ^ (2 * m + 2) := by
    have hdiv : 2 / (2 : ℝ) ^ (2 * m + 2) ≤ 1 / 2 :=
      (div_le_div_iff₀ h2pow_pos (by norm_num)).mpr (by linarith)
    linarith
  have hinv : ((1 : ℝ) - 2 / (2 : ℝ) ^ (2 * m + 2))⁻¹ ≤ 2 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at hi
    exact hi
  rw [div_le_iff₀ hfac]
  refine hb.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hinv
    (by positivity : 0 ≤ 2 * ((2 * m + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 2))
  linarith [show 2 * ((2 * m + 2).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 2) * 2 =
      4 / (2 * Real.pi) ^ (2 * m + 2) * ((2 * m + 2).factorial : ℝ) by ring]

/-- **Half-height geometric decay of arbitrary-order Euler–Maclaurin across `0 < Re z ≤ 1`:**
whenever `1 ≤ N`, `|Im z| ≤ 2 N`, and `2 m + 2 ≤ N` (`z ≠ 1`), every rising factor `z + i`
has modulus `≤ 3 N ≤ (2π / 2) N`, forcing geometric decay `4^{-m}` in the order `m`. -/
theorem norm_riemannZeta_sub_zetaEulerMaclaurinMain_le_rpow_div_four_pow
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) (hz_ne1 : z ≠ 1)
    {m N : ℕ} (hN1 : 1 ≤ N) (him : |z.im| ≤ 2 * (N : ℝ)) (hm : 2 * m + 2 ≤ N) :
    ‖riemannZeta z - _root_.RHTower.zetaEulerMaclaurinMain m N z‖ ≤
      (N : ℝ) ^ (1 - z.re) / ((4 : ℝ) ^ m * (z.re + (2 * (m : ℝ) + 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hm_r : 2 * (m : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hm
  have hrising : ‖_root_.RHTower.complexRisingFactor z (2 * m + 2)‖ ≤
      (3 * (N : ℝ)) ^ (2 * m + 2) := by
    unfold _root_.RHTower.complexRisingFactor
    rw [norm_prod]
    calc ∏ i ∈ Finset.range (2 * m + 2), ‖z + (i : ℂ)‖
        ≤ ∏ _i ∈ Finset.range (2 * m + 2), (3 * (N : ℝ)) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
          have hi_lt : i < 2 * m + 2 := Finset.mem_range.mp hi
          have hi_le : (i : ℝ) ≤ 2 * (m : ℝ) + 1 := by
            exact_mod_cast (by omega : i ≤ 2 * m + 1)
          have hdecomp : z + (i : ℂ) = ((z.re + (i : ℝ) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          rw [hdecomp]
          have htri := norm_add_le (((z.re + (i : ℝ) : ℝ) : ℂ)) ((z.im : ℂ) * Complex.I)
          have hre_nn : 0 ≤ z.re + (i : ℝ) := by positivity
          rw [Complex.norm_real, Real.norm_of_nonneg hre_nn, norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_eq_abs] at htri
          linarith
      _ = (3 * (N : ℝ)) ^ (2 * m + 2) := by
          rw [Finset.prod_const, Finset.card_range]
  have hprod_le :
      |((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
        ‖_root_.RHTower.complexRisingFactor z (2 * m + 2)‖ ≤
      (N : ℝ) ^ (2 * m + 2) / (4 : ℝ) ^ m := by
    have h2pow : (2 : ℝ) ^ (2 * m + 2) = 4 * (4 : ℝ) ^ m := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h4m_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    calc |((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
            ‖_root_.RHTower.complexRisingFactor z (2 * m + 2)‖
        ≤ (4 / (2 * Real.pi) ^ (2 * m + 2)) * (3 * (N : ℝ)) ^ (2 * m + 2) :=
          mul_le_mul (abs_bernoulli_even_div_factorial_le m) hrising (norm_nonneg _) (by positivity)
      _ = 4 * (3 * (N : ℝ) / (2 * Real.pi)) ^ (2 * m + 2) := by
          rw [div_pow]; ring
      _ ≤ 4 * ((N : ℝ) / 2) ^ (2 * m + 2) := by
          have hrat : 3 * (N : ℝ) / (2 * Real.pi) ≤ (N : ℝ) / 2 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [Real.pi_gt_three, hN_pos]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hrat _) (by norm_num)
      _ = (N : ℝ) ^ (2 * m + 2) / (4 : ℝ) ^ m := by
          rw [div_pow, h2pow]
          field_simp [h4m_ne]
  have hden_eq : z.re + ((2 * m + 2 : ℕ) : ℝ) - 1 = z.re + (2 * (m : ℝ) + 1) := by
    push_cast; ring
  have hden_pos : 0 < z.re + (2 * (m : ℝ) + 1) := by positivity
  have hrpow_tail_nn : 0 ≤ (N : ℝ) ^ (1 - z.re - ((2 * m + 2 : ℕ) : ℝ)) /
      (z.re + ((2 * m + 2 : ℕ) : ℝ) - 1) := by
    rw [hden_eq]; exact div_nonneg (Real.rpow_nonneg hN_pos.le _) hden_pos.le
  refine (_root_.RHTower.norm_riemannZeta_sub_zetaEulerMaclaurinMain_le hz0 hz_ne1 hN1 m).trans ?_
  refine (mul_le_mul_of_nonneg_right hprod_le hrpow_tail_nn).trans ?_
  rw [hden_eq, ← Real.rpow_natCast (N : ℝ) (2 * m + 2), div_mul_div_comm,
    ← Real.rpow_add hN_pos]
  have hexp : ((2 * m + 2 : ℕ) : ℝ) + (1 - z.re - ((2 * m + 2 : ℕ) : ℝ)) = 1 - z.re := by ring
  rw [hexp]

/-- Coupled half-order Euler–Maclaurin carrier `zetaEulerMaclaurinMain (N / 2 - 1) N z`,
achieving `O(N^{1 - Re z} 2^{-N})` accuracy starting at linear half-height `N = ⌈|Im z| / 2⌉₊`. -/
def expEMCarrier (N : ℕ) (z : ℂ) : ℂ :=
  _root_.RHTower.zetaEulerMaclaurinMain (N / 2 - 1) N z

/-- Explicit `ζ`-free exponential remainder bound `8 N^{1 - Re z} / 2^N` for `expEMCarrier N z`. -/
def expEMTruncationBound (N : ℕ) (z : ℂ) : ℝ :=
  8 * (N : ℝ) ^ (1 - z.re) / (2 : ℝ) ^ N

/-- **Exponential accuracy of `expEMCarrier N z` starting at linear half-height (`2 ≤ N`, `|Im z| ≤ 2 N`):**
across all `0 < Re z ≤ 1` (`z ≠ 1`), `‖ζ(z) - expEMCarrier N z‖ ≤ 8 N^{1 - Re z} / 2^N`. -/
theorem norm_riemannZeta_sub_expEMCarrier_le
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) (hz_ne1 : z ≠ 1)
    {N : ℕ} (hN2 : 2 ≤ N) (him : |z.im| ≤ 2 * (N : ℝ)) :
    ‖riemannZeta z - expEMCarrier N z‖ ≤ expEMTruncationBound N z := by
  have hN1 : 1 ≤ N := by omega
  have hm : 2 * (N / 2 - 1) + 2 ≤ N := by omega
  have hbase := norm_riemannZeta_sub_zetaEulerMaclaurinMain_le_rpow_div_four_pow
    hz0 hz1 hz_ne1 hN1 him hm
  unfold expEMCarrier expEMTruncationBound
  refine hbase.trans ?_
  have h2N : (2 : ℝ) ^ N ≤ 8 * (4 : ℝ) ^ (N / 2 - 1) := by
    have hexp : N ≤ 2 * (N / 2 - 1) + 3 := by omega
    calc (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * (N / 2 - 1) + 3) := pow_le_pow_right₀ one_le_two hexp
      _ = 8 * (4 : ℝ) ^ (N / 2 - 1) := by rw [pow_add, pow_mul]; norm_num; ring
  have hden_ge1 : (1 : ℝ) ≤ z.re + (2 * ((N / 2 - 1 : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) ≤ ((N / 2 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hrp_nn : 0 ≤ (N : ℝ) ^ (1 - z.re) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc (N : ℝ) ^ (1 - z.re) / ((4 : ℝ) ^ (N / 2 - 1) * (z.re + (2 * ((N / 2 - 1 : ℕ) : ℝ) + 1)))
      ≤ (N : ℝ) ^ (1 - z.re) / ((4 : ℝ) ^ (N / 2 - 1) * 1) := by
        refine div_le_div_of_nonneg_left hrp_nn (by positivity)
          (mul_le_mul_of_nonneg_left hden_ge1 (by positivity))
    _ = (N : ℝ) ^ (1 - z.re) / (4 : ℝ) ^ (N / 2 - 1) := by rw [mul_one]
    _ ≤ 8 * (N : ℝ) ^ (1 - z.re) / (2 : ℝ) ^ N := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

theorem tendsto_expEMTruncationBound_zero {z : ℂ} (hz0 : 0 < z.re) :
    Tendsto (fun N : ℕ => expEMTruncationBound N z) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun N : ℕ => 8 * (N : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop (by norm_num : (0 : ℝ) < 2)).const_mul 8
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with N _
    unfold expEMTruncationBound
    positivity
  · filter_upwards [eventually_ge_atTop 10] with N hN10
    unfold expEMTruncationBound
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hrp_le : (N : ℝ) ^ (1 - z.re) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 - z.re) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    have hcube : (N : ℝ) ^ 3 ≤ (2 : ℝ) ^ N := by exact_mod_cast nat_cube_le_two_pow hN10
    calc 8 * (N : ℝ) ^ (1 - z.re) / (2 : ℝ) ^ N
        ≤ 8 * (N : ℝ) / (N : ℝ) ^ 3 := by
          refine div_le_div₀ (by positivity) (by linarith) (by positivity) hcube
      _ = 8 * (N : ℝ) ^ (-2 : ℝ) := by
          rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            show 8 * (N : ℝ) / (N : ℝ) ^ ((3 : ℕ) : ℝ) =
              8 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((3 : ℕ) : ℝ)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_sub hN_pos]
          norm_num

theorem tendsto_expEMCarrier_zeta {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re ≤ 1) (hz_ne1 : z ≠ 1) :
    Tendsto (fun N : ℕ => expEMCarrier N z) atTop (𝓝 (riemannZeta z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_expEMTruncationBound_zero hz0)
  filter_upwards [eventually_ge_atTop (max 2 ⌈|z.im| / 2⌉₊)] with N hN
  rw [norm_sub_rev]
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hceil : (⌈|z.im| / 2⌉₊ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans hN)
  have him : |z.im| ≤ 2 * (N : ℝ) := by
    have hle := (Nat.le_ceil (|z.im| / 2)).trans hceil
    linarith
  exact norm_riemannZeta_sub_expEMCarrier_le hz0 hz1 hz_ne1 hN2 him

/-- **Half-height exponential reflected Route RSD witness production (`N ≥ ⌈|Im s| / 2⌉₊`):**
for `0 < Re s < 1 / 2` and `184 < |Im s|`, any single integer `N ≥ ⌈|Im s| / 2⌉₊` (in particular
already the linear half-height cutoff `N = ⌈|Im s| / 2⌉₊` whenever `‖ζ(1 - conj s)‖` exceeds
`16 |Im s|^{Re s} / 2^{⌈|Im s| / 2⌉₊}`) satisfying
`expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖` is amplified by
`(|Im s| / 7)^{1/2 - Re s} > 1` into `HasStrictPrimeGasWitness s hs0 Λ`. -/
theorem left_strict_witness_of_reflected_expEMCarrier_domination
    {s : ℂ} (hs0 : 0 < s.re) (hhi : s.re < 1 / 2) (him : 184 < |s.im|)
    {N : ℕ} (hN : ⌈|s.im| / 2⌉₊ ≤ N)
    (hdom : expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖) :
    0 < (|s.im| / 7) ^ (1 / 2 - s.re) *
        (‖expEMCarrier N (1 - conj s)‖ - expEMTruncationBound N (1 - conj s)) ∧
    (|s.im| / 7) ^ (1 / 2 - s.re) *
        (‖expEMCarrier N (1 - conj s)‖ - expEMTruncationBound N (1 - conj s)) ≤
      ‖riemannZeta s‖ ∧
    riemannZeta s ≠ 0 ∧
    ∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ := by
  set w : ℂ := 1 - conj s
  have hw0 : 0 < w.re := by simp [w]; linarith
  have hw1 : w.re < 1 := by simp [w]; linarith
  have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
  have hw_im : |w.im| = |s.im| := by simp [w]
  have hceil_ge2 : 2 ≤ ⌈|s.im| / 2⌉₊ :=
    Nat.lt_ceil.mpr (by norm_num; linarith : ((1 : ℕ) : ℝ) < |s.im| / 2)
  have hN2 : 2 ≤ N := hceil_ge2.trans hN
  have him_le : |w.im| ≤ 2 * (N : ℝ) := by
    rw [hw_im]
    have h1 : |s.im| / 2 ≤ (⌈|s.im| / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈|s.im| / 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hem := norm_riemannZeta_sub_expEMCarrier_le hw0 hw1.le hw_ne1 hN2 him_le
  have hzw_ge : ‖expEMCarrier N w‖ - expEMTruncationBound N w ≤ ‖riemannZeta w‖ := by
    have h := norm_sub_norm_le (expEMCarrier N w) (riemannZeta w)
    rw [norm_sub_rev] at h
    linarith
  have hspira := (strict_spira_zeta_amplification_above_oneHundredEightyFour hs0 hhi him).1
  have hr_pos : 0 < (|s.im| / 7) ^ (1 / 2 - s.re) := Real.rpow_pos_of_pos (by linarith) _
  have hpos : 0 < (|s.im| / 7) ^ (1 / 2 - s.re) *
      (‖expEMCarrier N w‖ - expEMTruncationBound N w) :=
    mul_pos hr_pos (sub_pos.mpr hdom)
  have hle : (|s.im| / 7) ^ (1 / 2 - s.re) *
      (‖expEMCarrier N w‖ - expEMTruncationBound N w) ≤ ‖riemannZeta s‖ :=
    (mul_le_mul_of_nonneg_left hzw_ge hr_pos.le).trans hspira
  have hζs : riemannZeta s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpos hle)
  exact ⟨hpos, hle, hζs,
    fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 (by linarith) hΛ).mpr hζs⟩

/-- **Four-way exponential-accuracy Stage-3 `RiemannHypothesis` equivalence starting at linear
half-height `N ≥ ⌈|Im s| / 2⌉₊` (`10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`):**
`RiemannHypothesis` is unconditionally equivalent to each of single-cutoff (`∃ N ≥ ⌈|Im s| / 2⌉₊`)
and cofinal (`∀ᶠ N in atTop`) reflected and reversed-antipodal `expEMCarrier` domination. -/
theorem rh_iff_reflected_and_antipodal_expEMCarrier_domination_sub_69993_above_184 :
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ N : ℕ, ⌈|s.im| / 2⌉₊ ≤ N ∧
          expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∀ᶠ N : ℕ in atTop,
          expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ N : ℕ, ⌈|s.im| / 2⌉₊ ≤ N ∧
          ‖expEMCarrier N (1 - conj s)‖ + expEMTruncationBound N s <
            ‖expEMCarrier N s‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∀ᶠ N : ℕ in atTop,
          ‖expEMCarrier N (1 - conj s)‖ + expEMTruncationBound N s <
            ‖expEMCarrier N s‖) := by
  have hrh_left : RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| → riemannZeta s ≠ 0 := by
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    constructor
    · intro hRH s hlo hhi _ h0
      have hs0 : 0 < s.re := by linarith
      have hs1 : s.re < 1 := by linarith
      exact hRH (1 - s) (by simp; linarith) (by simp; linarith)
        (_root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hs0 hs1)
    · intro hleft w hw_lo hw_hi hzw
      set s : ℂ := 1 - w
      have hs0 : 0 < s.re := by simp [s]; linarith
      have hs_hi : s.re < 1 / 2 := by simp [s]; linarith
      have hzs : riemannZeta s = 0 :=
        _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hzw (by linarith) hw_hi
      by_cases hreg : s.re < 10007 / 80000 ∨ |s.im| ≤ 184
      · rcases hreg with hlt | him
        · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
            hs0 hlt hzs
        · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
            hs0 (by linarith) hs_hi.ne him).1 hzs
      · rw [not_or, not_lt, not_le] at hreg
        exact hleft s hreg.1 hs_hi hreg.2 hzs
  have hpt : ∀ {s : ℂ}, 0 < s.re → s.re < 1 / 2 → 184 < |s.im| →
      (riemannZeta s ≠ 0 ↔
        ∃ N : ℕ, ⌈|s.im| / 2⌉₊ ≤ N ∧
          expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖) ∧
      (riemannZeta s ≠ 0 ↔
        ∀ᶠ N : ℕ in atTop,
          expEMTruncationBound N (1 - conj s) < ‖expEMCarrier N (1 - conj s)‖) ∧
      (riemannZeta s ≠ 0 ↔
        ∃ N : ℕ, ⌈|s.im| / 2⌉₊ ≤ N ∧
          ‖expEMCarrier N (1 - conj s)‖ + expEMTruncationBound N s <
            ‖expEMCarrier N s‖) ∧
      (riemannZeta s ≠ 0 ↔
        ∀ᶠ N : ℕ in atTop,
          ‖expEMCarrier N (1 - conj s)‖ + expEMTruncationBound N s <
            ‖expEMCarrier N s‖) := by
    intro s hs0 hhi him
    set w : ℂ := 1 - conj s
    have hw0 : 0 < w.re := by simp [w]; linarith
    have hw1 : w.re < 1 := by simp [w]; linarith
    have hw_ne1 : w ≠ 1 := fun h => hw1.ne (by rw [h, Complex.one_re])
    have hs1 : s.re < 1 := by linarith
    have hs_ne1 : s ≠ 1 := fun h => hs1.ne (by rw [h, Complex.one_re])
    have hzw_pos : riemannZeta s ≠ 0 → 0 < ‖riemannZeta w‖ := by
      intro hζs
      by_contra hle0
      have h0 : riemannZeta w = 0 :=
        norm_eq_zero.mp (le_antisymm (not_lt.mp hle0) (norm_nonneg _))
      have hcs0 := _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hw0 hw1
      rw [show 1 - w = conj s by simp [w], riemannZeta_conj] at hcs0
      have hnorm0 : ‖riemannZeta s‖ = 0 := by
        rw [← Complex.norm_conj (riemannZeta s), hcs0, norm_zero]
      exact hζs (norm_eq_zero.mp hnorm0)
    have hrefl_cof : riemannZeta s ≠ 0 →
        ∀ᶠ N : ℕ in atTop, expEMTruncationBound N w < ‖expEMCarrier N w‖ := by
      intro hζs
      have hlim := (tendsto_expEMCarrier_zeta hw0 hw1.le hw_ne1).norm.sub
        (tendsto_expEMTruncationBound_zero hw0)
      rw [sub_zero] at hlim
      filter_upwards [hlim.eventually (Ioi_mem_nhds (hzw_pos hζs))] with N hN
      exact sub_pos.mp hN
    have hantip_cof : riemannZeta s ≠ 0 →
        ∀ᶠ N : ℕ in atTop,
          ‖expEMCarrier N w‖ + expEMTruncationBound N s < ‖expEMCarrier N s‖ := by
      intro hζs
      have hgap : 0 < ‖riemannZeta s‖ - ‖riemannZeta w‖ :=
        sub_pos.mpr ((strict_spira_zeta_amplification_above_oneHundredEightyFour hs0 hhi him).2 hζs)
      have hlhs := (tendsto_expEMCarrier_zeta hw0 hw1.le hw_ne1).norm.add
        (tendsto_expEMTruncationBound_zero hs0)
      rw [add_zero] at hlhs
      have hdiff := (tendsto_expEMCarrier_zeta hs0 hs1.le hs_ne1).norm.sub hlhs
      filter_upwards [hdiff.eventually (Ioi_mem_nhds hgap)] with N hN
      exact sub_pos.mp hN
    have hantip_ex_imp :
        (∃ N : ℕ, ⌈|s.im| / 2⌉₊ ≤ N ∧
          ‖expEMCarrier N w‖ + expEMTruncationBound N s < ‖expEMCarrier N s‖) →
        riemannZeta s ≠ 0 := by
      rintro ⟨N, hN, hdom⟩ hzs0
      have hN2 : 2 ≤ N :=
        lt_of_lt_of_le (Nat.lt_ceil.mpr (by norm_num; linarith : ((1 : ℕ) : ℝ) < |s.im| / 2)) hN
      have him_le : |s.im| ≤ 2 * (N : ℝ) := by
        have h1 : |s.im| / 2 ≤ (⌈|s.im| / 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈|s.im| / 2⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hem := norm_riemannZeta_sub_expEMCarrier_le hs0 hs1.le hs_ne1 hN2 him_le
      rw [hzs0, zero_sub, norm_neg] at hem
      linarith [norm_nonneg (expEMCarrier N w)]
    refine ⟨⟨fun h => ((eventually_ge_atTop _).and (hrefl_cof h)).exists,
        fun ⟨N, hN, hdom⟩ =>
          (left_strict_witness_of_reflected_expEMCarrier_domination hs0 hhi him hN hdom).2.2.1⟩,
      ⟨hrefl_cof, fun hcof =>
        let ⟨N, hN, hdom⟩ := ((eventually_ge_atTop _).and hcof).exists
        (left_strict_witness_of_reflected_expEMCarrier_domination hs0 hhi him hN hdom).2.2.1⟩,
      ⟨fun h => ((eventually_ge_atTop _).and (hantip_cof h)).exists, hantip_ex_imp⟩,
      ⟨hantip_cof, fun hcof => hantip_ex_imp ((eventually_ge_atTop _).and hcof).exists⟩⟩
  refine ⟨hrh_left.trans ?_, hrh_left.trans ?_, hrh_left.trans ?_, hrh_left.trans ?_⟩
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => (hpt (by linarith) hhi him).1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => (hpt (by linarith) hhi him).2.1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => (hpt (by linarith) hhi him).2.2.1
  · refine forall_congr' fun s => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun him => (hpt (by linarith) hhi him).2.2.2

/-! ### Part 2: Fixed-Order Arbitrary-EM Möbius Convolution Breaking the `α < Re w` Barrier -/

/-- Intrinsic pre-truncation Dirichlet convolution of `c(d) d^{-w}` with arbitrary-order
`RHTower.zetaEulerMaclaurinMain m (X / d) w`. -/
def convolvedArbitraryEMCarrier (m M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 M,
    (c d : ℂ) * (d : ℂ) ^ (-w) * _root_.RHTower.zetaEulerMaclaurinMain m (X / d) w

/-- Explicit `|ζ(w)|`-free, `‖Q_{M,c}(w)‖`-free truncation threshold for `convolvedArbitraryEMCarrier`. -/
def convolvedArbitraryEMZeroThreshold (m M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) : ℝ :=
  (|((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
    ‖_root_.RHTower.complexRisingFactor w (2 * m + 2)‖ /
    (w.re + (2 * m + 2 : ℕ) - 1)) *
    ∑ d ∈ Finset.Icc 1 M,
      |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (1 - w.re - (2 * m + 2 : ℕ))

private lemma norm_real_mul_nat_cpow_neg_arb (r : ℝ) {d : ℕ} (hd : 1 ≤ d) (w : ℂ) :
    ‖(r : ℂ) * (d : ℂ) ^ (-w)‖ = |r| * (d : ℝ) ^ (-w.re) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]

theorem norm_convolvedArbitraryEMCarrier_sub_mul_zeta_le
    (m : ℕ) {M X : ℕ} (hMX : M ≤ X) (c : ℕ → ℝ) {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) :
    ‖convolvedArbitraryEMCarrier m M c X w - dirichletSurgPoly M c w * riemannZeta w‖ ≤
      convolvedArbitraryEMZeroThreshold m M c X w := by
  have hdiff : convolvedArbitraryEMCarrier m M c X w - dirichletSurgPoly M c w * riemannZeta w =
      ∑ d ∈ Finset.Icc 1 M,
        ((c d : ℂ) * (d : ℂ) ^ (-w)) *
          (_root_.RHTower.zetaEulerMaclaurinMain m (X / d) w - riemannZeta w) := by
    unfold convolvedArbitraryEMCarrier dirichletSurgPoly
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  unfold convolvedArbitraryEMZeroThreshold
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
  have hXd1 : 1 ≤ X / d :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [one_mul]; exact hdM.trans hMX)
  rw [norm_mul, norm_real_mul_nat_cpow_neg_arb (c d) hd1 w, norm_sub_rev]
  have hem := _root_.RHTower.norm_riemannZeta_sub_zetaEulerMaclaurinMain_le hw0 hw1 hXd1 m
  have hmul := mul_le_mul_of_nonneg_left hem
    (mul_nonneg (abs_nonneg (c d)) (Real.rpow_nonneg (Nat.cast_nonneg d) (-w.re)))
  refine hmul.trans (le_of_eq ?_)
  ring

/-- Exact decomposition of any divisor-indexed `zetaEulerMaclaurinMain (m_fn d) (X / d) w` sum
into `weightedRadialCutoff (dirichletSurgWeight M c) X w` minus its pole-and-Bernoulli boundary. -/
private lemma sum_zetaEulerMaclaurinMain_eq_weightedRadial_sub_boundary
    (m_fn : ℕ → ℕ) (M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) :
    (∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        _root_.RHTower.zetaEulerMaclaurinMain (m_fn d) (X / d) w) =
    weightedRadialCutoff (dirichletSurgWeight M c) X w -
      ∑ d ∈ Finset.Icc 1 M,
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          (((X / d : ℕ) : ℂ) ^ (1 - w) / (1 - w) +
            _root_.RHTower.zetaEMBoundary (m_fn d) w (X / d : ℕ)) := by
  have hmain : ∀ d : ℕ,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        _root_.RHTower.zetaEulerMaclaurinMain (m_fn d) (X / d) w =
      (c d : ℂ) * (d : ℂ) ^ (-w) * (∑ q ∈ Finset.Icc 1 (X / d), (q : ℂ) ^ (-w)) -
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          (((X / d : ℕ) : ℂ) ^ (1 - w) / (1 - w) +
            _root_.RHTower.zetaEMBoundary (m_fn d) w (X / d : ℕ)) := fun d => by
    unfold _root_.RHTower.zetaEulerMaclaurinMain
    ring
  simp_rw [hmain, Finset.sum_sub_distrib]
  congr 1
  unfold weightedRadialCutoff dirichletSurgWeight
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [Finset.mul_sum]
  have hite : ∀ n : ℕ, ((if d ∣ n then c d else 0 : ℝ) : ℂ) * (n : ℂ) ^ (-w) =
      if d ∣ n then (c d : ℂ) * (n : ℂ) ^ (-w) else 0 := fun n => by split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => d * q) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq1, hqX⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hq1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hqX⟩, dvd_mul_right d q⟩
  · intro n hn
    obtain ⟨hn_mem, hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_mem
    rcases hdn with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by rcases Nat.eq_zero_or_pos q with rfl | hq0 <;> [simp at hn1; exact hq0]
    rw [Nat.mul_div_right q hd_pos]
    exact Finset.mem_Icc.mpr ⟨hq1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnX)⟩
  · intro q _; exact Nat.mul_div_right q hd_pos
  · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
  · intro q _
    have hcpow : ((d * q : ℕ) : ℂ) ^ (-w) = (d : ℂ) ^ (-w) * (q : ℂ) ^ (-w) := by
      rw [Nat.cast_mul, show (d : ℂ) * (q : ℂ) = ((d : ℝ) : ℂ) * ((q : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg q)]
      simp
    rw [hcpow, mul_assoc]

/-- Exact sub-horizon sharp-Möbius annihilation (`1 ≤ M ≤ X`) for `convolvedArbitraryEMCarrier`:
every integer `2 ≤ n ≤ M` vanishes identically from the Dirichlet block. -/
theorem convolvedArbitraryEMCarrier_moebius_eq
    (m : ℕ) {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (w : ℂ) :
    convolvedArbitraryEMCarrier m M moebiusReal X w =
      1 + (∑ n ∈ Finset.Icc (M + 1) X, (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-w)) -
        ∑ d ∈ Finset.Icc 1 M,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            (((X / d : ℕ) : ℂ) ^ (1 - w) / (1 - w) +
              _root_.RHTower.zetaEMBoundary m w (X / d : ℕ)) := by
  unfold convolvedArbitraryEMCarrier
  rw [sum_zetaEulerMaclaurinMain_eq_weightedRadial_sub_boundary (fun _ => m) M moebiusReal X w]
  congr 1
  unfold weightedRadialCutoff
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [dirichletSurgWeight_moebiusReal_of_le le_rfl hM1]
  · intro n hn hn1
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    rw [dirichletSurgWeight_moebiusReal_of_le hn_lo hn_hi, if_neg hn1]
    simp
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩) hnot

/-- Closed-form `O_{m,w}(M^{2m+2} X^{-(Re w + 2m + 1)})` majorant for
`convolvedArbitraryEMZeroThreshold` whenever `2 M ≤ X` and `|c| ≤ 1`. -/
theorem convolvedArbitraryEMZeroThreshold_le_mul_rpow
    (m : ℕ) {M X : ℕ} (h2MX : 2 * M ≤ X) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    {w : ℂ} (hw0 : 0 < w.re) :
    convolvedArbitraryEMZeroThreshold m M c X w ≤
      ((2 : ℝ) ^ (w.re + (2 * (m : ℝ) + 1)) *
        (|((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
          ‖_root_.RHTower.complexRisingFactor w (2 * m + 2)‖ /
          (w.re + (2 * m + 2 : ℕ) - 1))) *
        ((M : ℝ) ^ (2 * m + 2) * (X : ℝ) ^ (-(w.re + (2 * (m : ℝ) + 1)))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [convolvedArbitraryEMZeroThreshold]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set β : ℝ := w.re + (2 * (m : ℝ) + 1)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hexp_eq : 1 - w.re - ((2 * m + 2 : ℕ) : ℝ) = -β := by
    dsimp only [β]; push_cast; ring
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (1 - w.re - (2 * m + 2 : ℕ)) ≤
        (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β) := by
    intro d hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdM_r : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdM
    set Q := X / d
    have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le hd_pos).mpr
      ((Nat.mul_le_mul_left 2 hdM).trans h2MX)
    have hX_le_2dQ : X ≤ 2 * d * Q := by
      have hdiv : d * Q + X % d = X := Nat.div_add_mod X d
      have hmod := Nat.mod_lt X hd_pos
      have h1 : X ≤ d * (Q + 1) := by
        have : d * Q + X % d < d * (Q + 1) := by
          rw [Nat.mul_add, mul_one]; exact Nat.add_lt_add_left hmod (d * Q)
        omega
      have h2 : d * (Q + 1) ≤ 2 * d * Q := by
        have : Q + 1 ≤ 2 * Q := by omega
        calc d * (Q + 1) ≤ d * (2 * Q) := Nat.mul_le_mul_left d this
          _ = 2 * d * Q := by ring
      exact h1.trans h2
    have hQ_ge : (X : ℝ) / (2 * (d : ℝ)) ≤ (Q : ℝ) := by
      have hcast : (X : ℝ) ≤ 2 * (d : ℝ) * (Q : ℝ) := by exact_mod_cast hX_le_2dQ
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hexp_eq]
    have hanti := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (X : ℝ) / (2 * (d : ℝ)))
      hQ_ge (by linarith : -β ≤ 0)
    have hrpow : (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-β) ≤
        (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β) := by
      calc (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-β)
          ≤ (d : ℝ) ^ (-w.re) * ((X : ℝ) / (2 * (d : ℝ))) ^ (-β) :=
            mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg hdr_pos.le _)
        _ = (2 : ℝ) ^ β * ((d : ℝ) ^ (-w.re) * (d : ℝ) ^ β) * (X : ℝ) ^ (-β) := by
            rw [Real.div_rpow hX_pos.le (by positivity),
              Real.mul_rpow zero_le_two hdr_pos.le,
              Real.rpow_neg zero_le_two β, Real.rpow_neg hdr_pos.le β]
            have h2_nz : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
            have hd_nz : (d : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hdr_pos _).ne'
            field_simp [h2_nz, hd_nz]
        _ = (2 : ℝ) ^ β * (d : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β) := by
            rw [← Real.rpow_add hdr_pos]
            have hexp_d : -w.re + β = ((2 * m + 1 : ℕ) : ℝ) := by
              dsimp only [β]; push_cast; ring
            rw [hexp_d, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdr_pos.le hdM_r _) (by positivity))
              (Real.rpow_nonneg hX_pos.le _)
    calc |c d| * (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-β)
        ≤ 1 * ((d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-β)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hc d)
            (mul_nonneg (Real.rpow_nonneg hdr_pos.le (-w.re))
              (Real.rpow_nonneg (Nat.cast_nonneg Q) (-β)))
      _ ≤ (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β) := by rw [one_mul]; exact hrpow
  unfold convolvedArbitraryEMZeroThreshold
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_le : ∑ d ∈ Finset.Icc 1 M,
      |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (1 - w.re - (2 * m + 2 : ℕ)) ≤
      (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 2) * (X : ℝ) ^ (-β) := by
    calc ∑ d ∈ Finset.Icc 1 M,
          |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (1 - w.re - (2 * m + 2 : ℕ))
        ≤ ∑ _d ∈ Finset.Icc 1 M, ((2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β)) :=
          Finset.sum_le_sum hterm
      _ = (M : ℝ) * ((2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 1) * (X : ℝ) ^ (-β)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = (2 : ℝ) ^ β * (M : ℝ) ^ (2 * m + 2) * (X : ℝ) ^ (-β) := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
          ring
  have hden_pos : 0 < w.re + ((2 * m + 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 2)
    linarith
  have hpref_nn : 0 ≤ |((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
      ‖_root_.RHTower.complexRisingFactor w (2 * m + 2)‖ /
      (w.re + (2 * m + 2 : ℕ) - 1) := by positivity
  refine (mul_le_mul_of_nonneg_left hsum_le hpref_nn).trans (le_of_eq ?_)
  dsimp only [β]
  ring

/-- **Breaking the `α < Re w` Möbius horizon barrier at fixed Euler–Maclaurin order `m`:**
whenever `α < 1 - (1 - Re w) / (2 m + 2)`, `convolvedArbitraryEMZeroThreshold m (M X) (c X) X w → 0`
along every schedule `M(X) ≤ X^α` (`2 M(X) ≤ X`, `|c| ≤ 1`). -/
theorem tendsto_convolvedArbitraryEMZeroThreshold_zero
    (m : ℕ) {c : ℕ → ℕ → ℝ} (hc : ∀ X d : ℕ, |c X d| ≤ 1)
    {w : ℂ} (hw0 : 0 < w.re) {α : ℝ}
    (hα : α < 1 - (1 - w.re) / (2 * (m : ℝ) + 2))
    {M : ℕ → ℕ} (h2M : ∀ᶠ X : ℕ in atTop, 2 * M X ≤ X)
    (hpow : ∀ᶠ X : ℕ in atTop, (M X : ℝ) ≤ (X : ℝ) ^ α) :
    Tendsto (fun X : ℕ => convolvedArbitraryEMZeroThreshold m (M X) (c X) X w) atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hgap : 0 < (w.re + (2 * (m : ℝ) + 1)) - (2 * (m : ℝ) + 2) * α := by
    have h1 : α * (2 * (m : ℝ) + 2) < 2 * (m : ℝ) + 2 - (1 - w.re) := by
      have := (lt_sub_iff_add_lt.mp hα)
      have hmul := mul_lt_mul_of_pos_right hα hm_pos
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hm_pos.ne'] at hmul
      exact hmul
    linarith
  set C_mw : ℝ := (2 : ℝ) ^ (w.re + (2 * (m : ℝ) + 1)) *
    (|((bernoulli (2 * m + 2) : ℚ) : ℝ)| / ((2 * m + 2).factorial : ℝ) *
      ‖_root_.RHTower.complexRisingFactor w (2 * m + 2)‖ /
      (w.re + (2 * m + 2 : ℕ) - 1))
  have hC_nn : 0 ≤ C_mw := by
    dsimp only [C_mw]
    have : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 2)
    have hden : 0 < w.re + ((2 * m + 2 : ℕ) : ℝ) - 1 := by linarith
    positivity
  have hmaj : Tendsto
      (fun X : ℕ => C_mw * (X : ℝ) ^ (-((w.re + (2 * (m : ℝ) + 1)) - (2 * (m : ℝ) + 2) * α)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap).const_mul C_mw
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    unfold convolvedArbitraryEMZeroThreshold
    have : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 2)
    have hden : 0 < w.re + ((2 * m + 2 : ℕ) : ℝ) - 1 := by linarith
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => ?_)
    positivity
  · filter_upwards [eventually_ge_atTop 1, h2M, hpow] with X hX1 h2MX hpowX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    refine (convolvedArbitraryEMZeroThreshold_le_mul_rpow m h2MX (hc X) hw0).trans ?_
    have hM_pow : (M X : ℝ) ^ (2 * m + 2) ≤ (X : ℝ) ^ ((2 * (m : ℝ) + 2) * α) := by
      calc (M X : ℝ) ^ (2 * m + 2)
          ≤ ((X : ℝ) ^ α) ^ (2 * m + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hpowX _
        _ = (X : ℝ) ^ ((2 * (m : ℝ) + 2) * α) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ α), ← Real.rpow_mul hX_pos.le]
            congr 1; push_cast; ring
    calc C_mw * ((M X : ℝ) ^ (2 * m + 2) * (X : ℝ) ^ (-(w.re + (2 * (m : ℝ) + 1))))
        ≤ C_mw * ((X : ℝ) ^ ((2 * (m : ℝ) + 2) * α) *
            (X : ℝ) ^ (-(w.re + (2 * (m : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM_pow (Real.rpow_nonneg hX_pos.le _)) hC_nn
      _ = C_mw * (X : ℝ) ^ (-((w.re + (2 * (m : ℝ) + 1)) - (2 * (m : ℝ) + 2) * α)) := by
          rw [← Real.rpow_add hX_pos]
          congr 2; ring

/-- **All-exponent admissibility (`α < 1`) across the entire half-plane `Re w > 0`:**
for **every** `0 < Re w` and **every** `α < 1` (even `α > Re w`), some fixed Euler–Maclaurin
order `m : ℕ` makes `convolvedArbitraryEMZeroThreshold m (M X) (c X) X w → 0` along all `M(X) ≤ X^α`. -/
theorem exists_order_tendsto_convolvedArbitraryEMZeroThreshold_zero
    {c : ℕ → ℕ → ℝ} (hc : ∀ X d : ℕ, |c X d| ≤ 1)
    {w : ℂ} (hw0 : 0 < w.re) {α : ℝ} (hα1 : α < 1)
    {M : ℕ → ℕ} (h2M : ∀ᶠ X : ℕ in atTop, 2 * M X ≤ X)
    (hpow : ∀ᶠ X : ℕ in atTop, (M X : ℝ) ≤ (X : ℝ) ^ α) :
    ∃ m : ℕ,
      Tendsto (fun X : ℕ => convolvedArbitraryEMZeroThreshold m (M X) (c X) X w) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - w.re) / (2 * (1 - α)))
  refine ⟨m, tendsto_convolvedArbitraryEMZeroThreshold_zero m hc hw0 ?_ h2M hpow⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hlt : 1 - w.re < (1 - α) * (2 * (m : ℝ) + 2) := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * (1 - α))).mp hm
    linarith
  have hdiv : (1 - w.re) / (2 * (m : ℝ) + 2) < 1 - α :=
    (div_lt_iff₀ hm_pos).mpr hlt
  linarith

/-! ### Part 3: Coupled Exponential EM Convolution, Logarithmic Quotient Compression, and `σ`-Independent `U^{5/4}` Power Saving -/

/-- Pre-truncation Dirichlet convolution of `c(d) d^{-w}` with the coupled exponential carrier
`expEMCarrier (X / d) w`. -/
def convolvedExpEMCarrier (M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * (d : ℂ) ^ (-w) * expEMCarrier (X / d) w

/-- Explicit `|ζ|`-free, `‖Q‖`-free exponential quotient-ratio threshold
`8 M X^{1 - Re w} / 2^{X / M}` for `convolvedExpEMCarrier`. -/
def convolvedExpEMZeroThreshold (M X : ℕ) (w : ℂ) : ℝ :=
  8 * (M : ℝ) * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M)

/-- Exact sub-horizon sharp-Möbius annihilation (`1 ≤ M ≤ X`) for `convolvedExpEMCarrier`:
every integer `2 ≤ n ≤ M` still vanishes identically from the Dirichlet block. -/
theorem convolvedExpEMCarrier_moebius_eq
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (w : ℂ) :
    convolvedExpEMCarrier M moebiusReal X w =
      1 + (∑ n ∈ Finset.Icc (M + 1) X, (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-w)) -
        ∑ d ∈ Finset.Icc 1 M,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            (((X / d : ℕ) : ℂ) ^ (1 - w) / (1 - w) +
              _root_.RHTower.zetaEMBoundary (X / d / 2 - 1) w (X / d : ℕ)) := by
  unfold convolvedExpEMCarrier expEMCarrier
  rw [sum_zetaEulerMaclaurinMain_eq_weightedRadial_sub_boundary
    (fun d => X / d / 2 - 1) M moebiusReal X w]
  congr 1
  unfold weightedRadialCutoff
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 M ∪ Finset.Icc (M + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [dirichletSurgWeight_moebiusReal_of_le le_rfl hM1]
  · intro n hn hn1
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    rw [dirichletSurgWeight_moebiusReal_of_le hn_lo hn_hi, if_neg hn1]
    simp
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩) hnot

/-- **Exponential quotient-ratio `|ζ|`-free, `‖Q‖`-free error bound (`M * max 2 ⌈|Im w| / 2⌉₊ ≤ X`):**
across `0 < Re w ≤ 1` (`w ≠ 1`) and `|c| ≤ 1`,
`‖convolvedExpEMCarrier M c X w - dirichletSurgPoly M c w * ζ(w)‖ ≤ 8 M X^{1 - Re w} / 2^{X / M}`. -/
theorem norm_convolvedExpEMCarrier_sub_mul_zeta_le
    {w : ℂ} {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M * max 2 ⌈|w.im| / 2⌉₊ ≤ X)
    {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    (hw0 : 0 < w.re) (hw1 : w.re ≤ 1) (hw_ne1 : w ≠ 1) :
    ‖convolvedExpEMCarrier M c X w - dirichletSurgPoly M c w * riemannZeta w‖ ≤
      convolvedExpEMZeroThreshold M X w := by
  have hdiff : convolvedExpEMCarrier M c X w - dirichletSurgPoly M c w * riemannZeta w =
      ∑ d ∈ Finset.Icc 1 M,
        ((c d : ℂ) * (d : ℂ) ^ (-w)) * (expEMCarrier (X / d) w - riemannZeta w) := by
    unfold convolvedExpEMCarrier dirichletSurgPoly
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hQM_ge : max 2 ⌈|w.im| / 2⌉₊ ≤ X / M :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hMX)
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      ‖((c d : ℂ) * (d : ℂ) ^ (-w)) * (expEMCarrier (X / d) w - riemannZeta w)‖ ≤
        8 * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M) := by
    intro d hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    have hQM_le_Qd : X / M ≤ X / d := Nat.div_le_div_left hdM hd_pos
    have hmax_le : max 2 ⌈|w.im| / 2⌉₊ ≤ X / d := hQM_ge.trans hQM_le_Qd
    have hQd2 : 2 ≤ X / d := (le_max_left _ _).trans hmax_le
    have him_Qd : |w.im| ≤ 2 * ((X / d : ℕ) : ℝ) := by
      have h1 : |w.im| / 2 ≤ (⌈|w.im| / 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈|w.im| / 2⌉₊ : ℝ) ≤ ((X / d : ℕ) : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans hmax_le)
      linarith
    rw [norm_mul, norm_real_mul_nat_cpow_neg_arb (c d) hd1 w, norm_sub_rev]
    have hd_rpow_le1 : (d : ℝ) ^ (-w.re) ≤ 1 := by
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      calc (d : ℝ) ^ (-w.re) ≤ (d : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hdr1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hcoef_le1 : |c d| * (d : ℝ) ^ (-w.re) ≤ 1 := by
      nlinarith [hc d, abs_nonneg (c d), Real.rpow_nonneg (Nat.cast_nonneg d) (-w.re)]
    have hem := norm_riemannZeta_sub_expEMCarrier_le hw0 hw1 hw_ne1 hQd2 him_Qd
    have hQd_le_X : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X d
    have hrp_le : ((X / d : ℕ) : ℝ) ^ (1 - w.re) ≤ (X : ℝ) ^ (1 - w.re) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hQd_le_X (by linarith)
    have hpow2 : (2 : ℝ) ^ (X / M) ≤ (2 : ℝ) ^ (X / d) :=
      pow_le_pow_right₀ one_le_two hQM_le_Qd
    calc |c d| * (d : ℝ) ^ (-w.re) * ‖riemannZeta w - expEMCarrier (X / d) w‖
        ≤ 1 * expEMTruncationBound (X / d) w :=
          mul_le_mul hcoef_le1 hem (norm_nonneg _) zero_le_one
      _ = 8 * ((X / d : ℕ) : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / d) := by
          rw [one_mul]; rfl
      _ ≤ 8 * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hpow2
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  calc ∑ d ∈ Finset.Icc 1 M,
        ‖((c d : ℂ) * (d : ℂ) ^ (-w)) * (expEMCarrier (X / d) w - riemannZeta w)‖
      ≤ ∑ _d ∈ Finset.Icc 1 M, (8 * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M)) :=
        Finset.sum_le_sum hterm
    _ = convolvedExpEMZeroThreshold M X w := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        unfold convolvedExpEMZeroThreshold
        ring

/-- **Logarithmic quotient compression (`M(X) ≍ X / log X`, shattering all `X^α` barriers):**
along any schedule `1 ≤ M X ≤ X` satisfying `4 * log X ≤ ⌊X / M X⌋` eventually,
`convolvedExpEMZeroThreshold (M X) X w → 0` at rate `O(X^{-1/2})` across all `0 < Re w`. -/
theorem tendsto_convolvedExpEMZeroThreshold_log_quotient_zero
    {w : ℂ} (hw0 : 0 < w.re)
    {M : ℕ → ℕ} (hMX : ∀ᶠ X : ℕ in atTop, M X ≤ X)
    (hlog : ∀ᶠ X : ℕ in atTop, 4 * Real.log (X : ℝ) ≤ ((X / M X : ℕ) : ℝ)) :
    Tendsto (fun X : ℕ => convolvedExpEMZeroThreshold (M X) X w) atTop (𝓝 0) := by
  have h4log2 : (5 / 2 : ℝ) ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmaj : Tendsto (fun X : ℕ => 8 * (X : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 8
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    unfold convolvedExpEMZeroThreshold
    positivity
  · filter_upwards [eventually_ge_atTop 1, hMX, hlog] with X hX1 hM_le hlogX
    unfold convolvedExpEMZeroThreshold
    have hX1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1_r
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1_r
    have hnum_le : (M X : ℝ) * (X : ℝ) ^ (1 - w.re) ≤ (X : ℝ) ^ (2 : ℝ) := by
      have hMr : (M X : ℝ) ≤ (X : ℝ) := by exact_mod_cast hM_le
      calc (M X : ℝ) * (X : ℝ) ^ (1 - w.re)
          ≤ (X : ℝ) * (X : ℝ) ^ (1 : ℝ) :=
            mul_le_mul hMr (Real.rpow_le_rpow_of_exponent_le hX1_r (by linarith))
              (Real.rpow_nonneg hX_pos.le _) hX_pos.le
        _ = (X : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
    have hden_ge : (X : ℝ) ^ (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (X / M X) := by
      rw [Real.rpow_def_of_pos hX_pos, ← Real.rpow_natCast (2 : ℝ) (X / M X),
        Real.rpow_def_of_pos zero_lt_two]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log (X : ℝ) * (5 / 2)
          ≤ Real.log (X : ℝ) * (4 * Real.log 2) :=
            mul_le_mul_of_nonneg_left h4log2 hlog_nn
        _ = Real.log 2 * (4 * Real.log (X : ℝ)) := by ring
        _ ≤ Real.log 2 * ((X / M X : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlogX (Real.log_pos one_lt_two).le
    calc 8 * (M X : ℝ) * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M X)
        ≤ 8 * (X : ℝ) ^ (2 : ℝ) / (X : ℝ) ^ (5 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (by linarith) (Real.rpow_pos_of_pos hX_pos _) hden_ge
      _ = 8 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hX_pos]
          norm_num

/-- **`σ`-independent quarter-height bilinear high-ordinate Möbius power-saving margin
(`X = M * ⌈U / 4⌉₊ ≍ (1 / 4) U^{5/4}`):**
in the high-ordinate window `1 / 2 < σ ≤ 1`, `U ≥ exp 100`, `M = ⌊U^{1/4}⌋₊`, `[T₁, T₂] ⊂ (U/4, U/2)`,
outside `badSet` of measure `≤ 4 B_mob (log U + 2)^5 U^{1 - (σ - 1/2)/5}`, **every** integer
budget `X` with `M * ⌈U / 4⌉₊ ≤ X` and `(X : ℝ) ≤ U ^ 2` (in particular the `σ`-independent
choice `X = M * ⌈U / 4⌉₊`) achieves `convolvedExpEMZeroThreshold M X (σ + i t) ≤ 1 / 10` and
`‖convolvedExpEMCarrier M moebiusReal X (σ + i t)‖ ≥ 2 / 5` uniformly for all `t ∈ [T₁, T₂] \ badSet`. -/
theorem moebius_powerSaving_quarterHeight_convolvedExpEM_margin :
    ∃ B_mob : ℝ, 0 < B_mob ∧
      ∀ {σ U T₁ T₂ : ℝ}, 1 / 2 < σ → σ ≤ 1 → Real.exp 100 ≤ U →
        U / 4 < T₁ → T₁ ≤ T₂ → T₂ < U / 2 →
        let M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
        let badSet : Set ℝ := {t ∈ Icc T₁ T₂ |
          (1 / 2 : ℝ) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
            dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖}
        MeasurableSet badSet ∧
        (volume badSet).toReal ≤
          4 * B_mob * (Real.log U + 2) ^ 5 * U ^ (1 - (σ - 1 / 2) / 5) ∧
        (M * ⌈U / 4⌉₊ ≤ M * ⌈U / 4⌉₊ ∧ ((M * ⌈U / 4⌉₊ : ℕ) : ℝ) ≤ U ^ 2) ∧
        ∀ {X : ℕ}, M * ⌈U / 4⌉₊ ≤ X → (X : ℝ) ≤ U ^ 2 →
          ∀ t ∈ Icc T₁ T₂ \ badSet,
            let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
            convolvedExpEMZeroThreshold M X w ≤ 1 / 10 ∧
            (2 / 5 : ℝ) ≤ ‖convolvedExpEMCarrier M moebiusReal X w‖ ∧
            convolvedExpEMZeroThreshold M X w + 3 / 10 ≤
              ‖convolvedExpEMCarrier M moebiusReal X w‖ := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  refine ⟨B_mob, hB_pos, fun {σ U T₁ T₂} hσ hσ1 hU hT₁ hT hT₂ => ?_⟩
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ hσ1 hU hT₁ hT hT₂
  set M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  have hU_big : (10000 : ℝ) ≤ U := by
    have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have hpow5 : (21 : ℝ) ^ 5 ≤ (Real.exp 20) ^ 5 := pow_le_pow_left₀ (by norm_num) he20 5
    rw [← Real.exp_nat_mul] at hpow5
    have he100 : Real.exp ((5 : ℕ) * 20) ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h21 : (10000 : ℝ) ≤ (21 : ℝ) ^ 5 := by norm_num
    linarith
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ U ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h1)
  have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hM_le_sqrt : (M : ℝ) ≤ U ^ (1 / 2 : ℝ) :=
    hM_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hwit_U2 : ((M * ⌈U / 4⌉₊ : ℕ) : ℝ) ≤ U ^ 2 := by
    push_cast
    have hceil_le : (⌈U / 4⌉₊ : ℝ) ≤ U / 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hU_sqrt : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < U)]; norm_num
    have hM_le_U : (M : ℝ) ≤ U := by
      have h1 : (1 : ℝ) ≤ U ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    nlinarith
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  refine ⟨hmeas, hvol, ⟨le_rfl, hwit_U2⟩, fun {X} hX_lo hX_hi t ht => ?_⟩
  dsimp only
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = σ := by simp [w]
  have hw0 : 0 < w.re := by rw [hw_re]; linarith
  have hw1 : w.re ≤ 1 := by rw [hw_re]; exact hσ1
  have ht_pos : 0 < t := by linarith [ht.1.1]
  have ht_hi : t < U / 2 := lt_of_le_of_lt ht.1.2 hT₂
  have hw_ne1 : w ≠ 1 := by
    intro he; have him := congrArg Complex.im he; simp [w] at him; linarith
  have hw_im : |w.im| = t := by
    have him : w.im = t := by simp [w]
    rw [him, abs_of_pos ht_pos]
  have hmax_le_ceil : max 2 ⌈|w.im| / 2⌉₊ ≤ ⌈U / 4⌉₊ := by
    refine max_le (Nat.lt_ceil.mpr (by norm_num; linarith : ((1 : ℕ) : ℝ) < U / 4)) ?_
    rw [hw_im]
    exact Nat.ceil_mono (by linarith)
  have hMX_budget : M * max 2 ⌈|w.im| / 2⌉₊ ≤ X :=
    (Nat.mul_le_mul_left M hmax_le_ceil).trans hX_lo
  have hQM_ge : ⌈U / 4⌉₊ ≤ X / M :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hX_lo)
  have hQM_10 : 10 ≤ X / M :=
    lt_of_lt_of_le (Nat.lt_ceil.mpr (by norm_num; linarith : ((9 : ℕ) : ℝ) < U / 4)) hQM_ge
  have hthr_le : convolvedExpEMZeroThreshold M X w ≤ 1 / 10 := by
    unfold convolvedExpEMZeroThreshold
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      have : 10 ≤ X := hQM_10.trans (Nat.div_le_self X M)
      exact_mod_cast (by omega : 1 ≤ X)
    have hXr_pow : (X : ℝ) ^ (1 - w.re) ≤ U := by
      rw [hw_re]
      calc (X : ℝ) ^ (1 - σ)
          ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ ≤ (U ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hX_hi (by norm_num)
        _ = U := by
            rw [← Real.rpow_natCast U 2, ← Real.rpow_mul (by linarith : 0 ≤ U)]
            norm_num
    have hnum_le : 8 * (M : ℝ) * (X : ℝ) ^ (1 - w.re) ≤ 8 * U ^ 2 := by
      have hM_le_U : (M : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ U ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have hU_sq : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < U)]; norm_num
        nlinarith
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ X) (1 - w.re)]
    have hden_ge : U ^ 3 / 64 ≤ (2 : ℝ) ^ (X / M) := by
      have hcube : ((X / M : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ (X / M) := by
        exact_mod_cast nat_cube_le_two_pow hQM_10
      have hU4_le : U / 4 ≤ ((X / M : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hQM_ge)
      have hpow3 : (U / 4) ^ 3 ≤ ((X / M : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hU4_le 3
      linarith [show (U / 4) ^ 3 = U ^ 3 / 64 by ring]
    calc 8 * (M : ℝ) * (X : ℝ) ^ (1 - w.re) / (2 : ℝ) ^ (X / M)
        ≤ (8 * U ^ 2) / (U ^ 3 / 64) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hnot_bad : ¬ ((1 / 2 : ℝ) <
      ‖riemannZeta w * dirichletSurgPoly M moebiusReal w - 1‖) := fun hgt =>
    ht.2 ⟨ht.1, hgt⟩
  have hmol_close : ‖dirichletSurgPoly M moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
    rw [mul_comm]; exact not_lt.mp hnot_bad
  have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly M moebiusReal w * riemannZeta w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly M moebiusReal w * riemannZeta w)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have herr := norm_convolvedExpEMCarrier_sub_mul_zeta_le hM1 hMX_budget habs_mob hw0 hw1 hw_ne1
  have hcarrier_ge : (2 / 5 : ℝ) ≤ ‖convolvedExpEMCarrier M moebiusReal X w‖ := by
    have h := norm_sub_norm_le (dirichletSurgPoly M moebiusReal w * riemannZeta w)
      (convolvedExpEMCarrier M moebiusReal X w)
    rw [norm_sub_rev] at h
    linarith
  exact ⟨hthr_le, hcarrier_ge, by linarith⟩

#print axioms abs_bernoulli_even_div_factorial_le
#print axioms norm_riemannZeta_sub_zetaEulerMaclaurinMain_le_rpow_div_four_pow
#print axioms norm_riemannZeta_sub_expEMCarrier_le
#print axioms left_strict_witness_of_reflected_expEMCarrier_domination
#print axioms rh_iff_reflected_and_antipodal_expEMCarrier_domination_sub_69993_above_184
#print axioms norm_convolvedArbitraryEMCarrier_sub_mul_zeta_le
#print axioms convolvedArbitraryEMCarrier_moebius_eq
#print axioms convolvedArbitraryEMZeroThreshold_le_mul_rpow
#print axioms tendsto_convolvedArbitraryEMZeroThreshold_zero
#print axioms exists_order_tendsto_convolvedArbitraryEMZeroThreshold_zero
#print axioms convolvedExpEMCarrier_moebius_eq
#print axioms norm_convolvedExpEMCarrier_sub_mul_zeta_le
#print axioms tendsto_convolvedExpEMZeroThreshold_log_quotient_zero
#print axioms moebius_powerSaving_quarterHeight_convolvedExpEM_margin

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedDomination
