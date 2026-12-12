import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.MollifiedAlignedCutoffMargin
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AntipodalAmplificationAndMultiPointWitnessExclusion
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane
import GaloisForLFunctions.RHTower.EMCarrier

/-!
# Intrinsic Euler–Maclaurin Möbius Convolution, Residue-Free Pole Cancellation, and Uniform Polynomial-Cutoff High-Ordinate Power Saving

This module fuses `RHTower.emCarrier` (first-order Euler–Maclaurin pole subtraction) with
pre-truncation Dirichlet convolution `dirichletSurgWeight M c`:

1. **Residue-free pole cancellation and `|ζ|`-free, `‖Q‖`-free remainder
   (`convolvedEMCarrier`, `convolvedEMZeroThreshold`,
   `norm_convolvedEMCarrier_sub_mul_zeta_le`, `convolvedEMZeroThreshold_le_mul_rpow`,
   `tendsto_convolvedEMZeroThreshold_super_sqrt_zero`)**:
   convolving `c(d) d^{-w}` directly against `emCarrier (X / d) w` cancels the `w = 1` pole
   term-by-term for **arbitrary** arithmetic weights `c` (with **no** `∑ c(d) / d = 0` constraint),
   approximating `dirichletSurgPoly M c w * riemannZeta w` across `Re w > 0` (`w ≠ 1`) within
   `convolvedEMZeroThreshold M c X w ≤ (2^{Re w} ‖w‖ / Re w) · M · X^{-Re w}` (`2 M ≤ X`, `|c| ≤ 1`).
   Along any super-square-root schedule `M(X) ≤ ⌊X^α⌋` (`α < Re w`), the zero threshold decays as
   `O_w(X^{-(Re w - α)}) → 0`.

2. **Exact sub-horizon sharp-Möbius annihilation without `(M, 4M]` modification and full-`X`
   floor-power collapse (`convolvedEMCarrier_eq_weightedRadial_add_poleSum`,
   `convolvedEMCarrier_moebius_eq`, `convolvedEMCarrier_fullMoebius_eq`)**:
   for unmodified sharp Möbius `moebiusReal` (`1 ≤ M ≤ X`), every `2 ≤ n ≤ M` cancels identically
   from the Dirichlet block while the `w = 1` pole is absorbed by the length-`M` floor-power sum
   `(w - 1)⁻¹ ∑_{1 ≤ d ≤ M} μ(d) d^{-w} ⌊X / d⌋^{1 - w}`; at `M = X` all `2 ≤ n ≤ X` vanish,
   collapsing `convolvedEMCarrier X moebiusReal X w` to `1 + (w - 1)⁻¹ ∑_{d=1}^X μ(d) d^{-w} ⌊X / d⌋^{1 - w}`.

3. **Uniform explicit polynomial-cutoff high-ordinate power-saving margin and Stage-3 `RH`
   equivalence (`moebius_powerSaving_explicit_polynomial_convolvedEM_margin`,
   `rh_iff_convolvedEM_moebius_margin_sub_69993_above_184`)**:
   in the power-saving window `1 / 2 < σ ≤ 1`, `U ≥ exp 100`, `M = ⌊U^{1/4}⌋₊`, `[T₁, T₂] ⊂ (U/4, U/2)`,
   outside `badSet` of measure `≤ 4 B_mob (log U + 2)^5 U^{1 - (σ - 1/2)/5}`, **every** integer
   budget `X` with `(20 (U + 2) M)^{1 / σ} ≤ X` (`X ≍ U^{5 / (4 σ)} ≤ U^{5/2}`) simultaneously
   achieves `convolvedEMZeroThreshold M moebiusReal X (σ + i t) + 1 / 10 ≤ 3 / 10 ≤ ‖convolvedEMCarrier M moebiusReal X (σ + i t)‖`
   across **all** `t ∈ [T₁, T₂] \ badSet` (replacing inexplicit `∃ K₀` exponential `9^{K₀}` shell
   depths with one `t`-uniform polynomial cutoff).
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

/-! ### Part 1: Intrinsic Euler–Maclaurin Convolved Carrier and Residue-Free `|ζ|`-Free Error Bound -/

/-- Intrinsic pre-truncation Dirichlet convolution of `c(d) d^{-w}` with `RHTower.emCarrier (X / d) w`
at mollifier cutoff `M` and total budget `X`. -/
def convolvedEMCarrier (M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * (d : ℂ) ^ (-w) * _root_.RHTower.emCarrier (X / d) w

/-- Explicit `|ζ(w)|`-free, `‖Q_{M,c}(w)‖`-free truncation threshold for `convolvedEMCarrier`. -/
def convolvedEMZeroThreshold (M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) : ℝ :=
  (‖w‖ / w.re) * ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re)

private lemma norm_real_mul_nat_cpow_neg_em (r : ℝ) {d : ℕ} (hd : 1 ≤ d) (w : ℂ) :
    ‖(r : ℂ) * (d : ℂ) ^ (-w)‖ = |r| * (d : ℝ) ^ (-w.re) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]

/-- **Residue-free `|ζ|`-free error bound (`1 ≤ M ≤ X`, `Re w > 0`, `w ≠ 1`):**
for **arbitrary** real coefficients `c : ℕ → ℝ` (with no `∑ c(d)/d = 0` condition),
`‖convolvedEMCarrier M c X w - dirichletSurgPoly M c w * riemannZeta w‖ ≤ convolvedEMZeroThreshold M c X w`. -/
theorem norm_convolvedEMCarrier_sub_mul_zeta_le
    {M X : ℕ} (hMX : M ≤ X) (c : ℕ → ℝ) {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) :
    ‖convolvedEMCarrier M c X w - dirichletSurgPoly M c w * riemannZeta w‖ ≤
      convolvedEMZeroThreshold M c X w := by
  have hdiff : convolvedEMCarrier M c X w - dirichletSurgPoly M c w * riemannZeta w =
      ∑ d ∈ Finset.Icc 1 M,
        ((c d : ℂ) * (d : ℂ) ^ (-w)) * (_root_.RHTower.emCarrier (X / d) w - riemannZeta w) := by
    unfold convolvedEMCarrier dirichletSurgPoly
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  unfold convolvedEMZeroThreshold
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
  have hXd1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [one_mul]; exact hdM.trans hMX)
  rw [norm_mul, norm_real_mul_nat_cpow_neg_em (c d) hd1 w, norm_sub_rev]
  have hem := _root_.RHTower.zeta_sub_emCarrier_norm_le hXd1 hw0 hw1
  have hmul := mul_le_mul_of_nonneg_left hem
    (mul_nonneg (abs_nonneg (c d)) (Real.rpow_nonneg (Nat.cast_nonneg d) (-w.re)))
  calc |c d| * (d : ℝ) ^ (-w.re) * ‖riemannZeta w - _root_.RHTower.emCarrier (X / d) w‖
      ≤ |c d| * (d : ℝ) ^ (-w.re) * (‖w‖ * ((X / d : ℕ) : ℝ) ^ (-w.re) / w.re) := hmul
    _ = ‖w‖ / w.re * (|c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re)) := by ring

/-- Pointwise zero bound at `ζ(w) = 0` (`1 ≤ M ≤ X`, `Re w > 0`, `w ≠ 1`):
`‖convolvedEMCarrier M c X w‖ ≤ convolvedEMZeroThreshold M c X w` with no `‖Q_{M,c}(w)‖` factor. -/
theorem norm_convolvedEMCarrier_le_zeroThreshold_of_zeta_eq_zero
    {M X : ℕ} (hMX : M ≤ X) (c : ℕ → ℝ)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w ≠ 1) (hζ : riemannZeta w = 0) :
    ‖convolvedEMCarrier M c X w‖ ≤ convolvedEMZeroThreshold M c X w := by
  simpa only [hζ, mul_zero, sub_zero] using norm_convolvedEMCarrier_sub_mul_zeta_le hMX c hw0 hw1

/-- Closed-form majorant `(2^{Re w} ‖w‖ / Re w) · M · X^{-Re w}` whenever `2 M ≤ X` and `|c| ≤ 1`. -/
theorem convolvedEMZeroThreshold_le_mul_rpow
    {M X : ℕ} (h2MX : 2 * M ≤ X) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    {w : ℂ} (hw0 : 0 < w.re) :
    convolvedEMZeroThreshold M c X w ≤
      ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [convolvedEMZeroThreshold]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re) ≤
        (2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by
    intro d hd
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    have hdr_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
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
    have hrpow : (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re) ≤
        (2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by
      have hanti := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (X : ℝ) / (2 * (d : ℝ)))
        hQ_ge (by linarith : -w.re ≤ 0)
      calc (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re)
          ≤ (d : ℝ) ^ (-w.re) * ((X : ℝ) / (2 * (d : ℝ))) ^ (-w.re) :=
            mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg hdr_pos.le _)
        _ = (2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by
            have h2_neg : (2 : ℝ) ^ (-w.re) = ((2 : ℝ) ^ w.re)⁻¹ := Real.rpow_neg zero_le_two w.re
            have h2_nz : (2 : ℝ) ^ w.re ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
            have hd_nz : (d : ℝ) ^ (-w.re) ≠ 0 := (Real.rpow_pos_of_pos hdr_pos _).ne'
            rw [Real.div_rpow hX_pos.le (by positivity), Real.mul_rpow zero_le_two hdr_pos.le, h2_neg]
            field_simp [hd_nz, h2_nz]
    calc |c d| * (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re)
        ≤ 1 * ((d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hc d)
            (mul_nonneg (Real.rpow_nonneg hdr_pos.le (-w.re))
              (Real.rpow_nonneg (Nat.cast_nonneg Q) (-w.re)))
      _ ≤ (2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := by rw [one_mul]; exact hrpow
  unfold convolvedEMZeroThreshold
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_le : ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re) ≤
      (M : ℝ) * ((2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re)) := by
    calc ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re) := Finset.sum_le_sum hterm
      _ = (M : ℝ) * ((2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hcoeff_nn : 0 ≤ ‖w‖ / w.re := div_nonneg (norm_nonneg w) hw0.le
  calc (‖w‖ / w.re) * ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) * ((X / d : ℕ) : ℝ) ^ (-w.re)
      ≤ (‖w‖ / w.re) * ((M : ℝ) * ((2 : ℝ) ^ w.re * (X : ℝ) ^ (-w.re))) :=
        mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    _ = ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (M : ℝ) * (X : ℝ) ^ (-w.re) := by ring

/-- **Super-square-root decay of `convolvedEMZeroThreshold` across `α < Re w`:**
for any unit-bounded family `|c X d| ≤ 1`, `0 < Re w`, `α < w.re`, and schedule `M : ℕ → ℕ` with
`2 * M X ≤ X` and `(M X : ℝ) ≤ (X : ℝ) ^ α` eventually,
`convolvedEMZeroThreshold (M X) (c X) X w → 0` as `X → ∞`. -/
theorem tendsto_convolvedEMZeroThreshold_super_sqrt_zero
    {c : ℕ → ℕ → ℝ} (hc : ∀ X d : ℕ, |c X d| ≤ 1)
    {w : ℂ} (hw0 : 0 < w.re) {α : ℝ} (hα : α < w.re) {M : ℕ → ℕ}
    (h2M : ∀ᶠ X : ℕ in atTop, 2 * M X ≤ X)
    (hpow : ∀ᶠ X : ℕ in atTop, (M X : ℝ) ≤ (X : ℝ) ^ α) :
    Tendsto (fun X : ℕ => convolvedEMZeroThreshold (M X) (c X) X w) atTop (𝓝 0) := by
  have hgap : 0 < w.re - α := sub_pos.mpr hα
  have hmaj : Tendsto
      (fun X : ℕ => ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (X : ℝ) ^ (-(w.re - α)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap).const_mul
        ((2 : ℝ) ^ w.re * ‖w‖ / w.re)
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    unfold convolvedEMZeroThreshold
    exact mul_nonneg (div_nonneg (norm_nonneg w) hw0.le) (Finset.sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · filter_upwards [eventually_ge_atTop 1, h2M, hpow] with X hX1 h2MX hpowX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    refine (convolvedEMZeroThreshold_le_mul_rpow h2MX (hc X) hw0).trans ?_
    calc ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (M X : ℝ) * (X : ℝ) ^ (-w.re)
        ≤ ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (X : ℝ) ^ α * (X : ℝ) ^ (-w.re) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpowX (by positivity))
            (Real.rpow_nonneg hX_pos.le _)
      _ = ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * ((X : ℝ) ^ α * (X : ℝ) ^ (-w.re)) := by ring
      _ = ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (X : ℝ) ^ (-(w.re - α)) := by
          rw [← Real.rpow_add hX_pos]; congr 2; ring

/-! ### Part 2: Exact Sub-Horizon Sharp-Möbius Decomposition and Full-`X` Floor-Power Collapse -/

/-- Exact decomposition of `convolvedEMCarrier` into `weightedRadialCutoff (dirichletSurgWeight M c)`
plus the length-`M` floor-power counterterm `∑_{1 ≤ d ≤ M} c(d) d^{-w} ⌊X / d⌋^{1 - w} / (w - 1)`. -/
theorem convolvedEMCarrier_eq_weightedRadial_add_poleSum
    (M : ℕ) (c : ℕ → ℝ) (X : ℕ) (w : ℂ) :
    convolvedEMCarrier M c X w =
      weightedRadialCutoff (dirichletSurgWeight M c) X w +
        ∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) * (((X / d : ℕ) : ℂ) ^ (1 - w) / (w - 1)) := by
  unfold convolvedEMCarrier _root_.RHTower.emCarrier _root_.RHTower.emPole
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  unfold weightedRadialCutoff dirichletSurgWeight _root_.RHTower.dirichletPoly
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

/-- **Sub-horizon sharp-Möbius annihilation without `(M, 4M]` modification (`1 ≤ M ≤ X`):**
every `2 ≤ n ≤ M` vanishes identically from the Dirichlet block of `convolvedEMCarrier M moebiusReal X w`. -/
theorem convolvedEMCarrier_moebius_eq
    {M X : ℕ} (hM1 : 1 ≤ M) (hMX : M ≤ X) (w : ℂ) :
    convolvedEMCarrier M moebiusReal X w =
      1 + (∑ n ∈ Finset.Icc (M + 1) X, (dirichletSurgWeight M moebiusReal n : ℂ) * (n : ℂ) ^ (-w)) +
        ∑ d ∈ Finset.Icc 1 M,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * (((X / d : ℕ) : ℂ) ^ (1 - w) / (w - 1)) := by
  rw [convolvedEMCarrier_eq_weightedRadial_add_poleSum]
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

/-- **Full-`X` Möbius collapse (`M = X ≥ 1`):**
at `M = X`, every `2 ≤ n ≤ X` is annihilated by Möbius inversion, collapsing
`convolvedEMCarrier X moebiusReal X w` identically to `1` plus the pure floor-power sum. -/
theorem convolvedEMCarrier_fullMoebius_eq {X : ℕ} (hX1 : 1 ≤ X) (w : ℂ) :
    convolvedEMCarrier X moebiusReal X w =
      1 + ∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * (((X / d : ℕ) : ℂ) ^ (1 - w) / (w - 1)) := by
  rw [convolvedEMCarrier_moebius_eq hX1 le_rfl w]
  have hempty : Finset.Icc (X + 1) X = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty, add_zero]

/-! ### Part 3: Uniform Explicit Polynomial-Cutoff High-Ordinate Power Saving and Stage-3 `RH` Equivalence -/

/-- **Uniform explicit polynomial-cutoff high-ordinate Möbius power-saving margin (`X ≍ U^{5/(4σ)}`):**
in the high-ordinate window `1 / 2 < σ ≤ 1`, `U ≥ exp 100`, `M = ⌊U^{1/4}⌋₊`, `[T₁, T₂] ⊂ (U/4, U/2)`,
outside `badSet` of measure `≤ 4 B_mob (log U + 2)^5 U^{1 - (σ - 1/2)/5}`, **every** integer
budget `X : ℕ` satisfying `(20 * (U + 2) * M)^{1 / σ} ≤ X` simultaneously achieves
`convolvedEMZeroThreshold M moebiusReal X (σ + i t) + 1 / 10 ≤ 3 / 10 ≤ ‖convolvedEMCarrier M moebiusReal X (σ + i t)‖`
across **all** `t ∈ [T₁, T₂] \ badSet`. -/
theorem moebius_powerSaving_explicit_polynomial_convolvedEM_margin :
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
        ∀ {X : ℕ}, (20 * (U + 2) * (M : ℝ)) ^ (1 / σ) ≤ (X : ℝ) →
          2 * M ≤ X ∧
          ∀ t ∈ Icc T₁ T₂ \ badSet,
            let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
            convolvedEMZeroThreshold M moebiusReal X w ≤ 1 / 5 ∧
            (3 / 10 : ℝ) ≤ ‖convolvedEMCarrier M moebiusReal X w‖ ∧
            convolvedEMZeroThreshold M moebiusReal X w + 1 / 10 ≤
              ‖convolvedEMCarrier M moebiusReal X w‖ := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  refine ⟨B_mob, hB_pos, fun {σ U T₁ T₂} hσ hσ1 hU hT₁ hT hT₂ => ?_⟩
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ hσ1 hU hT₁ hT hT₂
  refine ⟨hmeas, hvol, fun {X} hX_pow => ?_⟩
  set M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  have hσ0 : 0 < σ := by linarith
  have hU16 : (16 : ℝ) ≤ U := by
    have he100 : (16 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact he100.trans hU
  have hM1 : 1 ≤ M := by
    have h2 : (2 : ℝ) ≤ U ^ (1 / 4 : ℝ) := by
      have h16_pow : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [← h16_pow]
      exact Real.rpow_le_rpow (by norm_num) hU16 (by norm_num)
    exact Nat.le_floor (by linarith)
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set B : ℝ := 20 * (U + 2) * (M : ℝ)
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have h1_div_σ : (1 : ℝ) ≤ 1 / σ := (one_le_div hσ0).mpr hσ1
  have hB_le_X : B ≤ (X : ℝ) := by
    have hr := Real.rpow_le_rpow_of_exponent_le hB1 h1_div_σ
    rw [Real.rpow_one] at hr
    exact hr.trans hX_pow
  have h2M_le_X : 2 * M ≤ X := by
    have h2Mr : (2 * M : ℝ) ≤ (X : ℝ) := by
      have : (2 * M : ℝ) ≤ B := by dsimp only [B]; nlinarith
      exact this.trans hB_le_X
    exact_mod_cast h2Mr
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le hB_pos hB_le_X
  have hX_neg_σ : (X : ℝ) ^ (-σ) ≤ B⁻¹ := by
    have hB_le_Xσ : B ≤ (X : ℝ) ^ σ := by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hX_pow hσ0.le
      rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hσ0.ne', Real.rpow_one] at hr
      exact hr
    rw [Real.rpow_neg hX_pos.le]
    exact inv_anti₀ hB_pos hB_le_Xσ
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  refine ⟨h2M_le_X, fun t ht => ?_⟩
  dsimp only
  set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = σ := by simp [w]
  have hw0 : 0 < w.re := by rw [hw_re]; exact hσ0
  have ht_pos : 0 < t := by linarith [ht.1.1]
  have ht_hi : t < U / 2 := lt_of_le_of_lt ht.1.2 hT₂
  have hw_ne1 : w ≠ 1 := by
    intro he
    have him := congrArg Complex.im he
    simp [w] at him
    linarith
  have hw_norm : ‖w‖ ≤ U + 2 := by
    have htri := norm_add_le (σ : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hσ0.le, Real.norm_of_nonneg ht_pos.le] at htri
    linarith
  have h2σ_le : (2 : ℝ) ^ σ ≤ 2 := by
    calc (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hσ1
      _ = 2 := Real.rpow_one 2
  have hcoeff_le : (2 : ℝ) ^ w.re * ‖w‖ / w.re ≤ 4 * (U + 2) := by
    rw [hw_re, div_le_iff₀ hσ0]
    have hmul : (2 : ℝ) ^ σ * ‖w‖ ≤ 2 * (U + 2) :=
      mul_le_mul h2σ_le hw_norm (norm_nonneg w) zero_le_two
    nlinarith
  have hthr_le : convolvedEMZeroThreshold M moebiusReal X w ≤ 1 / 5 := by
    refine (convolvedEMZeroThreshold_le_mul_rpow h2M_le_X habs_mob hw0).trans ?_
    calc ((2 : ℝ) ^ w.re * ‖w‖ / w.re) * (M : ℝ) * (X : ℝ) ^ (-w.re)
        ≤ (4 * (U + 2)) * (M : ℝ) * B⁻¹ := by
          rw [hw_re] at hcoeff_le ⊢
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg M))
            hX_neg_σ (Real.rpow_nonneg hX_pos.le _) (by positivity)
      _ = 1 / 5 := by
          dsimp only [B]
          have hU2_ne : U + 2 ≠ 0 := by linarith
          have hM_ne : (M : ℝ) ≠ 0 := by linarith
          field_simp [hU2_ne, hM_ne]
          norm_num
  have hnot_bad : ¬ ((1 / 2 : ℝ) <
      ‖riemannZeta w * dirichletSurgPoly M moebiusReal w - 1‖) := fun hgt =>
    ht.2 ⟨ht.1, hgt⟩
  have hmol_close : ‖dirichletSurgPoly M moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
    rw [mul_comm]
    exact not_lt.mp hnot_bad
  have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly M moebiusReal w * riemannZeta w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly M moebiusReal w * riemannZeta w)
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hMX : M ≤ X := (by omega : M ≤ 2 * M).trans h2M_le_X
  have herr := norm_convolvedEMCarrier_sub_mul_zeta_le hMX moebiusReal hw0 hw_ne1
  have hcarrier_ge : (3 / 10 : ℝ) ≤ ‖convolvedEMCarrier M moebiusReal X w‖ := by
    have h := norm_sub_norm_le (dirichletSurgPoly M moebiusReal w * riemannZeta w)
      (convolvedEMCarrier M moebiusReal X w)
    rw [norm_sub_rev] at h
    linarith
  exact ⟨hthr_le, hcarrier_ge, by linarith⟩

/-- **Stage-3 residual-strip `RiemannHypothesis` equivalence for `convolvedEMCarrier`
(`1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`):**
`RiemannHypothesis` is unconditionally equivalent to every remaining strip point admitting a finite
sharp-Möbius pair `(M, X)` (`1 ≤ M ≤ X`) where `convolvedEMCarrier M moebiusReal X w` beats
`convolvedEMZeroThreshold M moebiusReal X w`. -/
theorem rh_iff_convolvedEM_moebius_margin_sub_69993_above_184 :
    RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ M X : ℕ, 1 ≤ M ∧ M ≤ X ∧
          convolvedEMZeroThreshold M moebiusReal X w <
            ‖convolvedEMCarrier M moebiusReal X w‖ := by
  rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
  constructor
  · intro hRH w hlo hhi _
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
    have hζ : riemannZeta w ≠ 0 := hRH w hlo hw1
    have hpos : 0 < ‖riemannZeta w‖ := norm_pos_iff.mpr hζ
    have hQ1 : dirichletSurgPoly 1 moebiusReal w = 1 := by simp [dirichletSurgPoly, moebiusReal]
    have habs : ∀ X d : ℕ, |moebiusReal d| ≤ 1 := fun _ d => by
      unfold moebiusReal
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
          Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
        exact zero_le_one
    have hthr0 := tendsto_convolvedEMZeroThreshold_super_sqrt_zero
      (c := fun _ d => moebiusReal d) habs hw0 (α := 0) hw0
      (M := fun _ => 1) (eventually_ge_atTop 2)
      (by filter_upwards [eventually_ge_atTop 1] with X _; simp)
    obtain ⟨X₀, hX2, hthr_lt⟩ :=
      ((eventually_ge_atTop 2).and (hthr0.eventually (Iio_mem_nhds (half_pos hpos)))).exists
    have h1X : 1 ≤ X₀ := by omega
    have herr := norm_convolvedEMCarrier_sub_mul_zeta_le h1X moebiusReal hw0 hw_ne1
    rw [hQ1, one_mul] at herr
    have htri := norm_sub_norm_le (riemannZeta w) (convolvedEMCarrier 1 moebiusReal X₀ w)
    rw [norm_sub_rev] at htri
    exact ⟨1, X₀, le_rfl, h1X, by linarith⟩
  · intro hconv w hlo hhi hζ
    by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt hζ
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hhi (by linarith) him).1 hζ
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨M, X, _, hMX, hmarg⟩ := hconv w hlo hreg.1 hreg.2
      have hw0 : 0 < w.re := by linarith
      have hw_ne1 : w ≠ 1 := fun he => hhi.ne (by rw [he, Complex.one_re])
      exact (norm_convolvedEMCarrier_le_zeroThreshold_of_zeta_eq_zero
        hMX moebiusReal hw0 hw_ne1 hζ).not_gt hmarg

#print axioms norm_convolvedEMCarrier_sub_mul_zeta_le
#print axioms norm_convolvedEMCarrier_le_zeroThreshold_of_zeta_eq_zero
#print axioms convolvedEMZeroThreshold_le_mul_rpow
#print axioms tendsto_convolvedEMZeroThreshold_super_sqrt_zero
#print axioms convolvedEMCarrier_eq_weightedRadial_add_poleSum
#print axioms convolvedEMCarrier_moebius_eq
#print axioms convolvedEMCarrier_fullMoebius_eq
#print axioms moebius_powerSaving_explicit_polynomial_convolvedEM_margin
#print axioms rh_iff_convolvedEM_moebius_margin_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedDomination
