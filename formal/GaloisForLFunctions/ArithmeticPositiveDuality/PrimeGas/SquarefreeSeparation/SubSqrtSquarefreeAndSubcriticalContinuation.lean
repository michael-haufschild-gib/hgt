import GaloisForLFunctions.ConjugateDiagonalGeometry.NearLineLogMean.TheRegularPartOfSquarefreeSections
import GaloisForLFunctions.BiScaleUncertainty.SquarefreeCancellationTransfer
import GaloisForLFunctions.RHTower.MobiusMertensAbscissaLittlewood
import GaloisForLFunctions.RHTower.Sieve.DirichletTruncationError
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation

/-!
# Power-Saving Mertens-to-Squarefree Transfer, Sub-Critical Continuation Across `Re s = 1 / 2`, and Singularity-Free Dyadic Squarefree Separation

This module transfers unconditional power-saving Mertens cancellation (`zetaZeroAbscissa ≤ 69993 / 80000`)
into the squarefree counting discrepancy `SquarefreeDiscrepancy.error x = ∑_{n ≤ x} μ(n)^2 - (6 / π^2) x`,
extends `SquarefreeDiscrepancy.moment` and `squarefreeRegularPart` holomorphically across `Re s = 1 / 2`
down to `Re s > 80000 / 170007`, and eliminates the `(Re s - 1 / 2)⁻¹` truncation singularity on Route SFD:

1. **Power-saving Mertens-to-squarefree transfer (`abs_squarefree_count_sub_le_of_mertens_rpow`,
   `exists_squarefree_error_rpow_of_mertens_rpow`, `exists_unconditional_squarefree_error_rpow`,
   `exists_squarefree_error_le_eight_div_seventeen`)**:
   any power-saving Mertens bound `|M(n)| ≤ C_M n^b` (`0 < b < 1`) implies
   `|∑_{n=1}^N μ(n)^2 - (6 / π^2) N| ≤ D + 6 C_M N D^{b - 2}` for all `1 ≤ D ≤ N` and hence
   `|error x| ≤ C' x^{1 / (3 - b)}` for all `x ≥ 1`. Unconditionally (`zetaZeroAbscissa ≤ 69993 / 80000`),
   `|error x| ≤ C_α x^α` holds for every `α > 80000 / 170007` (concretely at `α = 8 / 17 < 1 / 2`,
   saving `x^{-1 / 34}` below `√x`; under `RiemannHypothesis`, for every `α > 2 / 5`).

2. **Sub-critical holomorphic continuation across `Re s = 1 / 2` to `Re s > 80000 / 170007`
   (`integrable_moment_above_80000_div_170007`, `differentiableAt_moment_above_80000_div_170007`,
   `differentiableAt_squarefreeRegularPart_above_80000_div_170007`,
   `moment_poleCleared_identity_above_80000_div_170007`,
   `squarefreeRegularPart_eq_quotient_above_80000_div_170007`,
   `moment_half_eq`, `response_eq_one_iff_below_90007_div_170007`)**:
   both `SquarefreeDiscrepancy.moment` and `squarefreeRegularPart` continue holomorphically to
   `Re s > 80000 / 170007`, where `2 Re s > 160000 / 170007 > 69993 / 80000` guarantees `ζ(2s) ≠ 0`
   at every `s ≠ 1 / 2`. At `s = 1 / 2`, `moment (1 / 2) = 12 / π^2 = 2 · squarefreeDensity`;
   moreover `SquarefreeDiscrepancy.response a = 1 ↔ riemannZeta (1 - a) = 0` extends across the
   entire critical line `Re a = 1 / 2` (`a ≠ 1 / 2`) into `0 < Re a < 90007 / 170007`.

3. **Singularity-free closed-strip Route SFD truncation, critical-line zero detection, and Stage-3
   `RiemannHypothesis` equivalence (`exists_closedHalfPlane_squarefree_quotient_and_dyadic_error`,
   `criticalLine_dyadicSquarefree_tendsto_and_zero_iff`,
   `rh_iff_dyadicSquarefree_witness_sub_69993_above_184`)**:
   across all `1 / 2 ≤ Re s` (`s ∉ {1 / 2, 1}`) and `X ≥ 1`, both `squarefreeSection X s` (pole-subtracted)
   and `dyadicSquarefreeDifference X s` converge with uniform power-saving error
   `O((1 + 34 ‖s‖) X^{8 / 17 - Re s})` free of `(Re s - 1 / 2)⁻¹`, detecting critical-line zeros
   `s = 1 / 2 + i t` (`t ≠ 0`) and characterizing `RiemannHypothesis` on
   `1 / 2 < Re s ≤ 69993 / 80000 ∧ 184 < |Im s|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation

open Complex Filter Set MeasureTheory Finset ArithmeticFunction Asymptotics
open scoped Topology ComplexConjugate BigOperators ArithmeticFunction.Moebius
open _root_.RHTower.SquarefreeDiscrepancy (count error kernel moment response)
open _root_.RHTower.Sieve (squarefreeDensity)
open GaloisForLFunctions.ConjugateDiagonalGeometry.NearLineLogMean
  (squarefreeSection squarefreeSection_eq_positive squarefreeRegularPart
   weightedCountError squarefree_density_primitive dyadicSquarefreeDifference)

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Power-Saving Mertens-to-Squarefree Discrepancy Transfer -/

private lemma sum_Ioc_eq_prefix_sub' (f : ℕ → ℝ) {D R : ℕ} (hDR : D ≤ R) :
    (∑ n ∈ Finset.Ioc D R, f n) =
      (∑ n ∈ Finset.range (R + 1), f n) - ∑ n ∈ Finset.range (D + 1), f n := by
  have he : Finset.Ioc D R = Finset.Ico (D + 1) (R + 1) := by ext n; simp
  rw [he, Finset.sum_Ico_eq_sub _ (by omega : D + 1 ≤ R + 1)]

private lemma mobius_abel_tail' (w : ℕ → ℝ) {D R : ℕ} (hDR : D ≤ R) :
    (∑ n ∈ Finset.Ioc D R, ((μ n : ℤ) : ℝ) * w n) =
      _root_.RHTower.Sieve.mertensM R * w R - _root_.RHTower.Sieve.mertensM D * w D +
        ∑ n ∈ Finset.Ico D R, _root_.RHTower.Sieve.mertensM n * (w n - w (n + 1)) := by
  rw [sum_Ioc_eq_prefix_sub' _ hDR,
    _root_.RHTower.deningerAbelSummation _ _ R,
    _root_.RHTower.deningerAbelSummation _ _ D,
    Finset.sum_Ico_eq_sub _ hDR]
  simp only [_root_.RHTower.deningerPartialSum, _root_.RHTower.Sieve.mertensM]
  ring

private lemma rpow_weighted_telescoping (b : ℝ) (w : ℕ → ℝ) {D R : ℕ} (hDR : D ≤ R) :
    (R : ℝ) ^ b * w R + (D : ℝ) ^ b * w D +
        (∑ n ∈ Finset.Ico D R, (n : ℝ) ^ b * (w n - w (n + 1))) =
      2 * (D : ℝ) ^ b * w D +
        ∑ n ∈ Finset.Ioc D R, ((n : ℝ) ^ b - ((n - 1 : ℕ) : ℝ) ^ b) * w n := by
  induction R, hDR using Nat.le_induction with
  | base => simp; ring
  | succ R hDR ih =>
    have he : Finset.Ioc D (R + 1) = insert (R + 1) (Finset.Ioc D R) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [Finset.sum_Ico_succ_top hDR, he, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    linarith [ih]

private lemma rpow_sub_pred_le {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) :
    (n : ℝ) ^ b - ((n - 1 : ℕ) : ℝ) ^ b ≤ (n : ℝ) ^ (b - 1) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp [Real.zero_rpow hb0.ne']
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    set u : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    have hu_pos : 0 < u := div_pos hn1_pos hn_pos
    have hu_le1 : u ≤ 1 := (div_le_one hn_pos).mpr (by rw [hn1_cast]; linarith)
    have hpow_ge : u ^ (1 : ℝ) ≤ u ^ b :=
      Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hb1
    rw [Real.rpow_one] at hpow_ge
    have hudiv : u ^ b = ((n - 1 : ℕ) : ℝ) ^ b / (n : ℝ) ^ b := by
      dsimp only [u]
      exact Real.div_rpow hn1_pos.le hn_pos.le b
    rw [hudiv, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos b)] at hpow_ge
    have hmul : u * (n : ℝ) ^ b = (n : ℝ) ^ b - (n : ℝ) ^ (b - 1) := by
      dsimp only [u]
      rw [hn1_cast, sub_div, div_self hn_pos.ne', sub_mul, one_mul,
        div_mul_eq_mul_div, one_mul, ← Real.rpow_sub_one hn_pos.ne' b]
    linarith

private lemma sum_Ioc_rpow_sub_three_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {D R : ℕ} (hD : 1 ≤ D) :
    (∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 3)) ≤ (D : ℝ) ^ (b - 2) := by
  by_cases hDR : D ≤ R
  · have hbij : (∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 3)) =
        ∑ j ∈ Finset.range (R - D), (((j + D + 1 : ℕ) : ℝ)) ^ (-(3 - b)) := by
      refine Finset.sum_nbij' (fun n => n - (D + 1)) (fun j => j + D + 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_range.mpr (by omega)
      · intro j hj; have := Finset.mem_range.mp hj
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n hn; have := (Finset.mem_Ioc.mp hn).1; omega
      · intro j _; omega
      · intro n hn
        have heq : n - (D + 1) + D + 1 = n := by
          have := (Finset.mem_Ioc.mp hn).1; omega
        rw [heq, show b - 3 = -(3 - b) by ring]
    rw [hbij]
    have hsum : Summable (fun j : ℕ => (((j + D + 1 : ℕ) : ℝ)) ^ (-(3 - b))) := by
      have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 - b))) :=
        Real.summable_nat_rpow.mpr (by linarith)
      exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 - b))) (D + 1)).mpr h0).congr
        fun j => by push_cast; congr 1; ring
    calc (∑ j ∈ Finset.range (R - D), (((j + D + 1 : ℕ) : ℝ)) ^ (-(3 - b)))
        ≤ ∑' j : ℕ, (((j + D + 1 : ℕ) : ℝ)) ^ (-(3 - b)) :=
          hsum.sum_le_tsum _ fun _ _ => by positivity
      _ ≤ (D : ℝ) ^ (1 - (3 - b)) / ((3 - b) - 1) :=
          _root_.RHTower.Sieve.tsum_tail_rpow_neg_le (by linarith) hD
      _ = (D : ℝ) ^ (b - 2) / (2 - b) := by
          rw [show 1 - (3 - b) = b - 2 by ring, show 3 - b - 1 = 2 - b by ring]
      _ ≤ (D : ℝ) ^ (b - 2) :=
          div_le_self (Real.rpow_nonneg (Nat.cast_nonneg D) _) (by linarith)
  · have hemp : Finset.Ioc D R = ∅ := Finset.Ioc_eq_empty hDR
    rw [hemp, Finset.sum_empty]
    exact Real.rpow_nonneg (Nat.cast_nonneg D) _

/-- **Power-weighted signed Möbius tail inequality:**
if `|M(n)| ≤ C_M n^b` (`0 < b ≤ 1`) for all `n ≥ D ≥ 1` and `w` is nonnegative and nonincreasing
above `D`, then `|∑_{n ∈ Ioc D R} μ(n) w(n)| ≤ C_M (2 D^b w(D) + ∑_{n ∈ Ioc D R} n^{b - 1} w(n))`. -/
theorem abs_mobius_weighted_tail_le_of_rpow {D R : ℕ} (hD : 1 ≤ D) (hDR : D ≤ R)
    {b C_M : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hC : 0 ≤ C_M)
    (hM : ∀ n : ℕ, D ≤ n → |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b)
    (w : ℕ → ℝ) (hw0 : ∀ n : ℕ, D ≤ n → 0 ≤ w n)
    (hw : ∀ n : ℕ, D ≤ n → w (n + 1) ≤ w n) :
    |∑ n ∈ Finset.Ioc D R, ((μ n : ℤ) : ℝ) * w n| ≤
      C_M * (2 * (D : ℝ) ^ b * w D + ∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 1) * w n) := by
  have hboundary : ∀ n : ℕ, D ≤ n →
      |_root_.RHTower.Sieve.mertensM n * w n| ≤ C_M * ((n : ℝ) ^ b * w n) := fun n hn => by
    rw [abs_mul, abs_of_nonneg (hw0 n hn), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM n hn) (hw0 n hn)
  have hsum : |∑ n ∈ Finset.Ico D R, _root_.RHTower.Sieve.mertensM n * (w n - w (n + 1))| ≤
      C_M * ∑ n ∈ Finset.Ico D R, (n : ℝ) ^ b * (w n - w (n + 1)) := by
    calc |∑ n ∈ Finset.Ico D R, _root_.RHTower.Sieve.mertensM n * (w n - w (n + 1))|
        ≤ ∑ n ∈ Finset.Ico D R, |_root_.RHTower.Sieve.mertensM n * (w n - w (n + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico D R, C_M * ((n : ℝ) ^ b * (w n - w (n + 1))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hdiff := sub_nonneg.mpr (hw n (Finset.mem_Ico.mp hn).1)
          rw [abs_mul, abs_of_nonneg hdiff, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM n (Finset.mem_Ico.mp hn).1) hdiff
      _ = C_M * ∑ n ∈ Finset.Ico D R, (n : ℝ) ^ b * (w n - w (n + 1)) :=
          (Finset.mul_sum _ _ _).symm
  rw [mobius_abel_tail' w hDR]
  calc |_root_.RHTower.Sieve.mertensM R * w R - _root_.RHTower.Sieve.mertensM D * w D +
          ∑ n ∈ Finset.Ico D R, _root_.RHTower.Sieve.mertensM n * (w n - w (n + 1))|
      ≤ (|_root_.RHTower.Sieve.mertensM R * w R| + |_root_.RHTower.Sieve.mertensM D * w D|) +
          |∑ n ∈ Finset.Ico D R, _root_.RHTower.Sieve.mertensM n * (w n - w (n + 1))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (C_M * ((R : ℝ) ^ b * w R) + C_M * ((D : ℝ) ^ b * w D)) +
          C_M * ∑ n ∈ Finset.Ico D R, (n : ℝ) ^ b * (w n - w (n + 1)) :=
        add_le_add (add_le_add (hboundary R hDR) (hboundary D le_rfl)) hsum
    _ = C_M * ((R : ℝ) ^ b * w R + (D : ℝ) ^ b * w D +
          ∑ n ∈ Finset.Ico D R, (n : ℝ) ^ b * (w n - w (n + 1))) := by ring
    _ = C_M * (2 * (D : ℝ) ^ b * w D +
          ∑ n ∈ Finset.Ioc D R, ((n : ℝ) ^ b - ((n - 1 : ℕ) : ℝ) ^ b) * w n) := by
        rw [rpow_weighted_telescoping b w hDR]
    _ ≤ C_M * (2 * (D : ℝ) ^ b * w D +
          ∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 1) * w n) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
        refine Finset.sum_le_sum fun n hn => ?_
        have hnD : D ≤ n := (Finset.mem_Ioc.mp hn).1.le
        exact mul_le_mul_of_nonneg_right (rpow_sub_pred_le hb0 hb1 (hD.trans hnD)) (hw0 n hnD)

/-- **Reciprocal-square Möbius density tail under power-saving Mertens cancellation:**
if `|M(n)| ≤ C_M n^b` (`0 < b < 1`) for all `n ≥ D ≥ 1`, then
`|∑_{n=1}^D μ(n) / n^2 - 6 / π^2| ≤ 3 C_M D^{b - 2}`. -/
theorem abs_mobius_density_tail_le_of_rpow {D : ℕ} (hD : 1 ≤ D)
    {b C_M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hC : 0 ≤ C_M)
    (hM : ∀ n : ℕ, D ≤ n → |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b) :
    |(∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) - squarefreeDensity| ≤
      3 * C_M * (D : ℝ) ^ (b - 2) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfinite : ∀ R : ℕ, D ≤ R →
      |∑ n ∈ Finset.Ioc D R, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2| ≤
        3 * C_M * (D : ℝ) ^ (b - 2) := by
    intro R hDR
    have hb := abs_mobius_weighted_tail_le_of_rpow hD hDR hb0 hb1.le hC hM
      (fun n => 1 / (n : ℝ) ^ 2)
      (fun _ _ => by positivity)
      (fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hD.trans hn)
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        push_cast; nlinarith)
    have hD_term : 2 * (D : ℝ) ^ b * (1 / (D : ℝ) ^ 2) = 2 * (D : ℝ) ^ (b - 2) := by
      rw [mul_one_div, div_eq_mul_inv, ← Real.rpow_natCast (D : ℝ) 2,
        ← Real.rpow_neg hD_pos.le, mul_assoc, ← Real.rpow_add hD_pos]
      congr 2; push_cast; ring
    have hsum_term : (∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 1) * (1 / (n : ℝ) ^ 2)) ≤
        (D : ℝ) ^ (b - 2) := by
      have hcongr : (∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 1) * (1 / (n : ℝ) ^ 2)) =
          ∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 3) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hD.trans (Finset.mem_Ioc.mp hn).1.le)
        rw [mul_one_div, div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      rw [hcongr]
      exact sum_Ioc_rpow_sub_three_le hb0 hb1 hD
    simpa only [mul_one_div] using hb.trans (by
      rw [hD_term]
      calc C_M * (2 * (D : ℝ) ^ (b - 2) +
              ∑ n ∈ Finset.Ioc D R, (n : ℝ) ^ (b - 1) * (1 / (n : ℝ) ^ 2))
          ≤ C_M * (2 * (D : ℝ) ^ (b - 2) + (D : ℝ) ^ (b - 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_term) hC
        _ = 3 * C_M * (D : ℝ) ^ (b - 2) := by ring)
  have hlim := _root_.RHTower.Sieve.summable_moebius_div_sq.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hprefix : (∑ n ∈ Finset.range (D + 1), ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) =
      ∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
    have he : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [he, Finset.sum_insert (by simp)]; simp
  have hbound : ∀ᶠ R : ℕ in atTop,
      |(∑ n ∈ Finset.range (R + 1), ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) -
        ∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2| ≤
          3 * C_M * (D : ℝ) ^ (b - 2) := by
    filter_upwards [eventually_ge_atTop D] with R hR
    rw [← hprefix, ← sum_Ioc_eq_prefix_sub' _ hR]
    exact hfinite R hR
  have ht := le_of_tendsto ((hlim.sub_const
    (∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2)).abs) hbound
  simpa only [squarefreeDensity, abs_sub_comm] using ht

/-- **Power-saving Mertens-to-squarefree counting transfer (`1 ≤ D ≤ N`):**
if `|M(n)| ≤ C_M n^b` (`0 < b < 1`) for all `n ≥ D ≥ 1`, then
`|∑_{n=1}^N μ(n)^2 - (6 / π^2) N| ≤ D + 6 C_M N D^{b - 2}`. -/
theorem abs_squarefree_count_sub_le_of_mertens_rpow {N D : ℕ} (hD : 1 ≤ D) (hDN : D ≤ N)
    {b C_M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hC : 0 ≤ C_M)
    (hM : ∀ n : ℕ, D ≤ n → |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b) :
    |(∑ n ∈ Finset.Icc 1 N, ((μ n : ℤ) : ℝ) ^ 2) - squarefreeDensity * (N : ℝ)| ≤
      (D : ℝ) + 6 * C_M * (N : ℝ) * (D : ℝ) ^ (b - 2) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let w : ℕ → ℝ := fun n => ((N / (n * n) : ℕ) : ℝ)
  have hwle : ∀ n : ℕ, w n ≤ (N : ℝ) / (n : ℝ) ^ 2 := fun n => by
    simpa [w, pow_two] using (Nat.cast_div_le (m := N) (n := n * n) (α := ℝ))
  have hmono : ∀ n : ℕ, D ≤ n → w (n + 1) ≤ w n := fun n hn => by
    dsimp only [w]
    exact_mod_cast Nat.div_le_div_left (by nlinarith : n * n ≤ (n + 1) * (n + 1))
      (by nlinarith [hD, hn] : 0 < n * n)
  have htail : |∑ n ∈ Finset.Ioc D N, ((μ n : ℤ) : ℝ) * w n| ≤
      3 * C_M * (N : ℝ) * (D : ℝ) ^ (b - 2) := by
    have hb := abs_mobius_weighted_tail_le_of_rpow hD hDN hb0 hb1.le hC hM w
      (fun _ _ => Nat.cast_nonneg _) hmono
    have hD_term : 2 * (D : ℝ) ^ b * w D ≤ 2 * (N : ℝ) * (D : ℝ) ^ (b - 2) := by
      calc 2 * (D : ℝ) ^ b * w D
          ≤ 2 * (D : ℝ) ^ b * ((N : ℝ) / (D : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hwle D) (by positivity)
        _ = 2 * (N : ℝ) * ((D : ℝ) ^ b * ((D : ℝ) ^ 2)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = 2 * (N : ℝ) * (D : ℝ) ^ (b - 2) := by
            rw [← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_neg hD_pos.le,
              ← Real.rpow_add hD_pos]
            congr 2; push_cast; ring
    have hsum_w : (∑ n ∈ Finset.Ioc D N, (n : ℝ) ^ (b - 1) * w n) ≤
        (N : ℝ) * (D : ℝ) ^ (b - 2) := by
      calc (∑ n ∈ Finset.Ioc D N, (n : ℝ) ^ (b - 1) * w n)
          ≤ ∑ n ∈ Finset.Ioc D N, (n : ℝ) ^ (b - 1) * ((N : ℝ) / (n : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun n _ =>
              mul_le_mul_of_nonneg_left (hwle n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = (N : ℝ) * ∑ n ∈ Finset.Ioc D N, (n : ℝ) ^ (b - 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              exact_mod_cast (hD.trans (Finset.mem_Ioc.mp hn).1.le)
            rw [div_eq_mul_inv, mul_left_comm _ (N : ℝ),
              ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
              ← Real.rpow_add hn_pos]
            congr 2; push_cast; ring
        _ ≤ (N : ℝ) * (D : ℝ) ^ (b - 2) :=
            mul_le_mul_of_nonneg_left (sum_Ioc_rpow_sub_three_le hb0 hb1 hD) (Nat.cast_nonneg N)
    exact hb.trans (by
      calc C_M * (2 * (D : ℝ) ^ b * w D + ∑ n ∈ Finset.Ioc D N, (n : ℝ) ^ (b - 1) * w n)
          ≤ C_M * (2 * (N : ℝ) * (D : ℝ) ^ (b - 2) + (N : ℝ) * (D : ℝ) ^ (b - 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hD_term hsum_w) hC
        _ = 3 * C_M * (N : ℝ) * (D : ℝ) ^ (b - 2) := by ring)
  have hhead : |∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)| ≤
      (D : ℝ) := by
    calc |∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)|
        ≤ ∑ n ∈ Finset.Icc 1 D, |((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 := (Finset.mem_Icc.mp hn).1
          have hnn : 1 ≤ n * n := by nlinarith
          have hfrac := _root_.RHTower.natDiv_frac_mem (N := N) hnn
          have hfrac' : |w n - (N : ℝ) / (n : ℝ) ^ 2| ≤ 1 := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hwle n))]
            simpa [w, pow_two] using hfrac.2.le
          have hmu : |((μ n : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul hmu hfrac' (abs_nonneg _) zero_le_one
      _ = (D : ℝ) := by simp
  have hdensity : |(N : ℝ) * ((∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) -
      squarefreeDensity)| ≤ 3 * C_M * (N : ℝ) * (D : ℝ) ^ (b - 2) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc (N : ℝ) * |(∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) - squarefreeDensity|
        ≤ (N : ℝ) * (3 * C_M * (D : ℝ) ^ (b - 2)) :=
          mul_le_mul_of_nonneg_left
            (abs_mobius_density_tail_le_of_rpow hD hb0 hb1 hC hM) (Nat.cast_nonneg N)
      _ = 3 * C_M * (N : ℝ) * (D : ℝ) ^ (b - 2) := by ring
  have hcount : (∑ n ∈ Finset.Icc 1 N, ((μ n : ℤ) : ℝ) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, ((μ n : ℤ) : ℝ) * w n := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (_root_.RHTower.sum_moebius_sq_Icc N)
    push_cast at h
    exact h
  have hpref : ∀ (f : ℕ → ℝ), f 0 = 0 → ∀ R : ℕ,
      (∑ n ∈ Finset.range (R + 1), f n) = ∑ n ∈ Finset.Icc 1 R, f n := fun f hf R => by
    have he : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [he, Finset.sum_insert (by simp), hf, zero_add]
  have hsplit : (∑ n ∈ Finset.Icc 1 N, ((μ n : ℤ) : ℝ) ^ 2) - squarefreeDensity * (N : ℝ) =
      (∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)) +
      (∑ n ∈ Finset.Ioc D N, ((μ n : ℤ) : ℝ) * w n) +
      (N : ℝ) * ((∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) - squarefreeDensity) := by
    rw [hcount, sum_Ioc_eq_prefix_sub' _ hDN,
      hpref _ (by simp) N, hpref _ (by simp) D, mul_sub, Finset.mul_sum]
    have he : (∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)) =
        (∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * w n) -
        ∑ n ∈ Finset.Icc 1 D, (N : ℝ) * (((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]; ring
  rw [hsplit]
  have ht1 := abs_add_le
    ((∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2)) +
      (∑ n ∈ Finset.Ioc D N, ((μ n : ℤ) : ℝ) * w n))
    ((N : ℝ) * ((∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) / (n : ℝ) ^ 2) - squarefreeDensity))
  have ht2 := abs_add_le
    (∑ n ∈ Finset.Icc 1 D, ((μ n : ℤ) : ℝ) * (w n - (N : ℝ) / (n : ℝ) ^ 2))
    (∑ n ∈ Finset.Ioc D N, ((μ n : ℤ) : ℝ) * w n)
  linarith

/-- **Real-cutoff squarefree discrepancy exponent transfer (`1 / (3 - b)`):**
if `|M(n)| ≤ C_M n^b` (`0 < b < 1`) for all `n ≥ 1`, then
`|SquarefreeDiscrepancy.error x| ≤ (3 + 6 C_M) x^{1 / (3 - b)}` for all `x ≥ 1`. -/
theorem exists_squarefree_error_rpow_of_mertens_rpow
    {b C_M : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hC : 0 ≤ C_M)
    (hM : ∀ n : ℕ, 1 ≤ n → |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b) :
    ∀ {x : ℝ}, 1 ≤ x → |error x| ≤ (3 + 6 * C_M) * x ^ (1 / (3 - b)) := by
  intro x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNr_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr1
  have hNr_le_x : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hexp_pos : 0 < 1 / (3 - b) := div_pos zero_lt_one (by linarith)
  have hexp_le1 : 1 / (3 - b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  set D : ℕ := Nat.ceil ((N : ℝ) ^ (1 / (3 - b)))
  have hD1 : 1 ≤ D := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hNr_pos _)
  have hDN : D ≤ N := Nat.ceil_le.mpr (by
    calc (N : ℝ) ^ (1 / (3 - b)) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr1 hexp_le1
      _ = (N : ℝ) := Real.rpow_one _)
  have hDr_ge : (N : ℝ) ^ (1 / (3 - b)) ≤ (D : ℝ) := Nat.le_ceil _
  have hDr_le : (D : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (3 - b)) := by
    have hc : (D : ℝ) < (N : ℝ) ^ (1 / (3 - b)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ (N : ℝ) ^ (1 / (3 - b)) := Real.one_le_rpow hNr1 hexp_pos.le
    linarith
  have htail_N : (N : ℝ) * (D : ℝ) ^ (b - 2) ≤ (N : ℝ) ^ (1 / (3 - b)) := by
    have hpow_le : (D : ℝ) ^ (b - 2) ≤ ((N : ℝ) ^ (1 / (3 - b))) ^ (b - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hDr_ge (by linarith)
    calc (N : ℝ) * (D : ℝ) ^ (b - 2)
        ≤ (N : ℝ) ^ (1 : ℝ) * ((N : ℝ) ^ (1 / (3 - b))) ^ (b - 2) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left hpow_le hNr_pos.le
      _ = (N : ℝ) ^ (1 + (1 / (3 - b)) * (b - 2)) := by
          rw [← Real.rpow_mul hNr_pos.le, ← Real.rpow_add hNr_pos]
      _ = (N : ℝ) ^ (1 / (3 - b)) := by
          congr 1
          have h3b_ne : 3 - b ≠ 0 := by linarith
          field_simp [h3b_ne]
  have hcount_N := abs_squarefree_count_sub_le_of_mertens_rpow hD1 hDN hb0 hb1 hC
    (fun n hn => hM n (hD1.trans hn))
  have hN_err : |count x - squarefreeDensity * (N : ℝ)| ≤
      (2 + 6 * C_M) * x ^ (1 / (3 - b)) := by
    have h1 : |count x - squarefreeDensity * (N : ℝ)| ≤
        (2 + 6 * C_M) * (N : ℝ) ^ (1 / (3 - b)) := by
      dsimp only [count, N] at hcount_N ⊢
      have := mul_le_mul_of_nonneg_left htail_N (by positivity : 0 ≤ 6 * C_M)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hNr_pos.le hNr_le_x hexp_pos.le) (by positivity))
  have hdens_nn : 0 ≤ squarefreeDensity := by
    rw [_root_.RHTower.Sieve.squarefreeDensity_eq]; positivity
  have hdens_le1 : squarefreeDensity ≤ 1 := by
    rw [_root_.RHTower.Sieve.squarefreeDensity_eq, div_le_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith [Real.pi_gt_three]
  have hfrac_x : |squarefreeDensity * ((N : ℝ) - x)| ≤ x ^ (1 / (3 - b)) := by
    have hlt1 : x - (N : ℝ) < 1 := by
      have := Nat.lt_floor_add_one x; dsimp only [N] at *; linarith
    rw [abs_mul, abs_of_nonneg hdens_nn, abs_of_nonpos (sub_nonpos.mpr hNr_le_x), neg_sub]
    calc squarefreeDensity * (x - (N : ℝ))
        ≤ 1 * 1 := mul_le_mul hdens_le1 hlt1.le (by linarith) zero_le_one
      _ = 1 := one_mul 1
      _ ≤ x ^ (1 / (3 - b)) := Real.one_le_rpow hx hexp_pos.le
  have hdecomp : error x = (count x - squarefreeDensity * (N : ℝ)) +
      squarefreeDensity * ((N : ℝ) - x) := by
    dsimp only [error]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans (by linarith)

private lemma mertensM_eq_re_mobiusMertensPartialSum (n : ℕ) :
    |_root_.RHTower.Sieve.mertensM n| = ‖_root_.RHTower.mobiusMertensPartialSum n‖ := by
  have heq : _root_.RHTower.mobiusMertensPartialSum n =
      ((_root_.RHTower.Sieve.mertensM n : ℝ) : ℂ) := by
    unfold _root_.RHTower.mobiusMertensPartialSum _root_.RHTower.Sieve.mertensM
      _root_.RHTower.deningerPartialSum _root_.RHTower.mobiusComplexCoefficient
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [heq, Complex.norm_real, Real.norm_eq_abs]

/-- **Unconditional Stage-3 Sub-Square-Root Squarefree Discrepancy Theorem:**
for every `α > 80000 / 170007` (`= 1 / (3 - 69993 / 80000) ≈ 0.4705688 < 1 / 2`), there exists
`C_α > 0` such that `|SquarefreeDiscrepancy.error x| ≤ C_α * x^α` for all `x ≥ 1`. -/
theorem exists_unconditional_squarefree_error_rpow {α : ℝ}
    (hα : 80000 / 170007 < α) :
    ∃ C_α : ℝ, 0 < C_α ∧ ∀ {x : ℝ}, 1 ≤ x → |error x| ≤ C_α * x ^ α := by
  set α₀ : ℝ := min α (1 / 2)
  have hα₀_gt : 80000 / 170007 < α₀ := lt_min hα (by norm_num)
  have hα₀_le_α : α₀ ≤ α := min_le_left _ _
  have hα₀_pos : 0 < α₀ := lt_trans (by norm_num) hα₀_gt
  set b : ℝ := 3 - 1 / α₀
  have hb_gt : 69993 / 80000 < b := by
    dsimp only [b]
    have hinv : 1 / α₀ < 170007 / 80000 := by
      rw [div_lt_div_iff₀ hα₀_pos (by norm_num)]
      linarith
    linarith
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    have hle_half : α₀ ≤ 1 / 2 := min_le_right _ _
    have hinv2 : (2 : ℝ) ≤ 1 / α₀ := (le_div_iff₀ hα₀_pos).mpr (by linarith)
    linarith
  have hb_pos : 0 < b := lt_trans (by norm_num) hb_gt
  have hΘ_le : _root_.RHTower.zetaZeroAbscissa ≤ 69993 / 80000 :=
    (GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le
      (by norm_num : (1 / 2 : ℝ) ≤ 69993 / 80000)).mp
      (by
        refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
        by_contra hgt
        exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z))
  set ε : ℝ := b - _root_.RHTower.zetaZeroAbscissa
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := _root_.RHTower.mobiusMertens_subpower_zetaZeroAbscissa ε hε_pos
  have hΘε : _root_.RHTower.zetaZeroAbscissa + ε = b := by dsimp only [ε]; ring
  set C_M : ℝ := (2 : ℝ) ^ b * C₀
  have hCM_nn : 0 ≤ C_M := by dsimp only [C_M]; positivity
  have hM_bound : ∀ n : ℕ, 1 ≤ n →
      |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b := by
    intro n hn1
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [mertensM_eq_re_mobiusMertensPartialSum]
    have h0 := hC₀ n
    rw [hΘε] at h0
    calc ‖_root_.RHTower.mobiusMertensPartialSum n‖
        ≤ C₀ * ((n : ℝ) + 1) ^ b := h0
      _ ≤ C₀ * (2 * (n : ℝ)) ^ b :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) hb_pos.le) hC₀_nn
      _ = C_M * (n : ℝ) ^ b := by
          dsimp only [C_M]
          rw [Real.mul_rpow zero_le_two (by positivity)]; ring
  have h1_3b : 1 / (3 - b) = α₀ := by
    dsimp only [b]
    have : 3 - (3 - 1 / α₀) = 1 / α₀ := by ring
    rw [this, one_div_one_div]
  have herr₀ := exists_squarefree_error_rpow_of_mertens_rpow hb_pos hb_lt1 hCM_nn hM_bound
  refine ⟨3 + 6 * C_M, by positivity, fun {x} hx => ?_⟩
  calc |error x| ≤ (3 + 6 * C_M) * x ^ (1 / (3 - b)) := herr₀ hx
    _ = (3 + 6 * C_M) * x ^ α₀ := by rw [h1_3b]
    _ ≤ (3 + 6 * C_M) * x ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hα₀_le_α) (by positivity)

/-- **Concrete `x^{8 / 17}` unconditional squarefree discrepancy bound (`8 / 17 < 1 / 2`):**
saves `x^{-1 / 34}` uniformly below `√x`. -/
theorem exists_squarefree_error_le_eight_div_seventeen :
    ∃ C_sqf : ℝ, 0 < C_sqf ∧ ∀ {x : ℝ}, 1 ≤ x → |error x| ≤ C_sqf * x ^ (8 / 17 : ℝ) :=
  exists_unconditional_squarefree_error_rpow (by norm_num : (80000 / 170007 : ℝ) < 8 / 17)

/-- **Under `RiemannHypothesis`, `|error x| ≤ C_α x^α` holds for every `α > 2 / 5`.** -/
theorem exists_squarefree_error_rpow_of_riemannHypothesis
    (hRH : RiemannHypothesis) {α : ℝ} (hα : 2 / 5 < α) :
    ∃ C_α : ℝ, 0 < C_α ∧ ∀ {x : ℝ}, 1 ≤ x → |error x| ≤ C_α * x ^ α := by
  set α₀ : ℝ := min α (1 / 2)
  have hα₀_gt : 2 / 5 < α₀ := lt_min hα (by norm_num)
  have hα₀_le_α : α₀ ≤ α := min_le_left _ _
  have hα₀_pos : 0 < α₀ := lt_trans (by norm_num) hα₀_gt
  set b : ℝ := 3 - 1 / α₀
  have hb_gt : 1 / 2 < b := by
    dsimp only [b]
    have hinv : 1 / α₀ < 5 / 2 := by
      rw [div_lt_div_iff₀ hα₀_pos (by norm_num)]; linarith
    linarith
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    have hinv2 : (2 : ℝ) ≤ 1 / α₀ :=
      (le_div_iff₀ hα₀_pos).mpr (by linarith [min_le_right α (1 / 2)])
    linarith
  have hb_pos : 0 < b := lt_trans (by norm_num) hb_gt
  have hzf : ∀ z : ℂ, (1 / 2 : ℝ) < z.re → riemannZeta z ≠ 0 := by
    intro z hz
    by_cases hlt1 : z.re < 1
    · exact (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        z hz hlt1
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        (by linarith)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := _root_.RHTower.mobiusMertens_subpower_of_zeroFree
    le_rfl (by norm_num) hzf (b - 1 / 2) (by linarith)
  set C_M : ℝ := (2 : ℝ) ^ b * C₀
  have hM_bound : ∀ n : ℕ, 1 ≤ n →
      |_root_.RHTower.Sieve.mertensM n| ≤ C_M * (n : ℝ) ^ b := by
    intro n hn1
    rw [mertensM_eq_re_mobiusMertensPartialSum]
    have h0 := hC₀ n
    rw [show (1 / 2 : ℝ) + (b - 1 / 2) = b by ring] at h0
    calc ‖_root_.RHTower.mobiusMertensPartialSum n‖
        ≤ C₀ * ((n : ℝ) + 1) ^ b := h0
      _ ≤ C₀ * (2 * (n : ℝ)) ^ b :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n))
              hb_pos.le) hC₀_nn
      _ = C_M * (n : ℝ) ^ b := by
          dsimp only [C_M]; rw [Real.mul_rpow zero_le_two (by positivity)]; ring
  have h1_3b : 1 / (3 - b) = α₀ := by
    dsimp only [b]
    rw [show 3 - (3 - 1 / α₀) = 1 / α₀ by ring, one_div_one_div]
  have herr₀ := exists_squarefree_error_rpow_of_mertens_rpow hb_pos hb_lt1
    (by dsimp only [C_M]; positivity) hM_bound
  refine ⟨3 + 6 * C_M, by positivity, fun {x} hx => ?_⟩
  calc |error x| ≤ (3 + 6 * C_M) * x ^ (1 / (3 - b)) := herr₀ hx
    _ = (3 + 6 * C_M) * x ^ α₀ := by rw [h1_3b]
    _ ≤ (3 + 6 * C_M) * x ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hα₀_le_α) (by positivity)

/-! ### Part 2: Sub-Critical Holomorphic Continuation Across `Re s = 1 / 2` to `Re s > 80000 / 170007` -/

private lemma kernel_isBigO_atTop_above_80000_div_170007 {α : ℝ}
    (hα : 80000 / 170007 < α) :
    kernel =O[atTop] (fun x : ℝ => x ^ α) := by
  obtain ⟨C_α, hC_pos, hC⟩ := exists_unconditional_squarefree_error_rpow hα
  refine IsBigO.of_bound C_α ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx).le α)]
  simpa only [kernel, Set.mem_Ioi.mpr hx, indicator_of_mem, Complex.norm_real,
    Real.norm_eq_abs] using hC hx.le

/-- **Sub-critical absolute integrability of `SquarefreeDiscrepancy.moment` down to
`Re s > 80000 / 170007` (including the entire critical line `Re s = 1 / 2`):** -/
theorem integrable_moment_above_80000_div_170007 {s : ℂ}
    (hs : 80000 / 170007 < s.re) :
    IntegrableOn (fun x : ℝ => (error x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  set α : ℝ := (80000 / 170007 + s.re) / 2
  have hα_gt : 80000 / 170007 < α := by dsimp only [α]; linarith
  have hα_lt : α < s.re := by dsimp only [α]; linarith
  have h : MellinConvergent kernel (-s) :=
    mellinConvergent_of_isBigO_rpow _root_.RHTower.SquarefreeDiscrepancy.locallyIntegrableOn_kernel
      (a := -α) (b := -s.re - 1)
      (by simpa using kernel_isBigO_atTop_above_80000_div_170007 hα_gt)
      (by simp; linarith)
      (_root_.RHTower.SquarefreeDiscrepancy.kernel_isBigO_zero _)
      (by simp; linarith)
  change IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * kernel x) (Ioi 0) at h
  have hrew : (fun x : ℝ => (x : ℂ) ^ (-s - 1) * kernel x) =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ => (error x : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
    funext x
    by_cases hx : 1 < x
    · simp [kernel, hx, show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp [kernel, hx]
  rw [hrew, integrableOn_indicator_iff measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))] at h
  exact h

/-- **Sub-critical holomorphic continuation of `SquarefreeDiscrepancy.moment` across `Re s = 1 / 2`
down to `Re s > 80000 / 170007`:** -/
theorem differentiableAt_moment_above_80000_div_170007 {s : ℂ}
    (hs : 80000 / 170007 < s.re) :
    DifferentiableAt ℂ moment s := by
  set α : ℝ := (80000 / 170007 + s.re) / 2
  have hα_gt : 80000 / 170007 < α := by dsimp only [α]; linarith
  have hα_lt : α < s.re := by dsimp only [α]; linarith
  have hm : DifferentiableAt ℂ (mellin kernel) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow
      _root_.RHTower.SquarefreeDiscrepancy.locallyIntegrableOn_kernel
      (a := -α) (b := -s.re - 1)
      (by simpa using kernel_isBigO_atTop_above_80000_div_170007 hα_gt)
      (by simp; linarith)
      (_root_.RHTower.SquarefreeDiscrepancy.kernel_isBigO_zero _)
      (by simp; linarith)
  exact hm.comp s differentiableAt_id.neg

/-- **Sub-critical holomorphic continuation of `squarefreeRegularPart` across `Re s = 1 / 2`
down to `Re s > 80000 / 170007`:** -/
theorem differentiableAt_squarefreeRegularPart_above_80000_div_170007 {s : ℂ}
    (hs : 80000 / 170007 < s.re) :
    DifferentiableAt ℂ squarefreeRegularPart s :=
  (differentiableAt_const _).add
    (differentiableAt_id.mul (differentiableAt_moment_above_80000_div_170007 hs))

/-- **Doubly pole-cleared squarefree Mellin identity across `Re s > 80000 / 170007`
(valid simultaneously at both `s = 1` and `s = 1 / 2`):** -/
theorem moment_poleCleared_identity_above_80000_div_170007 {s : ℂ}
    (hs : 80000 / 170007 < s.re) :
    (s - 1) * s * moment s * _root_.RHTower.zetaResidueUnit (2 * s) =
      (2 * s - 1) * _root_.RHTower.zetaResidueUnit s -
        (squarefreeDensity : ℂ) * s * _root_.RHTower.zetaResidueUnit (2 * s) := by
  let U : Set ℂ := {z : ℂ | 80000 / 170007 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change (80000 / 170007 : ℝ) < x.re at hx
    change (80000 / 170007 : ℝ) < y.re at hy
    change (80000 / 170007 : ℝ) < (a • x + b • y).re
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha0 | rfl
    · nlinarith [mul_pos ha0 (sub_pos.mpr hx), mul_nonneg hb (sub_pos.mpr hy).le]
    · have hb0 : 0 < b := by linarith
      nlinarith [mul_pos hb0 (sub_pos.mpr hy)]
  have hm : AnalyticOnNhd ℂ moment U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_moment_above_80000_div_170007 hz).differentiableWithinAt)
      hU_open
  have hu2 : AnalyticOnNhd ℂ (fun z : ℂ => _root_.RHTower.zetaResidueUnit (2 * z)) U :=
    fun z _ => (_root_.RHTower.analyticAt_zetaResidueUnit (2 * z)).comp
      (analyticAt_const.mul analyticAt_id)
  have hl : AnalyticOnNhd ℂ
      (fun z : ℂ => (z - 1) * z * moment z * _root_.RHTower.zetaResidueUnit (2 * z)) U :=
    fun z hzU => (((analyticAt_id.sub analyticAt_const).mul analyticAt_id).mul (hm z hzU)).mul
      (hu2 z hzU)
  have hr : AnalyticOnNhd ℂ
      (fun z : ℂ => (2 * z - 1) * _root_.RHTower.zetaResidueUnit z -
        (squarefreeDensity : ℂ) * z * _root_.RHTower.zetaResidueUnit (2 * z)) U :=
    fun z hzU =>
      (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).mul
        (_root_.RHTower.analyticAt_zetaResidueUnit z)).sub
        ((analyticAt_const.mul analyticAt_id).mul (hu2 z hzU))
  have hevent :
      (fun z : ℂ => (z - 1) * z * moment z * _root_.RHTower.zetaResidueUnit (2 * z)) =ᶠ[𝓝 (2 : ℂ)]
        (fun z : ℂ => (2 * z - 1) * _root_.RHTower.zetaResidueUnit z -
          (squarefreeDensity : ℂ) * z * _root_.RHTower.zetaResidueUnit (2 * z)) := by
    have hgt : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hgt] with z hz1
    have h2z_ne1 : 2 * z ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [two_mul] at this; linarith
    have hid := _root_.RHTower.SquarefreeDiscrepancy.moment_identity (s := z) (by linarith)
    rw [_root_.RHTower.zetaResidueUnit, Function.update_of_ne h2z_ne1]
    linear_combination (2 * z - 1) * hid
  exact hl.eqOn_of_preconnected_of_eventuallyEq hr hU_conv.isPreconnected
    (show (2 : ℂ) ∈ U by change (80000 / 170007 : ℝ) < (2 : ℂ).re; norm_num) hevent hs

/-- **Exact value of `moment` and `squarefreeRegularPart` at the critical point `s = 1 / 2`:**
`moment (1 / 2) = 2 * squarefreeDensity = 12 / π^2` and
`squarefreeRegularPart (1 / 2) = 2 * squarefreeDensity`. -/
theorem moment_and_regularPart_at_half :
    moment ((1 / 2 : ℝ) : ℂ) = 2 * (squarefreeDensity : ℂ) ∧
      squarefreeRegularPart ((1 / 2 : ℝ) : ℂ) = 2 * (squarefreeDensity : ℂ) := by
  have hs : (80000 / 170007 : ℝ) < (((1 / 2 : ℝ) : ℂ)).re := by norm_num
  have hid := moment_poleCleared_identity_above_80000_div_170007 hs
  have h2_eq1 : 2 * (((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; norm_num
  have hu1 : _root_.RHTower.zetaResidueUnit 1 = 1 := by
    simp [_root_.RHTower.zetaResidueUnit]
  rw [h2_eq1, hu1, sub_self, zero_mul, zero_sub] at hid
  have hm_eq : moment ((1 / 2 : ℝ) : ℂ) = 2 * (squarefreeDensity : ℂ) := by
    push_cast at hid ⊢
    linear_combination -4 * hid
  refine ⟨hm_eq, ?_⟩
  unfold squarefreeRegularPart
  rw [hm_eq]
  push_cast; ring

private lemma riemannZeta_two_mul_ne_zero_above_80000_div_170007
    {s : ℂ} (hs : 80000 / 170007 < s.re) (hne_half : s ≠ ((1 / 2 : ℝ) : ℂ)) :
    riemannZeta (2 * s) ≠ 0 := by
  have h2_gt : 69993 / 80000 < (2 * s).re := by
    simp only [two_mul, Complex.add_re]
    linarith
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
    h2_gt

/-- **Quotient representation of `squarefreeRegularPart` across `Re s > 80000 / 170007`
(including every nonreal critical-line point `s = 1 / 2 + i t`, `t ≠ 0`):** -/
theorem squarefreeRegularPart_eq_quotient_above_80000_div_170007
    {s : ℂ} (hs : 80000 / 170007 < s.re) (hne1 : s ≠ 1)
    (hne_half : s ≠ ((1 / 2 : ℝ) : ℂ)) :
    squarefreeRegularPart s =
      riemannZeta s / riemannZeta (2 * s) - (squarefreeDensity : ℂ) / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; norm_num at hs
  have h2s_ne1 : 2 * s ≠ 1 := by
    intro h
    apply hne_half
    push_cast
    linear_combination (1 / 2 : ℂ) * h
  have hz2 : riemannZeta (2 * s) ≠ 0 :=
    riemannZeta_two_mul_ne_zero_above_80000_div_170007 hs hne_half
  have h2s_sub : 2 * s - 1 ≠ 0 := sub_ne_zero.mpr h2s_ne1
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hid := moment_poleCleared_identity_above_80000_div_170007 hs
  have hu_s : _root_.RHTower.zetaResidueUnit s = (s - 1) * riemannZeta s := by
    simp [_root_.RHTower.zetaResidueUnit, hne1]
  have hu_2s : _root_.RHTower.zetaResidueUnit (2 * s) = (2 * s - 1) * riemannZeta (2 * s) := by
    simp [_root_.RHTower.zetaResidueUnit, h2s_ne1]
  rw [hu_s, hu_2s] at hid
  have hm_eq : s * moment s =
      riemannZeta s / riemannZeta (2 * s) - (squarefreeDensity : ℂ) * s / (s - 1) := by
    rw [eq_sub_iff_add_eq, div_add_div _ _ hs_sub hz2, eq_div_iff (mul_ne_zero hs_sub hz2)]
    apply mul_right_cancel₀ h2s_sub
    linear_combination hid
  unfold squarefreeRegularPart
  rw [hm_eq]
  field_simp [hs_sub, hz2]

/-- **Extension of `SquarefreeDiscrepancy.response a = 1 ↔ riemannZeta (1 - a) = 0` across the
critical line `Re a = 1 / 2` (`a ≠ 1 / 2`) into `0 < Re a < 90007 / 170007`:** -/
theorem response_eq_one_iff_below_90007_div_170007
    {a : ℂ} (ha0 : 0 < a.re) (ha_hi : a.re < 90007 / 170007)
    (hne_half : a ≠ ((1 / 2 : ℝ) : ℂ)) :
    response a = 1 ↔ riemannZeta (1 - a) = 0 := by
  have ha_ne0 : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha0; norm_num at ha0
  have h1a_gt : 80000 / 170007 < (1 - a).re := by simp; linarith
  have h1a_ne0 : 1 - a ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h1a_ne1 : 1 - a ≠ 1 := fun h => ha_ne0 (by linear_combination -h)
  have h1a_ne_half : 1 - a ≠ ((1 / 2 : ℝ) : ℂ) := fun h =>
    hne_half (by push_cast at h ⊢; linear_combination -h)
  have hz2 : riemannZeta (2 * (1 - a)) ≠ 0 :=
    riemannZeta_two_mul_ne_zero_above_80000_div_170007 h1a_gt h1a_ne_half
  have hdens_pos : 0 < squarefreeDensity := by
    rw [_root_.RHTower.Sieve.squarefreeDensity_eq]; positivity
  have hrho : (squarefreeDensity : ℂ) ≠ 0 := by exact_mod_cast hdens_pos.ne'
  have hreg := squarefreeRegularPart_eq_quotient_above_80000_div_170007 h1a_gt h1a_ne1 h1a_ne_half
  unfold squarefreeRegularPart at hreg
  have hm : moment (1 - a) =
      riemannZeta (1 - a) / ((1 - a) * riemannZeta (2 * (1 - a))) +
        (squarefreeDensity : ℂ) / a := by
    have h1 : (1 - a) * moment (1 - a) =
        riemannZeta (1 - a) / riemannZeta (2 * (1 - a)) -
          (squarefreeDensity : ℂ) / (-a) - (squarefreeDensity : ℂ) := by
      rw [show (1 : ℂ) - a - 1 = -a by ring] at hreg
      linear_combination hreg
    apply mul_left_cancel₀ h1a_ne0
    rw [h1]
    field_simp [ha_ne0, h1a_ne0, hz2]
  have hresp : response a =
      1 + a * riemannZeta (1 - a) /
        ((squarefreeDensity : ℂ) * (1 - a) * riemannZeta (2 * (1 - a))) := by
    rw [_root_.RHTower.SquarefreeDiscrepancy.response, hm]
    field_simp [hrho, ha_ne0, h1a_ne0, hz2]
  rw [hresp]
  simp only [add_eq_left, div_eq_zero_iff, mul_eq_zero, ha_ne0, h1a_ne0, hrho, hz2,
    or_false, false_or]

/-! ### Part 3: Singularity-Free Closed-Strip Truncation, Critical-Line Convergence, and Stage-3 `RH` Equivalence -/

private lemma squarefree_cutoff_remainder_above_80000_div_170007
    {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 80000 / 170007 < s.re) :
    squarefreeSection X s - (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s)) -
        squarefreeRegularPart s =
      (error X : ℂ) * (X : ℂ) ^ (-s) - s * ∫ t in Set.Ioi X, weightedCountError s t := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; norm_num at hs
  let atom : ℕ → ℝ := fun n => ((μ n : ℤ) : ℝ) ^ 2
  have hcount_pref : ∀ x : ℝ, (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (atom n : ℂ)) = (count x : ℂ) := by
    intro x
    rw [count, Complex.ofReal_sum, ← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ',
      _root_.RHTower.sum_Icc_eq_sum_range_shift]
    simp [atom]
  have habel : squarefreeSection X s =
      (X : ℂ) ^ (-s) * (count X : ℂ) +
        s * ∫ t in Set.Ioc 1 X, (count t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    have hd : ∀ t ∈ Set.Icc 1 X,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t :=
      fun t ht => hasDerivAt_ofReal_cpow_const (zero_lt_one.trans_le ht.1).ne'
        (neg_ne_zero.mpr hs0)
    have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Icc 1 X) :=
      fun x hx => (Complex.continuousAt_ofReal_cpow_const _ _
        (Or.inr (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt
    have hi : IntegrableOn (deriv fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Icc 1 X) :=
      (((continuousOn_const.mul hc).integrableOn_compact (μ := volume) isCompact_Icc :
        IntegrableOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc 1 X))).congr_fun
        (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
    have h := sum_mul_eq_sub_integral_mul₀ (fun n => (atom n : ℂ)) (by simp [atom])
      X (fun t ht => (hd t ht).differentiableAt) hi
    simp only [hcount_pref] at h
    change squarefreeSection X s = _ at h
    rw [h]
    have hc' : (∫ t in Set.Ioc 1 X, deriv (fun t : ℝ => (t : ℂ) ^ (-s)) t * (count t : ℂ)) =
        (-s) * ∫ t in Set.Ioc 1 X, (count t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, show -s - 1 = -(s + 1) by ring]
      ring
    rw [hc']; ring
  let d : ℂ := (squarefreeDensity : ℂ)
  have hx_pos : 0 < X := zero_lt_one.trans_le hX
  have hc_eq : ∀ t : ℝ, (count t : ℂ) = (error t : ℂ) + d * (t : ℂ) := fun t => by
    simp only [d, error, Complex.ofReal_sub, Complex.ofReal_mul, sub_add_cancel]
  have herr : IntegrableOn (weightedCountError s) (Set.Ioi 1) :=
    integrable_moment_above_80000_div_170007 hs
  have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Icc 1 X) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hp_step : ∀ {x : ℝ}, 0 < x → ∀ z : ℂ, (x : ℂ) * (x : ℂ) ^ z = (x : ℂ) ^ (1 + z) :=
    fun {x} hx z => by rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
  have hu : (∫ t in Set.Ioc 1 X, (count t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Set.Ioc 1 X, weightedCountError s t) +
        d * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s)) := by
    rw [← integral_const_mul, ← integral_add (herr.mono_set Set.Ioc_subset_Ioi_self)
      (((hcpow_cont.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).const_mul d)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    dsimp only
    rw [hc_eq, add_mul, mul_assoc, hp_step (zero_lt_one.trans ht.1) (-(s + 1)),
      show (1 : ℂ) + -(s + 1) = -s by ring]
    rfl
  have heq := setIntegral_union (μ := volume) (s := Set.Ioc 1 X) (t := Set.Ioi X)
    (Set.disjoint_left.mpr fun _ h h' => h'.not_ge h.2) measurableSet_Ioi
    (herr.mono_set Set.Ioc_subset_Ioi_self) (herr.mono_set (Set.Ioi_subset_Ioi hX))
  rw [Set.Ioc_union_Ioi_eq_Ioi hX] at heq
  have hm_split : moment s =
      (∫ t in Set.Ioc 1 X, weightedCountError s t) + ∫ t in Set.Ioi X, weightedCountError s t :=
    (_root_.RHTower.SquarefreeDiscrepancy.moment_eq_integral s).trans heq
  rw [habel, hu, hc_eq, squarefreeRegularPart, hm_split]
  have hpX := hp_step hx_pos (-s)
  rw [show (1 : ℂ) + -s = 1 - s by ring] at hpX
  change _ - d * _ - (d + s * _) = _
  linear_combination d * hpX + d * squarefree_density_primitive hX s

/-- **Singularity-Free Closed-Half-Plane Route SFD Truncation & Dyadic Error Theorem (`1 / 2 ≤ Re s`):**
there exists an unconditional constant `C_sqf > 0` such that across **all** `s ∈ ℂ` with
`1 / 2 ≤ Re s` and **all** `X ≥ 1` (with **no** `(Re s - 1 / 2)⁻¹` blowup):
1. `‖squarefreeSection X s - (6 / π^2) ∫_1^X t^{-s} dt - squarefreeRegularPart s‖ ≤ C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s}`;
2. for `s ∉ {1 / 2, 1}`,
   `‖squarefreeSection X s - (6 / π^2) X^{1 - s} / (1 - s) - ζ(s) / ζ(2s)‖ ≤ C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s}`
   and
   `‖dyadicSquarefreeDifference X s - (1 - 2^{1 - s}) (ζ(s) / ζ(2s))‖ ≤ 3 C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s}`;
3. at `s = 1 / 2`, `‖dyadicSquarefreeDifference X (1 / 2)‖ ≤ 87 C_sqf X^{-1 / 34}`. -/
theorem exists_closedHalfPlane_squarefree_quotient_and_dyadic_error :
    ∃ C_sqf : ℝ, 0 < C_sqf ∧
      (∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 ≤ s.re →
        ‖squarefreeSection X s -
            (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s)) -
            squarefreeRegularPart s‖ ≤
          C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re)) ∧
      (∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 → s ≠ ((1 / 2 : ℝ) : ℂ) →
        ‖squarefreeSection X s -
            (squarefreeDensity : ℂ) * (X : ℂ) ^ (1 - s) / (1 - s) -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) ∧
        ‖dyadicSquarefreeDifference X s -
            (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
          3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re)) ∧
      (∀ {X : ℝ}, 1 ≤ X →
        ‖dyadicSquarefreeDifference X ((1 / 2 : ℝ) : ℂ)‖ ≤
          87 * C_sqf * X ^ (-(1 / 34 : ℝ))) := by
  obtain ⟨C_sqf, hC_pos, hC⟩ := exists_squarefree_error_le_eight_div_seventeen
  have hreg_bd : ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 ≤ s.re →
      ‖squarefreeSection X s -
          (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s)) -
          squarefreeRegularPart s‖ ≤
        C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) := by
    intro X hX s hs
    have hx_pos : 0 < X := zero_lt_one.trans_le hX
    have hs_sub : 80000 / 170007 < s.re := lt_of_lt_of_le (by norm_num) hs
    rw [squarefree_cutoff_remainder_above_80000_div_170007 hX hs_sub]
    have hpt : ∀ {y : ℝ}, 1 ≤ y → ∀ z : ℂ,
        ‖(error y : ℂ) * (y : ℂ) ^ (-z)‖ ≤ C_sqf * y ^ ((8 / 17 : ℝ) - z.re) := by
      intro y hy z
      have hy_pos : 0 < y := zero_lt_one.trans_le hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, Complex.neg_re]
      calc |error y| * y ^ (-z.re)
          ≤ (C_sqf * y ^ (8 / 17 : ℝ)) * y ^ (-z.re) :=
            mul_le_mul_of_nonneg_right (hC hy) (Real.rpow_nonneg hy_pos.le _)
        _ = C_sqf * y ^ ((8 / 17 : ℝ) - z.re) := by
            rw [mul_assoc, ← Real.rpow_add hy_pos, sub_eq_add_neg]
    have hlt_m1 : (8 / 17 : ℝ) - (s.re + 1) < -1 := by linarith
    have htail_int : ‖∫ t in Set.Ioi X, weightedCountError s t‖ ≤
        34 * C_sqf * X ^ ((8 / 17 : ℝ) - s.re) := by
      have hi : IntegrableOn (weightedCountError s) (Set.Ioi X) :=
        (integrable_moment_above_80000_div_170007 hs_sub).mono_set (Set.Ioi_subset_Ioi hX)
      calc ‖∫ t in Set.Ioi X, weightedCountError s t‖
          ≤ ∫ t in Set.Ioi X, ‖weightedCountError s t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi X, C_sqf * t ^ ((8 / 17 : ℝ) - (s.re + 1)) := by
            refine setIntegral_mono_on hi.norm
              ((integrableOn_Ioi_rpow_of_lt hlt_m1 hx_pos).const_mul C_sqf) measurableSet_Ioi
              fun t (ht : X < t) => ?_
            simpa only [weightedCountError, Complex.add_re, Complex.one_re] using
              hpt (hX.trans ht.le) (s + 1)
        _ = C_sqf * (X ^ ((8 / 17 : ℝ) - s.re) / (s.re - 8 / 17)) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt_m1 hx_pos,
              show (8 / 17 : ℝ) - (s.re + 1) + 1 = 8 / 17 - s.re by ring,
              show (8 / 17 : ℝ) - s.re = -(s.re - 8 / 17) by ring,
              div_neg, neg_neg, show -(s.re - 8 / 17) = 8 / 17 - s.re by ring]
        _ ≤ C_sqf * (X ^ ((8 / 17 : ℝ) - s.re) * 34) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
            have hden : (1 / 34 : ℝ) ≤ s.re - 8 / 17 := by linarith
            calc X ^ ((8 / 17 : ℝ) - s.re) / (s.re - 8 / 17)
                ≤ X ^ ((8 / 17 : ℝ) - s.re) / (1 / 34 : ℝ) :=
                  div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) (by norm_num) hden
              _ = X ^ ((8 / 17 : ℝ) - s.re) * 34 := by ring
        _ = 34 * C_sqf * X ^ ((8 / 17 : ℝ) - s.re) := by ring
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul s]
    have h1 := hpt hX s
    have h2 := mul_le_mul_of_nonneg_left htail_int (norm_nonneg s)
    linarith
  have hquot_bd : ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 →
      s ≠ ((1 / 2 : ℝ) : ℂ) →
      ‖squarefreeSection X s -
          (squarefreeDensity : ℂ) * (X : ℂ) ^ (1 - s) / (1 - s) -
          riemannZeta s / riemannZeta (2 * s)‖ ≤
        C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) := by
    intro X hX s hs hne1 hne_half
    have hh := hreg_bd hX hs
    have hs_sub : 80000 / 170007 < s.re := lt_of_lt_of_le (by norm_num) hs
    rw [squarefreeRegularPart_eq_quotient_above_80000_div_170007 hs_sub hne1 hne_half] at hh
    have hd := squarefree_density_primitive hX s
    have hrec : (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s)) =
        ((X : ℂ) ^ (1 - s) - 1) / (1 - s) := by
      rw [eq_div_iff (sub_ne_zero.mpr hne1.symm), mul_comm]
      exact hd.symm
    rw [hrec] at hh
    convert hh using 2
    rw [show s - 1 = -(1 - s) by ring, div_neg]
    ring
  have h2_sqrt_le2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one 2)
  refine ⟨C_sqf, hC_pos, hreg_bd, fun {X} hX {s} hs hne1 hne_half => ?_, fun {X} hX => ?_⟩
  · refine ⟨hquot_bd hX hs hne1 hne_half, ?_⟩
    have h2X : 1 ≤ 2 * X := by linarith
    have hx_pos : 0 < X := zero_lt_one.trans_le hX
    let P : ℝ → ℂ := fun y => (squarefreeDensity : ℂ) * (y : ℂ) ^ (1 - s) / (1 - s)
    let Z : ℂ := riemannZeta s / riemannZeta (2 * s)
    have hP_scale : P (2 * X) = (2 : ℂ) ^ (1 - s) * P X := by
      dsimp only [P]
      rw [Complex.ofReal_mul, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
        show (2 : ℂ) * (X : ℂ) = ((2 : ℝ) : ℂ) * ((X : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg zero_le_two hx_pos.le]
      simp; ring
    have hdiff_id : dyadicSquarefreeDifference X s - (1 - (2 : ℂ) ^ (1 - s)) * Z =
        (squarefreeSection (2 * X) s - P (2 * X) - Z) -
          (2 : ℂ) ^ (1 - s) * (squarefreeSection X s - P X - Z) := by
      unfold dyadicSquarefreeDifference
      rw [hP_scale]; ring
    rw [hdiff_id]
    have hb1 := hquot_bd h2X hs hne1 hne_half
    have hb2 := hquot_bd hX hs hne1 hne_half
    have h2X_pow : (2 * X) ^ ((8 / 17 : ℝ) - s.re) ≤ X ^ ((8 / 17 : ℝ) - s.re) :=
      Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by linarith)
    have h2s_norm : ‖(2 : ℂ) ^ (1 - s)‖ ≤ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact (Real.rpow_le_rpow_of_exponent_le one_lt_two.le
        (by simp; linarith : (1 - s).re ≤ 1 / 2)).trans h2_sqrt_le2
    have htri := norm_sub_le
      (squarefreeSection (2 * X) s - P (2 * X) - Z)
      ((2 : ℂ) ^ (1 - s) * (squarefreeSection X s - P X - Z))
    rw [norm_mul] at htri
    have hm1 : C_sqf * (1 + 34 * ‖s‖) * (2 * X) ^ ((8 / 17 : ℝ) - s.re) ≤
        C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) :=
      mul_le_mul_of_nonneg_left h2X_pow (by positivity)
    have hm2 : ‖(2 : ℂ) ^ (1 - s)‖ * ‖squarefreeSection X s - P X - Z‖ ≤
        2 * (C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re)) :=
      mul_le_mul h2s_norm hb2 (norm_nonneg _) zero_le_two
    linarith
  · set s₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
    have hs₀_re : s₀.re = 1 / 2 := by simp [s₀]
    have hs₀_ne1 : s₀ ≠ 1 := by simp [s₀]
    have hs₀_norm : ‖s₀‖ = 1 / 2 := by
      dsimp only [s₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hx_pos : 0 < X := zero_lt_one.trans_le hX
    have h2X : 1 ≤ 2 * X := by linarith
    have hprim : ∀ {y : ℝ}, 1 ≤ y →
        (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 y, (t : ℂ) ^ (-s₀)) +
          squarefreeRegularPart s₀ =
        2 * (squarefreeDensity : ℂ) * (y : ℂ) ^ (1 - s₀) := by
      intro y hy
      have hd := squarefree_density_primitive hy s₀
      have hrec : (∫ t in Set.Ioc 1 y, (t : ℂ) ^ (-s₀)) =
          ((y : ℂ) ^ (1 - s₀) - 1) / (1 - s₀) := by
        rw [eq_div_iff (sub_ne_zero.mpr hs₀_ne1.symm), mul_comm]
        exact hd.symm
      rw [hrec, moment_and_regularPart_at_half.2]
      have h1m : 1 - s₀ = ((1 / 2 : ℝ) : ℂ) := by dsimp only [s₀]; push_cast; norm_num
      rw [h1m]
      push_cast; ring
    have hscale : (2 * X : ℂ) ^ (1 - s₀) = (2 : ℂ) ^ (1 - s₀) * (X : ℂ) ^ (1 - s₀) := by
      rw [show (2 : ℂ) * (X : ℂ) = ((2 : ℝ) : ℂ) * ((X : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg zero_le_two hx_pos.le]
      simp
    have hdiff0 : dyadicSquarefreeDifference X s₀ =
        (squarefreeSection (2 * X) s₀ -
          (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 (2 * X), (t : ℂ) ^ (-s₀)) -
          squarefreeRegularPart s₀) -
        (2 : ℂ) ^ (1 - s₀) *
          (squarefreeSection X s₀ -
            (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s₀)) -
            squarefreeRegularPart s₀) := by
      unfold dyadicSquarefreeDifference
      have h1 := hprim h2X
      have h2 := hprim hX
      push_cast at h1
      rw [show ∀ a b c : ℂ, a - b - c = a - (b + c) by intros; ring, h1, h2, hscale]
      ring
    rw [hdiff0]
    have hb1 := hreg_bd h2X (by rw [hs₀_re])
    have hb2 := hreg_bd hX (by rw [hs₀_re])
    rw [hs₀_re, hs₀_norm, show (8 / 17 : ℝ) - 1 / 2 = -(1 / 34 : ℝ) by norm_num,
      show (1 : ℝ) + 34 * (1 / 2) = 18 by norm_num] at hb1 hb2
    have h2X_pow : (2 * X) ^ (-(1 / 34 : ℝ)) ≤ X ^ (-(1 / 34 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by norm_num)
    have h2s_norm : ‖(2 : ℂ) ^ (1 - s₀)‖ ≤ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 - s₀).re = 1 / 2 by simp [s₀]]
      exact h2_sqrt_le2
    have htri := norm_sub_le
      (squarefreeSection (2 * X) s₀ -
        (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 (2 * X), (t : ℂ) ^ (-s₀)) -
        squarefreeRegularPart s₀)
      ((2 : ℂ) ^ (1 - s₀) *
        (squarefreeSection X s₀ -
          (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s₀)) -
          squarefreeRegularPart s₀))
    rw [norm_mul] at htri
    have hm1 : C_sqf * 18 * (2 * X) ^ (-(1 / 34 : ℝ)) ≤ C_sqf * 18 * X ^ (-(1 / 34 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2X_pow (by positivity)
    have hm2 : ‖(2 : ℂ) ^ (1 - s₀)‖ *
        ‖squarefreeSection X s₀ -
          (squarefreeDensity : ℂ) * (∫ t in Set.Ioc 1 X, (t : ℂ) ^ (-s₀)) -
          squarefreeRegularPart s₀‖ ≤
        2 * (C_sqf * 18 * X ^ (-(1 / 34 : ℝ))) :=
      mul_le_mul h2s_norm hb2 (norm_nonneg _) zero_le_two
    have h54 : C_sqf * 18 * X ^ (-(1 / 34 : ℝ)) + 2 * (C_sqf * 18 * X ^ (-(1 / 34 : ℝ))) ≤
        87 * C_sqf * X ^ (-(1 / 34 : ℝ)) := by
      have : 0 ≤ C_sqf * X ^ (-(1 / 34 : ℝ)) := mul_nonneg hC_pos.le (Real.rpow_nonneg hx_pos.le _)
      linarith
    linarith

/-- **Critical-Line Convergence and Zero Detection by `dyadicSquarefreeDifference`:**
1. at `s = 1 / 2`, `dyadicSquarefreeDifference X (1 / 2) → 0` unconditionally as `X → +∞`;
2. at every nonreal critical-line point `s` (`s.re = 1 / 2`, `s.im ≠ 0`),
   `dyadicSquarefreeDifference X s → (1 - 2^{1 - s}) (ζ(s) / ζ(2s))` as `X → +∞`, and
   `dyadicSquarefreeDifference X s → 0 ↔ riemannZeta s = 0`. -/
theorem criticalLine_dyadicSquarefree_tendsto_and_zero_iff :
    Tendsto (fun X : ℝ => dyadicSquarefreeDifference X ((1 / 2 : ℝ) : ℂ)) atTop (𝓝 0) ∧
      ∀ {s : ℂ}, s.re = 1 / 2 → s.im ≠ 0 →
        Tendsto (fun X : ℝ => dyadicSquarefreeDifference X s) atTop
          (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s)))) ∧
        (Tendsto (fun X : ℝ => dyadicSquarefreeDifference X s) atTop (𝓝 0) ↔
          riemannZeta s = 0) := by
  obtain ⟨C_sqf, _, -, hmain, hhalf⟩ :=
    exists_closedHalfPlane_squarefree_quotient_and_dyadic_error
  have hrpow0 : Tendsto (fun X : ℝ => X ^ (-(1 / 34 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 34)
  refine ⟨?_, fun {s} hs_re hs_im => ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun X : ℝ => 87 * C_sqf * X ^ (-(1 / 34 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrpow0.const_mul (87 * C_sqf)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact hhalf hX
  · have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs_re; norm_num at hs_re
    have hs_ne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h =>
      hs_im (by rw [h, Complex.ofReal_im])
    have hlim : Tendsto (fun X : ℝ => dyadicSquarefreeDifference X s) atTop
        (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmaj : Tendsto
          (fun X : ℝ => (3 * C_sqf * (1 + 34 * ‖s‖)) * X ^ (-(1 / 34 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hrpow0.const_mul (3 * C_sqf * (1 + 34 * ‖s‖))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hb := (hmain hX (by linarith) hs_ne1 hs_ne_half).2
      rwa [hs_re, show (8 / 17 : ℝ) - 1 / 2 = -(1 / 34 : ℝ) by norm_num] at hb
    refine ⟨hlim, ?_⟩
    have h2_ne1 : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hgt1 : 1 < (2 : ℝ) ^ ((1 - s).re) :=
        Real.one_lt_rpow one_lt_two (by simp [hs_re])
      linarith
    have hz2_ne0 : riemannZeta (2 * s) ≠ 0 :=
      riemannZeta_two_mul_ne_zero_above_80000_div_170007 (by linarith) hs_ne_half
    constructor
    · intro h0
      have heq := tendsto_nhds_unique hlim h0
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left h2_ne1)).resolve_right hz2_ne0
    · intro hζ
      simpa only [hζ, zero_div, mul_zero] using hlim

/-- **Tightened Stage-3 Route SFD `RiemannHypothesis` Equivalence (`1 / 2 < Re s ≤ 69993 / 80000`, `184 < |Im s|`):**
there exists `C_sqf > 0` such that `RiemannHypothesis` holds if and only if for every `s` in
`1 / 2 < Re s ≤ 69993 / 80000` with `184 < |Im s|`, there exists a single finite cutoff `X ≥ 1`
where `dyadicSquarefreeDifference X s` strictly exceeds the singularity-free power-saving
truncation threshold `3 C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s}`. -/
theorem rh_iff_dyadicSquarefree_witness_sub_69993_above_184 :
    ∃ C_sqf : ℝ, 0 < C_sqf ∧
      (∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 < s.re → s.re < 1 →
        ‖dyadicSquarefreeDifference X s -
            (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
          3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re)) ∧
      (RiemannHypothesis ↔
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 69993 / 80000 → 184 < |s.im| →
          ∃ X : ℝ, 1 ≤ X ∧
            3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) <
              ‖dyadicSquarefreeDifference X s‖) := by
  obtain ⟨C_sqf, hC_pos, -, hmain, -⟩ :=
    exists_closedHalfPlane_squarefree_quotient_and_dyadic_error
  have hstrip : ∀ {X : ℝ}, 1 ≤ X → ∀ {s : ℂ}, 1 / 2 < s.re → s.re < 1 →
      ‖dyadicSquarefreeDifference X s -
          (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
        3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) := by
    intro X hX s hlo hhi
    have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hhi; norm_num at hhi
    have hne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
      rw [h, Complex.ofReal_re] at hlo; norm_num at hlo
    exact (hmain hX hlo.le hne1 hne_half).2
  refine ⟨C_sqf, hC_pos, hstrip, ?_⟩
  constructor
  · intro hRH s hlo hhi him
    have hs1 : s.re < 1 := by linarith
    have hζ : riemannZeta s ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        s hlo hs1
    have h2_ne1 : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hgt1 : 1 < (2 : ℝ) ^ ((1 - s).re) :=
        Real.one_lt_rpow one_lt_two (by simp; linarith)
      linarith
    have hz2_ne0 : riemannZeta (2 * s) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp [two_mul]; linarith)
    set L : ℂ := (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))
    have hL_pos : 0 < ‖L‖ :=
      norm_pos_iff.mpr (mul_ne_zero h2_ne1 (div_ne_zero hζ hz2_ne0))
    have herr_lim : Tendsto
        (fun X : ℝ => 3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re)) atTop (𝓝 0) := by
      have hr0 : Tendsto (fun X : ℝ => X ^ (-(s.re - 8 / 17))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simpa only [show -(s.re - 8 / 17) = (8 / 17 : ℝ) - s.re by ring, mul_zero] using
        hr0.const_mul (3 * C_sqf * (1 + 34 * ‖s‖))
    have hev := (herr_lim.eventually (Iio_mem_nhds (half_pos hL_pos))).and
      (eventually_ge_atTop (1 : ℝ))
    obtain ⟨X, hX_small, hX1⟩ := hev.exists
    have hbd := hstrip hX1 hlo hs1
    have htri := norm_sub_norm_le L (dyadicSquarefreeDifference X s)
    rw [norm_sub_rev] at htri
    refine ⟨X, hX1, ?_⟩
    change 3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) < ‖L‖ / 2 at hX_small
    linarith
  · intro hwit
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro s hlo hhi hzs
    by_cases hreg : 69993 / 80000 < s.re ∨ |s.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt hzs
      · exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hhi (by linarith) him).1 hzs
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨X, hX1, hstrict⟩ := hwit s hlo hreg.1 hreg.2
      have hbd := hstrip hX1 hlo hhi
      rw [hzs, zero_div, mul_zero, sub_zero] at hbd
      linarith

#print axioms abs_mobius_weighted_tail_le_of_rpow
#print axioms abs_mobius_density_tail_le_of_rpow
#print axioms abs_squarefree_count_sub_le_of_mertens_rpow
#print axioms exists_squarefree_error_rpow_of_mertens_rpow
#print axioms exists_unconditional_squarefree_error_rpow
#print axioms exists_squarefree_error_le_eight_div_seventeen
#print axioms exists_squarefree_error_rpow_of_riemannHypothesis
#print axioms integrable_moment_above_80000_div_170007
#print axioms differentiableAt_moment_above_80000_div_170007
#print axioms differentiableAt_squarefreeRegularPart_above_80000_div_170007
#print axioms moment_poleCleared_identity_above_80000_div_170007
#print axioms moment_and_regularPart_at_half
#print axioms squarefreeRegularPart_eq_quotient_above_80000_div_170007
#print axioms response_eq_one_iff_below_90007_div_170007
#print axioms exists_closedHalfPlane_squarefree_quotient_and_dyadic_error
#print axioms criticalLine_dyadicSquarefree_tendsto_and_zero_iff
#print axioms rh_iff_dyadicSquarefree_witness_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation
