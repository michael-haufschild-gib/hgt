import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.IntrinsicEulerAndHyperbolaTail
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BertrandAndBarbanVehovCore
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SignedPartialSumClassificationAndReflectedSieve
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane
import GaloisForLFunctions.BezoutValuationIncidence.CoprimeMoebiusSigmaSumsDecay
import GaloisForLFunctions.MultiscaleMollifiedZetaField.TheZerosOfTheMollifierCondense

/-!
# Single-Radix Open-Strip Nonvanishing, Super-Square-Root Hyperbola Compression, and Intrinsic Barban–Vehov Shell Inversion

This module advances the intrinsic shell-convolution framework of `CutoffSeparation` across three
structural fronts:

1. **Single-radix open-strip nonvanishing and height-uniform pole-unit floor
   (`contrastTransfer_ne_zero_of_re_ne_one`, `mul_contrastTransfer_eq_closed`,
   `singleRadixPoleUnitFloor_le_norm_mul_contrastTransfer`)**:
   by `contrastTransfer_zero_iff` and `heat_return_lattice`, every zero of `contrastTransfer C` in
   `Re w > 0` lies on the boundary lattice `Re w = 1`. Consequently, a **single** integer radix
   `C ≥ 2` (in particular `C = 2` on `halfTurnClock`, eliminating the `9^K` triadic channel!) is
   nonvanishing throughout `0 < Re w < 1` and `Re w > 1`, and satisfies the height-uniform floor
   `2 C^{-Re w} (C^{1 - Re w} - 1) / (1 + C^{-2 Re w}) ≤ ‖(w - 1) * contrastTransfer C w‖` across
   all `0 < Re w < 1` and `Im w ∈ ℝ`.

2. **Super-square-root single-radix zero-threshold decay and sub-square-root hyperbola compression
   (`singleRadixReconstructed_fullMoebius_eq_of_pred_pow`,
   `singleRadixMoebiusTail_eq_quotient_sum`,
   `tendsto_singleRadixZeroThreshold_super_sqrt_zero`,
   `zeta_ne_zero_of_singleRadix_super_sqrt_moebiusTail`)**:
   on a single prime-gas clock `(t, j)` with radix `C = tailRadix t j ≥ 2`, full Möbius shell
   collapse holds already at `M ≥ C^(2K - 1)` (`= 2^(2K - 1) = (1/2) · 4^K` for `C = 2`), and for
   **every** exponent `α < Re w` (exceeding `1 / 2` across `1 / 2 < Re w < 1`), the single-radix
   `|ζ|`-free zero threshold decays exponentially as `O(K · C^{-2(Re w - α) K}) → 0` along any
   schedule `M(K) ≤ min(C^(2K - 1), ⌊C^(2α K)⌋)`. This compresses the remaining Dirichlet-hyperbola
   quotient band to `C ≤ q ≤ ⌊C^(2K) / (M(K) + 1)⌋` (`≤ ⌊C^(2(1 - α) K)⌋`, strictly sub-square-root
   whenever `1 / 2 < α < Re w`) against a strictly positive height-independent target floor.

3. **Intrinsic Barban–Vehov pole-cleared shell insertion and upgraded `(69993 / 80000, 184)`
   single-radix `RiemannHypothesis` equivalences
   (`weightedRadialCutoff_poleClearedMoebius_eq`,
   `tendsto_weightedRadialCutoff_poleClearedMoebius`,
   `singleRadixReconstructed_poleClearedMoebius_eq_of_pred_pow`,
   `rh_iff_singleRadix_intrinsic_margins_sub_69993_above_184`)**:
   inserting the `[1, 4U]` Barban–Vehov pole-cleared Möbius weight `poleClearedMoebius U` inside
   `weightedAdjacentCutoff` gives the exact radial identity
   `weightedRadialCutoff = 1 - poleClearedShortDirichletPoly U Y w`, preserving exact finite-depth
   shell collapse when `C^(2K - 1) ≤ U` while making `weightedRadialCutoff` converge unconditionally
   to `ζ(w) · poleClearedMoebiusDirichletPoly U w` across **all** `Re w > 0` (`w ≠ 1`). Combining
   the Stage-3 `69993 / 80000` half-plane and height-`184` verification yields three single-radix
   equivalences with `RiemannHypothesis` (sharp Möbius, fixed-aperture Euler sieve, and Barban–Vehov
   pole-cleared Möbius) on `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open AntipodalSpectrum Complex Filter Set Metric Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
open GaloisForLFunctions.SquareRootThreshold
  (zetaZeroWidth zetaZeroWidth_nonneg riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Single-Radix Open-Strip Nonvanishing and Height-Uniform Pole-Unit Floor -/

/-- **Single-radix nonvanishing off `Re w = 1`:** for every integer radix `C > 1` and every `w ∈ ℂ`
with `Re w > 0` and `Re w ≠ 1` (in particular throughout the open critical strip `0 < Re w < 1` and
throughout `Re w > 1`), `contrastTransfer C w ≠ 0`. -/
theorem contrastTransfer_ne_zero_of_re_ne_one {C : ℕ+} (hC : 1 < C.val)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re ≠ 1) :
    contrastTransfer C w ≠ 0 := by
  intro h0
  obtain ⟨_, hret⟩ := (contrastTransfer_zero_iff ⟨C, hC⟩ ⟨w, hw0⟩).mp h0
  obtain ⟨k, hk⟩ := (heat_return_lattice ⟨C, hC⟩ w).mp hret
  have hrew : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / (energy C : ℂ) =
      (((k : ℝ) * (2 * Real.pi) * (energy C)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  have hre := congrArg Complex.re hk
  rw [hrew] at hre
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero] at hre
  exact hw1 (by linarith [hre])

/-- Exact closed pole-unit transfer formula valid across all `w ∈ ℂ`:
`(w - 1) · contrastTransfer C w = -2 · heat w C · (C · heat w C - 1) / (1 - (heat w C)^2)`. -/
theorem mul_contrastTransfer_eq_closed (C : ℕ+) (w : ℂ) :
    (w - 1) * contrastTransfer C w =
      -2 * heat w C * ((C.val : ℂ) * heat w C - 1) / (1 - (heat w C) ^ 2) := by
  have hdslope : (w - 1) * dslope (fun z => heat z C) 1 w = heat w C - (C.val : ℂ)⁻¹ := by
    have h1 : heat 1 C = (C.val : ℂ)⁻¹ := by rw [heat_eq_cpow, Complex.cpow_neg_one]
    by_cases hw1 : w = 1
    · subst hw1
      rw [sub_self, zero_mul, h1, sub_self]
    · rw [dslope_of_ne _ hw1, slope_def_field, h1]
      field_simp [sub_ne_zero.mpr hw1]
  have hc_ne : (C.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.ne_zero
  unfold contrastTransfer
  rw [mul_div_assoc']
  congr 1
  have hrearrange :
      (w - 1) * (-2 * (C.val : ℂ) * heat w C * dslope (fun z => heat z C) 1 w) =
        -2 * (C.val : ℂ) * heat w C * ((w - 1) * dslope (fun z => heat z C) 1 w) := by ring
  rw [hrearrange, hdslope]
  field_simp [hc_ne]

/-- Height-independent lower bound `2 C^{-σ} (C^{1 - σ} - 1) / (1 + C^{-2σ})` for
`‖(w - 1) · contrastTransfer C w‖` across `0 < σ = Re w < 1`. -/
def singleRadixPoleUnitFloor (C : ℕ+) (σ : ℝ) : ℝ :=
  2 * (C.val : ℝ) ^ (-σ) * ((C.val : ℝ) ^ (1 - σ) - 1) / (1 + (C.val : ℝ) ^ (-2 * σ))

theorem singleRadixPoleUnitFloor_pos {C : ℕ+} (hC : 1 < C.val) {σ : ℝ} (hσ1 : σ < 1) :
    0 < singleRadixPoleUnitFloor C σ := by
  have hCr1 : (1 : ℝ) < (C.val : ℝ) := by exact_mod_cast hC
  have hCr0 : (0 : ℝ) < (C.val : ℝ) := by linarith
  have hgt1 : (1 : ℝ) < (C.val : ℝ) ^ (1 - σ) := Real.one_lt_rpow hCr1 (sub_pos.mpr hσ1)
  unfold singleRadixPoleUnitFloor
  exact div_pos
    (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hCr0 (-σ))) (sub_pos.mpr hgt1))
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hCr0.le (-2 * σ)))

/-- **Height-uniform open-strip pole-unit floor on a single radix `C ≥ 2`:**
for every `w ∈ ℂ` with `0 < Re w < 1` (uniformly across all heights `Im w ∈ ℝ`),
`0 < singleRadixPoleUnitFloor C w.re ≤ ‖(w - 1) * contrastTransfer C w‖`. -/
theorem singleRadixPoleUnitFloor_le_norm_mul_contrastTransfer {C : ℕ+} (hC : 1 < C.val)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) :
    singleRadixPoleUnitFloor C w.re ≤ ‖(w - 1) * contrastTransfer C w‖ := by
  set c : ℝ := (C.val : ℝ)
  have hc1 : (1 : ℝ) < c := by dsimp only [c]; exact_mod_cast hC
  have hc0 : (0 : ℝ) < c := by linarith
  have hq_norm : ‖heat w C‖ = c ^ (-w.re) := by
    simpa [c] using norm_heat_pow C 1 w
  have hq2_norm : ‖(heat w C) ^ 2‖ = c ^ (-2 * w.re) := by
    simpa [c, Nat.cast_ofNat] using norm_heat_pow C 2 w
  have hcq_norm : ‖(C.val : ℂ) * heat w C‖ = c ^ (1 - w.re) := by
    rw [norm_mul, show (C.val : ℂ) = (c : ℂ) by simp [c], Complex.norm_real,
      Real.norm_of_nonneg hc0.le, hq_norm,
      show c * c ^ (-w.re) = c ^ (1 : ℝ) * c ^ (-w.re) by rw [Real.rpow_one],
      ← Real.rpow_add hc0, show (1 : ℝ) + -w.re = 1 - w.re by ring]
  have hgt1 : (1 : ℝ) < c ^ (1 - w.re) := Real.one_lt_rpow hc1 (sub_pos.mpr hw1)
  have hnum_ge : c ^ (1 - w.re) - 1 ≤ ‖(C.val : ℂ) * heat w C - 1‖ := by
    have h := norm_sub_norm_le ((C.val : ℂ) * heat w C) (1 : ℂ)
    rwa [hcq_norm, norm_one] at h
  have hden_le : ‖(1 : ℂ) - (heat w C) ^ 2‖ ≤ 1 + c ^ (-2 * w.re) := by
    have h := norm_sub_le (1 : ℂ) ((heat w C) ^ 2)
    rwa [norm_one, hq2_norm] at h
  have hq2_lt1 : c ^ (-2 * w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc1 (by linarith)
  have hden_pos : 0 < ‖(1 : ℂ) - (heat w C) ^ 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((heat w C) ^ 2)
    rw [norm_one, hq2_norm] at h
    linarith
  rw [mul_contrastTransfer_eq_closed, norm_div, norm_mul, norm_mul, norm_neg,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, hq_norm]
  unfold singleRadixPoleUnitFloor
  change 2 * c ^ (-w.re) * (c ^ (1 - w.re) - 1) / (1 + c ^ (-2 * w.re)) ≤
    2 * c ^ (-w.re) * ‖(C.val : ℂ) * heat w C - 1‖ / ‖(1 : ℂ) - (heat w C) ^ 2‖
  have hnum_nn : 0 ≤ 2 * c ^ (-w.re) * (c ^ (1 - w.re) - 1) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hc0.le _)) (sub_nonneg.mpr hgt1.le)
  have hnum_le : 2 * c ^ (-w.re) * (c ^ (1 - w.re) - 1) ≤
      2 * c ^ (-w.re) * ‖(C.val : ℂ) * heat w C - 1‖ :=
    mul_le_mul_of_nonneg_left hnum_ge (mul_nonneg zero_le_two (Real.rpow_nonneg hc0.le _))
  exact (div_le_div_of_nonneg_left hnum_nn hden_pos hden_le).trans
    (div_le_div_of_nonneg_right hnum_le hden_pos.le)

/-! ### Part 2: Single-Radix Super-Square-Root Threshold Decay and Hyperbola Compression -/

/-- Normalized single-radix intrinsic shell reading at depth `K` on prime-gas clock `(t, j)`:
`weightedAdjacentCutoff a t j (C^(2K)) w / (1 - (heat w C)^(2K))` (`C = tailRadix t j`). -/
def singleRadixReconstructed (a : ℕ → ℝ) (t : ExceptionalTime) (j K : ℕ) (w : ℂ) : ℂ :=
  let C := tailRadix t j
  weightedAdjacentCutoff a t j (C.val ^ (2 * K)) w / (1 - (heat w C) ^ (2 * K))

/-- Single-radix `|ζ(w)|`-free, `‖Q_{M,c}(w)‖`-free zero-exclusion threshold on clock `(t, j)`. -/
def singleRadixZeroThreshold (M : ℕ) (c : ℕ → ℝ) (t : ExceptionalTime) (j K : ℕ) (w : ℂ) : ℝ :=
  let C := tailRadix t j
  (∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) *
    zetaFreeAdjacentBound t j (C.val ^ (2 * K) / d) w) /
    (1 - (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re))

/-- Single-radix short-shell Möbius tail `M < d ≤ C^(2K - 1)` complementing
`singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w` inside
`(w - 1) * contrastTransfer (tailRadix t j) w`. -/
def singleRadixMoebiusTail (t : ExceptionalTime) (j M K : ℕ) (w : ℂ) : ℂ :=
  (w - 1) * contrastTransfer (tailRadix t j) w -
    singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w

private theorem one_sub_heat_even_pow_ne_zero (C : ℕ+) (hC : 1 < C.val)
    {K : ℕ} (hK : 1 ≤ K) {w : ℂ} (hw : 0 < w.re) :
    (1 : ℂ) - (heat w C) ^ (2 * K) ≠ 0 := by
  have hlt : ‖(heat w C) ^ (2 * K)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (heat_contraction C hC w hw) (by omega)
  exact sub_ne_zero.mpr fun he => hlt.ne (by rw [← he, norm_one])

private theorem zetaFreeAdjacentBound_nonneg_single (t : ExceptionalTime) (j : ℕ)
    {Y : ℕ} (hY : 1 ≤ Y) {w : ℂ} (hw : 0 < w.re) :
    0 ≤ zetaFreeAdjacentBound t j Y w := by
  have hzf : ∀ m : ℕ, 0 ≤ zetaFreeTruncationBound t m Y w := fun m => by
    have hC1 : (1 : ℝ) < (tailRadix t m).val := by exact_mod_cast radix_gt_one t m
    have hYr1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hl : 0 ≤ Real.logb (tailRadix t m).val (Y : ℝ) := Real.logb_nonneg hC1 hYr1
    have hc_nn : 0 ≤ zetaFreeDigitErrorConst t m w := by
      unfold zetaFreeDigitErrorConst; dsimp only
      have h1 : 0 ≤ 2 * ((tailRadix t m).val : ℝ) / (((tailRadix t m).val - 1) * ‖1 - w‖) :=
        div_nonneg (by positivity) (mul_nonneg (sub_pos.mpr hC1).le (norm_nonneg _))
      have h2 : 0 ≤ 2 * ((tailRadix t m).val : ℝ) / ((tailRadix t m).val - 1) + 1 :=
        add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hC1).le) zero_le_one
      have h3 : 0 ≤ (((tailRadix t m).val : ℝ) / ((tailRadix t m).val - 1)) *
          (2 : ℝ) ^ (w.re + 1) * (3 * ‖w‖ + ‖w * (w + 1)‖ / (4 * (w.re + 1))) :=
        mul_nonneg (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hC1).le)
          (Real.rpow_nonneg zero_le_two _))
          (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) (by linarith)))
      linarith
    unfold zetaFreeTruncationBound
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  unfold zetaFreeAdjacentBound
  exact add_nonneg (hzf j) (mul_nonneg (by positivity) (hzf (j + 1)))

/-- **Sharp `C^(2K - 1)` single-radix Möbius shell collapse (eliminating `9^K`):**
for `K ≥ 1`, `M ≥ C^(2K - 1)` (`= 2^(2K - 1)` on `halfTurnClock`), and `Re w > 0`,
`singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w` equals
`(w - 1) * contrastTransfer C w` identically, and `singleRadixMoebiusTail t j M K w = 0`. -/
theorem singleRadixReconstructed_fullMoebius_eq_of_pred_pow (t : ExceptionalTime) (j : ℕ)
    {K M : ℕ} (hK : 1 ≤ K) (hM : (tailRadix t j).val ^ (2 * K - 1) ≤ M)
    {w : ℂ} (hw : 0 < w.re) :
    singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w =
      (w - 1) * contrastTransfer (tailRadix t j) w ∧
    singleRadixMoebiusTail t j M K w = 0 := by
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hq2_ne : (1 : ℂ) - (heat w C) ^ 2 ≠ 0 := by
    simpa using one_sub_heat_even_pow_ne_zero C hC1 le_rfl hw
  have hq2K_ne : (1 : ℂ) - (heat w C) ^ (2 * K) ≠ 0 :=
    one_sub_heat_even_pow_ne_zero C hC1 hK hw
  have hmain : singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w =
      (w - 1) * contrastTransfer C w := by
    change weightedAdjacentCutoff (dirichletSurgWeight M moebiusReal) t j (C.val ^ (2 * K)) w /
        (1 - (heat w C) ^ (2 * K)) =
      (w - 1) * contrastTransfer C w
    rw [weightedAdjacentCutoff_fullMoebius_eq_of_pred_pow t j hK hM w,
      finiteContrastTransfer_eq_damped C K hq2_ne]
    field_simp [hq2K_ne]
  exact ⟨hmain, by unfold singleRadixMoebiusTail; rw [hmain, sub_self]⟩

/-- **Exact single-radix head-plus-tail conservation and Dirichlet-hyperbola quotient formula:**
for every `K ≥ 1`, `M : ℕ`, and `Re w > 0`, `singleRadixReconstructed + singleRadixMoebiusTail`
equals `(w - 1) * contrastTransfer C w`, and `singleRadixMoebiusTail` decomposes strictly over
single-radix integer quotients `C ≤ q ≤ ⌊C^(2K) / (M + 1)⌋`. -/
theorem singleRadixMoebiusTail_eq_quotient_sum (t : ExceptionalTime) (j : ℕ)
    {K : ℕ} (hK : 1 ≤ K) (M : ℕ) {w : ℂ} (hw : 0 < w.re) :
    let C := tailRadix t j
    let X := C.val ^ (2 * K)
    singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K w +
        singleRadixMoebiusTail t j M K w =
      (w - 1) * contrastTransfer C w ∧
    singleRadixMoebiusTail t j M K w =
      (∑ q ∈ Finset.Icc C.val (X / (M + 1)),
        adjacentCutoff t j q w *
          moebiusDirichletBlock (max (M + 1) (X / (q + 1) + 1)) (X / q) w) /
        (1 - (heat w C) ^ (2 * K)) := by
  dsimp only
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hq2_ne : (1 : ℂ) - (heat w C) ^ 2 ≠ 0 := by
    simpa using one_sub_heat_even_pow_ne_zero C hC1 le_rfl hw
  have hq2K_ne : (1 : ℂ) - (heat w C) ^ (2 * K) ≠ 0 :=
    one_sub_heat_even_pow_ne_zero C hC1 hK hw
  refine ⟨by unfold singleRadixMoebiusTail; ring, ?_⟩
  have hq := moebiusChannelTail_eq_quotient_sum t j hK M w
  dsimp only at hq
  unfold singleRadixMoebiusTail singleRadixReconstructed
  dsimp only
  have hrew : (w - 1) * contrastTransfer C w -
      weightedAdjacentCutoff (dirichletSurgWeight M moebiusReal) t j (C.val ^ (2 * K)) w /
        (1 - (heat w C) ^ (2 * K)) =
      ((w - 1) * finiteContrastTransfer C K w -
        weightedAdjacentCutoff (dirichletSurgWeight M moebiusReal) t j (C.val ^ (2 * K)) w) /
        (1 - (heat w C) ^ (2 * K)) := by
    rw [finiteContrastTransfer_eq_damped C K hq2_ne]
    field_simp [hq2K_ne]
  rw [hrew, hq]

/-- **Single-radix `|ζ|`-free zero bound:** at any zero `ζ(w) = 0` (`Re w > 0`, `w ≠ 1`), for every
`K ≥ 1` and `M ≤ C^(2K)`, `‖singleRadixReconstructed (dirichletSurgWeight M c) t j K w‖` is bounded
by `singleRadixZeroThreshold M c t j K w` with no external `‖Q_{M,c}(w)‖` factor. -/
theorem norm_singleRadixReconstructed_le_zeroThreshold_of_zeta_eq_zero
    (M : ℕ) (c : ℕ → ℝ) (t : ExceptionalTime) (j : ℕ)
    {K : ℕ} (hK : 1 ≤ K) (hM : M ≤ (tailRadix t j).val ^ (2 * K))
    {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1) (hζ : riemannZeta w = 0) :
    ‖singleRadixReconstructed (dirichletSurgWeight M c) t j K w‖ ≤
      singleRadixZeroThreshold M c t j K w := by
  set C := tailRadix t j
  have hC1 : (1 : ℝ) < (C.val : ℝ) := by exact_mod_cast radix_gt_one t j
  have hrpow_lt1 : (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hC1
      (mul_neg_of_neg_of_pos (by have : (0 : ℝ) < K := Nat.cast_pos.mpr hK; linarith) hw)
  have hden_r : 0 < 1 - (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re) := sub_pos.mpr hrpow_lt1
  have hden_ge : 1 - (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re) ≤ ‖(1 : ℂ) - (heat w C) ^ (2 * K)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((heat w C) ^ (2 * K))
    have hnorm : ‖(heat w C) ^ (2 * K)‖ = (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using norm_heat_pow C (2 * K) w
    rwa [norm_one, hnorm] at h
  have hden_pos : 0 < ‖(1 : ℂ) - (heat w C) ^ (2 * K)‖ := lt_of_lt_of_le hden_r hden_ge
  have hnorm_term : ∀ (r : ℝ) {d : ℕ}, 1 ≤ d →
      ‖(r : ℂ) * (d : ℂ) ^ (-w)‖ = |r| * (d : ℝ) ^ (-w.re) := fun r {d} hd => by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (d : ℂ) = ((d : ℝ) : ℂ) by simp,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd_pos.ne'),
      ← Complex.ofReal_log hd_pos.le, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, sub_zero, Real.rpow_def_of_pos hd_pos]
  have hnum_le : ‖weightedAdjacentCutoff (dirichletSurgWeight M c) t j (C.val ^ (2 * K)) w‖ ≤
      ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) *
        zetaFreeAdjacentBound t j (C.val ^ (2 * K) / d) w := by
    rw [weightedAdjacentCutoff_dirichletSurgWeight]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hdiv1 : 1 ≤ C.val ^ (2 * K) / d :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [one_mul]; exact hd.2.trans hM)
    rw [norm_mul, hnorm_term (c d) hd.1]
    exact mul_le_mul_of_nonneg_left
      (norm_adjacentCutoff_le_zetaFreeAdjacentBound_of_zeta_eq_zero t j hdiv1 hw hw1 hζ)
      (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
  have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, |c d| * (d : ℝ) ^ (-w.re) *
      zetaFreeAdjacentBound t j (C.val ^ (2 * K) / d) w := by
    refine Finset.sum_nonneg fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hdiv1 : 1 ≤ C.val ^ (2 * K) / d :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [one_mul]; exact hd.2.trans hM)
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      (zetaFreeAdjacentBound_nonneg_single t j hdiv1 hw)
  unfold singleRadixReconstructed singleRadixZeroThreshold
  dsimp only
  rw [norm_div]
  exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
    (div_le_div_of_nonneg_left hsum_nn hden_r hden_ge)

/-- Pointwise zero exclusion from a single-radix intrinsic margin at depth `K₀ ≥ 1`. -/
theorem singleRadix_intrinsic_margin_forces_zeta_ne_zero
    (M : ℕ) (c : ℕ → ℝ) (t : ExceptionalTime) (j : ℕ)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (hM : M ≤ (tailRadix t j).val ^ (2 * K₀))
    {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1)
    (hmarg : singleRadixZeroThreshold M c t j K₀ w <
      ‖singleRadixReconstructed (dirichletSurgWeight M c) t j K₀ w‖) :
    riemannZeta w ≠ 0 := fun hζ =>
  (norm_singleRadixReconstructed_le_zeroThreshold_of_zeta_eq_zero
    M c t j hK₀ hM hw hw1 hζ).not_gt hmarg

/-- **Resolution of the `#imt-full-inversion` range gap on a single radix:**
unlike the two-prime setting (where `3^(2K - 1)` and `4^K` are disjoint for `K ≥ 2`), on a single
radix `C = tailRadix t j` the full-inversion scale `M = C^(2K - 1)` lies strictly inside the
admissible zero-bound range `[1, C^(2K)]` for every `K ≥ 1`; consequently, at any strip zero
`ζ(w) = 0` (`0 < Re w < 1`), `singleRadixZeroThreshold (C^(2K - 1)) moebiusReal t j K w` is bounded
below by `singleRadixPoleUnitFloor C w.re > 0` for all `K ≥ 1`. -/
theorem singleRadixZeroThreshold_pred_pow_ge_floor_of_zeta_eq_zero
    (t : ExceptionalTime) (j : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) (hζ : riemannZeta w = 0) :
    singleRadixPoleUnitFloor (tailRadix t j) w.re ≤
      singleRadixZeroThreshold ((tailRadix t j).val ^ (2 * K - 1)) moebiusReal t j K w := by
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
  have hle_2K : C.val ^ (2 * K - 1) ≤ C.val ^ (2 * K) :=
    Nat.pow_le_pow_right C.pos (by omega)
  have hfull := (singleRadixReconstructed_fullMoebius_eq_of_pred_pow t j hK le_rfl hw0).1
  have hbd := norm_singleRadixReconstructed_le_zeroThreshold_of_zeta_eq_zero
    (C.val ^ (2 * K - 1)) moebiusReal t j hK hle_2K hw0 hw_ne1 hζ
  rw [hfull] at hbd
  exact (singleRadixPoleUnitFloor_le_norm_mul_contrastTransfer hC1 hw0 hw1).trans hbd

/-- Holomorphic convergence of `singleRadixReconstructed (dirichletSurgWeight M c) t j K w` to
`dirichletSurgPoly M c w * contrastResponse (tailRadix t j) w` across `Re w > 0`. -/
theorem tendsto_singleRadixReconstructed_dirichletSurgWeight
    (M : ℕ) (c : ℕ → ℝ) (t : ExceptionalTime) (j : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun K : ℕ => singleRadixReconstructed (dirichletSurgWeight M c) t j K w)
      atTop (𝓝 (dirichletSurgPoly M c w * contrastResponse (tailRadix t j) w)) := by
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hCr1 : (1 : ℝ) < (C.val : ℝ) := by exact_mod_cast hC1
  have hCr0 : (0 : ℝ) < (C.val : ℝ) := by linarith
  have hpow_top : Tendsto (fun K : ℕ => C.val ^ (2 * K)) atTop atTop :=
    tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun K hK =>
      hK.trans ((by omega : K ≤ 2 * K).trans (Nat.lt_pow_self hC1).le)
  have hnum := (tendsto_weightedAdjacentCutoff_dirichletSurgWeight M c t j hw).comp hpow_top
  have hden : Tendsto (fun K : ℕ => (1 : ℂ) - (heat w C) ^ (2 * K)) atTop (𝓝 1) := by
    have hq0 : Tendsto (fun K : ℕ => (heat w C) ^ (2 * K)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hexp : Tendsto (fun K : ℕ => (K : ℝ) * (2 * w.re * Real.log C.val)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (by linarith) (Real.log_pos hCr1))
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp).congr fun K => ?_
      dsimp only [Function.comp_apply]
      have hn : ‖(heat w C) ^ (2 * K)‖ = (C.val : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using norm_heat_pow C (2 * K) w
      rw [hn, Real.rpow_def_of_pos hCr0]
      congr 1; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub hq0
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun _ => rfl

/-- **Super-square-root exponential decay of `singleRadixZeroThreshold` across `α < Re w`:**
for any unit-bounded family `c : ℕ → ℕ → ℝ` (`∀ K d, |c K d| ≤ 1`), any `w` with `0 < Re w`,
any exponent `α < w.re` (including super-square-root exponents `1 / 2 < α < w.re`), and any
schedule `M : ℕ → ℕ` with `M K ≤ C^(2K - 1)` and `(M K : ℝ) ≤ C^(2α K)` eventually,
`singleRadixZeroThreshold (M K) (c K) t j K w → 0` as `K → ∞`. -/
theorem tendsto_singleRadixZeroThreshold_super_sqrt_zero
    {c : ℕ → ℕ → ℝ} (hc : ∀ K d : ℕ, |c K d| ≤ 1)
    (t : ExceptionalTime) (j : ℕ) {w : ℂ} (hw0 : 0 < w.re)
    {α : ℝ} (hα : α < w.re) {M : ℕ → ℕ}
    (hM_pred : ∀ᶠ K : ℕ in atTop, M K ≤ (tailRadix t j).val ^ (2 * K - 1))
    (hM_pow : ∀ᶠ K : ℕ in atTop, (M K : ℝ) ≤ ((tailRadix t j).val : ℝ) ^ (2 * α * (K : ℝ))) :
    Tendsto (fun K : ℕ => singleRadixZeroThreshold (M K) (c K) t j K w) atTop (𝓝 0) := by
  set C := (tailRadix t j).val
  have hC1_nat : 1 < C := radix_gt_one t j
  have hC2 : 2 ≤ C := hC1_nat
  have hCr1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast hC1_nat
  have hCr0 : (0 : ℝ) < (C : ℝ) := by linarith
  let A₁ : ℝ := (2 * Real.log C / Real.log 2) * (1 + ((C : ℝ) + 1)) * (2 : ℝ) ^ w.re
  let A₀ : ℝ := ((1 + zetaFreeDigitErrorConst t j w) +
    ((C : ℝ) + 1) * (1 + zetaFreeDigitErrorConst t (j + 1) w)) * (2 : ℝ) ^ w.re
  set β : ℝ := 2 * (w.re - α) * Real.log C
  have hβ : 0 < β := mul_pos (mul_pos two_pos (sub_pos.mpr hα)) (Real.log_pos hCr1)
  have hnum_maj : ∀ K : ℕ, 1 ≤ K → M K ≤ C ^ (2 * K - 1) →
      (M K : ℝ) ≤ (C : ℝ) ^ (2 * α * (K : ℝ)) →
      ∑ d ∈ Finset.Icc 1 (M K), |c K d| * (d : ℝ) ^ (-w.re) *
        zetaFreeAdjacentBound t j (C ^ (2 * K) / d) w ≤
      (A₁ * (K : ℝ) + A₀) * Real.exp (-(K : ℝ) * β) := by
    intro K hK1 hMK_pred hMK_pow
    have hpow_C : C * C ^ (2 * K - 1) = C ^ (2 * K) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * K)]
    have hterm : ∀ d ∈ Finset.Icc 1 (M K),
        |c K d| * (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j (C ^ (2 * K) / d) w ≤
          (A₁ * (K : ℝ) + A₀) * (C : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd_pos : 0 < d := by omega
      have hdr_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      set Q := C ^ (2 * K) / d
      have hCd_le : C * d ≤ C ^ (2 * K) := by
        rw [← hpow_C]
        exact Nat.mul_le_mul_left C (hd.2.trans hMK_pred)
      have hQC : C ≤ Q := (Nat.le_div_iff_mul_le hd_pos).mpr hCd_le
      have hQ2 : 2 ≤ Q := hC2.trans hQC
      have hQ1 : 1 ≤ Q := by omega
      have hQr_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
      have hC_le_2dQ : C ^ (2 * K) ≤ 2 * d * Q := by
        have hdiv : d * Q + C ^ (2 * K) % d = C ^ (2 * K) := Nat.div_add_mod (C ^ (2 * K)) d
        have hmod := Nat.mod_lt (C ^ (2 * K)) hd_pos
        have hQ_succ : d * Q + C ^ (2 * K) % d < d * (Q + 1) := by
          rw [Nat.mul_add, mul_one]
          exact Nat.add_lt_add_left hmod (d * Q)
        have hle1 : C ^ (2 * K) ≤ d * (Q + 1) := by omega
        have hle2 : d * (Q + 1) ≤ 2 * d * Q := by
          have : Q + 1 ≤ 2 * Q := by omega
          calc d * (Q + 1) ≤ d * (2 * Q) := Nat.mul_le_mul_left d this
            _ = 2 * d * Q := by ring
        exact hle1.trans hle2
      have hQ_ge_real : (C : ℝ) ^ (2 * K) / (2 * (d : ℝ)) ≤ (Q : ℝ) := by
        have hcast : (C : ℝ) ^ (2 * K) ≤ 2 * (d : ℝ) * (Q : ℝ) := by exact_mod_cast hC_le_2dQ
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hrpow_prod : (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re) ≤
          (2 : ℝ) ^ w.re * (C : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
        have hbase_pos : 0 < (C : ℝ) ^ (2 * K) / (2 * (d : ℝ)) := by positivity
        have hanti := Real.rpow_le_rpow_of_nonpos hbase_pos hQ_ge_real (by linarith : -w.re ≤ 0)
        calc (d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re)
            ≤ (d : ℝ) ^ (-w.re) * ((C : ℝ) ^ (2 * K) / (2 * (d : ℝ))) ^ (-w.re) :=
              mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg hdr_pos.le _)
          _ = (2 : ℝ) ^ w.re * (C : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
              have h2_neg : (2 : ℝ) ^ (-w.re) = ((2 : ℝ) ^ w.re)⁻¹ :=
                Real.rpow_neg zero_le_two w.re
              have h2_nz : (2 : ℝ) ^ w.re ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
              have hd_nz : (d : ℝ) ^ (-w.re) ≠ 0 := (Real.rpow_pos_of_pos hdr_pos _).ne'
              rw [Real.div_rpow (by positivity) (by positivity),
                Real.mul_rpow zero_le_two hdr_pos.le,
                show ((C : ℝ) ^ (2 * K)) ^ (-w.re) = (C : ℝ) ^ (-(2 * K : ℝ) * w.re) by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hCr0.le]; push_cast; ring,
                h2_neg]
              field_simp [hd_nz, h2_nz]
      have hQ_le_C : (Q : ℝ) ≤ (C : ℝ) ^ (2 * K) := by
        exact_mod_cast Nat.div_le_self (C ^ (2 * K)) d
      have hlogQ : Real.log Q ≤ (2 * Real.log C) * (K : ℝ) := by
        calc Real.log Q ≤ Real.log ((C : ℝ) ^ (2 * K)) := Real.log_le_log hQr_pos hQ_le_C
          _ = (2 * Real.log C) * (K : ℝ) := by rw [Real.log_pow]; push_cast; ring
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogb_le : ∀ m : ℕ,
          Real.logb (tailRadix t m).val Q ≤ (2 * Real.log C / Real.log 2) * (K : ℝ) := fun m => by
        have hm2 : 2 ≤ (tailRadix t m).val := radix_gt_one t m
        have hCm_ge : Real.log 2 ≤ Real.log (tailRadix t m).val :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
        have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
        rw [Real.logb]
        calc Real.log Q / Real.log (tailRadix t m).val
            ≤ Real.log Q / Real.log 2 := div_le_div_of_nonneg_left hlogQ_nn hlog2_pos hCm_ge
          _ ≤ ((2 * Real.log C) * (K : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right hlogQ hlog2_pos.le
          _ = (2 * Real.log C / Real.log 2) * (K : ℝ) := by ring
      have hconst_nn : ∀ m : ℕ, 0 ≤ 1 + zetaFreeDigitErrorConst t m w := fun m => by
        have hCm1 : (1 : ℝ) < (tailRadix t m).val := by exact_mod_cast radix_gt_one t m
        unfold zetaFreeDigitErrorConst; dsimp only
        have h1 : 0 ≤ 2 * ((tailRadix t m).val : ℝ) / (((tailRadix t m).val - 1) * ‖1 - w‖) :=
          div_nonneg (by positivity) (mul_nonneg (sub_pos.mpr hCm1).le (norm_nonneg _))
        have h2 : 0 ≤ 2 * ((tailRadix t m).val : ℝ) / ((tailRadix t m).val - 1) + 1 :=
          add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le) zero_le_one
        have h3 : 0 ≤ (((tailRadix t m).val : ℝ) / ((tailRadix t m).val - 1)) *
            (2 : ℝ) ^ (w.re + 1) * (3 * ‖w‖ + ‖w * (w + 1)‖ / (4 * (w.re + 1))) :=
          mul_nonneg (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le)
            (Real.rpow_nonneg zero_le_two _))
            (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) (by linarith)))
        linarith
      have hadj_nn := zetaFreeAdjacentBound_nonneg_single t j hQ1 hw0
      have hc1_le : |c K d| * (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j Q w ≤
          (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j Q w := by
        have := mul_le_mul_of_nonneg_right (hc K d)
          (mul_nonneg (Real.rpow_nonneg hdr_pos.le (-w.re)) hadj_nn)
        linarith
      have hpoly_le : (Real.logb C Q + 1 + zetaFreeDigitErrorConst t j w) +
          ((C : ℝ) + 1) *
            (Real.logb (tailRadix t (j + 1)).val Q + 1 + zetaFreeDigitErrorConst t (j + 1) w) ≤
          ((2 * Real.log C / Real.log 2) * (1 + ((C : ℝ) + 1))) * (K : ℝ) +
            ((1 + zetaFreeDigitErrorConst t j w) +
              ((C : ℝ) + 1) * (1 + zetaFreeDigitErrorConst t (j + 1) w)) := by
        have hb0 : Real.logb C Q ≤ (2 * Real.log C / Real.log 2) * (K : ℝ) := hlogb_le j
        have hb1 := mul_le_mul_of_nonneg_left (hlogb_le (j + 1))
          (by positivity : (0 : ℝ) ≤ (C : ℝ) + 1)
        linarith
      have hpoly_nn : 0 ≤ (Real.logb C Q + 1 + zetaFreeDigitErrorConst t j w) +
          ((C : ℝ) + 1) *
            (Real.logb (tailRadix t (j + 1)).val Q + 1 + zetaFreeDigitErrorConst t (j + 1) w) := by
        have hl0 : 0 ≤ Real.logb C Q := Real.logb_nonneg hCr1 (by exact_mod_cast hQ1)
        have hl1 : 0 ≤ Real.logb (tailRadix t (j + 1)).val Q :=
          Real.logb_nonneg (by exact_mod_cast radix_gt_one t (j + 1)) (by exact_mod_cast hQ1)
        nlinarith [hconst_nn j, hconst_nn (j + 1), hCr0]
      have hfact : (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j Q w =
          ((Real.logb C Q + 1 + zetaFreeDigitErrorConst t j w) +
            ((C : ℝ) + 1) *
              (Real.logb (tailRadix t (j + 1)).val Q + 1 + zetaFreeDigitErrorConst t (j + 1) w)) *
            ((d : ℝ) ^ (-w.re) * (Q : ℝ) ^ (-w.re)) := by
        unfold zetaFreeAdjacentBound zetaFreeTruncationBound
        dsimp only [C]
        ring
      calc |c K d| * (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j Q w
          ≤ (d : ℝ) ^ (-w.re) * zetaFreeAdjacentBound t j Q w := hc1_le
        _ = _ := hfact
        _ ≤ (((2 * Real.log C / Real.log 2) * (1 + ((C : ℝ) + 1))) * (K : ℝ) +
              ((1 + zetaFreeDigitErrorConst t j w) +
                ((C : ℝ) + 1) * (1 + zetaFreeDigitErrorConst t (j + 1) w))) *
            ((2 : ℝ) ^ w.re * (C : ℝ) ^ (-(2 * K : ℝ) * w.re)) :=
              mul_le_mul hpoly_le hrpow_prod (by positivity) (le_trans hpoly_nn hpoly_le)
        _ = (A₁ * (K : ℝ) + A₀) * (C : ℝ) ^ (-(2 * K : ℝ) * w.re) := by
              dsimp only [A₁, A₀]; ring
    have hA_nn : 0 ≤ A₁ * (K : ℝ) + A₀ := by
      have h0 : 0 ≤ 1 + zetaFreeDigitErrorConst t j w := by
        have hCm1 : (1 : ℝ) < C := hCr1
        unfold zetaFreeDigitErrorConst; dsimp only [C]
        have p1 : 0 ≤ 2 * (C : ℝ) / (((C : ℝ) - 1) * ‖1 - w‖) :=
          div_nonneg (by positivity) (mul_nonneg (sub_pos.mpr hCm1).le (norm_nonneg _))
        have p2 : 0 ≤ 2 * (C : ℝ) / ((C : ℝ) - 1) + 1 :=
          add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le) zero_le_one
        have p3 : 0 ≤ ((C : ℝ) / ((C : ℝ) - 1)) * (2 : ℝ) ^ (w.re + 1) *
            (3 * ‖w‖ + ‖w * (w + 1)‖ / (4 * (w.re + 1))) :=
          mul_nonneg (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le)
            (Real.rpow_nonneg zero_le_two _))
            (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) (by linarith)))
        linarith
      have h1 : 0 ≤ 1 + zetaFreeDigitErrorConst t (j + 1) w := by
        have hCm1 : (1 : ℝ) < (tailRadix t (j + 1)).val := by exact_mod_cast radix_gt_one t (j + 1)
        unfold zetaFreeDigitErrorConst; dsimp only
        have p1 : 0 ≤ 2 * ((tailRadix t (j + 1)).val : ℝ) /
            (((tailRadix t (j + 1)).val - 1) * ‖1 - w‖) :=
          div_nonneg (by positivity) (mul_nonneg (sub_pos.mpr hCm1).le (norm_nonneg _))
        have p2 : 0 ≤ 2 * ((tailRadix t (j + 1)).val : ℝ) / ((tailRadix t (j + 1)).val - 1) + 1 :=
          add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le) zero_le_one
        have p3 : 0 ≤ (((tailRadix t (j + 1)).val : ℝ) / ((tailRadix t (j + 1)).val - 1)) *
            (2 : ℝ) ^ (w.re + 1) * (3 * ‖w‖ + ‖w * (w + 1)‖ / (4 * (w.re + 1))) :=
          mul_nonneg (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hCm1).le)
            (Real.rpow_nonneg zero_le_two _))
            (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) (by linarith)))
        linarith
      have hA1_nn : 0 ≤ A₁ := by
        dsimp only [A₁]
        exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hCr1.le))
          (Real.log_nonneg (by norm_num))) (by positivity)) (Real.rpow_nonneg zero_le_two _)
      have hA0_nn : 0 ≤ A₀ := by
        dsimp only [A₀]
        exact mul_nonneg (add_nonneg h0 (mul_nonneg (by positivity) h1))
          (Real.rpow_nonneg zero_le_two _)
      nlinarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]
    have hcard : ((Finset.Icc 1 (M K)).card : ℝ) = (M K : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc ∑ d ∈ Finset.Icc 1 (M K), |c K d| * (d : ℝ) ^ (-w.re) *
            zetaFreeAdjacentBound t j (C ^ (2 * K) / d) w
        ≤ ∑ _d ∈ Finset.Icc 1 (M K),
            (A₁ * (K : ℝ) + A₀) * (C : ℝ) ^ (-(2 * K : ℝ) * w.re) :=
          Finset.sum_le_sum hterm
      _ = (M K : ℝ) * ((A₁ * (K : ℝ) + A₀) * (C : ℝ) ^ (-(2 * K : ℝ) * w.re)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ (C : ℝ) ^ (2 * α * (K : ℝ)) *
            ((A₁ * (K : ℝ) + A₀) * (C : ℝ) ^ (-(2 * K : ℝ) * w.re)) :=
          mul_le_mul_of_nonneg_right hMK_pow
            (mul_nonneg hA_nn (Real.rpow_nonneg hCr0.le _))
      _ = (A₁ * (K : ℝ) + A₀) * Real.exp (-(K : ℝ) * β) := by
          rw [Real.rpow_def_of_pos hCr0, Real.rpow_def_of_pos hCr0,
            mul_left_comm (Real.exp (Real.log C * (2 * α * (K : ℝ)))), ← Real.exp_add]
          congr 2
          dsimp only [β]
          ring
  have hexp_K : Tendsto (fun K : ℕ => (K : ℝ) * Real.exp (-(K : ℝ) * β)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hβ)).const_mul (1 / β)
    rw [mul_zero] at h
    refine h.congr fun K => ?_
    dsimp only [Function.comp_apply]
    rw [pow_one, show -((K : ℝ) * β) = -(K : ℝ) * β by ring]
    field_simp [hβ.ne']
  have hexp_1 : Tendsto (fun K : ℕ => Real.exp (-(K : ℝ) * β)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hβ)).congr fun K => ?_
    dsimp only [Function.comp_apply]; congr 1; ring
  have hmaj0 : Tendsto (fun K : ℕ => (A₁ * (K : ℝ) + A₀) * Real.exp (-(K : ℝ) * β))
      atTop (𝓝 0) := by
    have h := (hexp_K.const_mul A₁).add (hexp_1.const_mul A₀)
    rw [mul_zero, mul_zero, add_zero] at h
    exact h.congr fun K => by ring
  have hsum0 : Tendsto (fun K : ℕ =>
      ∑ d ∈ Finset.Icc 1 (M K), |c K d| * (d : ℝ) ^ (-w.re) *
        zetaFreeAdjacentBound t j (C ^ (2 * K) / d) w) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj0
    · filter_upwards [eventually_ge_atTop 1, hM_pred] with K hK1 hMK_pred
      have hle_2K : C ^ (2 * K - 1) ≤ C ^ (2 * K) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      refine Finset.sum_nonneg fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      have hdiv1 : 1 ≤ C ^ (2 * K) / d :=
        (Nat.le_div_iff_mul_le (by omega)).mpr
          (by rw [one_mul]; exact (hd.2.trans hMK_pred).trans hle_2K)
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
        (zetaFreeAdjacentBound_nonneg_single t j hdiv1 hw0)
    · filter_upwards [eventually_ge_atTop 1, hM_pred, hM_pow] with K hK1 hMK_pred hMK_pow
      exact hnum_maj K hK1 hMK_pred hMK_pow
  have hden1 : Tendsto (fun K : ℕ => 1 - (C : ℝ) ^ (-(2 * K : ℝ) * w.re)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun K : ℕ => (K : ℝ) * (2 * w.re * Real.log C)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (by linarith) (Real.log_pos hCr1))
    have hr0 : Tendsto (fun K : ℕ => (C : ℝ) ^ (-(2 * K : ℝ) * w.re)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hexp).congr fun K => ?_
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos hCr0]; congr 1; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hr0
  have hdiv0 := hsum0.div hden1 one_ne_zero
  rw [zero_div] at hdiv0
  exact hdiv0.congr fun _ => rfl

/-- Fixed-cutoff corollary (`M` constant, `Re w > 0`) for `singleRadixZeroThreshold`. -/
theorem tendsto_singleRadixZeroThreshold_const_zero
    (M : ℕ) {c : ℕ → ℝ} (hc : ∀ d : ℕ, |c d| ≤ 1)
    (t : ExceptionalTime) (j : ℕ) {w : ℂ} (hw0 : 0 < w.re) :
    Tendsto (fun K : ℕ => singleRadixZeroThreshold M c t j K w) atTop (𝓝 0) := by
  set C := (tailRadix t j).val
  have hC1 : 1 < C := radix_gt_one t j
  have hpred : ∀ᶠ K : ℕ in atTop, M ≤ C ^ (2 * K - 1) := by
    filter_upwards [eventually_ge_atTop (M + 1)] with K hK
    have h1 : M ≤ 2 * K - 1 := by omega
    exact h1.trans (Nat.lt_pow_self hC1).le
  have hpow : ∀ᶠ K : ℕ in atTop, (M : ℝ) ≤ (C : ℝ) ^ (2 * (w.re / 2) * (K : ℝ)) := by
    have hCr1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
    have htop : Tendsto (fun K : ℕ => (C : ℝ) ^ (w.re * (K : ℝ))) atTop atTop := by
      have hexp : Tendsto (fun K : ℕ => (K : ℝ) * (w.re * Real.log C)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hw0 (Real.log_pos hCr1))
      refine (Real.tendsto_exp_atTop.comp hexp).congr fun K => ?_
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < C)]
      congr 1; ring
    filter_upwards [htop.eventually_ge_atTop (M : ℝ)] with K hK
    simpa [show 2 * (w.re / 2) * (K : ℝ) = w.re * (K : ℝ) by ring] using hK
  exact tendsto_singleRadixZeroThreshold_super_sqrt_zero
    (c := fun _ d => c d) (fun _ d => hc d) t j hw0 (α := w.re / 2) (by linarith) hpred hpow

/-- **Height-uniform single-radix super-square-root Möbius tail nonvanishing certificate:**
on any single prime-gas clock `(t, j)` (`C = tailRadix t j ≥ 2`, e.g. `C = 2` on `halfTurnClock`),
if `0 < Re w < 1`, `α < Re w` (in particular any super-square-root exponent `1 / 2 < α < Re w`),
`M K = ⌊C^(2α K)⌋₊`, and `‖singleRadixMoebiusTail t j (M K) K w‖` falls infinitely often below any
`r < singleRadixPoleUnitFloor C w.re` (a strictly positive **height-independent** constant), then
`riemannZeta w ≠ 0`. -/
theorem zeta_ne_zero_of_singleRadix_super_sqrt_moebiusTail
    (t : ExceptionalTime) (j : ℕ)
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1)
    {α : ℝ} (hα : α < w.re)
    {r : ℝ} (hr : r < singleRadixPoleUnitFloor (tailRadix t j) w.re)
    (hfreq : ∃ᶠ K : ℕ in atTop,
      ‖singleRadixMoebiusTail t j ⌊((tailRadix t j).val : ℝ) ^ (2 * α * (K : ℝ))⌋₊ K w‖ ≤ r) :
    (∃ K₀ : ℕ, 1 ≤ K₀ ∧
      let M₀ := ⌊((tailRadix t j).val : ℝ) ^ (2 * α * (K₀ : ℝ))⌋₊
      M₀ ≤ (tailRadix t j).val ^ (2 * K₀) ∧
      singleRadixZeroThreshold M₀ moebiusReal t j K₀ w <
        ‖singleRadixReconstructed (dirichletSurgWeight M₀ moebiusReal) t j K₀ w‖) ∧
    riemannZeta w ≠ 0 := by
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hCr1 : (1 : ℝ) < (C.val : ℝ) := by exact_mod_cast hC1
  have hCr0 : (0 : ℝ) < (C.val : ℝ) := by linarith
  have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
  set M : ℕ → ℕ := fun K => ⌊(C.val : ℝ) ^ (2 * α * (K : ℝ))⌋₊
  have hM_pow : ∀ᶠ K : ℕ in atTop, (M K : ℝ) ≤ (C.val : ℝ) ^ (2 * α * (K : ℝ)) :=
    Eventually.of_forall fun K => Nat.floor_le (Real.rpow_nonneg hCr0.le _)
  have hα_lt1 : α < 1 := hα.trans hw1
  have hM_pred : ∀ᶠ K : ℕ in atTop, M K ≤ C.val ^ (2 * K - 1) := by
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / (2 * (1 - α)))
    filter_upwards [eventually_ge_atTop (max 1 K₁)] with K hK
    have hK_ge1 : 1 ≤ K := (le_max_left 1 K₁).trans hK
    have hK_gt : 1 / (2 * (1 - α)) < (K : ℝ) :=
      lt_of_lt_of_le hK₁ (by exact_mod_cast (le_max_right 1 K₁).trans hK)
    have hden_pos : 0 < 2 * (1 - α) := by linarith
    have hexp_le : 2 * α * (K : ℝ) ≤ ((2 * K - 1 : ℕ) : ℝ) := by
      have hcast : ((2 * K - 1 : ℕ) : ℝ) = 2 * (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * K), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      have hmul : 1 < (K : ℝ) * (2 * (1 - α)) := (div_lt_iff₀ hden_pos).mp hK_gt
      linarith
    have hrpow_le : (C.val : ℝ) ^ (2 * α * (K : ℝ)) ≤ (C.val ^ (2 * K - 1) : ℕ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hCr1.le hexp_le
    exact Nat.floor_le_of_le hrpow_le
  have habs_mob : ∀ K d : ℕ, |moebiusReal d| ≤ 1 := fun _ d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hthr := tendsto_singleRadixZeroThreshold_super_sqrt_zero
    (c := fun _ d => moebiusReal d) habs_mob t j hw0 hα hM_pred hM_pow
  have hfloor := singleRadixPoleUnitFloor_le_norm_mul_contrastTransfer hC1 hw0 hw1
  have hε : 0 < singleRadixPoleUnitFloor C w.re - r := sub_pos.mpr hr
  have hev := ((eventually_ge_atTop 1).and hM_pred).and (hthr.eventually (Iio_mem_nhds hε))
  obtain ⟨K₀, htail_le, ⟨hK1, hM₀_pred⟩, hthr_lt⟩ := (hfreq.and_eventually hev).exists
  have hM₀_le : M K₀ ≤ C.val ^ (2 * K₀) :=
    hM₀_pred.trans (Nat.pow_le_pow_right C.pos (by omega))
  have hid := (singleRadixMoebiusTail_eq_quotient_sum t j hK1 (M K₀) hw0).1
  have htri : ‖(w - 1) * contrastTransfer C w‖ ≤
      ‖singleRadixReconstructed (dirichletSurgWeight (M K₀) moebiusReal) t j K₀ w‖ +
        ‖singleRadixMoebiusTail t j (M K₀) K₀ w‖ := by
    rw [← hid]
    exact norm_add_le _ _
  have hmarg : singleRadixZeroThreshold (M K₀) moebiusReal t j K₀ w <
      ‖singleRadixReconstructed (dirichletSurgWeight (M K₀) moebiusReal) t j K₀ w‖ := by
    linarith
  exact ⟨⟨K₀, hK1, hM₀_le, hmarg⟩,
    singleRadix_intrinsic_margin_forces_zeta_ne_zero (M K₀) moebiusReal t j hK1 hM₀_le hw0 hw_ne1 hmarg⟩

/-! ### Part 3: Intrinsic Barban–Vehov Pole-Cleared Shell Insertion and `(69993 / 80000, 184)` `RH` Equivalences -/

/-- Exact Dirichlet-convolution identity for the `[1, 4U]` Barban–Vehov pole-cleared Möbius weight:
`dirichletSurgWeight (4 * U) (poleClearedMoebius U) n = [n = 1] - poleClearedTypeIIShort U n`
for all `n ≥ 1`. -/
theorem dirichletSurgWeight_poleClearedMoebius_eq (U : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d) n =
      (if n = 1 then 1 else 0) - poleClearedTypeIIShort U n := by
  have hrhs : (if n = 1 then (1 : ℝ) else 0) - poleClearedTypeIIShort U n =
      ∑ d ∈ n.divisors, poleClearedMoebius U d := by
    change (if n = 1 then (1 : ℝ) else 0) -
        ((1 : ArithmeticFunction ℝ) n -
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * poleClearedMoebius U) n) = _
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.coe_zeta_mul_apply]
    ring
  rw [hrhs]
  unfold dirichletSurgWeight
  rw [← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
  · intro d hd hnot
    rw [Nat.mem_divisors] at hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hn
    have hgt : 4 * U < d := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩, hd.1⟩)
    exact poleClearedMoebius_eq_zero_of_gt hgt

/-- **Exact Barban–Vehov radial cutoff decomposition (`1 - poleClearedShortDirichletPoly`):**
for all `U : ℕ`, `Y ≥ 1`, and `w ∈ ℂ`, inserting `poleClearedMoebius U` inside `weightedRadialCutoff`
equals `1 - poleClearedShortDirichletPoly U Y w` (hence identically `1` whenever `1 ≤ Y ≤ U`). -/
theorem weightedRadialCutoff_poleClearedMoebius_eq (U : ℕ) {Y : ℕ} (hY : 1 ≤ Y) (w : ℂ) :
    weightedRadialCutoff (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) Y w =
      1 - poleClearedShortDirichletPoly U Y w := by
  unfold weightedRadialCutoff
  have hcongr :
      ∑ n ∈ Finset.Icc 1 Y,
          (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d) n : ℂ) * (n : ℂ) ^ (-w) =
        ∑ n ∈ Finset.Icc 1 Y,
          ((if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-w) -
            (poleClearedTypeIIShort U n : ℂ) * (n : ℂ) ^ (-w)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [dirichletSurgWeight_poleClearedMoebius_eq U (Finset.mem_Icc.mp hn).1, Complex.ofReal_sub,
      sub_mul]
    split_ifs <;> simp
  rw [hcongr, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1; simp [hn1]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hY⟩) h1
  · unfold poleClearedShortDirichletPoly
    symm
    refine Finset.sum_subset
      (fun n hn => Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hn).1; omega, (Finset.mem_Icc.mp hn).2⟩)
      fun n hn hnot => ?_
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    have hnU : n ≤ U := by
      by_contra hgt
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hnY⟩)
    rw [poleClearedTypeIIShort_eq_zero_of_le hn1 hnU, Complex.ofReal_zero, zero_mul]

/-- **All-strip unconditional convergence of the Barban–Vehov radial cutoff across `Re w > 0` (`w ≠ 1`):**
unlike sharp-cutoff Möbius radial sums (which diverge on `0 < Re w < 1` because `M_U(1) ≠ 0`),
`weightedRadialCutoff (dirichletSurgWeight (4 * U) (poleClearedMoebius U)) Y w` converges across
the entire open right half-plane `0 < Re w` (`w ≠ 1`, including `Re w = 1 / 2`) to
`ζ(w) · poleClearedMoebiusDirichletPoly U w` with explicit `ζ`-free error `poleClearedShortTailBound`. -/
theorem tendsto_weightedRadialCutoff_poleClearedMoebius {U : ℕ} (hU : 1 ≤ U)
    {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1) :
    (∀ Y : ℕ, 1 ≤ Y →
      ‖weightedRadialCutoff (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) Y w -
          riemannZeta w * poleClearedMoebiusDirichletPoly U w‖ ≤
        poleClearedShortTailBound U Y w) ∧
    Tendsto
      (fun Y : ℕ =>
        weightedRadialCutoff (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) Y w)
      atTop (𝓝 (riemannZeta w * poleClearedMoebiusDirichletPoly U w)) := by
  have hbd : ∀ Y : ℕ, 1 ≤ Y →
      ‖weightedRadialCutoff (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) Y w -
          riemannZeta w * poleClearedMoebiusDirichletPoly U w‖ ≤
        poleClearedShortTailBound U Y w := fun Y hY => by
    rw [weightedRadialCutoff_poleClearedMoebius_eq U hY w]
    have h := norm_one_sub_zeta_mul_poleClearedMoebius_sub_le hU Y hw hw1
    have heq : (1 : ℂ) - poleClearedShortDirichletPoly U Y w -
        riemannZeta w * poleClearedMoebiusDirichletPoly U w =
        (1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) -
          poleClearedShortDirichletPoly U Y w := by ring
    rwa [heq]
  refine ⟨hbd, ?_⟩
  have htail0 : Tendsto (fun Y : ℕ => poleClearedShortTailBound U Y w) atTop (𝓝 0) := by
    unfold poleClearedShortTailBound
    have hr0 : Tendsto (fun Y : ℕ => ((Y : ℝ) + 1) ^ (-w.re)) atTop (𝓝 0) := by
      have h := (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hw).comp
        (Filter.tendsto_add_atTop_nat 1)
      exact h.congr fun Y => by dsimp only [Function.comp_apply]; push_cast; ring_nf
    simpa only [mul_zero] using hr0.const_mul (2 * (4 * (U : ℝ) + 1) * (1 + ‖w‖ / w.re))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htail0
  filter_upwards [eventually_ge_atTop 1] with Y hY
  exact hbd Y hY

/-- **Exact finite-depth shell collapse of intrinsic Barban–Vehov Möbius (`C^(2K - 1) ≤ U`):**
whenever `K ≥ 1`, `C^(2K - 1) ≤ U`, and `Re w > 0`, inserting `poleClearedMoebius U` inside
`singleRadixReconstructed` collapses identically to `(w - 1) * contrastTransfer C w`. -/
theorem singleRadixReconstructed_poleClearedMoebius_eq_of_pred_pow
    (t : ExceptionalTime) (j : ℕ) {K U : ℕ} (hK : 1 ≤ K)
    (hU : (tailRadix t j).val ^ (2 * K - 1) ≤ U) {w : ℂ} (hw : 0 < w.re) :
    singleRadixReconstructed
        (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) t j K w =
      (w - 1) * contrastTransfer (tailRadix t j) w := by
  set C := tailRadix t j
  have hC_pos : 0 < C.val := C.pos
  have hpow_C : C.val * C.val ^ (2 * K - 1) = C.val ^ (2 * K) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * K)]
  have hdiv_C : C.val ^ (2 * K) / C.val = C.val ^ (2 * K - 1) := by
    rw [← hpow_C, Nat.mul_div_right _ hC_pos]
  have hrad_bv : ∀ Y : ℕ, 1 ≤ Y → Y ≤ C.val ^ (2 * K - 1) →
      weightedRadialCutoff
        (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) Y w = 1 := by
    intro Y hY1 hYC
    rw [weightedRadialCutoff_poleClearedMoebius_eq U hY1 w]
    have hempty : Finset.Icc (U + 1) Y = ∅ :=
      Finset.Icc_eq_empty (by have := hYC.trans hU; omega)
    simp [poleClearedShortDirichletPoly, hempty]
  have hrad_mob : ∀ Y : ℕ, 1 ≤ Y → Y ≤ C.val ^ (2 * K - 1) →
      weightedRadialCutoff (dirichletSurgWeight (C.val ^ (2 * K)) moebiusReal) Y w = 1 := by
    intro Y hY1 hYC
    have hle : C.val ^ (2 * K - 1) ≤ C.val ^ (2 * K) :=
      Nat.pow_le_pow_right hC_pos (by omega)
    have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 Y := by
      intro n hn; rw [Finset.mem_singleton.mp hn]; exact Finset.mem_Icc.mpr ⟨le_rfl, hY1⟩
    unfold weightedRadialCutoff
    rw [← Finset.sum_subset hsub]
    · simp [dirichletSurgWeight_moebiusReal_of_le le_rfl (hY1.trans (hYC.trans hle))]
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn
      rw [dirichletSurgWeight_moebiusReal_of_le hn.1 (hn.2.trans (hYC.trans hle)),
        if_neg (by simpa using hnot)]
      simp
  have hsh_eq : ∀ m : ℕ, C.val ≤ (tailRadix t m).val →
      weightedShellCutoff
        (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) t m (C.val ^ (2 * K)) w =
      weightedShellCutoff
        (dirichletSurgWeight (C.val ^ (2 * K)) moebiusReal) t m (C.val ^ (2 * K)) w := by
    intro m hCm
    rw [weightedShellCutoff, weightedShellCutoff]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < Nat.log (tailRadix t m).val (C.val ^ (2 * K)) := Finset.mem_range.mp hi
    set Cm := (tailRadix t m).val
    have hCm_pos : 0 < Cm := (tailRadix t m).pos
    have hdiv_pos : 1 ≤ C.val ^ (2 * K) / Cm ^ (i + 1) := by
      have hpow_le : Cm ^ (i + 1) ≤ Cm ^ Nat.log Cm (C.val ^ (2 * K)) :=
        Nat.pow_le_pow_right hCm_pos (by omega)
      have hle_X : Cm ^ (i + 1) ≤ C.val ^ (2 * K) :=
        hpow_le.trans (Nat.pow_log_le_self Cm (pow_pos hC_pos (2 * K)).ne')
      exact Nat.div_pos hle_X (pow_pos hCm_pos (i + 1))
    have hdiv_le : C.val ^ (2 * K) / Cm ^ (i + 1) ≤ C.val ^ (2 * K - 1) := by
      rw [← hdiv_C]
      refine Nat.div_le_div_left ?_ hC_pos
      calc C.val = C.val ^ 1 := (pow_one C.val).symm
        _ ≤ Cm ^ 1 := Nat.pow_le_pow_left hCm 1
        _ ≤ Cm ^ (i + 1) := Nat.pow_le_pow_right hCm_pos (by omega)
    rw [hrad_bv _ hdiv_pos hdiv_le, hrad_mob _ hdiv_pos hdiv_le]
  have hm1 : C.val ≤ (tailRadix t (j + 1)).val := by
    rw [tailRadix_succ, PNat.pow_coe]
    have hC1 : 1 < C.val := radix_gt_one t j
    nlinarith
  have hadj_eq :
      weightedAdjacentCutoff
        (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) t j (C.val ^ (2 * K)) w =
      weightedAdjacentCutoff
        (dirichletSurgWeight (C.val ^ (2 * K)) moebiusReal) t j (C.val ^ (2 * K)) w := by
    rw [weightedAdjacentCutoff, weightedAdjacentCutoff, hsh_eq j le_rfl, hsh_eq (j + 1) hm1]
  have hle_2K : C.val ^ (2 * K - 1) ≤ C.val ^ (2 * K) :=
    Nat.pow_le_pow_right hC_pos (by omega)
  unfold singleRadixReconstructed
  dsimp only
  rw [hadj_eq]
  exact (singleRadixReconstructed_fullMoebius_eq_of_pred_pow t j hK hle_2K hw).1

private theorem exists_poleClearedMoebiusDirichletPoly_ne_zero_of_abscissa_lt
    {w : ℂ} (hw : 1 / 2 + zetaZeroWidth < w.re) (hw1 : w ≠ 1) :
    ∃ U₀ : ℕ, 1 ≤ U₀ ∧ poleClearedMoebiusDirichletPoly U₀ w ≠ 0 := by
  set σ_mid : ℝ := (1 / 2 + zetaZeroWidth + w.re) / 2
  have hσ_mid_gt : 1 / 2 + zetaZeroWidth < ((σ_mid : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hσ_mid_lt_w : ((σ_mid : ℝ) : ℂ).re < w.re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hconv_mid :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.moebius_convergesAt_of_abscissa_lt hσ_mid_gt
  have hmul_one :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.dirichletSum_mul_zeta_of_convergesAt
      hconv_mid hσ_mid_lt_w hw1
  have hconv_w : GaloisForLFunctions.RHTower.DirichletConvergesAt _root_.RHTower.moebiusShift w :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_mid hσ_mid_lt_w
  have hharm0 : Tendsto harmonicMoebiusPartial atTop (𝓝 0) := by
    obtain ⟨C_h, hCh⟩ := GaloisForLFunctions.BezoutValuationIncidence.exists_abs_moebiusHarmonicSum_le
    have hlog4 : Tendsto (fun N : ℕ => C_h / (1 + Real.log (N : ℝ)) ^ 4) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + Real.log (N : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ (1 : ℝ)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp h1)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlog4
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [sub_zero, Real.norm_eq_abs]
    exact hCh N hN
  have hpart1 : ∀ U : ℕ,
      GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift U 1 =
        (harmonicMoebiusPartial U : ℂ) := fun U => by
    unfold GaloisForLFunctions.RHTower.dirichletPartialSum harmonicMoebiusPartial
    rw [Complex.ofReal_sum]
    refine Finset.sum_nbij' (fun n => n + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro d hd; obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_range.mpr (by omega)
    · intro _ _; omega
    · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
    · intro n _
      unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC
      rw [Complex.cpow_neg_one]; push_cast; rw [div_eq_mul_inv]
  have hsplit_poly : ∀ U : ℕ, 1 ≤ U →
      poleClearedMoebiusDirichletPoly U w =
        GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift U w +
          ((-harmonicMoebiusPartial U / harmonicTailWindow U : ℝ) : ℂ) *
            ∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w) := by
    intro U _
    unfold poleClearedMoebiusDirichletPoly
    have hunion : Finset.Icc 1 U ∪ Finset.Icc (U + 1) (4 * U) = Finset.Icc 1 (4 * U) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) (4 * U)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have := (Finset.mem_Icc.mp hd1).2; have := (Finset.mem_Icc.mp hd2).1; omega
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · symm
      unfold GaloisForLFunctions.RHTower.dirichletPartialSum
      refine Finset.sum_nbij' (fun n => n + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d hd; obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
      · intro n hn
        have hnU : n + 1 ≤ U := by have := Finset.mem_range.mp hn; omega
        rw [poleClearedMoebius_apply_of_le (by omega) hnU]
        unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC
        push_cast; rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
      rw [poleClearedMoebius_apply_window (by omega) hd_hi]
  have hbv_tail_zero : Tendsto
      (fun U : ℕ =>
        ((-harmonicMoebiusPartial U / harmonicTailWindow U : ℝ) : ℂ) *
          ∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w))
      atTop (𝓝 0) := by
    by_cases hw_ge1 : 1 ≤ w.re
    · have habs_m : Tendsto (fun U : ℕ => |harmonicMoebiusPartial U|) atTop (𝓝 0) := by
        simpa using hharm0.abs
      refine squeeze_zero_norm' ?_ habs_m
      filter_upwards [eventually_ge_atTop 1] with U hU
      have hH_pos : 0 < harmonicTailWindow U := by linarith [one_le_harmonicTailWindow hU]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hH_pos]
      have hwin_le : ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖ ≤ harmonicTailWindow U := by
        unfold harmonicTailWindow
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re, one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      calc |harmonicMoebiusPartial U| / harmonicTailWindow U *
              ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
          ≤ |harmonicMoebiusPartial U| / harmonicTailWindow U * harmonicTailWindow U :=
            mul_le_mul_of_nonneg_left hwin_le (by positivity)
        _ = |harmonicMoebiusPartial U| := div_mul_cancel₀ _ hH_pos.ne'
    · have hσ_lt1 : ((σ_mid : ℝ) : ℂ).re < (1 : ℂ).re := by
        rw [Complex.ofReal_re, Complex.one_re]; dsimp only [σ_mid]; linarith
      obtain ⟨C_b, hCb⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
        hconv_mid.choose_spec.cauchySeq.isBounded_range
      set B₀ : ℝ := max C_b 0
      have hpartial_mid : ∀ N : ℕ,
          ‖GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift N (σ_mid : ℂ)‖ ≤
            B₀ := fun N => by
        have hmem := hCb (Set.mem_range_self N)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left _ _)
      have hconv_one : GaloisForLFunctions.RHTower.DirichletConvergesAt _root_.RHTower.moebiusShift 1 :=
        GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_mid hσ_lt1
      have hsum_one_zero :
          GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift 1 = 0 := by
        have ht1 := GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_one
        have ht2 : Tendsto
            (fun N : ℕ => GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift N 1)
            atTop (𝓝 (0 : ℂ)) := by
          have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hharm0
          rw [Complex.ofReal_zero] at hc
          exact hc.congr fun N => (hpart1 N).symm
        exact tendsto_nhds_unique ht1 ht2
      have hgap : 0 < w.re - σ_mid := by dsimp only [σ_mid]; linarith
      have hmaj : Tendsto (fun U : ℕ => (12 * B₀) * (U : ℝ) ^ (-(w.re - σ_mid))) atTop (𝓝 0) := by
        simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap).const_mul (12 * B₀)
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_ge_atTop 1] with U hU
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
      have hH_ge1 : 1 ≤ harmonicTailWindow U := one_le_harmonicTailWindow hU
      have hH_pos : 0 < harmonicTailWindow U := by linarith
      have hMU_le : |harmonicMoebiusPartial U| ≤ 4 * B₀ * (U : ℝ) ^ (σ_mid - 1) := by
        have htail1 := GaloisForLFunctions.RHTower.norm_dirichletSum_sub_partialSum_le
          hpartial_mid hσ_lt1 hconv_one U
        rw [hsum_one_zero, zero_sub, norm_neg, hpart1, Complex.norm_real, Real.norm_eq_abs] at htail1
        have hdiff_re : ((1 : ℂ) - (σ_mid : ℂ)).re = 1 - σ_mid := by simp
        have hdiff_norm : ‖(1 : ℂ) - (σ_mid : ℂ)‖ = 1 - σ_mid := by
          rw [show (1 : ℂ) - (σ_mid : ℂ) = ((1 - σ_mid : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by dsimp only [σ_mid]; linarith)]
        rw [hdiff_re, hdiff_norm, div_self (by dsimp only [σ_mid]; linarith)] at htail1
        have hU1_le : ((U : ℝ) + 1) ^ (-(1 - σ_mid)) ≤ (U : ℝ) ^ (σ_mid - 1) := by
          rw [show -(1 - σ_mid) = σ_mid - 1 by ring]
          exact Real.rpow_le_rpow_of_nonpos hU_pos (by linarith) (by dsimp only [σ_mid]; linarith)
        calc |harmonicMoebiusPartial U|
            ≤ 2 * B₀ * (1 + 1) * ((U : ℝ) + 1) ^ (-(1 - σ_mid)) := htail1
          _ = 4 * B₀ * ((U : ℝ) + 1) ^ (-(1 - σ_mid)) := by ring
          _ ≤ 4 * B₀ * (U : ℝ) ^ (σ_mid - 1) :=
              mul_le_mul_of_nonneg_left hU1_le (by positivity)
      have hwin_le :
          ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖ ≤ 3 * (U : ℝ) ^ (1 - w.re) := by
        have hw_pos : 0 < w.re := by linarith [zetaZeroWidth_nonneg]
        calc ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
            ≤ ∑ d ∈ Finset.Icc (U + 1) (4 * U), ‖(d : ℂ) ^ (-w)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ Finset.Icc (U + 1) (4 * U), (U : ℝ) ^ (-w.re) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_lo : U + 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
                Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
              exact Real.rpow_le_rpow_of_nonpos hU_pos (by exact_mod_cast (by omega : U ≤ d))
                (by linarith)
          _ = 3 * (U : ℝ) ^ (1 - w.re) := by
              rw [Finset.sum_const, Nat.card_Icc, show 4 * U + 1 - (U + 1) = 3 * U by omega,
                nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
                show (U : ℝ) * (U : ℝ) ^ (-w.re) = (U : ℝ) ^ (1 : ℝ) * (U : ℝ) ^ (-w.re) by
                  rw [Real.rpow_one],
                ← Real.rpow_add hU_pos, show (1 : ℝ) + -w.re = 1 - w.re by ring]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hH_pos]
      have hdiv_le : |harmonicMoebiusPartial U| / harmonicTailWindow U ≤ |harmonicMoebiusPartial U| :=
        div_le_self (abs_nonneg _) hH_ge1
      calc |harmonicMoebiusPartial U| / harmonicTailWindow U *
              ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
          ≤ (4 * B₀ * (U : ℝ) ^ (σ_mid - 1)) * (3 * (U : ℝ) ^ (1 - w.re)) :=
            mul_le_mul (hdiv_le.trans hMU_le) hwin_le (norm_nonneg _) (by positivity)
        _ = (12 * B₀) * ((U : ℝ) ^ (σ_mid - 1) * (U : ℝ) ^ (1 - w.re)) := by ring
        _ = (12 * B₀) * (U : ℝ) ^ (-(w.re - σ_mid)) := by
            rw [← Real.rpow_add hU_pos]; congr 2; ring
  have hpoly_lim : Tendsto (fun U : ℕ => poleClearedMoebiusDirichletPoly U w) atTop
      (𝓝 (GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift w)) := by
    have hadd := (GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_w).add hbv_tail_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with U hU
    exact (hsplit_poly U hU).symm
  have hlim_ne : GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift w ≠ 0 :=
    left_ne_zero_of_mul_eq_one hmul_one
  have hev_ne := hpoly_lim.eventually_ne hlim_ne
  obtain ⟨U₀, hU1, hne⟩ := ((eventually_ge_atTop 1).and hev_ne).exists
  exact ⟨U₀, hU1, hne⟩

/-- Exact reduction of `RiemannHypothesis` to `riemannZeta w ≠ 0` on the Stage-3 / height-`184`
residual right-half critical strip `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`. -/
theorem rh_iff_zeta_ne_zero_sub_69993_above_184 :
    RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w ≠ 0 := by
  rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
  constructor
  · intro hRH w hlo _ _
    exact hRH w hlo (by linarith)
  · intro hstrip w hlo hhi
    by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt
      · exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hhi (by linarith) him).1
    · rw [not_or, not_lt, not_le] at hreg
      exact hstrip w hlo hreg.1 hreg.2

/-- **Three-way single-radix `RiemannHypothesis` equivalence on `1 / 2 < Re w ≤ 69993 / 80000`
above height `184` (eliminating the `9^K` triadic channel):**
for **every** single prime-gas clock `(t, j)` (`C = tailRadix t j ≥ 2`, e.g. `halfTurnClock` with
`C = 2` and `X = 4^K`) and **every** fixed Euler-sieve aperture `y : ℕ`, `RiemannHypothesis` is
unconditionally equivalent to each of:
1. a finite single-radix sharp-Möbius intrinsic shell margin (`M ≤ C^(2K₀)`),
2. a finite single-radix fixed-aperture Euler-sieve intrinsic shell margin (`y# ≤ C^(2K₀)`), and
3. a finite single-radix Barban–Vehov pole-cleared Möbius intrinsic shell margin (`4U ≤ C^(2K₀)`). -/
theorem rh_iff_singleRadix_intrinsic_margins_sub_69993_above_184
    (t : ExceptionalTime) (j y : ℕ) :
    let C := tailRadix t j
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ M K₀ : ℕ, 1 ≤ K₀ ∧ M ≤ C.val ^ (2 * K₀) ∧
          singleRadixZeroThreshold M moebiusReal t j K₀ w <
            ‖singleRadixReconstructed (dirichletSurgWeight M moebiusReal) t j K₀ w‖) ∧
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ K₀ : ℕ, 1 ≤ K₀ ∧ eulerPrimorial y ≤ C.val ^ (2 * K₀) ∧
          singleRadixZeroThreshold (eulerPrimorial y) (eulerSieveSurgCoeff y) t j K₀ w <
            ‖singleRadixReconstructed
              (dirichletSurgWeight (eulerPrimorial y) (eulerSieveSurgCoeff y)) t j K₀ w‖) ∧
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ U K₀ : ℕ, 1 ≤ U ∧ 1 ≤ K₀ ∧ 4 * U ≤ C.val ^ (2 * K₀) ∧
          singleRadixZeroThreshold (4 * U) (fun d => poleClearedMoebius U d) t j K₀ w <
            ‖singleRadixReconstructed
              (dirichletSurgWeight (4 * U) (fun d => poleClearedMoebius U d)) t j K₀ w‖) := by
  dsimp only
  set C := tailRadix t j
  have hC1 : 1 < C.val := radix_gt_one t j
  have hresp_ne : ∀ {w : ℂ}, 0 < w.re → w.re < 1 → riemannZeta w ≠ 0 → contrastResponse C w ≠ 0 := by
    intro w hw0 hw1 hζ
    have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
    unfold contrastResponse
    rw [_root_.RHTower.zetaPoleUnit_of_ne hw_ne1]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw_ne1) hζ)
      (contrastTransfer_ne_zero_of_re_ne_one hC1 hw0 hw1.ne)
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have habs_euler : ∀ d : ℕ, |eulerSieveSurgCoeff y d| ≤ 1 := fun d => by
    unfold eulerSieveSurgCoeff
    split_ifs
    · exact habs_mob d
    · rw [abs_zero]; exact zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Sharp Möbius single-radix equivalence
    rw [rh_iff_zeta_ne_zero_sub_69993_above_184]
    refine forall_congr' fun w => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun _ => ?_
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
    constructor
    · intro hζ
      have hQ1 : dirichletSurgPoly 1 moebiusReal w = 1 := by simp [dirichletSurgPoly, moebiusReal]
      have hlim := (tendsto_singleRadixReconstructed_dirichletSurgWeight 1 moebiusReal t j hw0).norm
      rw [hQ1, one_mul] at hlim
      have hpos : 0 < ‖contrastResponse C w‖ := norm_pos_iff.mpr (hresp_ne hw0 hw1 hζ)
      have hthr := tendsto_singleRadixZeroThreshold_const_zero 1 habs_mob t j hw0
      obtain ⟨K₀, ⟨hK1, hthr_lt⟩, hw_gt⟩ :=
        (((eventually_ge_atTop 1).and (hthr.eventually (Iio_mem_nhds (half_pos hpos)))).and
          (hlim.eventually (Ioi_mem_nhds (half_lt_self hpos)))).exists
      exact ⟨1, K₀, hK1, one_le_pow₀ (by omega), hthr_lt.trans hw_gt⟩
    · rintro ⟨M, K₀, hK1, hM, hmarg⟩
      exact singleRadix_intrinsic_margin_forces_zeta_ne_zero M moebiusReal t j hK1 hM hw0 hw_ne1 hmarg
  · -- (2) Fixed-aperture Euler-sieve single-radix equivalence
    rw [rh_iff_zeta_ne_zero_sub_69993_above_184]
    refine forall_congr' fun w => imp_congr_right fun hlo => imp_congr_right fun hhi =>
      imp_congr_right fun _ => ?_
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
    constructor
    · intro hζ
      have hQ_ne := dirichletSurgPoly_eulerSieve_ne_zero y hw0
      have hpos : 0 < ‖dirichletSurgPoly (eulerPrimorial y) (eulerSieveSurgCoeff y) w *
          contrastResponse C w‖ :=
        norm_pos_iff.mpr (mul_ne_zero hQ_ne (hresp_ne hw0 hw1 hζ))
      have hlim := (tendsto_singleRadixReconstructed_dirichletSurgWeight
        (eulerPrimorial y) (eulerSieveSurgCoeff y) t j hw0).norm
      have hthr := tendsto_singleRadixZeroThreshold_const_zero
        (eulerPrimorial y) habs_euler t j hw0
      obtain ⟨K₀, ⟨⟨hK1, hKP⟩, hthr_lt⟩, hw_gt⟩ :=
        ((((eventually_ge_atTop 1).and (eventually_ge_atTop (eulerPrimorial y))).and
          (hthr.eventually (Iio_mem_nhds (half_pos hpos)))).and
          (hlim.eventually (Ioi_mem_nhds (half_lt_self hpos)))).exists
      have hP_le : eulerPrimorial y ≤ C.val ^ (2 * K₀) :=
        hKP.trans ((by omega : K₀ ≤ 2 * K₀).trans (Nat.lt_pow_self hC1).le)
      exact ⟨K₀, hK1, hP_le, hthr_lt.trans hw_gt⟩
    · rintro ⟨K₀, hK1, hM, hmarg⟩
      exact singleRadix_intrinsic_margin_forces_zeta_ne_zero
        (eulerPrimorial y) (eulerSieveSurgCoeff y) t j hK1 hM hw0 hw_ne1 hmarg
  · -- (3) Barban–Vehov pole-cleared Möbius single-radix equivalence
    constructor
    · intro hRH w hlo hhi him
      have hw0 : 0 < w.re := by linarith
      have hw1 : w.re < 1 := by linarith
      have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
      have hζ : riemannZeta w ≠ 0 :=
        rh_iff_zeta_ne_zero_sub_69993_above_184.mp hRH w hlo hhi him
      have hw_absc : 1 / 2 + zetaZeroWidth < w.re := by
        rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH, add_zero]
        exact hlo
      obtain ⟨U₀, hU1, hMU_ne⟩ := exists_poleClearedMoebiusDirichletPoly_ne_zero_of_abscissa_lt
        hw_absc hw_ne1
      have hQ_eq : dirichletSurgPoly (4 * U₀) (fun d => poleClearedMoebius U₀ d) w =
          poleClearedMoebiusDirichletPoly U₀ w := rfl
      have hpos : 0 < ‖dirichletSurgPoly (4 * U₀) (fun d => poleClearedMoebius U₀ d) w *
          contrastResponse C w‖ := by
        rw [hQ_eq]
        exact norm_pos_iff.mpr (mul_ne_zero hMU_ne (hresp_ne hw0 hw1 hζ))
      have hlim := (tendsto_singleRadixReconstructed_dirichletSurgWeight
        (4 * U₀) (fun d => poleClearedMoebius U₀ d) t j hw0).norm
      have hthr := tendsto_singleRadixZeroThreshold_const_zero
        (4 * U₀) (abs_poleClearedMoebius_le_one U₀) t j hw0
      obtain ⟨K₀, ⟨⟨hK1, hK4U⟩, hthr_lt⟩, hw_gt⟩ :=
        ((((eventually_ge_atTop 1).and (eventually_ge_atTop (4 * U₀))).and
          (hthr.eventually (Iio_mem_nhds (half_pos hpos)))).and
          (hlim.eventually (Ioi_mem_nhds (half_lt_self hpos)))).exists
      have h4U_le : 4 * U₀ ≤ C.val ^ (2 * K₀) :=
        hK4U.trans ((by omega : K₀ ≤ 2 * K₀).trans (Nat.lt_pow_self hC1).le)
      exact ⟨U₀, K₀, hU1, hK1, h4U_le, hthr_lt.trans hw_gt⟩
    · intro hbv
      rw [rh_iff_zeta_ne_zero_sub_69993_above_184]
      intro w hlo hhi him
      have hw0 : 0 < w.re := by linarith
      have hw1 : w.re < 1 := by linarith
      have hw_ne1 : w ≠ 1 := fun he => hw1.ne (by rw [he, Complex.one_re])
      obtain ⟨U₀, K₀, _, hK1, hM, hmarg⟩ := hbv w hlo hhi him
      exact singleRadix_intrinsic_margin_forces_zeta_ne_zero
        (4 * U₀) (fun d => poleClearedMoebius U₀ d) t j hK1 hM hw0 hw_ne1 hmarg

#print axioms contrastTransfer_ne_zero_of_re_ne_one
#print axioms mul_contrastTransfer_eq_closed
#print axioms singleRadixPoleUnitFloor_le_norm_mul_contrastTransfer
#print axioms singleRadixReconstructed_fullMoebius_eq_of_pred_pow
#print axioms singleRadixMoebiusTail_eq_quotient_sum
#print axioms norm_singleRadixReconstructed_le_zeroThreshold_of_zeta_eq_zero
#print axioms singleRadixZeroThreshold_pred_pow_ge_floor_of_zeta_eq_zero
#print axioms tendsto_singleRadixZeroThreshold_super_sqrt_zero
#print axioms zeta_ne_zero_of_singleRadix_super_sqrt_moebiusTail
#print axioms weightedRadialCutoff_poleClearedMoebius_eq
#print axioms tendsto_weightedRadialCutoff_poleClearedMoebius
#print axioms singleRadixReconstructed_poleClearedMoebius_eq_of_pred_pow
#print axioms rh_iff_singleRadix_intrinsic_margins_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
