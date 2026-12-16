import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.OptimalHyperbolaOverHeightTypeIAndSlidingWindowTransfer
import GaloisForLFunctions.RHTower.Sieve.ShiftedPerronHalfPlane

/-!
# `dslope`-Regularized Dyadic Shifted Perron Transfer, Height-Uniform Over-Height Type-II Bounds, and Undiluted Power-Bandwidth Sliding-Window `IsRuler`s

This module eliminates the artificial `(1 + |ω|)` partial-summation height factor from the forward
zero-free-to-mode transfer by constructing a `dslope`-regularized single-pole dyadic shifted Perron
contour formula, establishing height-uniform linear-height bounds for `dyadicVonMangoldtMode` and
over-height bounds for `jetClearedDyadicTypeIIMode`, and upgrading the polylogarithmic `IsRuler`s
of `OptimalHyperbolaOverHeightTypeIAndSlidingWindowTransfer` to polynomial clock bandwidths
`X^θ` across the entire Kuzmin–Landau cone `0 ≤ θ < 1 - (u + v)`:

1. **`dslope`-regularized dyadic shifted Perron contour transfer and height-uniform linear-height
   von Mangoldt mode bounds (`dyadicVonMangoldtMode_sub_smoothMode_le_of_xiZeroHalfPlaneBound`,
   `dyadicVonMangoldtMode_uniform_overHeight_of_zeroReSup_lt`,
   `unconditional_stage3_overHeight_dyadicVonMangoldtMode_bound`)**:
   - Subtracting the half-integer Perron integrals at `x₂ = 2 X - 1 / 2` and `x₁ = X - 1 / 2`
     replaces `x^w / w` by the entire divided-difference kernel
     `dyadicDiffKernel x₁ x₂ := dslope (fun w => x₂^w - x₁^w) 0`, which completely cancels the
     `w = 0` pole of `shiftedPerronIntegrand` across all `0 < σ < 1 / 2` (including `2σ ≤ σ₁`) and
     satisfies `‖dyadicDiffKernel x₁ x₂ w‖ ≤ 16 X^{Re w} / (1 + |Im w|)` uniformly for `|Re w| ≤ 2`.
   - Consequently, `(-ζ'/ζ)(s₀ + w) · dyadicDiffKernel x₁ x₂ w` has a single simple pole at
     `w₁ = 1 - s₀` inside `[σ₁ - 2σ, 1 - 2σ + ε / 2] × [-X, X]` for all `|ω| ≤ X / 2`, proving
     `sup_{|ω| ≤ X / 2} ‖D_Λ(2σ + iω, X) - S_dyad(2σ + iω, X)‖ ≤ K_vm X^{1 - 2σ - α}` whenever
     `zeroReSup < 1 - α` (and unconditionally across `0 < α < 10007 / 80000`).

2. **Height-uniform over-height pure Type-II power bounds and unconditional Stage-3 over-height
   Type-II saving (`jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt`,
   `unconditional_stage3_overHeight_jetClearedTypeIIMode_bound`)**:
   - Combining (1) with `norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal`
     yields `‖jetClearedDyadicTypeIIMode U_X V_X (2σ + iω) X‖ ≤ K_II X^{1 - 2σ - α}` uniformly
     across `|ω| ≤ min(X / 2, (π / 24) X / (U_X V_X))` whenever `u + v < 1 - α` and
     `zeroReSup < 1 - α`, and unconditionally across `0 < α < 10007 / 80000`.

3. **Exact two-way polynomial-bandwidth sliding unit-window `IsRuler`s and `RiemannHypothesis`
   equivalences (`isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading`,
   `optimalTriangle_powerBandwidth_slidingTypeIIReading_sub_69993_seed`,
   `rh_iff_optimalTriangle_powerBandwidth_slidingTypeII`,
   `isRuler_powerBandwidth_slidingFullModeReading`,
   `powerBandwidth_slidingFullModeReading_sub_69993_seed`,
   `rh_iff_powerBandwidth_slidingFullMode`)**:
   - Uniform sliding unit-window pure Type-II decay across `τ ∈ [-X^θ, X^θ]` is an exact two-way
     `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)` across **every** `(u, v)` in the optimal
     critical-line hyperbola triangle `u > 0, v > 0, u + v < 1 / 2` and **every** power bandwidth
     `0 ≤ θ < 1 - (u + v)` (with zero `θ / 2` dilution), while the sieve-free full mode is an exact
     two-way `IsRuler` across all `0 ≤ θ < 1`.

4. **Growing-clock wavepacket dilution asymmetry (`zeroReSup_implies_optimalTriangle_powerBandwidth_growingClockMeanSq`,
   `rh_implies_optimalTriangle_powerBandwidth_growingClockMeanSq`)**:
   - In the forward direction, `zeroReSup ≤ 1 / 2 + β` (and `RiemannHypothesis` at `β = 0`) implies
     `O(X^{2(1 - 2σ - α)})` decay of both `jetClearedGrowingClockMeanSq` and
     `fullDyadicVonMangoldtGrowingClockMeanSq` at `T_X = X^θ` across all `0 ≤ θ < 1 - (u + v)` and
     `0 < α < 1 / 2 - β` with zero forward `θ / 2` loss.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology ComplexConjugate

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Entire `dslope`-Regularized Dyadic Perron Kernel and Uniform Strip Bounds -/

/-- Entire divided-difference Perron kernel `dslope (w ↦ x₂^w - x₁^w) 0`, equal to
`(x₂^w - x₁^w) / w` for `w ≠ 0` and `log x₂ - log x₁` at `w = 0`. -/
def dyadicDiffKernel (x₁ x₂ : ℝ) : ℂ → ℂ :=
  dslope (fun w : ℂ => (x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) 0

/-- Shifted dyadic Perron integrand `(-ζ'/ζ)(s₀ + w) · dyadicDiffKernel x₁ x₂ w`, free of the
`w = 0` pole across all `s₀ ∈ ℂ`. -/
def dyadicShiftedPerronIntegrand (s₀ : ℂ) (x₁ x₂ : ℝ) (w : ℂ) : ℂ :=
  (-deriv riemannZeta (s₀ + w) / riemannZeta (s₀ + w)) * dyadicDiffKernel x₁ x₂ w

private lemma ofReal_mul_cpow_per {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1; ring

private lemma hasDerivAt_ofReal_cpow_const_pos_per {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma continuousOn_ofReal_cpow_Ici_pos_per (c : ℂ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.Ici a) :=
  ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
    Or.inl (by simp; exact lt_of_lt_of_le ha hy)

private lemma differentiable_dyadicDiffKernel {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    Differentiable ℂ (dyadicDiffKernel x₁ x₂) := by
  have hx₁c : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₁.ne'
  have hx₂c : (x₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₂.ne'
  have hf : Differentiable ℂ (fun w : ℂ => (x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) := fun w =>
    (differentiableAt_id.const_cpow (Or.inl hx₂c)).sub
      (differentiableAt_id.const_cpow (Or.inl hx₁c))
  unfold dyadicDiffKernel
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (s := Set.univ) (by simp)).mpr hf.differentiableOn

private lemma dyadicDiffKernel_of_ne_zero (x₁ x₂ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    dyadicDiffKernel x₁ x₂ w = ((x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w) / w := by
  rw [dyadicDiffKernel, dslope_of_ne _ hw, slope_def_field]
  simp

private lemma dyadicDiffKernel_zero {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    dyadicDiffKernel x₁ x₂ 0 = ((Real.log x₂ - Real.log x₁ : ℝ) : ℂ) := by
  have hderiv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (fun w : ℂ => (x : ℂ) ^ w) ((Real.log x : ℝ) : ℂ) 0 := by
    intro x hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hfun : (fun w : ℂ => (x : ℂ) ^ w) =
        fun w : ℂ => Complex.exp (((Real.log x : ℝ) : ℂ) * w) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero hxc, ← Complex.ofReal_log hx.le]
    rw [hfun]
    have hd : HasDerivAt (fun w : ℂ => Complex.exp (((Real.log x : ℝ) : ℂ) * w))
        (Complex.exp (((Real.log x : ℝ) : ℂ) * 0) * ((Real.log x : ℝ) : ℂ)) 0 := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (0 : ℂ)).const_mul ((Real.log x : ℝ) : ℂ)).cexp)
    simpa only [mul_zero, Complex.exp_zero, one_mul] using hd
  rw [dyadicDiffKernel, dslope_same]
  exact (((hderiv hx₂).sub (hderiv hx₁)).deriv).trans (Complex.ofReal_sub _ _).symm

private lemma rpow_dyadic_band_le {X u a : ℝ} (hX : 0 < X)
    (hlo : X / 2 ≤ u) (hhi : u ≤ 2 * X) (ha_lo : -3 ≤ a) (ha_hi : a ≤ 2) :
    u ^ a ≤ 8 * X ^ a := by
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hX) hlo
  rcases le_or_gt 0 a with ha0 | ha_neg
  · have h1 : u ^ a ≤ (2 * X) ^ a := Real.rpow_le_rpow hu_pos.le hhi ha0
    rw [Real.mul_rpow zero_le_two hX.le] at h1
    have h2 : (2 : ℝ) ^ a ≤ 8 := by
      calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two ha_hi
        _ = 4 := by norm_num
        _ ≤ 8 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX.le a))
  · have h1 : u ^ a ≤ (X / 2) ^ a :=
      Real.rpow_le_rpow_of_nonpos (half_pos hX) hlo ha_neg.le
    have hdiv : (X / 2) ^ a = (2 : ℝ) ^ (-a) * X ^ a := by
      rw [Real.div_rpow hX.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]
    rw [hdiv] at h1
    have h2 : (2 : ℝ) ^ (-a) ≤ 8 := by
      calc (2 : ℝ) ^ (-a) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 8 := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX.le a))

/-- Uniform strip estimate for `dyadicDiffKernel (X - 1 / 2) (2 X - 1 / 2)` across `|Re w| ≤ 2`,
free of any `w = 0` singularity. -/
private lemma norm_dyadicDiffKernel_halfInt_le {X : ℕ} (hX : 16 ≤ X)
    {w : ℂ} (hw_re : |w.re| ≤ 2) :
    ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤
      16 * (X : ℝ) ^ w.re / (1 + |w.im|) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  set x₁ : ℝ := (X : ℝ) - 1 / 2
  set x₂ : ℝ := 2 * (X : ℝ) - 1 / 2
  have hx₁_lo : (X : ℝ) / 2 ≤ x₁ := by dsimp only [x₁]; linarith
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (half_pos hX_pos) hx₁_lo
  have hx₁_le_x₂ : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₁_le_x₂
  have hx₂_hi : x₂ ≤ 2 * (X : ℝ) := by dsimp only [x₂]; linarith
  have hre_bounds : -2 ≤ w.re ∧ w.re ≤ 2 := abs_le.mp hw_re
  have hden_pos : 0 < 1 + |w.im| := by positivity
  by_cases hw0 : w = 0
  · subst hw0
    rw [dyadicDiffKernel_zero hx₁_pos hx₂_pos, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, add_zero, div_one, Real.rpow_zero,
      mul_one]
    have hdiff_nn : 0 ≤ Real.log x₂ - Real.log x₁ :=
      sub_nonneg.mpr (Real.log_le_log hx₁_pos hx₁_le_x₂)
    rw [abs_of_nonneg hdiff_nn, ← Real.log_div hx₂_pos.ne' hx₁_pos.ne']
    have hquot_le : x₂ / x₁ ≤ 4 := by
      rw [div_le_iff₀ hx₁_pos]; dsimp only [x₁, x₂]; linarith
    have hlog4 : Real.log (x₂ / x₁) ≤ 2 := by
      refine (Real.log_le_log (div_pos hx₂_pos hx₁_pos) hquot_le).trans ?_
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    linarith
  · rcases le_or_gt |w.im| 1 with him_le | him_gt
    · -- Near the real axis (`|w.im| ≤ 1`, `w ≠ 0`): express `(x₂^w - x₁^w) / w = ∫_{x₁}^{x₂} u^{w-1} du`.
      have hcont : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (w - 1)) volume x₁ x₂ :=
        ((continuousOn_ofReal_cpow_Ici_pos_per (w - 1) hx₁_pos).mono
          Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx₁_le_x₂
      have hd : ∀ u ∈ Set.uIcc x₁ x₂,
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ w / w) ((u : ℂ) ^ (w - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hx₁_le_x₂] at hu
        exact ((hasDerivAt_ofReal_cpow_const_pos_per (c := w)
          (lt_of_lt_of_le hx₁_pos hu.1)).div_const w).congr_deriv
          (mul_div_cancel_left₀ _ hw0)
      have hint_eq : (∫ u in x₁..x₂, (u : ℂ) ^ (w - 1)) = dyadicDiffKernel x₁ x₂ w := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
          dyadicDiffKernel_of_ne_zero x₁ x₂ hw0, sub_div]
      rw [← hint_eq]
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x₁) (b := x₂) (f := fun u : ℝ => (u : ℂ) ^ (w - 1))
        (C := 8 * (X : ℝ) ^ (w.re - 1)) fun u hu => by
          rw [Set.uIoc_of_le hx₁_le_x₂] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hx₁_pos hu.1.le
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
          exact rpow_dyadic_band_le hX_pos (hx₁_lo.trans hu.1.le) (hu.2.trans hx₂_hi)
            (by linarith [hre_bounds.1]) (by linarith [hre_bounds.2])
      have hlen : |x₂ - x₁| = (X : ℝ) := by
        rw [show x₂ - x₁ = (X : ℝ) by dsimp only [x₁, x₂]; ring, abs_of_pos hX_pos]
      rw [hlen] at hm
      have hprod : 8 * (X : ℝ) ^ (w.re - 1) * (X : ℝ) = 8 * (X : ℝ) ^ w.re := by
        calc 8 * (X : ℝ) ^ (w.re - 1) * (X : ℝ)
            = 8 * ((X : ℝ) ^ (w.re - 1) * (X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 8 * (X : ℝ) ^ w.re := by
              rw [← Real.rpow_add hX_pos, show w.re - 1 + 1 = w.re by ring]
      rw [hprod] at hm
      have hden_le2 : 1 + |w.im| ≤ 2 := by linarith
      refine hm.trans ?_
      rw [le_div_iff₀ hden_pos]
      have hX_nn : 0 ≤ (X : ℝ) ^ w.re := Real.rpow_nonneg hX_pos.le _
      nlinarith
    · -- Away from the real axis (`1 < |w.im|`): bound `‖(x₂^w - x₁^w) / w‖ ≤ (x₂^{w.re} + x₁^{w.re}) / |w.im|`.
      rw [dyadicDiffKernel_of_ne_zero x₁ x₂ hw0, norm_div]
      have him_pos : 0 < |w.im| := by linarith
      have hw_ge_im : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      have hnum_le : ‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ ≤ 16 * (X : ℝ) ^ w.re / 2 := by
        have htri := norm_sub_le ((x₂ : ℂ) ^ w) ((x₁ : ℂ) ^ w)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₂_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos] at htri
        have hb2 : x₂ ^ w.re ≤ 4 * (X : ℝ) ^ w.re := by
          rcases le_or_gt 0 w.re with ha0 | ha_neg
          · have h1 : x₂ ^ w.re ≤ (2 * (X : ℝ)) ^ w.re := Real.rpow_le_rpow hx₂_pos.le hx₂_hi ha0
            rw [Real.mul_rpow zero_le_two hX_pos.le] at h1
            have h2 : (2 : ℝ) ^ w.re ≤ 4 := by
              calc (2 : ℝ) ^ w.re ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two hre_bounds.2
                _ = 4 := by norm_num
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _))
          · have h1 : x₂ ^ w.re ≤ ((X : ℝ) / 2) ^ w.re :=
              Real.rpow_le_rpow_of_nonpos (half_pos hX_pos) (hx₁_lo.trans hx₁_le_x₂) ha_neg.le
            rw [Real.div_rpow hX_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              mul_comm] at h1
            have h2 : (2 : ℝ) ^ (-w.re) ≤ 4 := by
              calc (2 : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hre_bounds.1])
                _ = 4 := by norm_num
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _))
        have hb1 : x₁ ^ w.re ≤ 4 * (X : ℝ) ^ w.re := by
          rcases le_or_gt 0 w.re with ha0 | ha_neg
          · have h1 : x₁ ^ w.re ≤ (2 * (X : ℝ)) ^ w.re :=
              Real.rpow_le_rpow hx₁_pos.le (hx₁_le_x₂.trans hx₂_hi) ha0
            rw [Real.mul_rpow zero_le_two hX_pos.le] at h1
            have h2 : (2 : ℝ) ^ w.re ≤ 4 := by
              calc (2 : ℝ) ^ w.re ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two hre_bounds.2
                _ = 4 := by norm_num
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _))
          · have h1 : x₁ ^ w.re ≤ ((X : ℝ) / 2) ^ w.re :=
              Real.rpow_le_rpow_of_nonpos (half_pos hX_pos) hx₁_lo ha_neg.le
            rw [Real.div_rpow hX_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              mul_comm] at h1
            have h2 : (2 : ℝ) ^ (-w.re) ≤ 4 := by
              calc (2 : ℝ) ^ (-w.re) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hre_bounds.1])
                _ = 4 := by norm_num
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _))
        linarith
      have h1 : ‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ / ‖w‖ ≤ (8 * (X : ℝ) ^ w.re) / |w.im| := by
        calc ‖(x₂ : ℂ) ^ w - (x₁ : ℂ) ^ w‖ / ‖w‖
            ≤ (8 * (X : ℝ) ^ w.re) / ‖w‖ :=
              div_le_div_of_nonneg_right (by linarith) (norm_nonneg w)
          _ ≤ (8 * (X : ℝ) ^ w.re) / |w.im| :=
              div_le_div_of_nonneg_left (by positivity) him_pos hw_ge_im
      refine h1.trans ?_
      rw [div_le_div_iff₀ him_pos hden_pos]
      have hX_nn : 0 ≤ (X : ℝ) ^ w.re := Real.rpow_nonneg hX_pos.le _
      nlinarith

/-! ### Part 2: Single-Pole Rectangle Residue Theorem and Shifted Dyadic Perron Master Inequality -/

private lemma rectangleIntegral'_dyadicShiftedPerronIntegrand
    {β : ℝ} (hβ : 0 ≤ β) (hXi : _root_.RHTower.XiZeroHalfPlaneBound β)
    {s₀ : ℂ} {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    {σ₁ c T : ℝ} (hσ₁ : 1 / 2 + β < σ₁) (hσ₁1 : σ₁ < 1)
    (hc : 1 - s₀.re < c) (hT : |s₀.im| < T) (hs₀1 : s₀ ≠ 1) :
    RectangleIntegral' (dyadicShiftedPerronIntegrand s₀ x₁ x₂)
        (((σ₁ - s₀.re : ℝ) : ℂ) - Complex.I * (T : ℂ)) ((c : ℂ) + Complex.I * (T : ℂ)) =
      ((x₂ : ℂ) ^ (1 - s₀) - (x₁ : ℂ) ^ (1 - s₀)) / (1 - s₀) := by
  set z : ℂ := ((σ₁ - s₀.re : ℝ) : ℂ) - Complex.I * (T : ℂ)
  set w : ℂ := (c : ℂ) + Complex.I * (T : ℂ)
  have hzre : z.re = σ₁ - s₀.re := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = c := by simp [w]
  have hwim : w.im = T := by simp [w]
  set w₁ : ℂ := 1 - s₀
  have hw₁re : w₁.re = 1 - s₀.re := by simp [w₁]
  have hw₁im : w₁.im = -s₀.im := by simp [w₁]
  have hw₁ne : w₁ ≠ 0 := sub_ne_zero.mpr hs₀1.symm
  have hzw_re : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hzw_im : z.im ≤ w.im := by
    have : 0 ≤ |s₀.im| := abs_nonneg _
    rw [hzim, hwim]; linarith
  have him1 : -T < -s₀.im := by have := le_abs_self s₀.im; linarith
  have him2 : -s₀.im < T := by have := neg_abs_le s₀.im; linarith
  have hK_diff : Differentiable ℂ (dyadicDiffKernel x₁ x₂) :=
    differentiable_dyadicDiffKernel hx₁ hx₂
  rw [← dyadicDiffKernel_of_ne_zero x₁ x₂ hw₁ne]
  refine ResidueTheoremOnRectangleWithSimplePole' (p := w₁) (A := dyadicDiffKernel x₁ x₂ w₁)
    hzw_re hzw_im ?_ ?_ ?_
  · rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hzw_re, Set.uIoo_of_le hzw_im,
      hzre, hwre, hzim, hwim]
    exact ⟨⟨by rw [hw₁re]; linarith, by rw [hw₁re]; exact hc⟩,
      ⟨by rw [hw₁im]; exact him1, by rw [hw₁im]; exact him2⟩⟩
  · intro u hu
    have hure : z.re ≤ u.re := by
      have h := hu.1.1
      rw [Set.uIcc_of_le hzw_re] at h
      exact h.1
    have hre : 1 / 2 + β < (s₀ + u).re := by
      rw [Complex.add_re]; rw [hzre] at hure; linarith
    have hne1 : s₀ + u ≠ 1 := by
      intro h1; apply hu.2
      rw [Set.mem_singleton_iff]; dsimp only [w₁]; linear_combination h1
    have hzne : riemannZeta (s₀ + u) ≠ 0 :=
      _root_.RHTower.riemannZeta_ne_zero_of_xiZeroHalfPlaneBound hβ hXi hre
    have hadd : DifferentiableAt ℂ (fun v : ℂ => s₀ + v) u := by fun_prop
    have hd1 : DifferentiableAt ℂ (fun v : ℂ => deriv riemannZeta (s₀ + v)) u :=
      (differentiableAt_deriv_riemannZeta hne1).comp u hadd
    have hd2 : DifferentiableAt ℂ (fun v : ℂ => riemannZeta (s₀ + v)) u :=
      (differentiableAt_riemannZeta hne1).comp u hadd
    exact ((hd1.neg.div hd2 hzne).mul (hK_diff u)).differentiableWithinAt
  have hL : (fun u : ℂ => (-deriv riemannZeta (s₀ + u) / riemannZeta (s₀ + u)) -
      (s₀ + u - 1)⁻¹) =O[𝓝[≠] w₁] (1 : ℂ → ℂ) := by
    have hzeta := riemannZetaLogDerivResidueBigO
    have htend : Tendsto (fun u : ℂ => s₀ + u) (𝓝[≠] w₁) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun u : ℂ => s₀ + u) (𝓝 w₁) (𝓝 (s₀ + w₁)) :=
          (continuous_const.add continuous_id).tendsto w₁
        rw [show s₀ + w₁ = 1 by dsimp only [w₁]; ring] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        intro h1; apply hu
        rw [Set.mem_singleton_iff] at h1 ⊢
        dsimp only [w₁]; linear_combination h1
    refine (hzeta.comp_tendsto htend).congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards with u
    simp [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Function.comp]
  have hK_bigO : dyadicDiffKernel x₁ x₂ =O[𝓝[≠] w₁] (1 : ℂ → ℂ) :=
    _root_.RHTower.Sieve.isBigO_one_of_continuousAt (hK_diff w₁).continuousAt
  have hslope : (fun u : ℂ =>
      (dyadicDiffKernel x₁ x₂ u - dyadicDiffKernel x₁ x₂ w₁) / (u - w₁))
      =O[𝓝[≠] w₁] (1 : ℂ → ℂ) := by
    have htend := hasDerivAt_iff_tendsto_slope.1 (hK_diff w₁).hasDerivAt
    have heq : (fun u : ℂ => slope (dyadicDiffKernel x₁ x₂) w₁ u) =
        fun u : ℂ => (dyadicDiffKernel x₁ x₂ u - dyadicDiffKernel x₁ x₂ w₁) / (u - w₁) := by
      funext u; rw [slope_def_field]
    rw [← heq]
    exact htend.isBigO_one ℂ
  have hprod : (fun u : ℂ =>
      ((-deriv riemannZeta (s₀ + u) / riemannZeta (s₀ + u)) - (s₀ + u - 1)⁻¹) *
        dyadicDiffKernel x₁ x₂ u) =O[𝓝[≠] w₁] (1 : ℂ → ℂ) := by
    refine (hL.mul hK_bigO).trans ?_
    exact Asymptotics.isBigO_of_le _ fun u => by simp
  refine (hprod.add hslope).congr' ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hsw : u - w₁ ≠ 0 := sub_ne_zero.mpr hu
  have hsw' : s₀ + u - 1 = u - w₁ := by dsimp only [w₁]; ring
  simp only [Pi.add_apply, Pi.sub_apply, dyadicShiftedPerronIntegrand, hsw']
  field_simp [hsw]; try ring

private lemma continuous_shiftedPerronIntegrand_right_line
    {s₀ : ℂ} {x c : ℝ} (hx : 0 < x) (hc0 : 0 < c) (hc1 : 1 < s₀.re + c) :
    Continuous fun t : ℝ =>
      _root_.RHTower.Sieve.shiftedPerronIntegrand s₀ x
        ((c : ℂ) + (t : ℂ) * Complex.I) := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  refine continuous_iff_continuousAt.2 fun t => ?_
  set w : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hw_re : w.re = c := by simp [w]
  have hw_ne0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
  have hsw_re : 1 < (s₀ + w).re := by rw [Complex.add_re, hw_re]; exact hc1
  have hsw_ne1 : s₀ + w ≠ 1 := fun h => by rw [h, Complex.one_re] at hsw_re; linarith
  have hzne : riemannZeta (s₀ + w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hsw_re
  have hinner : ContinuousAt (fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I) t := by fun_prop
  have hadd : DifferentiableAt ℂ (fun v : ℂ => s₀ + v) w := by fun_prop
  have hd1 : DifferentiableAt ℂ (fun v : ℂ => -deriv riemannZeta (s₀ + v) / riemannZeta (s₀ + v)) w :=
    ((differentiableAt_deriv_riemannZeta hsw_ne1).comp w hadd).neg.div
      ((differentiableAt_riemannZeta hsw_ne1).comp w hadd) hzne
  have hd2 : DifferentiableAt ℂ (fun v : ℂ => (x : ℂ) ^ v / v) w :=
    (differentiableAt_id.const_cpow (Or.inl hxne)).div differentiableAt_id hw_ne0
  exact ContinuousAt.comp (g := _root_.RHTower.Sieve.shiftedPerronIntegrand s₀ x)
    (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I) (hd1.mul hd2).continuousAt hinner

private lemma vIntegral'_shiftedPerron_sub_eq_dyadic
    {s₀ : ℂ} {x₁ x₂ c T : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hc0 : 0 < c) (hc1 : 1 < s₀.re + c) :
    VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ x₂) c (-T) T -
        VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ x₁) c (-T) T =
      VIntegral' (dyadicShiftedPerronIntegrand s₀ x₁ x₂) c (-T) T := by
  have hc_int2 := (continuous_shiftedPerronIntegrand_right_line hx₂ hc0 hc1).intervalIntegrable
    (μ := volume) (-T) T
  have hc_int1 := (continuous_shiftedPerronIntegrand_right_line hx₁ hc0 hc1).intervalIntegrable
    (μ := volume) (-T) T
  rw [VIntegral', VIntegral', VIntegral', VIntegral, VIntegral, VIntegral, ← smul_sub, ← smul_sub,
    ← intervalIntegral.integral_sub hc_int2 hc_int1]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hw_ne0 : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    linarith
  simp only [_root_.RHTower.Sieve.shiftedPerronIntegrand, dyadicShiftedPerronIntegrand,
    dyadicDiffKernel_of_ne_zero x₁ x₂ hw_ne0]
  ring

private lemma shifted_perron_error_halfInt_le
    {s₀ : ℂ} {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hs₀_re : s₀.re = 2 * σ)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {X N : ℕ} (hX : 16 ≤ X) (hN_lo : X - 1 ≤ N) (hN_hi : N ≤ 2 * X - 1) :
    (∑' n : ℕ, ‖_root_.RHTower.Sieve.shiftedVonMangoldt s₀ n‖ *
        ((((N : ℝ) + 1 / 2) / n) ^ (1 - 2 * σ + ε / 2) /
          (Real.pi * (X : ℝ) * |Real.log (((N : ℝ) + 1 / 2) / n)|))) ≤
      (512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi) *
        (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (ε / 2 - 2 * σ) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hN1 : 1 ≤ N := by omega
  set x : ℝ := (N : ℝ) + 1 / 2
  have hx_lo : (X : ℝ) / 2 ≤ x := by
    have : ((X - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_lo
    rw [Nat.cast_sub (by omega : 1 ≤ X)] at this
    dsimp only [x]; push_cast at this; linarith
  have hx_hi : x ≤ 2 * (X : ℝ) := by
    have : (N : ℝ) ≤ ((2 * X - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hN_hi
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * X)] at this
    dsimp only [x]; push_cast at this; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (half_pos hX_pos) hx_lo
  have hpt : ∀ n : ℕ,
      ‖_root_.RHTower.Sieve.shiftedVonMangoldt s₀ n‖ *
          ((x / n) ^ (1 - 2 * σ + ε / 2) / (Real.pi * (X : ℝ) * |Real.log (x / n)|)) =
        x ^ (-(2 * σ)) *
          (‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ *
            ((x / n) ^ (1 + ε / 2) / (Real.pi * (X : ℝ) * |Real.log (x / n)|))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [_root_.RHTower.Sieve.shiftedVonMangoldt]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [_root_.RHTower.Sieve.norm_shiftedVonMangoldt, hs₀_re, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.div_rpow hx_pos.le hn_pos.le, Real.div_rpow hx_pos.le hn_pos.le]
      have hnum : x ^ (1 - 2 * σ + ε / 2) = x ^ (-(2 * σ)) * x ^ (1 + ε / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hden : (n : ℝ) ^ (1 + ε / 2) = (n : ℝ) ^ (2 * σ) * (n : ℝ) ^ (1 - 2 * σ + ε / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hn_neg : (n : ℝ) ^ (-(2 * σ)) = ((n : ℝ) ^ (2 * σ))⁻¹ := Real.rpow_neg hn_pos.le (2 * σ)
      rw [hnum, hden, hn_neg]
      have hn2σ_ne : (n : ℝ) ^ (2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hn2σ_ne]; try ring
  simp_rw [hpt]
  rw [tsum_mul_left]
  have hE := _root_.RHTower.Sieve.perron_error_vonMangoldt_total_le
    (N := N) (σ := 1 + ε / 2) (T := (X : ℝ)) hN1 (by linarith) (by linarith) hX_pos
  have hx_neg2σ : x ^ (-(2 * σ)) ≤ 2 * (X : ℝ) ^ (-(2 * σ)) := by
    have h2 : (2 : ℝ) ^ (2 * σ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    calc x ^ (-(2 * σ))
        ≤ ((X : ℝ) / 2) ^ (-(2 * σ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hX_pos) hx_lo (by linarith)
      _ = (2 : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) := by
          rw [Real.div_rpow hX_pos.le zero_le_two, div_eq_mul_inv,
            ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
      _ ≤ 2 * (X : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _)
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
  have hterm1 :
      (1 / (Real.pi * (X : ℝ) * Real.log 2)) * (x ^ (1 + ε / 2) * (8 / ((1 + ε / 2) - 1) ^ 2)) ≤
        (256 / (Real.pi * Real.log 2 * ε ^ 2)) * L ^ 2 * (X : ℝ) ^ (ε / 2) := by
    have hx_pow : x ^ (1 + ε / 2) ≤ 4 * (X : ℝ) * (X : ℝ) ^ (ε / 2) := by
      have h1 : x ^ (1 + ε / 2) ≤ (2 * (X : ℝ)) ^ (1 + ε / 2) :=
        Real.rpow_le_rpow hx_pos.le hx_hi (by linarith)
      rw [Real.mul_rpow zero_le_two hX_pos.le, Real.rpow_add hX_pos, Real.rpow_one] at h1
      have h2 : (2 : ℝ) ^ (1 + ε / 2) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + ε / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
      calc x ^ (1 + ε / 2)
          ≤ (2 : ℝ) ^ (1 + ε / 2) * ((X : ℝ) * (X : ℝ) ^ (ε / 2)) := h1
        _ ≤ 4 * ((X : ℝ) * (X : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 4 * (X : ℝ) * (X : ℝ) ^ (ε / 2) := by ring
    have h1 : (1 / (Real.pi * (X : ℝ) * Real.log 2)) *
          (x ^ (1 + ε / 2) * (8 / ((1 + ε / 2) - 1) ^ 2)) ≤
        (1 / (Real.pi * (X : ℝ) * Real.log 2)) *
          ((4 * (X : ℝ) * (X : ℝ) ^ (ε / 2)) * (8 / (ε / 2) ^ 2)) := by
      rw [show (1 : ℝ) + ε / 2 - 1 = ε / 2 by ring]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hx_pow (by positivity)) (by positivity)
    have hid : (1 / (Real.pi * (X : ℝ) * Real.log 2)) *
          ((4 * (X : ℝ) * (X : ℝ) ^ (ε / 2)) * (8 / (ε / 2) ^ 2)) =
        (128 / (Real.pi * Real.log 2 * ε ^ 2)) * (X : ℝ) ^ (ε / 2) := by
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [Real.pi_pos.ne', hX_pos.ne', hlog2_ne, hε0.ne']; try ring
    rw [hid] at h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc (1 / (Real.pi * (X : ℝ) * Real.log 2)) *
            (x ^ (1 + ε / 2) * (8 / ((1 + ε / 2) - 1) ^ 2))
        ≤ (128 / (Real.pi * Real.log 2 * ε ^ 2)) * 1 * (X : ℝ) ^ (ε / 2) := by linarith
      _ ≤ (256 / (Real.pi * Real.log 2 * ε ^ 2)) * L ^ 2 * (X : ℝ) ^ (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
          have hc_pos : 0 < 128 / (Real.pi * Real.log 2 * ε ^ 2) := by positivity
          have : 256 / (Real.pi * Real.log 2 * ε ^ 2) =
              2 * (128 / (Real.pi * Real.log 2 * ε ^ 2)) := by ring
          rw [this]; nlinarith
  have hterm2 :
      (16 * Real.log (2 * x) * x / (Real.pi * (X : ℝ))) *
          (4 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ))) ≤
        (512 / Real.pi) * L ^ 2 * (X : ℝ) ^ (ε / 2) := by
    have hlog2x : Real.log (2 * x) ≤ L :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    have h2N2_le : ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
      have hnat : 2 * N + 2 ≤ 4 * X := by omega
      exact_mod_cast hnat
    have hlogN2 : 1 + Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ 2 * L := by
      have hl : Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) h2N2_le
      linarith
    have hlogN2_nn : 0 ≤ 1 + Real.log ((2 * N + 2 : ℕ) : ℝ) := by
      have : 0 ≤ Real.log ((2 * N + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      linarith
    have hq1 : 16 * Real.log (2 * x) * x / (Real.pi * (X : ℝ)) ≤ (32 / Real.pi) * L := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hX_pos)]
      have hmul : Real.log (2 * x) * x ≤ L * (2 * (X : ℝ)) :=
        mul_le_mul hlog2x hx_hi hx_pos.le (by linarith)
      have hid : (32 / Real.pi) * L * (Real.pi * (X : ℝ)) = 16 * (L * (2 * (X : ℝ))) := by
        field_simp [Real.pi_pos.ne']; try ring
      rw [hid]; linarith
    have hprod_L :
        (16 * Real.log (2 * x) * x / (Real.pi * (X : ℝ))) *
            (4 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ))) ≤
          (256 / Real.pi) * L ^ 2 := by
      calc (16 * Real.log (2 * x) * x / (Real.pi * (X : ℝ))) *
              (4 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)))
          ≤ ((32 / Real.pi) * L) * (4 * (2 * L)) :=
            mul_le_mul hq1 (by linarith) (by positivity) (by positivity)
        _ = (256 / Real.pi) * L ^ 2 := by ring
    have hXe_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      Real.one_le_rpow (by linarith) (by linarith)
    calc (16 * Real.log (2 * x) * x / (Real.pi * (X : ℝ))) *
            (4 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)))
        ≤ (256 / Real.pi) * L ^ 2 * 1 := by linarith
      _ ≤ (512 / Real.pi) * L ^ 2 * (X : ℝ) ^ (ε / 2) := by
          have h256_le : (256 / Real.pi) * L ^ 2 ≤ (512 / Real.pi) * L ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (sq_nonneg L)
          exact mul_le_mul h256_le hXe_ge1 zero_le_one (by positivity)
  have hsum_nn : 0 ≤ ∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ *
      ((x / n) ^ (1 + ε / 2) / (Real.pi * (X : ℝ) * |Real.log (x / n)|)) :=
    tsum_nonneg fun n => by positivity
  have hE_tot :
      (∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ *
        ((x / n) ^ (1 + ε / 2) / (Real.pi * (X : ℝ) * |Real.log (x / n)|))) ≤
      (256 / (Real.pi * Real.log 2 * ε ^ 2) + 512 / Real.pi) *
        L ^ 2 * (X : ℝ) ^ (ε / 2) := by
    linarith [hE, hterm1, hterm2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc x ^ (-(2 * σ)) *
        (∑' n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ *
          ((x / n) ^ (1 + ε / 2) / (Real.pi * (X : ℝ) * |Real.log (x / n)|)))
      ≤ (2 * (X : ℝ) ^ (-(2 * σ))) *
          ((256 / (Real.pi * Real.log 2 * ε ^ 2) + 512 / Real.pi) *
            L ^ 2 * (X : ℝ) ^ (ε / 2)) :=
        mul_le_mul hx_neg2σ hE_tot hsum_nn (by positivity)
    _ = (512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi) * L ^ 2 *
          ((X : ℝ) ^ (-(2 * σ)) * (X : ℝ) ^ (ε / 2)) := by ring
    _ = (512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi) *
          L ^ 2 * (X : ℝ) ^ (ε / 2 - 2 * σ) := by
        rw [← Real.rpow_add hX_pos]; congr 2; ring

private lemma integral_one_div_one_add_abs_le {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (-T)..T, 1 / (1 + |t|)) ≤ 2 + 2 * Real.log T := by
  have hc : Continuous (fun t : ℝ => 1 / (1 + |t|)) :=
    continuous_const.div (continuous_const.add continuous_abs) fun t => by positivity
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => 1 / (1 + |t|)) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, 1 / (1 + |t|)) =
      (∫ t in (-T)..(-1), 1 / (1 + |t|)) + (∫ t in (-1 : ℝ)..1, 1 / (1 + |t|)) +
        (∫ t in (1 : ℝ)..T, 1 / (1 + |t|)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hint (-T) (-1)) (hint (-1) 1),
      intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hint (-T) 1) (hint 1 T)]
  rw [hsplit]
  have hmid : (∫ t in (-1 : ℝ)..1, 1 / (1 + |t|)) ≤ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hint (-1) 1) (intervalIntegrable_const (c := (1 : ℝ))) fun t _ =>
        div_le_one_of_le₀ (by linarith [abs_nonneg t]) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hright : (∫ t in (1 : ℝ)..T, 1 / (1 + |t|)) ≤ Real.log T := by
    have hbase : IntervalIntegrable (fun t : ℝ => 1 / t) volume 1 T :=
      intervalIntegral.intervalIntegrable_one_div
        (fun y hy => by rw [Set.uIcc_of_le hT] at hy; linarith [hy.1]) continuousOn_id
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT (hint 1 T) hbase fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      rw [abs_of_pos ht0]
      exact one_div_le_one_div_of_le ht0 (by linarith)
    rw [integral_one_div (by rw [Set.uIcc_of_le hT]; intro hc0; linarith [hc0.1]), div_one] at hm
    exact hm
  have hleft : (∫ t in (-T)..(-1), 1 / (1 + |t|)) ≤ Real.log T := by
    have hTle : (-T : ℝ) ≤ -1 := by linarith
    have hbase : IntervalIntegrable (fun t : ℝ => 1 / t) volume (-T) (-1) :=
      intervalIntegral.intervalIntegrable_one_div
        (fun y hy => by rw [Set.uIcc_of_le hTle] at hy; linarith [hy.2]) continuousOn_id
    have hii : IntervalIntegrable (fun t : ℝ => -(1 / t)) volume (-T) (-1) := hbase.neg
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTle (hint (-T) (-1)) hii fun t ht => by
      have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (by norm_num)
      rw [abs_of_neg ht_neg, show -(1 / t) = 1 / (-t) by field_simp]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [intervalIntegral.integral_neg,
      integral_one_div (by rw [Set.uIcc_of_le hTle]; intro hc0; linarith [hc0.2]),
      show (-1 : ℝ) / (-T) = T⁻¹ by field_simp, Real.log_inv, neg_neg] at hm
    exact hm
  linarith

private lemma norm_halfInt_residue_sub_dyadicSmoothMode_le
    {s₀ : ℂ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hs₀_re : s₀.re = 2 * σ)
    {X : ℕ} (hX : 16 ≤ X) :
    ‖((((2 * (X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀) - (((X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀)) /
          (1 - s₀)) -
        CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
      2 * (X : ℝ) ^ (-(2 * σ)) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hs_ne1 : s₀ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₀_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hsm_eq : CriticalBorn.dyadicSmoothMode s₀ X =
      ((((2 * (X : ℝ) : ℝ) : ℂ) ^ (1 - s₀) - ((X : ℝ) : ℂ) ^ (1 - s₀)) / (1 - s₀)) := by
    unfold CriticalBorn.dyadicSmoothMode
    rw [ofReal_mul_cpow_per zero_lt_two hX_pos (1 - s₀), Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    field_simp [h1s_ne]; try ring
  rw [hsm_eq]
  have hsplit :
      ((((2 * (X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀) - (((X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀)) /
          (1 - s₀)) -
        ((((2 * (X : ℝ) : ℝ) : ℂ) ^ (1 - s₀) - ((X : ℝ) : ℂ) ^ (1 - s₀)) / (1 - s₀)) =
      -((((2 * (X : ℝ) : ℝ) : ℂ) ^ (1 - s₀) - ((2 * (X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀)) /
          (1 - s₀)) +
        ((((X : ℝ) : ℂ) ^ (1 - s₀) - (((X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀)) / (1 - s₀)) := by
    field_simp [h1s_ne]; try ring
  rw [hsplit]
  have hseg : ∀ {a : ℝ}, (X : ℝ) / 2 ≤ a →
      ‖(((a + 1 / 2 : ℝ) : ℂ) ^ (1 - s₀) - (a : ℂ) ^ (1 - s₀)) / (1 - s₀)‖ ≤
        (X : ℝ) ^ (-(2 * σ)) := by
    intro a ha_lo
    have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hX_pos) ha_lo
    have hle : a ≤ a + 1 / 2 := by linarith
    have hcont : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s₀)) volume a (a + 1 / 2) :=
      ((continuousOn_ofReal_cpow_Ici_pos_per (-s₀) ha_pos).mono
        Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hle
    have hd : ∀ u ∈ Set.uIcc a (a + 1 / 2),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s₀) / (1 - s₀)) ((u : ℂ) ^ (-s₀)) u := by
      intro u hu; rw [Set.uIcc_of_le hle] at hu
      exact ((hasDerivAt_ofReal_cpow_const_pos_per (c := 1 - s₀)
        (lt_of_lt_of_le ha_pos hu.1)).div_const (1 - s₀)).congr_deriv
        (by rw [show (1 : ℂ) - s₀ - 1 = -s₀ by ring, mul_div_cancel_left₀ _ h1s_ne])
    have hint_eq : (∫ u in a..(a + 1 / 2), (u : ℂ) ^ (-s₀)) =
        (((a + 1 / 2 : ℝ) : ℂ) ^ (1 - s₀) - (a : ℂ) ^ (1 - s₀)) / (1 - s₀) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont, sub_div]
    rw [← hint_eq]
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ((X : ℝ) / 2) ^ (-(2 * σ))) fun u hu => by
        rw [Set.uIoc_of_le hle] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1.le
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.neg_re, hs₀_re]
        exact Real.rpow_le_rpow_of_nonpos (half_pos hX_pos) (ha_lo.trans hu.1.le) (by linarith)
    rw [show a + 1 / 2 - a = (1 / 2 : ℝ) by ring, abs_of_nonneg (by norm_num)] at hm
    refine hm.trans ?_
    rw [Real.div_rpow hX_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      neg_neg]
    have h2 : (2 : ℝ) ^ (2 * σ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
    have hX_nn : 0 ≤ (X : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hX_pos.le _
    nlinarith
  have hb2 := hseg (a := 2 * (X : ℝ) - 1 / 2) (by linarith)
  have hb1 := hseg (a := (X : ℝ) - 1 / 2) (by linarith)
  rw [show 2 * (X : ℝ) - 1 / 2 + 1 / 2 = 2 * (X : ℝ) by ring] at hb2
  rw [show (X : ℝ) - 1 / 2 + 1 / 2 = (X : ℝ) by ring] at hb1
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  linarith

private lemma norm_dyadicVonMangoldt_sub_vIntegral'_le
    {σ ε σ₁ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hε_σ₁ : ε / 2 ≤ σ₁)
    {X : ℕ} (hX : 16 ≤ X) (ω : ℝ) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖CriticalBorn.dyadicVonMangoldtMode s₀ X -
        VIntegral' (dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2))
          (1 - 2 * σ + ε / 2) (-(X : ℝ)) (X : ℝ)‖ ≤
      2 * (512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi) *
        ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (σ₁ - 2 * σ)) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  have hs₀_re : s₀.re = 2 * σ := by simp [s₀]
  let c : ℝ := 1 - 2 * σ + ε / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc1 : 1 < s₀.re + c := by rw [hs₀_re]; dsimp only [c]; linarith
  have hper_single : ∀ (N : ℕ), X - 1 ≤ N → N ≤ 2 * X - 1 →
      ‖(∑ n ∈ Finset.Icc 1 N, _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) -
          VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ ((N : ℝ) + 1 / 2))
            c (-(X : ℝ)) (X : ℝ)‖ ≤
        (512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi) *
          ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (σ₁ - 2 * σ)) := by
    intro N hN_lo hN_hi
    have hx_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have hne : ∀ n : ℕ, (n : ℝ) ≠ (N : ℝ) + 1 / 2 := by
      intro n hcon
      have h2 : (2 * n : ℤ) = 2 * (N : ℤ) + 1 := by
        have : 2 * (n : ℝ) = 2 * (N : ℝ) + 1 := by rw [hcon]; ring
        exact_mod_cast this
      omega
    have hconv := _root_.RHTower.Sieve.summable_shiftedVonMangoldt_perron
      (s₀ := s₀) (x := (N : ℝ) + 1 / 2) (σ := c) hx_pos hc1
    have hdef := _root_.RHTower.Sieve.summable_perron_error
      (c := _root_.RHTower.Sieve.shiftedVonMangoldt s₀) hx_pos hc0 hX_pos hconv
    have hp := _root_.RHTower.Sieve.norm_tsum_lt_sub_perron_integral_le
      (c := _root_.RHTower.Sieve.shiftedVonMangoldt s₀)
      (_root_.RHTower.Sieve.shiftedVonMangoldt_zero s₀) hx_pos hne hc0 hX_pos hconv hdef
    have hind :
        (∑' n : ℕ, if (n : ℝ) < (N : ℝ) + 1 / 2 then
          _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n else 0) =
        ∑ n ∈ Finset.Icc 1 N, _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n := by
      have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 N →
          (if (n : ℝ) < (N : ℝ) + 1 / 2 then
            _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n else 0) = 0 := by
        intro n hn
        rw [Finset.mem_Icc, not_and_or] at hn
        rcases hn with hn | hn
        · have : n = 0 := by omega
          subst this; simp [_root_.RHTower.Sieve.shiftedVonMangoldt_zero]
        · refine if_neg ?_
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ n)
          linarith
      rw [tsum_eq_sum hsupp]
      refine Finset.sum_congr rfl fun n hn => if_pos ?_
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
      linarith
    rw [hind, _root_.RHTower.Sieve.shiftedPerron_integral_eq_vIntegral'
      (x := (N : ℝ) + 1 / 2) (T := (X : ℝ)) hc1] at hp
    have herr := shifted_perron_error_halfInt_le hσ0 hσ1 hs₀_re hε0 hε4 hX hN_lo hN_hi
    have hexp_le : (X : ℝ) ^ (ε / 2 - 2 * σ) ≤ (X : ℝ) ^ (σ₁ - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    refine hp.trans (herr.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hx₁_eq : ((X - 1 : ℕ) : ℝ) + 1 / 2 = (X : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; push_cast; ring
  have hx₂_eq : ((2 * X - 1 : ℕ) : ℝ) + 1 / 2 = 2 * (X : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * X)]; push_cast; ring
  have hdyad_sum :
      CriticalBorn.dyadicVonMangoldtMode s₀ X =
        (∑ n ∈ Finset.Icc 1 (2 * X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) -
          (∑ n ∈ Finset.Icc 1 (X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) := by
    have hu : Finset.Icc 1 (2 * X - 1) = Finset.Icc 1 (X - 1) ∪ Finset.Ico X (2 * X) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 (X - 1)) (Finset.Ico X (2 * X)) := by
      rw [Finset.disjoint_left]
      intro n a b; rw [Finset.mem_Icc] at a; rw [Finset.mem_Ico] at b; omega
    rw [hu, Finset.sum_union hdisj, add_sub_cancel_left]
    rfl
  change ‖CriticalBorn.dyadicVonMangoldtMode s₀ X -
      VIntegral' (dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2))
        c (-(X : ℝ)) (X : ℝ)‖ ≤ _
  rw [hdyad_sum, ← vIntegral'_shiftedPerron_sub_eq_dyadic (by linarith : 0 < (X : ℝ) - 1 / 2)
    (by linarith : 0 < 2 * (X : ℝ) - 1 / 2) hc0 hc1,
    show ((∑ n ∈ Finset.Icc 1 (2 * X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) -
          (∑ n ∈ Finset.Icc 1 (X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n)) -
        (VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ (2 * (X : ℝ) - 1 / 2)) c (-(X : ℝ)) (X : ℝ) -
          VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2)) c (-(X : ℝ)) (X : ℝ)) =
      ((∑ n ∈ Finset.Icc 1 (2 * X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) -
          VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ (2 * (X : ℝ) - 1 / 2)) c (-(X : ℝ)) (X : ℝ)) -
        ((∑ n ∈ Finset.Icc 1 (X - 1), _root_.RHTower.Sieve.shiftedVonMangoldt s₀ n) -
          VIntegral' (_root_.RHTower.Sieve.shiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2)) c (-(X : ℝ)) (X : ℝ))
      by ring]
  have hb2 := hper_single (2 * X - 1) (by omega) le_rfl
  have hb1 := hper_single (X - 1) le_rfl (by omega)
  rw [hx₂_eq] at hb2
  rw [hx₁_eq] at hb1
  exact (norm_sub_le _ _).trans (by linarith)

private lemma norm_vIntegral_dyadicShiftedPerron_left_le
    {β σ σ₁ K_line : ℝ} (hβ0 : 0 ≤ β)
    (hXi : _root_.RHTower.XiZeroHalfPlaneBound β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hσ₁_lo : 1 / 2 + β < σ₁) (hσ₁_hi : σ₁ < 1)
    (hKline_pos : 0 < K_line)
    (hKline : ∀ t : ℝ, ‖logDeriv riemannZeta ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      K_line * (1 + Real.log (2 + |t|)))
    {X : ℕ} (hX : 16 ≤ X) {ω : ℝ} (hω : |ω| ≤ (X : ℝ) / 2) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖VIntegral (dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2))
        (σ₁ - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ ≤
      128 * K_line * ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (σ₁ - 2 * σ)) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  let F : ℂ → ℂ := dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2)
  let L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge1 : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hK_diff := differentiable_dyadicDiffKernel
    (by linarith : (0 : ℝ) < (X : ℝ) - 1 / 2) (by linarith : (0 : ℝ) < 2 * (X : ℝ) - 1 / 2)
  have hcont_F : Continuous fun t : ℝ => F (((σ₁ - 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    let w : ℂ := ((σ₁ - 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hsw_re : (s₀ + w).re = σ₁ := by simp [s₀, w]
    have hsw_ne1 : s₀ + w ≠ 1 := fun h => by rw [h, Complex.one_re] at hsw_re; linarith
    have hzne : riemannZeta (s₀ + w) ≠ 0 :=
      _root_.RHTower.riemannZeta_ne_zero_of_xiZeroHalfPlaneBound hβ0 hXi
        (by rw [hsw_re]; exact hσ₁_lo)
    have hinner : ContinuousAt (fun u : ℝ => ((σ₁ - 2 * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) t := by
      fun_prop
    have hadd : DifferentiableAt ℂ (fun v : ℂ => s₀ + v) w := by fun_prop
    have hd1 : DifferentiableAt ℂ
        (fun v : ℂ => -deriv riemannZeta (s₀ + v) / riemannZeta (s₀ + v)) w :=
      ((differentiableAt_deriv_riemannZeta hsw_ne1).comp w hadd).neg.div
        ((differentiableAt_riemannZeta hsw_ne1).comp w hadd) hzne
    exact ContinuousAt.comp (g := F)
      (f := fun u : ℝ => ((σ₁ - 2 * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      (hd1.mul (hK_diff w)).continuousAt hinner
  change ‖VIntegral F (σ₁ - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ ≤ 128 * K_line * (L ^ 2 * (X : ℝ) ^ (σ₁ - 2 * σ))
  rw [VIntegral, norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -(X : ℝ) ≤ (X : ℝ))).trans ?_
  have hc_maj : Continuous (fun t : ℝ =>
      (32 * K_line * L * (X : ℝ) ^ (σ₁ - 2 * σ)) * (1 / (1 + |t|))) :=
    continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs)
      fun _ => by positivity)
  have hpt_V : ∀ t ∈ Set.Icc (-(X : ℝ)) (X : ℝ),
      ‖F (((σ₁ - 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (32 * K_line * L * (X : ℝ) ^ (σ₁ - 2 * σ)) * (1 / (1 + |t|)) := by
    intro t ht
    have ht_abs : |t| ≤ (X : ℝ) := abs_le.mpr ht
    let w : ℂ := ((σ₁ - 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hw_re : w.re = σ₁ - 2 * σ := by simp [w]
    have hw_im : w.im = t := by simp [w]
    have hsw_eq : s₀ + w = (σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I := by
      dsimp only [s₀, w]; push_cast; ring
    change ‖dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤ _
    dsimp only [dyadicShiftedPerronIntegrand]
    rw [hsw_eq, show -deriv riemannZeta ((σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I) /
          riemannZeta ((σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I) =
        -logDeriv riemannZeta ((σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I)
      by rw [logDeriv_apply, neg_div], norm_mul, norm_neg]
    have hld := hKline (ω + t)
    have hlog_le : 1 + Real.log (2 + |ω + t|) ≤ 2 * L := by
      have habs_sum : 2 + |ω + t| ≤ 4 * (X : ℝ) := by
        have := abs_add_le ω t; linarith
      have hl : Real.log (2 + |ω + t|) ≤ L :=
        Real.log_le_log (by positivity) habs_sum
      linarith
    have hK_le : ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤
        16 * (X : ℝ) ^ (σ₁ - 2 * σ) / (1 + |t|) := by
      have hk := norm_dyadicDiffKernel_halfInt_le hX (w := w)
        (by rw [hw_re, abs_le]; constructor <;> linarith)
      rwa [hw_re, hw_im] at hk
    have hld' : ‖logDeriv riemannZeta ((σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * K_line * L :=
      hld.trans (by nlinarith)
    calc ‖logDeriv riemannZeta ((σ₁ : ℂ) + ((ω + t : ℝ) : ℂ) * Complex.I)‖ *
            ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖
        ≤ (2 * K_line * L) * (16 * (X : ℝ) ^ (σ₁ - 2 * σ) / (1 + |t|)) :=
          mul_le_mul hld' hK_le (norm_nonneg _) (by positivity)
      _ = (32 * K_line * L * (X : ℝ) ^ (σ₁ - 2 * σ)) * (1 / (1 + |t|)) := by ring
  have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -(X : ℝ) ≤ (X : ℝ))
    ((hcont_F.norm).intervalIntegrable (μ := volume) _ _)
    (hc_maj.intervalIntegrable (μ := volume) _ _) hpt_V
  rw [intervalIntegral.integral_const_mul] at hm
  have hint_w : (∫ t in (-(X : ℝ))..(X : ℝ), 1 / (1 + |t|)) ≤ 4 * L := by
    have h1 := integral_one_div_one_add_abs_le hX_ge1
    have h2 : Real.log (X : ℝ) ≤ L := Real.log_le_log hX_pos (by linarith)
    linarith
  calc (∫ t in (-(X : ℝ))..(X : ℝ), ‖F (((σ₁ - 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (32 * K_line * L * (X : ℝ) ^ (σ₁ - 2 * σ)) * (4 * L) :=
        hm.trans (mul_le_mul_of_nonneg_left hint_w (by positivity))
    _ = 128 * K_line * (L ^ 2 * (X : ℝ) ^ (σ₁ - 2 * σ)) := by ring

private lemma norm_hIntegral_dyadicShiftedPerron_horiz_le
    {β σ ε C_hd : ℝ} (hβ0 : 0 ≤ β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hε_margin : ε ≤ 1 / 2 - β)
    (hChd_pos : 0 < C_hd)
    (hChd : ∀ u γ : ℝ, 7 ≤ |γ| → 1 / 2 + β < u → u ≤ 9 / 8 →
      ‖logDeriv riemannZeta ((u : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
        C_hd * Real.log |γ| / (u - (1 / 2 + β)))
    {X : ℕ} (hX : 16 ≤ X) {ω y : ℝ} (hω : |ω| ≤ (X : ℝ) / 2) (hy_abs : |y| = (X : ℝ)) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖HIntegral (dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2))
        (1 / 2 + β + ε / 2 - 2 * σ) (1 - 2 * σ + ε / 2) y‖ ≤
      (32 * C_hd / ε) *
        ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ)) := by
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  let a_lo : ℝ := 1 / 2 + β + ε / 2 - 2 * σ
  let c : ℝ := 1 - 2 * σ + ε / 2
  have ha_le_c : a_lo ≤ c := by dsimp only [a_lo, c]; linarith
  let L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge1 : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  let F : ℂ → ℂ := dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2)
  have hpt_H : ∀ u ∈ Set.uIoc a_lo c,
      ‖F ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (32 * C_hd / ε) * L * (X : ℝ) ^ (ε / 2 - 2 * σ) := by
    intro u hu
    rw [Set.uIoc_of_le ha_le_c, Set.mem_Ioc] at hu
    have hu_lo : 1 / 2 + β + ε / 2 ≤ 2 * σ + u := by dsimp only [a_lo] at hu; linarith [hu.1]
    have hu_hi : 2 * σ + u ≤ 9 / 8 := by dsimp only [c] at hu; linarith [hu.2]
    have hu_abs : |u| ≤ 2 := by
      rw [abs_le]; dsimp only [a_lo, c] at hu; constructor <;> linarith [hu.1, hu.2]
    let w : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = u := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hsw_eq : s₀ + w = ((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I := by
      dsimp only [s₀, w]; push_cast; ring
    change ‖dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤ _
    dsimp only [dyadicShiftedPerronIntegrand]
    rw [hsw_eq, show -deriv riemannZeta (((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I) /
          riemannZeta (((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I) =
        -logDeriv riemannZeta (((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I)
      by rw [logDeriv_apply, neg_div], norm_mul, norm_neg]
    have hγ_lo : 7 ≤ |ω + y| := by
      have htri := abs_sub_abs_le_abs_sub y (-ω)
      rw [abs_neg, sub_neg_eq_add, hy_abs, add_comm] at htri
      linarith
    have hγ_hi : |ω + y| ≤ 4 * (X : ℝ) := by
      have htri := abs_add_le ω y
      rw [hy_abs] at htri; linarith
    have hld := hChd (2 * σ + u) (ω + y) hγ_lo (by linarith) hu_hi
    have hld' :
        ‖logDeriv riemannZeta (((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I)‖ ≤
          (2 * C_hd / ε) * L := by
      have hlog_le : Real.log |ω + y| ≤ L := Real.log_le_log (by linarith) hγ_hi
      have hden_ge : ε / 2 ≤ (2 * σ + u) - (1 / 2 + β) := by linarith
      have h1 : C_hd * Real.log |ω + y| / ((2 * σ + u) - (1 / 2 + β)) ≤
          C_hd * L / (ε / 2) := by
        calc C_hd * Real.log |ω + y| / ((2 * σ + u) - (1 / 2 + β))
            ≤ C_hd * L / ((2 * σ + u) - (1 / 2 + β)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_le hChd_pos.le) (by linarith)
          _ ≤ C_hd * L / (ε / 2) :=
              div_le_div_of_nonneg_left (by positivity) (half_pos hε0) hden_ge
      have heq_c : C_hd * L / (ε / 2) = (2 * C_hd / ε) * L := by
        field_simp [hε0.ne']
      exact hld.trans (h1.trans_eq heq_c)
    have hK_le : ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤
        16 * (X : ℝ) ^ (ε / 2 - 2 * σ) := by
      have hb : ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖ ≤
          16 * (X : ℝ) ^ u / (1 + (X : ℝ)) := by
        have hk := norm_dyadicDiffKernel_halfInt_le hX (w := w) (by rwa [hw_re])
        rwa [hw_re, hw_im, hy_abs] at hk
      have hXu : (X : ℝ) ^ u ≤ (X : ℝ) ^ c :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 hu.2
      have hdiv : 16 * (X : ℝ) ^ u / (1 + (X : ℝ)) ≤ 16 * (X : ℝ) ^ c / (X : ℝ) := by
        calc 16 * (X : ℝ) ^ u / (1 + (X : ℝ))
            ≤ 16 * (X : ℝ) ^ c / (1 + (X : ℝ)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXu (by norm_num)) (by positivity)
          _ ≤ 16 * (X : ℝ) ^ c / (X : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hX_pos (by linarith)
      have hexp_c : 16 * (X : ℝ) ^ c / (X : ℝ) = 16 * (X : ℝ) ^ (ε / 2 - 2 * σ) := by
        have hc_split : (X : ℝ) ^ c = (X : ℝ) ^ (ε / 2 - 2 * σ) * (X : ℝ) := by
          rw [show c = (ε / 2 - 2 * σ) + 1 by dsimp only [c]; ring,
            Real.rpow_add hX_pos, Real.rpow_one]
        rw [hc_split]
        field_simp [hX_pos.ne']
      exact hb.trans (hdiv.trans_eq hexp_c)
    calc ‖logDeriv riemannZeta (((2 * σ + u : ℝ) : ℂ) + ((ω + y : ℝ) : ℂ) * Complex.I)‖ *
            ‖dyadicDiffKernel ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2) w‖
        ≤ ((2 * C_hd / ε) * L) * (16 * (X : ℝ) ^ (ε / 2 - 2 * σ)) :=
          mul_le_mul hld' hK_le (norm_nonneg _) (by positivity)
      _ = (32 * C_hd / ε) * L * (X : ℝ) ^ (ε / 2 - 2 * σ) := by ring
  change ‖HIntegral F a_lo c y‖ ≤ (32 * C_hd / ε) * (L ^ 2 * (X : ℝ) ^ a_lo)
  rw [HIntegral]
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a_lo) (b := c) (f := fun u : ℝ => F ((u : ℂ) + (y : ℂ) * Complex.I))
    (C := (32 * C_hd / ε) * L * (X : ℝ) ^ (ε / 2 - 2 * σ)) hpt_H
  have hwidth : |c - a_lo| ≤ 1 := by
    rw [show c - a_lo = 1 / 2 - β by dsimp only [c, a_lo]; ring,
      abs_of_nonneg (by linarith)]
    linarith
  have hexp_le : (X : ℝ) ^ (ε / 2 - 2 * σ) ≤ (X : ℝ) ^ a_lo :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [a_lo]; linarith)
  calc ‖∫ u in a_lo..c, F ((u : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ((32 * C_hd / ε) * L * (X : ℝ) ^ (ε / 2 - 2 * σ)) * 1 :=
        hm.trans (mul_le_mul_of_nonneg_left hwidth (by positivity))
    _ ≤ (32 * C_hd / ε) * L ^ 2 * (X : ℝ) ^ a_lo := by
        rw [mul_one]
        have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hL_le_L2 (by positivity))
          hexp_le (Real.rpow_nonneg hX_pos.le _) (by positivity)
    _ = (32 * C_hd / ε) * (L ^ 2 * (X : ℝ) ^ a_lo) := by ring

/-- **Explicit height-uniform linear-height dyadic von Mangoldt mode bound from a `Xi` frontier
(`0 ≤ β < 1 / 2`, `0 < σ < 1 / 2`, `0 < ε ≤ min(1 / 4, 1 / 2 - β)`, `X ≥ 16`, `|ω| ≤ X / 2`):**
eliminates the `(1 + |ω|)` partial-summation height factor completely up to `|ω| ≤ X / 2`. -/
theorem dyadicVonMangoldtMode_sub_smoothMode_le_of_xiZeroHalfPlaneBound
    {β σ ε : ℝ} (hβ0 : 0 ≤ β) (_hβ_half : β < 1 / 2)
    (hXi : _root_.RHTower.XiZeroHalfPlaneBound β)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hε0 : 0 < ε) (hε_hi : ε ≤ min (1 / 4) (1 / 2 - β)) :
    ∃ C_per : ℝ, 0 < C_per ∧ ∀ (X : ℕ), 16 ≤ X →
      ∀ (ω : ℝ), |ω| ≤ (X : ℝ) / 2 →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
          C_per * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ) := by
  have hε4 : ε ≤ 1 / 4 := hε_hi.trans (min_le_left _ _)
  have hε_margin : ε ≤ 1 / 2 - β := hε_hi.trans (min_le_right _ _)
  have hσ₁_lo : 1 / 2 + β < 1 / 2 + β + ε / 2 := by linarith
  have hσ₁_hi : 1 / 2 + β + ε / 2 < 1 := by linarith
  obtain ⟨K_line, hKline_pos, hKline⟩ :=
    _root_.RHTower.Sieve.exists_logDeriv_zeta_line_bound_of_xiZeroHalfPlaneBound
      hβ0 hXi hσ₁_lo hσ₁_hi
  obtain ⟨C_hd, hChd_pos, hChd⟩ :=
    _root_.RHTower.Sieve.exists_logDeriv_zeta_bound_of_xiZeroHalfPlaneBound hβ0 hXi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_err : ℝ := 512 / (Real.pi * Real.log 2 * ε ^ 2) + 1024 / Real.pi
  let C_per : ℝ := 2 * C_err + (128 * K_line + 64 * C_hd / ε) / (2 * Real.pi) + 2
  refine ⟨C_per, by dsimp only [C_per, C_err]; positivity, fun X hX ω hω => ?_⟩
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  have hs₀_re : s₀.re = 2 * σ := by simp [s₀]
  have hs₀_im : s₀.im = ω := by simp [s₀]
  have hs₀_ne1 : s₀ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₀_re, Complex.one_re] at this; linarith
  let c : ℝ := 1 - 2 * σ + ε / 2
  let Q : ℝ := (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ)
  let F : ℂ → ℂ := dyadicShiftedPerronIntegrand s₀ ((X : ℝ) - 1 / 2) (2 * (X : ℝ) - 1 / 2)
  let A_res : ℂ :=
    ((((2 * (X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀) - (((X : ℝ) - 1 / 2 : ℝ) : ℂ) ^ (1 - s₀)) /
      (1 - s₀))
  have hper_diff :
      ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - VIntegral' F c (-(X : ℝ)) (X : ℝ)‖ ≤
        2 * C_err * Q :=
    norm_dyadicVonMangoldt_sub_vIntegral'_le hσ0 hσ1 hε0 hε4
      (by linarith : ε / 2 ≤ 1 / 2 + β + ε / 2) hX ω
  have hres : RectangleIntegral' F
      (((1 / 2 + β + ε / 2 - s₀.re : ℝ) : ℂ) - Complex.I * ((X : ℝ) : ℂ))
      ((c : ℂ) + Complex.I * ((X : ℝ) : ℂ)) = A_res :=
    rectangleIntegral'_dyadicShiftedPerronIntegrand hβ0 hXi
      (by linarith : (0 : ℝ) < (X : ℝ) - 1 / 2) (by linarith : (0 : ℝ) < 2 * (X : ℝ) - 1 / 2)
      hσ₁_lo hσ₁_hi (by rw [hs₀_re]; dsimp only [c]; linarith)
      (by rw [hs₀_im]; linarith) hs₀_ne1
  have hshift_le :
      ‖VIntegral' F c (-(X : ℝ)) (X : ℝ) - A_res‖ ≤
        (1 / (2 * Real.pi)) *
          (‖VIntegral F (1 / 2 + β + ε / 2 - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (-(X : ℝ))‖) := by
    have hsh := _root_.RHTower.Sieve.vIntegral_shift F (1 / 2 + β + ε / 2 - s₀.re) c (X : ℝ)
    have hexp : VIntegral' F c (-(X : ℝ)) (X : ℝ) - A_res =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) •
          (VIntegral F (1 / 2 + β + ε / 2 - s₀.re) (-(X : ℝ)) (X : ℝ) +
            HIntegral F (1 / 2 + β + ε / 2 - s₀.re) c (X : ℝ) -
            HIntegral F (1 / 2 + β + ε / 2 - s₀.re) c (-(X : ℝ))) := by
      rw [VIntegral', hsh, ← hres, RectangleIntegral', ← smul_sub]
      congr 1; ring
    rw [hexp, norm_smul, _root_.RHTower.Sieve.norm_two_pi_I_inv, hs₀_re]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hV_le :
      ‖VIntegral F (1 / 2 + β + ε / 2 - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ ≤ 128 * K_line * Q :=
    norm_vIntegral_dyadicShiftedPerron_left_le hβ0 hXi hσ0 hσ1 hσ₁_lo hσ₁_hi
      hKline_pos hKline hX hω
  have hHp :
      ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (X : ℝ)‖ ≤ (32 * C_hd / ε) * Q :=
    norm_hIntegral_dyadicShiftedPerron_horiz_le hβ0 hσ0 hσ1 hε0 hε4 hε_margin
      hChd_pos hChd hX hω (abs_of_pos hX_pos)
  have hHm :
      ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (-(X : ℝ))‖ ≤ (32 * C_hd / ε) * Q :=
    norm_hIntegral_dyadicShiftedPerron_horiz_le hβ0 hσ0 hσ1 hε0 hε4 hε_margin
      hChd_pos hChd hX hω (by rw [abs_neg, abs_of_pos hX_pos])
  have hround : ‖A_res - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤ 2 * Q := by
    have hr := norm_halfInt_residue_sub_dyadicSmoothMode_le hσ0 hσ1 hs₀_re hX
    have hexp_le : (X : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hL_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
      have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    have hL2_ge1 : 1 ≤ (Real.log (4 * (X : ℝ))) ^ 2 := by nlinarith
    calc ‖A_res - CriticalBorn.dyadicSmoothMode s₀ X‖
        ≤ 2 * (1 * (X : ℝ) ^ (-(2 * σ))) := by dsimp only [A_res]; linarith
      _ ≤ 2 * Q :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hL2_ge1 hexp_le (Real.rpow_nonneg hX_pos.le _) (by positivity))
            zero_le_two
  have htri1 := norm_sub_le_norm_sub_add_norm_sub
    (CriticalBorn.dyadicVonMangoldtMode s₀ X)
    (VIntegral' F c (-(X : ℝ)) (X : ℝ))
    (CriticalBorn.dyadicSmoothMode s₀ X)
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (VIntegral' F c (-(X : ℝ)) (X : ℝ))
    A_res
    (CriticalBorn.dyadicSmoothMode s₀ X)
  have hsides_scaled :
      (1 / (2 * Real.pi)) *
          (‖VIntegral F (1 / 2 + β + ε / 2 - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (-(X : ℝ))‖) ≤
        ((128 * K_line + 64 * C_hd / ε) / (2 * Real.pi)) * Q := by
    have hsum :
        ‖VIntegral F (1 / 2 + β + ε / 2 - 2 * σ) (-(X : ℝ)) (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (X : ℝ)‖ +
            ‖HIntegral F (1 / 2 + β + ε / 2 - 2 * σ) c (-(X : ℝ))‖ ≤
          (128 * K_line + 64 * C_hd / ε) * Q := by
      have hdist :
          (128 * K_line + 64 * C_hd / ε) * Q =
            128 * K_line * Q + (32 * C_hd / ε) * Q + (32 * C_hd / ε) * Q := by ring
      rw [hdist]
      linarith [hV_le, hHp, hHm]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  calc ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖
      ≤ 2 * C_err * Q + ((128 * K_line + 64 * C_hd / ε) / (2 * Real.pi)) * Q + 2 * Q := by
        linarith [htri1, htri2, hper_diff, hshift_le, hsides_scaled, hround]
    _ = C_per * Q := by dsimp only [C_per]; ring
    _ = C_per * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ) := by
        dsimp only [Q]; ring

private lemma height_independent_dyadicVonMangoldt_prefix_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {X : ℕ} (hX2 : 2 ≤ X) (ω : ℝ) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
      (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
        (X : ℝ) ^ (1 - 2 * σ) := by
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  have hs_re : s₀.re = 2 * σ := by simp [s₀]
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hvm_le :
      ‖CriticalBorn.dyadicVonMangoldtMode s₀ X‖ ≤
        ∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ) := by
    unfold CriticalBorn.dyadicVonMangoldtMode
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.neg_re, hs_re]
    have hr : (n : ℝ) ^ (-(2 * σ)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans_eq
        (Real.rpow_zero _)
    linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n),
      mul_le_mul_of_nonneg_left hr (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
  have hsm_le : ‖CriticalBorn.dyadicSmoothMode s₀ X‖ ≤ (X : ℝ) ^ (1 - 2 * σ) := by
    have hs_ne1 : s₀ ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
    have h1s_ne : (1 : ℂ) - s₀ ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
    have hcont : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s₀)) volume (X : ℝ) (2 * (X : ℝ)) :=
      ((continuousOn_ofReal_cpow_Ici_pos_per (-s₀) hX_pos).mono
        Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
    have hd : ∀ y ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s₀) / (1 - s₀)) ((y : ℂ) ^ (-s₀)) y := by
      intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
      exact ((hasDerivAt_ofReal_cpow_const_pos_per (c := 1 - s₀)
        (lt_of_lt_of_le hX_pos hy.1)).div_const (1 - s₀)).congr_deriv
        (by rw [show (1 : ℂ) - s₀ - 1 = -s₀ by ring, mul_div_cancel_left₀ _ h1s_ne])
    have hint_eq : (∫ y in (X : ℝ)..(2 * (X : ℝ)), (y : ℂ) ^ (-s₀)) =
        CriticalBorn.dyadicSmoothMode s₀ X := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
        ofReal_mul_cpow_per zero_lt_two hX_pos (1 - s₀)]
      simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
      field_simp [h1s_ne]; try ring
    rw [← hint_eq]
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-s₀))
      (C := (X : ℝ) ^ (-(2 * σ))) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1.le
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hs_re]
        exact Real.rpow_le_rpow_of_nonpos hX_pos hy.1.le (by linarith)
    rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
    refine hm.trans_eq ?_
    rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
  exact (norm_sub_le _ _).trans (add_le_add hvm_le hsm_le)

/-- **Height-uniform linear-height (`|ω| ≤ X / 2`) dyadic von Mangoldt mode power bound
(`0 < σ < 1 / 2`, `0 < α < 1 / 2`, `zeroReSup < 1 - α`):**
upgrades `dyadicVonMangoldtMode_bound_of_zeroReSup_lt` by completely removing the `(1 + |ω|)`
height factor across all `|ω| ≤ X / 2`. -/
theorem dyadicVonMangoldtMode_uniform_overHeight_of_zeroReSup_lt
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (_hα_half : α < 1 / 2)
    (hsup : _root_.RHTower.zeroReSup < 1 - α) :
    ∃ K_vm : ℝ, 0 < K_vm ∧ ∀ (X : ℕ), 2 ≤ X →
      ∀ (ω : ℝ), |ω| ≤ (X : ℝ) / 2 →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
          K_vm * (X : ℝ) ^ (1 - 2 * σ - α) := by
  have hΘ_lo := _root_.RHTower.half_le_zeroReSup
  set β : ℝ := _root_.RHTower.zeroReSup - 1 / 2
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβ_half : β < 1 / 2 := by dsimp only [β]; linarith
  have hXi : _root_.RHTower.XiZeroHalfPlaneBound β := by
    intro ρ hρ
    obtain ⟨q, hq⟩ := _root_.RHTower.exists_xiZeroCopy_of_xi_eq_zero hρ
    rw [← hq]
    have := _root_.RHTower.re_le_zeroReSup q
    dsimp only [β]; linarith
  set ε : ℝ := min (1 / 4) ((1 - α) - _root_.RHTower.zeroReSup)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_hi : ε ≤ min (1 / 4) (1 / 2 - β) := by
    refine le_min (min_le_left _ _) ?_
    have : ε ≤ (1 - α) - _root_.RHTower.zeroReSup := min_le_right _ _
    dsimp only [β]; linarith
  obtain ⟨C_per, hCper_pos, hCper⟩ :=
    dyadicVonMangoldtMode_sub_smoothMode_le_of_xiZeroHalfPlaneBound
      hβ0 hβ_half hXi hσ0 hσ1 hε0 hε_hi
  obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound 2 (half_pos hε0)
  let pad_vm (k : ℕ) : ℝ :=
    ((∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ)) +
        (k : ℝ) ^ (1 - 2 * σ)) *
      (k : ℝ) ^ (-(1 - 2 * σ - α))
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := fun k =>
    mul_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_vm : ℝ := C_per * B_log + (∑ k ∈ Finset.range 16, pad_vm k) + 1
  refine ⟨K_vm, by
      dsimp only [K_vm]
      have : 0 ≤ ∑ k ∈ Finset.range 16, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
      positivity,
    fun X hX2 ω hω => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 16, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
  by_cases hX16 : 16 ≤ X
  · have hb := hCper X hX16 ω hω
    have hlog_bd : (Real.log (4 * (X : ℝ))) ^ 2 ≤ B_log * (X : ℝ) ^ (ε / 2) := by
      simpa only [Real.rpow_two] using hBlog X hX2
    have hexp_le : (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ) ≤
        (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [← Real.rpow_add hX_pos]
      refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
      have : ε ≤ (1 - α) - _root_.RHTower.zeroReSup := min_le_right _ _
      dsimp only [β]; linarith
    have hK_ge : C_per * B_log ≤ K_vm := by dsimp only [K_vm]; linarith
    calc ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖
        ≤ C_per * (B_log * (X : ℝ) ^ (ε / 2)) * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ) :=
          hb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_bd hCper_pos.le) (Real.rpow_nonneg hX_pos.le _))
      _ = (C_per * B_log) * ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 / 2 + β + ε / 2 - 2 * σ)) := by ring
      _ ≤ K_vm * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul hK_ge hexp_le (by positivity) (by linarith [mul_pos hCper_pos hBlog_pos])
  · have hmem : X ∈ Finset.range 16 := Finset.mem_range.mpr (Nat.lt_of_not_ge hX16)
    have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range 16, pad_vm k :=
      Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
    have hpref := height_independent_dyadicVonMangoldt_prefix_le hσ0 hσ1 hX2 ω
    have hscale :
        ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
            (X : ℝ) ^ (1 - 2 * σ)) =
          pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α) := by
      dsimp only [pad_vm]
      rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hK_ge : pad_vm X ≤ K_vm := by
      dsimp only [K_vm]
      have : 0 < C_per * B_log := mul_pos hCper_pos hBlog_pos
      linarith
    exact (hpref.trans_eq hscale).trans
      (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Unconditional Stage-3 linear-height (`|ω| ≤ X / 2`) von Mangoldt mode power saving
(`0 < σ < 1 / 2`, `0 < α < 10007 / 80000`):**
uniformly across all `|ω| ≤ X / 2` and `X ≥ 2`,
`‖D_Λ(2σ + iω, X) - S_dyad(2σ + iω, X)‖ ≤ K_vm X^{1 - 2σ - α}` holds unconditionally. -/
theorem unconditional_stage3_overHeight_dyadicVonMangoldtMode_bound
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_s3 : α < 10007 / 80000) :
    ∃ K_vm : ℝ, 0 < K_vm ∧ ∀ (X : ℕ), 2 ≤ X →
      ∀ (ω : ℝ), |ω| ≤ (X : ℝ) / 2 →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
          K_vm * (X : ℝ) ^ (1 - 2 * σ - α) :=
  dyadicVonMangoldtMode_uniform_overHeight_of_zeroReSup_lt
    hσ0 hσ1 hα0 (by linarith)
    (lt_of_le_of_lt zeroReSup_le_69993_div_80000 (by linarith))

/-! ### Part 3: Height-Uniform Over-Height Pure Type-II Bound and Unconditional Stage-3 Over-Height Type-II Saving -/

/-- **Height-uniform over-height pure Type-II power bound (`0 < σ < 1 / 2`, `0 < α < 1 / 2`,
`u > 0, v > 0, u + v < 1 - α`, `zeroReSup < 1 - α`):**
uniformly across `|ω| ≤ min(X / 2, (π / 24) · X / (U_X V_X))`,
`‖jetClearedDyadicTypeIIMode U_X V_X (2σ + iω) X‖ ≤ K_II X^{1 - 2σ - α}`. -/
theorem jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt
    {σ α u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α)
    (hsup : _root_.RHTower.zeroReSup < 1 - α) :
    ∃ K_II : ℝ, 0 < K_II ∧ ∀ (X : ℕ), 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      ∀ (ω : ℝ), |ω| ≤ min ((X : ℝ) / 2) ((Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))) →
        ‖jetClearedDyadicTypeIIMode U_X V_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
          K_II * (X : ℝ) ^ (1 - 2 * σ - α) := by
  obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
    dyadicVonMangoldtMode_uniform_overHeight_of_zeroReSup_lt hσ0 hσ1 hα0 hα_half hsup
  obtain ⟨C_opt, hCopt_pos, hCopt⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight_optimal hσ0 hσ1
  set δ : ℝ := (1 - α) - (u + v)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨B_I, hBI_pos, hBI⟩ := exists_polylog_div_rpow_bound 3 hδ_pos
  have hlim_256 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 2).and (hlim_256.eventually_ge_atTop 256)).and
      (hlim_u.eventually_ge_atTop 2))
  let pad_II (k : ℕ) : ℝ :=
    let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
    let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
    (∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k V_k n|) *
      (k : ℝ) ^ (-(1 - 2 * σ - α))
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_II : ℝ := K_vm + C_opt * B_I + (∑ k ∈ Finset.range X₁, pad_II k) + 1
  refine ⟨K_II, by
      dsimp only [K_II]
      have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
      positivity,
    fun X hX2 => ?_⟩
  intro U_X V_X ω hω
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
  by_cases hge : X₁ ≤ X
  · obtain ⟨⟨_, hX256⟩, hXu2⟩ := hX₁ X hge
    have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
    have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
    have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul, Real.rpow_add hX_pos]
      exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
    have h256UV : 256 * U_X * V_X ≤ X := by
      have hr : ((256 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        calc (256 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
            = (256 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
              mul_le_mul hX256 hUV_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
      exact Nat.cast_le.mp hr
    have hUX_lt : U_X < X := by
      have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
        have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
        have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
          calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
            _ = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show 1 - u + u = 1 by ring, Real.rpow_one]
        have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
        linarith
      exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
    set s₀ : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s₀
    have hid : jetClearedDyadicTypeIIMode U_X V_X s₀ X =
        (CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X) -
          (jetClearedDyadicTypeIMode U_X V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X) := by
      rw [hd]; ring
    rw [hid]
    have hb_vm := hKvm X hX2 ω (hω.trans (min_le_left _ _))
    have hb_I := hCopt ω (le_max_left 1 _) (le_max_left 1 _) h256UV (hω.trans (min_le_right _ _))
    have hlog3 : (Real.log (4 * (X : ℝ))) ^ 3 ≤ B_I * (X : ℝ) ^ δ := by
      have h0 := hBI X hX2
      rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h0
    have hb_I' :
        ‖jetClearedDyadicTypeIMode U_X V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖ ≤
          (C_opt * B_I) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      calc ‖jetClearedDyadicTypeIMode U_X V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X‖
          ≤ C_opt * (B_I * (X : ℝ) ^ δ) * (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ)) :=
            hb_I.trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_left hlog3 hCopt_pos.le)
                  hUV_rpow (Nat.cast_nonneg _) (by positivity))
                (Real.rpow_nonneg hX_pos.le _))
        _ = (C_opt * B_I) * ((X : ℝ) ^ δ * (X : ℝ) ^ (u + v) * (X : ℝ) ^ (-(2 * σ))) := by ring
        _ = (C_opt * B_I) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            congr 2; dsimp only [δ]; ring
    have hK_ge : K_vm + C_opt * B_I ≤ K_II := by dsimp only [K_II]; linarith
    calc ‖(CriticalBorn.dyadicVonMangoldtMode s₀ X - CriticalBorn.dyadicSmoothMode s₀ X) -
            (jetClearedDyadicTypeIMode U_X V_X s₀ X - CriticalBorn.dyadicSmoothMode s₀ X)‖
        ≤ (K_vm + C_opt * B_I) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          (norm_sub_le _ _).trans (by linarith)
      _ ≤ K_II * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
  · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
    have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
      Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
    have htriv :
        ‖jetClearedDyadicTypeIIMode U_X V_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
          ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n| := by
      unfold jetClearedDyadicTypeIIMode
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        show (-(((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)).re = -(2 * σ) by simp]
      have hr : (n : ℝ) ^ (-(2 * σ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans_eq
          (Real.rpow_zero _)
      exact mul_le_of_le_one_right (abs_nonneg _) hr
    have hscale :
        (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|) =
          pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
      dsimp only [pad_II, U_X, V_X]
      rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hK_ge : pad_II X ≤ K_II := by
      dsimp only [K_II]
      have : 0 < K_vm + C_opt * B_I := by positivity
      linarith
    exact (htriv.trans_eq hscale).trans
      (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Unconditional Stage-3 over-height pure Type-II power saving (`0 < σ < 1 / 2`,
`0 < α < 10007 / 80000`, `u > 0, v > 0, u + v < 1 - α`):**
uniformly across `|ω| ≤ min(X / 2, (π / 24) · X / (U_X V_X))` and `X ≥ 2`,
`‖jetClearedDyadicTypeIIMode U_X V_X (2σ + iω) X‖ ≤ K_II X^{1 - 2σ - α}` holds unconditionally. -/
theorem unconditional_stage3_overHeight_jetClearedTypeIIMode_bound
    {σ α u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_s3 : α < 10007 / 80000)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α) :
    ∃ K_II : ℝ, 0 < K_II ∧ ∀ (X : ℕ), 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      ∀ (ω : ℝ), |ω| ≤ min ((X : ℝ) / 2) ((Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))) →
        ‖jetClearedDyadicTypeIIMode U_X V_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
          K_II * (X : ℝ) ^ (1 - 2 * σ - α) :=
  jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt
    hσ0 hσ1 hα0 (by linarith) hu0 hv0 huv
    (lt_of_le_of_lt zeroReSup_le_69993_div_80000 (by linarith))

/-! ### Part 4: Exact Two-Way Power-Bandwidth Sliding-Window `IsRuler`s and Growing-Clock Dilution Asymmetry -/

/-- Power-bandwidth (`τ ∈ [-X^θ, X^θ]`) sliding unit-window pure Type-II width reading at any fixed
cutoff pair `(u, v)` (`U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊`). -/
def OptimalTrianglePowerBandwidthSlidingTypeIIReading
    (u v σ θ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
        let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
        jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

/-- Power-bandwidth (`τ ∈ [-X^θ, X^θ]`) sliding unit-window sieve-free full dyadic von Mangoldt
width reading. -/
def PowerBandwidthSlidingFullModeReading
    (σ θ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ),
        fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ ≤
          K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

/-- **Full critical-line triangle (`u > 0, v > 0, u + v < 1 / 2`) polynomial-bandwidth
(`0 ≤ θ < 1 - (u + v)`) sliding unit-window pure Type-II `IsRuler` (`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
upgrades `isRuler_optimalTriangle_polylogGrowingClockL2TypeIIReading` from polylogarithmic bandwidth
`(\log(4 X))^A` to polynomial clock bandwidth `X^θ` across the entire Kuzmin–Landau cone
`0 ≤ θ < 1 - (u + v)` with **zero** `θ / 2` dilution. -/
theorem isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading
    {u v σ θ : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2))
      (OptimalTrianglePowerBandwidthSlidingTypeIIReading u v σ θ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · -- Forward (`zeroReSup ≤ 1 / 2 + β ⇒ OptimalTrianglePowerBandwidthSlidingTypeIIReading`):
    intro hsup α hα0 hα_lt
    have hα_half : α < 1 / 2 := by linarith
    have huv_α : u + v < 1 - α := by linarith
    obtain ⟨K_II, hKII_pos, hKII⟩ :=
      jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt
        hσ0 hσ1 hα0 hα_half hu0 hv0 huv_α (by linarith)
    have hlim_half : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hlim_kl : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      (((eventually_ge_atTop 2).and
        (hlim_half.eventually_ge_atTop (4 * |(k₀ : ℝ)|))).and
        (hlim_kl.eventually_ge_atTop (48 * |(k₀ : ℝ)| / Real.pi)))
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
      ((∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k V_k n|) ^ 2) *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set K_out : ℝ := K_II ^ 2 + (∑ k ∈ Finset.range X₁, pad_II k) + 1
    refine ⟨K_out, by
        dsimp only [K_out]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 τ hτ => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 hθ0
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
    let g_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X V_X
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hg_cont : Continuous g_II := by
      dsimp only [g_II]
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact ((continuous_jetClearedMode_pieces hX1 σ
        (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
    by_cases hge : X₁ ≤ X
    · obtain ⟨⟨_, hX_half⟩, hX_kl⟩ := hX₁ X hge
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
      have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
        dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
      have hUV_pos : (0 : ℝ) < ((U_X * V_X : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
        rw [Nat.cast_mul, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
      have hpt : ∀ t ∈ Set.Icc (τ - 1) (τ + 1),
          g_II t ≤ K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hτ_abs : |τ| ≤ (X : ℝ) ^ θ := abs_le.mpr hτ
        have ht_abs : |t| ≤ 2 * (X : ℝ) ^ θ := by
          rw [abs_le] at hτ_abs ⊢
          constructor <;> linarith [ht.1, ht.2, hτ_abs.1, hτ_abs.2, hT_ge1]
        have hω_le_half : |ω| ≤ (X : ℝ) / 2 := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have h1 : 2 * |(k₀ : ℝ)| * (X : ℝ) ^ θ ≤ (X : ℝ) / 2 := by
            have hm := mul_le_mul_of_nonneg_right hX_half (Real.rpow_nonneg hX_pos.le θ)
            rw [← Real.rpow_add hX_pos, show 1 - θ + θ = 1 by ring, Real.rpow_one] at hm
            linarith
          calc |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * (2 * (X : ℝ) ^ θ) :=
                mul_le_mul_of_nonneg_left ht_abs hk0_pos.le
            _ = 2 * |(k₀ : ℝ)| * (X : ℝ) ^ θ := by ring
            _ ≤ (X : ℝ) / 2 := h1
        have hω_le_kl : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have h1 : (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ)) ≤
              (X : ℝ) := by
            calc (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ))
                ≤ (X : ℝ) ^ (1 - (u + v) - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (u + v)) :=
                  mul_le_mul hX_kl
                    (mul_le_mul_of_nonneg_left hUV_rpow (Real.rpow_nonneg hX_pos.le θ))
                    (by positivity) (by positivity)
              _ = (X : ℝ) := by
                  rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                    show 1 - (u + v) - θ + (θ + (u + v)) = 1 by ring, Real.rpow_one]
          have h2 := (div_le_iff₀ Real.pi_pos).mp (by
            calc (48 * |(k₀ : ℝ)| * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ))) / Real.pi
                = (48 * |(k₀ : ℝ)| / Real.pi) * ((X : ℝ) ^ θ * ((U_X * V_X : ℕ) : ℝ)) := by ring
              _ ≤ (X : ℝ) := h1)
          calc |(k₀ : ℝ)| * |t|
              ≤ |(k₀ : ℝ)| * (2 * (X : ℝ) ^ θ) :=
                mul_le_mul_of_nonneg_left ht_abs hk0_pos.le
            _ ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * V_X : ℕ) : ℝ) :=
                (le_div_iff₀ hUV_pos).mpr (by linarith)
            _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by ring
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hKII X hX2 ω (le_min hω_le_half hω_le_kl)
        dsimp only [g_II]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
        (hg_cont.intervalIntegrable (τ - 1) (τ + 1)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, show (τ + 1) - (τ - 1) = 2 by ring] at hm
      have hms_le : jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤
          K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        unfold jetClearedTypeIIShiftedUnitMeanSq; dsimp only [g_II] at hm; linarith
      have hK_ge : K_II ^ 2 ≤ K_out := by dsimp only [K_out]; linarith
      exact hms_le.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
      set B_II : ℝ := ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X V_X n|
      have hpt : ∀ t ∈ Set.Icc (τ - 1) (τ + 1), g_II t ≤ B_II ^ 2 := by
        intro t _
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        unfold jetClearedDyadicTypeIIMode
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)).re = -(2 * σ)
            by simp]
        have hr : (n : ℝ) ^ (-(2 * σ)) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)).trans_eq
            (Real.rpow_zero _)
        exact mul_le_of_le_one_right (abs_nonneg _) hr
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : τ - 1 ≤ τ + 1)
        (hg_cont.intervalIntegrable (τ - 1) (τ + 1)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, show (τ + 1) - (τ - 1) = 2 by ring] at hm
      have hms_le : jetClearedTypeIIShiftedUnitMeanSq σ k₀ U_X V_X X τ ≤ B_II ^ 2 := by
        unfold jetClearedTypeIIShiftedUnitMeanSq; dsimp only [g_II] at hm; linarith
      have hscale : B_II ^ 2 = pad_II X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_II, B_II, U_X, V_X]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K_out := by
        dsimp only [K_out]
        have : 0 ≤ K_II ^ 2 := sq_nonneg _
        linarith
      exact (hms_le.trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  · -- Reverse (`OptimalTrianglePowerBandwidthSlidingTypeIIReading ⇒ zeroReSup ≤ 1 / 2 + β`):
    intro hread
    by_contra hgt
    replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
    set δ : ℝ := min ((_root_.RHTower.zeroReSup - (1 / 2 + β)) / 2) ((1 / 2 - β) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set α : ℝ := (1 / 2 - β) - δ
    have hα0 : 0 < α := by
      have : δ ≤ (1 / 2 - β) / 2 := min_le_right _ _
      dsimp only [α]; linarith
    have hα_lt : α < 1 / 2 - β := by dsimp only [α]; linarith
    have hα_half : α < 1 / 2 := by linarith
    have huv_α : u + v < 1 - α := by linarith
    have hle := zeroReSup_le_of_slidingUnitWindow_full_or_typeII
      hσ0 hσ1 hk₀ hα0 hα_half hu0 hv0 huv_α hθ0 hθ_hi (Or.inl (hread α hα0 hα_lt))
    have : δ ≤ (_root_.RHTower.zeroReSup - (1 / 2 + β)) / 2 := min_le_left _ _
    dsimp only [α] at hle
    linarith

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for
`OptimalTrianglePowerBandwidthSlidingTypeIIReading`** across all `u > 0, v > 0, u + v < 1 / 2`,
`0 ≤ θ < 1 - (u + v)`, `0 < σ < 1 / 2`, `k₀ ≠ 0`. -/
theorem optimalTriangle_powerBandwidth_slidingTypeIIReading_sub_69993_seed
    {u v σ θ : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    OptimalTrianglePowerBandwidthSlidingTypeIIReading u v σ θ k₀ (29993 / 80000) := by
  have hr := isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading
    hu0 hv0 huv hσ0 hσ1 hθ0 hθ_hi hk₀ (29993 / 80000) ⟨by norm_num, by norm_num⟩
  apply hr.mp
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
    show (1 : ℝ) / 2 + 29993 / 80000 = 69993 / 80000 by norm_num]
  exact zeroReSup_le_69993_div_80000

/-- **Full critical-line triangle (`∀ u > 0, v > 0, u + v < 1 / 2`) polynomial-bandwidth
(`∀ 0 ≤ θ < 1 - (u + v)`) sliding unit-window `RiemannHypothesis` equivalence (`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
for every cutoff pair `(u, v)` in `u + v < 1 / 2` and every power bandwidth `0 ≤ θ < 1 - (u + v)`,
`RiemannHypothesis` is unconditionally equivalent to
`OptimalTrianglePowerBandwidthSlidingTypeIIReading u v σ θ k₀ 0`. -/
theorem rh_iff_optimalTriangle_powerBandwidth_slidingTypeII
    {u v σ θ : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔ OptimalTrianglePowerBandwidthSlidingTypeIIReading u v σ θ k₀ 0 := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  have hr := isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading
    hu0 hv0 huv hσ0 hσ1 hθ0 hθ_hi hk₀ 0 ⟨le_rfl, by norm_num⟩
  constructor
  · intro h0; exact hr.mp (le_of_eq h0)
  · intro hread
    exact le_antisymm (hr.mpr hread) GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg

/-- **Sieve-free full-mode polynomial-bandwidth (`0 ≤ θ < 1`) sliding unit-window `IsRuler`
(`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
`PowerBandwidthSlidingFullModeReading σ θ k₀` is an exact two-way `IsRuler` for `zetaZeroWidth`
on `[0, 1 / 2)` across **every** power bandwidth `0 ≤ θ < 1`. -/
theorem isRuler_powerBandwidth_slidingFullModeReading
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2))
      (PowerBandwidthSlidingFullModeReading σ θ k₀) := by
  set w_uv : ℝ := min (1 / 4) ((1 - θ) / 2)
  have hw_pos : 0 < w_uv := lt_min (by norm_num) (by linarith)
  set u : ℝ := w_uv / 2
  have hu0 : 0 < u := half_pos hw_pos
  have huv : u + u < 1 / 2 := by
    have : w_uv ≤ 1 / 4 := min_le_left _ _
    dsimp only [u]; linarith
  have hθ_hi : θ < 1 - (u + u) := by
    have : w_uv ≤ (1 - θ) / 2 := min_le_right _ _
    dsimp only [u]; linarith
  have hr_II := isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading
    hu0 hu0 huv hσ0 hσ1 hθ0 hθ_hi hk₀
  intro β hβ
  rw [hr_II β hβ]
  have hβ0 : 0 ≤ β := hβ.1
  constructor
  · intro hII α hα0 hα_lt
    have huv_α : u + u < 1 - α := by linarith
    exact (slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal
      hσ0 hσ1 hk₀ hα0.le (by linarith) hu0 hu0 huv_α hθ0 hθ_hi).mp (hII α hα0 hα_lt)
  · intro hfull α hα0 hα_lt
    have huv_α : u + u < 1 - α := by linarith
    exact (slidingUnitWindow_fullDyadicVonMangoldt_iff_typeII_optimal
      hσ0 hσ1 hk₀ hα0.le (by linarith) hu0 hu0 huv_α hθ0 hθ_hi).mpr (hfull α hα0 hα_lt)

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for `PowerBandwidthSlidingFullModeReading`**
across all `0 ≤ θ < 1`, `0 < σ < 1 / 2`, `k₀ ≠ 0`. -/
theorem powerBandwidth_slidingFullModeReading_sub_69993_seed
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    PowerBandwidthSlidingFullModeReading σ θ k₀ (29993 / 80000) := by
  have hr := isRuler_powerBandwidth_slidingFullModeReading
    hσ0 hσ1 hθ0 hθ1 hk₀ (29993 / 80000) ⟨by norm_num, by norm_num⟩
  apply hr.mp
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
    show (1 : ℝ) / 2 + 29993 / 80000 = 69993 / 80000 by norm_num]
  exact zeroReSup_le_69993_div_80000

/-- **Sieve-free full-mode polynomial-bandwidth (`∀ 0 ≤ θ < 1`) sliding unit-window
`RiemannHypothesis` equivalence (`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
`RiemannHypothesis` is unconditionally equivalent to `PowerBandwidthSlidingFullModeReading σ θ k₀ 0`. -/
theorem rh_iff_powerBandwidth_slidingFullMode
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔ PowerBandwidthSlidingFullModeReading σ θ k₀ 0 := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  have hr := isRuler_powerBandwidth_slidingFullModeReading
    hσ0 hσ1 hθ0 hθ1 hk₀ 0 ⟨le_rfl, by norm_num⟩
  constructor
  · intro h0; exact hr.mp (le_of_eq h0)
  · intro hread
    exact le_antisymm (hr.mpr hread) GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg

/-- **Growing-clock wavepacket dilution asymmetry theorem (`u > 0, v > 0, u + v < 1 / 2`,
`0 ≤ θ < 1 - (u + v)`, `0 < σ < 1 / 2`, `k₀ ≠ 0`):**
in the forward direction, `zeroReSup ≤ 1 / 2 + β` implies `O(X^{2(1 - 2σ - α)})` decay of **both**
`jetClearedGrowingClockMeanSq` and `fullDyadicVonMangoldtGrowingClockMeanSq` at `T_X = X^θ` across
all `0 < α < 1 / 2 - β` with **zero** forward `θ / 2` loss (even when `θ ≥ 2α`). -/
theorem zeroReSup_implies_optimalTriangle_powerBandwidth_growingClockMeanSq
    {u v σ θ β : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hβ0 : 0 ≤ β) (_hβ_half : β < 1 / 2)
    (hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + β)
    {α : ℝ} (hα0 : 0 < α) (hα_lt : α < 1 / 2 - β) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ∧
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  have hα_half : α < 1 / 2 := by linarith
  have huv_α : u + v < 1 - α := by linarith
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  obtain ⟨K_II, hKII_pos, hKII⟩ :=
    jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt
      hσ0 hσ1 hα0 hα_half hu0 hv0 huv_α (by linarith)
  have hlim_half : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_kl : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 2).and
      (hlim_half.eventually_ge_atTop (2 * |(k₀ : ℝ)|))).and
      (hlim_kl.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)))
  let pad_ms (k : ℕ) : ℝ :=
    let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
    let V_k := max 1 ⌊(k : ℝ) ^ v⌋₊
    |jetClearedGrowingClockMeanSq σ k₀ U_k V_k k ((k : ℝ) ^ θ)| *
      (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_ms k := fun k =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hII_ex :
      ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
        let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
        let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
        jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
          K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    set K₂ : ℝ := K_II ^ 2 + (∑ k ∈ Finset.range X₁, pad_ms k) + 1
    refine ⟨K₂, by
        dsimp only [K₂]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_ms k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    set T_X : ℝ := (X : ℝ) ^ θ
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_pos : 0 < T_X := Real.rpow_pos_of_pos hX_pos θ
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_ms k := Finset.sum_nonneg fun k _ => hpad_nn k
    by_cases hge : X₁ ≤ X
    · obtain ⟨⟨_, hX_half⟩, hX_kl⟩ := hX₁ X hge
      have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
        dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
      have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
        dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
      have hUV_pos : (0 : ℝ) < ((U_X * V_X : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
      have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
        rw [Nat.cast_mul, Real.rpow_add hX_pos]
        exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
      let g_II (t : ℝ) : ℝ :=
        ‖jetClearedDyadicTypeIIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
      have hg_cont : Continuous g_II := by
        dsimp only [g_II]
        have hfun : ∀ t : ℝ,
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
              (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          intro t; push_cast; ring
        simp_rw [hfun]
        exact ((continuous_jetClearedMode_pieces hX1 σ
          (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
      have hpt : ∀ t ∈ Set.Icc (-T_X) T_X,
          g_II t ≤ K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        intro t ht
        set ω : ℝ := -((k₀ : ℝ) * t)
        have ht_abs : |t| ≤ T_X := abs_le.mpr ht
        have hω_le_half : |ω| ≤ (X : ℝ) / 2 := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have hm := mul_le_mul_of_nonneg_right hX_half hT_pos.le
          rw [show (X : ℝ) ^ (1 - θ) * T_X = (X : ℝ) by
            dsimp only [T_X]; rw [← Real.rpow_add hX_pos, show 1 - θ + θ = 1 by ring, Real.rpow_one]]
            at hm
          calc |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T_X := mul_le_mul_of_nonneg_left ht_abs hk0_pos.le
            _ ≤ (X : ℝ) / 2 := by linarith
        have hω_le_kl : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have h1 : (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
            calc (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ))
                ≤ (X : ℝ) ^ (1 - (u + v) - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (u + v)) :=
                  mul_le_mul hX_kl (mul_le_mul_of_nonneg_left hUV_rpow hT_pos.le)
                    (by positivity) (by positivity)
              _ = (X : ℝ) := by
                  rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                    show 1 - (u + v) - θ + (θ + (u + v)) = 1 by ring, Real.rpow_one]
          have h2 := (div_le_iff₀ Real.pi_pos).mp (by
            calc (24 * |(k₀ : ℝ)| * (T_X * ((U_X * V_X : ℕ) : ℝ))) / Real.pi
                = (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) := by ring
              _ ≤ (X : ℝ) := h1)
          calc |(k₀ : ℝ)| * |t|
              ≤ |(k₀ : ℝ)| * T_X := mul_le_mul_of_nonneg_left ht_abs hk0_pos.le
            _ ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * V_X : ℕ) : ℝ) :=
                (le_div_iff₀ hUV_pos).mpr (by linarith)
            _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by ring
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hKII X hX2 ω (le_min hω_le_half hω_le_kl)
        dsimp only [g_II]; rw [hs_eq]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
        congr 1; congr 1; push_cast; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
        (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
      have hms_le : jetClearedGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
          K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        unfold jetClearedGrowingClockMeanSq
        calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_II t
            ≤ (1 / (2 * T_X)) * ((2 * T_X) * (K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = K_II ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by field_simp [hT_pos.ne']
      have hK_ge : K_II ^ 2 ≤ K₂ := by dsimp only [K₂]; linarith
      exact hms_le.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_ms X ≤ ∑ k ∈ Finset.range X₁, pad_ms k :=
        Finset.single_le_sum (f := pad_ms) (fun k _ => hpad_nn k) hmem
      have hscale : |jetClearedGrowingClockMeanSq σ k₀ U_X V_X X T_X| =
          pad_ms X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_ms, U_X, V_X, T_X]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_ms X ≤ K₂ := by
        dsimp only [K₂]
        have : 0 ≤ K_II ^ 2 := sq_nonneg _
        linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  refine ⟨hII_ex, ?_⟩
  exact (optimalTriangle_fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
    hσ0 hσ1 hk₀ hu0 hv0 huv hα0.le hα_half.le hθ0 hθ_hi).mp hII_ex

/-- **`RiemannHypothesis` forward growing-clock corollary (`u > 0, v > 0, u + v < 1 / 2`,
`0 ≤ θ < 1 - (u + v)`, `0 < σ < 1 / 2`, `k₀ ≠ 0`, `0 < α < 1 / 2`):**
under `RiemannHypothesis`, both `jetClearedGrowingClockMeanSq` and
`fullDyadicVonMangoldtGrowingClockMeanSq` at `T_X = X^θ` satisfy `O(X^{2(1 - 2σ - α)})` with zero
forward `θ / 2` exponent loss. -/
theorem rh_implies_optimalTriangle_powerBandwidth_growingClockMeanSq
    (hRH : RiemannHypothesis)
    {u v σ θ α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v))
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ∧
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  have hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + 0 := by
    have h0 : zetaZeroWidth ≤ 0 :=
      le_of_eq (riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH)
    rwa [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le
        (by norm_num)] at h0
  exact zeroReSup_implies_optimalTriangle_powerBandwidth_growingClockMeanSq
    hu0 hv0 huv hσ0 hσ1 hθ0 hθ_hi hk₀ le_rfl (by norm_num) hsup hα0 (by linarith)

#print axioms dyadicVonMangoldtMode_sub_smoothMode_le_of_xiZeroHalfPlaneBound
#print axioms dyadicVonMangoldtMode_uniform_overHeight_of_zeroReSup_lt
#print axioms unconditional_stage3_overHeight_dyadicVonMangoldtMode_bound
#print axioms jetClearedDyadicTypeIIMode_uniform_overHeight_of_zeroReSup_lt
#print axioms unconditional_stage3_overHeight_jetClearedTypeIIMode_bound
#print axioms isRuler_optimalTriangle_powerBandwidth_slidingTypeIIReading
#print axioms optimalTriangle_powerBandwidth_slidingTypeIIReading_sub_69993_seed
#print axioms rh_iff_optimalTriangle_powerBandwidth_slidingTypeII
#print axioms isRuler_powerBandwidth_slidingFullModeReading
#print axioms powerBandwidth_slidingFullModeReading_sub_69993_seed
#print axioms rh_iff_powerBandwidth_slidingFullMode
#print axioms zeroReSup_implies_optimalTriangle_powerBandwidth_growingClockMeanSq
#print axioms rh_implies_optimalTriangle_powerBandwidth_growingClockMeanSq

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
