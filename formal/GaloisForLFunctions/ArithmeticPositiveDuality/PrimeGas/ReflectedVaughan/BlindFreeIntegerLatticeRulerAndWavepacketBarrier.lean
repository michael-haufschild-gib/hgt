import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.SmoothedDyadicOptimalLinearSparseResonance

/-!
# Zero-Free Horizontal Strip of the Smoothed Mellin Symbol, Blind-Free Discrete Integer-Lattice `RiemannHypothesis` Ruler, and Sharp `X^α` Bilinear Wavepacket Barrier

This module bridges the scale-free smoothed dyadic observable
`smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X`
of `SmoothedDyadicOptimalLinearSparseResonance` directly to `zeroReSup`, `zetaZeroWidth`, and
`RiemannHypothesis` on the discrete `1`-separated integer-ordinate lattice `ℤ` across the entire
critical strip `0 < σ < 1 / 2` (with zero window integration `T = 0` and zero blind points), and
proves that the `α < θ ≤ 1` exponent horizon of
`tendsto_zero_smoothedDyadic_largeValues_optimal_linear` is information-theoretically sharp under
coefficient-blind `L¹`/`L²` factor bounds:

1. **Zero-free horizontal strip `|Im z| ≤ 1` of `smoothDyadicMellinSymbol`
   (`cos_log_three_pos`, `re_smoothDyadicMellinSymbol_ge_cos_log_three_mul`,
   `smoothDyadicMellinSymbol_ne_zero_of_abs_im_le_one`)**:
   - Since `log 3 < 3 / 2 < π / 2`, `cos(log 3) > 0`, and for every `r ∈ ℝ` and `τ ∈ [-1, 1]`,
     `Re Φ_sm(r + iτ) ≥ cos(log 3) * Φ_sm(r) > 0`. Thus `Φ_sm(z) ≠ 0` throughout `|Im z| ≤ 1`.

2. **Exact continuous-scale Mellin–Landau pole identity and blind-free discrete `1`-separated
   integer-lattice `RiemannHypothesis` ruler
   (`mellin_smoothedMellinKernel_eq_on_gt_one`,
   `not_smoothedDyadicMode_bound_of_zeta_zero_abs_im_le_one`,
   `not_smoothedDyadicMode_bound_at_floor_and_ceil_of_zeta_zero`,
   `zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound`,
   `riemannHypothesis_of_integerLattice_smoothedDyadicMode_bound`)**:
   - Every zero `ρ = β + iγ` of `riemannZeta` with `β > 1 - α` (`0 < α < 1 / 2`) forces every
     ordinate `ω ∈ [-γ - 1, -γ + 1]` — including `ω = -γ` as well as both adjacent integers
     `m = ⌊-γ⌋ ∈ ℤ` and `m = ⌊-γ⌋ + 1 ∈ ℤ` — to violate `O(X^{1 - 2σ - α})` decay of
     `smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X` across
     `X ≥ 16`, for **every** `0 < σ < 1 / 2` (including `σ = 1 / 4`).
   - Consequently, `O_m(X^{1 - 2σ - α})` decay on the discrete `1`-separated integer lattice `m ∈ ℤ`
     forces `zeroReSup ≤ 1 - α` (and across all `0 < α < 1 / 2`, forces `RiemannHypothesis`).

3. **Sharp `X^α` multi-harmonic bilinear wavepacket barrier
   (`exists_smoothedBox2_largeValues_wavepacket_barrier`)**:
   - For every `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `α < θ ≤ 1`, and `K > 0`, multi-harmonic cosine
     wavepackets on a dyadic block `I_X ⊆ [M_X, 2 M_X)` obey the exact `L¹` and `L²` factor bounds
     of `SmoothedDyadicOptimalLinearSparseResonance` while forcing `|W_X| ≥ c_K X^α` `1`-separated
     large-value ordinates inside `[0, X^θ]`. Thus crossing from `θ > α` down to the `θ = 0`
     integer-lattice RH ruler provably requires arithmetic correlation structure of
     `(Λ_{> V}, 1 - ζ * μ_{≤ V})` beyond `L¹`/`L²` factor moments.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Zero-Free Horizontal Strip `|Im z| ≤ 1` of `smoothDyadicMellinSymbol` -/

/-- `log 3 < 3 / 2 < π / 2` and `0 < cos(log 3)`. -/
theorem cos_log_three_pos :
    Real.log 3 < 3 / 2 ∧ Real.log 3 < Real.pi / 2 ∧ 0 < Real.cos (Real.log 3) := by
  have hlog3_lt : Real.log 3 < 3 / 2 := by
    have he1 : (2.718281828 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he3 : (9 : ℝ) < Real.exp 3 := by
      have hcube : (9 : ℝ) < (2.718281828 : ℝ) ^ (3 : ℕ) := by norm_num
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp3]
      exact lt_trans hcube (pow_lt_pow_left₀ he1 (by norm_num) (by omega))
    have hl := Real.log_lt_log (by norm_num) he3
    rw [Real.log_exp, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hl
    norm_num at hl
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt_pi2 : Real.log 3 < Real.pi / 2 := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨hlog3_lt, hlt_pi2,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_pi2⟩⟩

/-- **Uniform real-part lower bound on the horizontal strip `|τ| ≤ 1`:**
for every `r ∈ ℝ` and every `τ ∈ [-1, 1]`,
`Re(smoothDyadicMellinSymbol (r + iτ)) ≥ cos(log 3) * (smoothDyadicMellinSymbol r).re > 0`. -/
theorem re_smoothDyadicMellinSymbol_ge_cos_log_three_mul
    (r : ℝ) {τ : ℝ} (hτ : |τ| ≤ 1) :
    Real.cos (Real.log 3) * (smoothDyadicMellinSymbol (r : ℂ)).re ≤
      (smoothDyadicMellinSymbol ((r : ℂ) + (τ : ℂ) * Complex.I)).re ∧
    0 < (smoothDyadicMellinSymbol ((r : ℂ) + (τ : ℂ) * Complex.I)).re := by
  obtain ⟨_, hlt_pi2, hcos3_pos⟩ := cos_log_three_pos
  obtain ⟨_, hpos_r, _⟩ := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
  obtain ⟨hw_smooth, _, _, hw_bounds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hr_pos : 0 < (smoothDyadicMellinSymbol (r : ℂ)).re := hpos_r r
  have hw_cont : Continuous smoothDyadicWindow := hw_smooth.continuous
  -- Identify `(smoothDyadicMellinSymbol ((r : ℂ) + (τ : ℂ) * I)).re` and `(smoothDyadicMellinSymbol r).re`
  -- as real interval integrals on `[1, 3]`:
  have hint_complex : ∀ z : ℂ,
      IntervalIntegrable
        (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1))
        volume (1 : ℝ) (3 : ℝ) := fun z => by
    refine (ContinuousOn.mul (Complex.continuous_ofReal.comp hw_cont).continuousOn ?_).intervalIntegrable_of_Icc
      (by norm_num)
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
      Or.inl (by simp; linarith [hy.1])
  have hre_int : ∀ z : ℂ,
      (smoothDyadicMellinSymbol z).re =
        ∫ y in (1 : ℝ)..(3 : ℝ),
          smoothDyadicWindow y * ((y : ℂ) ^ (z - 1)).re := fun z => by
    unfold smoothDyadicMellinSymbol
    have h := Complex.reCLM.intervalIntegral_comp_comm (hint_complex z)
    dsimp only [Complex.reCLM_apply] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcpow_re : ∀ y ∈ Set.Icc (1 : ℝ) (3 : ℝ),
      ((y : ℂ) ^ (((r : ℂ) + (τ : ℂ) * Complex.I) - 1)).re =
        y ^ (r - 1) * Real.cos (τ * Real.log y) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy_pos.le]
    have hexp_arg :
        ((Real.log y : ℂ) * (((r : ℂ) + (τ : ℂ) * Complex.I) - 1)) =
          (((r - 1) * Real.log y : ℝ) : ℂ) + ((τ * Real.log y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_arg, Complex.exp_add_mul_I, Complex.mul_re, Complex.add_re,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, sub_self, add_zero, Complex.mul_im, sub_zero]
    rw [Real.rpow_def_of_pos hy_pos, mul_comm (Real.log y) (r - 1)]
  have hcpow_r0 : ∀ y ∈ Set.Icc (1 : ℝ) (3 : ℝ),
      ((y : ℂ) ^ ((r : ℂ) - 1)).re = y ^ (r - 1) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hy_pos.le, Complex.ofReal_re]
  have hint_re_z : IntervalIntegrable
      (fun y : ℝ => smoothDyadicWindow y * ((y : ℂ) ^ (((r : ℂ) + (τ : ℂ) * Complex.I) - 1)).re)
      volume (1 : ℝ) (3 : ℝ) := by
    have h := (Complex.reCLM.continuous.comp_intervalIntegrable (hint_complex ((r : ℂ) + (τ : ℂ) * Complex.I)))
    refine h.congr fun y _ => ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hint_re_r : IntervalIntegrable
      (fun y : ℝ => Real.cos (Real.log 3) * (smoothDyadicWindow y * ((y : ℂ) ^ ((r : ℂ) - 1)).re))
      volume (1 : ℝ) (3 : ℝ) := by
    have h := (Complex.reCLM.continuous.comp_intervalIntegrable (hint_complex (r : ℂ))).const_mul
      (Real.cos (Real.log 3))
    refine h.congr fun y _ => ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmono_pt : ∀ y ∈ Set.Icc (1 : ℝ) (3 : ℝ),
      Real.cos (Real.log 3) * (smoothDyadicWindow y * ((y : ℂ) ^ ((r : ℂ) - 1)).re) ≤
        smoothDyadicWindow y * ((y : ℂ) ^ (((r : ℂ) + (τ : ℂ) * Complex.I) - 1)).re := by
    intro y hy
    rw [hcpow_r0 y hy, hcpow_re y hy]
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy.1
    have hlog_le3 : Real.log y ≤ Real.log 3 := Real.log_le_log hy_pos hy.2
    have habs_le : |τ * Real.log y| ≤ Real.log 3 := by
      rw [abs_mul, abs_of_nonneg hlog_nn]
      calc |τ| * Real.log y ≤ 1 * Real.log 3 :=
            mul_le_mul hτ hlog_le3 hlog_nn zero_le_one
        _ = Real.log 3 := one_mul _
    have hcos_ge : Real.cos (Real.log 3) ≤ Real.cos (τ * Real.log y) := by
      rw [← Real.cos_abs (τ * Real.log y)]
      exact Real.antitoneOn_cos
        ⟨abs_nonneg _, le_trans habs_le (le_trans hlt_pi2.le (by linarith [Real.pi_pos]))⟩
        ⟨le_trans (abs_nonneg _) habs_le, le_trans hlt_pi2.le (by linarith [Real.pi_pos])⟩
        habs_le
    have hw_nn : 0 ≤ smoothDyadicWindow y * y ^ (r - 1) :=
      mul_nonneg (hw_bounds y).1 (Real.rpow_nonneg hy_pos.le _)
    calc Real.cos (Real.log 3) * (smoothDyadicWindow y * y ^ (r - 1))
        = (smoothDyadicWindow y * y ^ (r - 1)) * Real.cos (Real.log 3) := by ring
      _ ≤ (smoothDyadicWindow y * y ^ (r - 1)) * Real.cos (τ * Real.log y) :=
          mul_le_mul_of_nonneg_left hcos_ge hw_nn
      _ = smoothDyadicWindow y * (y ^ (r - 1) * Real.cos (τ * Real.log y)) := by ring
  have hle_int := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3)
    hint_re_r hint_re_z hmono_pt
  rw [intervalIntegral.integral_const_mul, ← hre_int (r : ℂ), ← hre_int ((r : ℂ) + (τ : ℂ) * Complex.I)]
    at hle_int
  exact ⟨hle_int, lt_of_lt_of_le (mul_pos hcos3_pos hr_pos) hle_int⟩

/-- **Zero-free horizontal strip theorem (`|Im z| ≤ 1`):**
`smoothDyadicMellinSymbol z ≠ 0` for every `z ∈ ℂ` satisfying `|z.im| ≤ 1`. -/
theorem smoothDyadicMellinSymbol_ne_zero_of_abs_im_le_one
    {z : ℂ} (hz : |z.im| ≤ 1) :
    smoothDyadicMellinSymbol z ≠ 0 := by
  intro h0
  have hdecomp : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hpos := (re_smoothDyadicMellinSymbol_ge_cos_log_three_mul z.re hz).2
  rw [hdecomp, h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### Part 2: Exact Continuous-Scale Mellin–Landau Pole Identity and Blind-Free Discrete `ℤ` RH Ruler -/

/-- Unclipped continuous-scale smoothed Mellin kernel for `s₀ ∈ ℂ`:
`H_sm(s₀, x) = x^{s₀} ∑_{2 ≤ n ≤ ⌊3 x⌋₊} Λ(n) w₀(n / x) n^{-s₀} - 1_{x > 1} Φ_sm(1 - s₀) x`
for `x > 0`, and `0` for `x ≤ 0`. -/
def smoothedMellinKernel (s₀ : ℂ) (x : ℝ) : ℂ :=
  if x ≤ 0 then 0
  else
    (x : ℂ) ^ s₀ *
        (∑ n ∈ Finset.Icc 2 ⌊3 * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
      (if 1 < x then smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ) else 0)

/-- `smoothedMellinKernel s₀ x = 0` identically for all `x ≤ 2 / 3`. -/
lemma smoothedMellinKernel_eq_zero_of_le_two_thirds (s₀ : ℂ) {x : ℝ} (hx : x ≤ 2 / 3) :
    smoothedMellinKernel s₀ x = 0 := by
  unfold smoothedMellinKernel
  by_cases hx0 : x ≤ 0
  · rw [if_pos hx0]
  · rw [if_neg hx0, if_neg (by linarith : ¬(1 < x)), sub_zero]
    have hx_pos : 0 < x := not_le.mp hx0
    obtain ⟨_, _, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
    have hsum0 :
        (∑ n ∈ Finset.Icc 2 ⌊3 * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1
      have h3_le : (3 : ℝ) ≤ (n : ℝ) / x := by
        rw [le_div_iff₀ hx_pos]; linarith
      rw [hge3 _ h3_le, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hsum0, mul_zero]

private lemma ofReal_mul_cpow_bf {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

private lemma ofReal_div_cpow_bf {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_bf hq hy z, div_mul_cancel₀ x hy.ne']

private lemma hasDerivAt_ofReal_cpow_pos_bf {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simpa using hx))
  have hcomp := hout.comp x hb
  change HasDerivAt ((fun z : ℂ => z ^ c) ∘ Complex.ofReal) _ x
  exact hcomp.congr_deriv (by ring)

private lemma smoothedMellinKernel_eq_indicator_sum_on_Ioc
    (s₀ : ℂ) {x B : ℝ} (hx0 : 0 < x) (hxB : x ≤ B) :
    smoothedMellinKernel s₀ x =
      (∑ n ∈ Finset.Icc 2 ⌊3 * B⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) *
          (Set.Ioc ((n : ℝ) / 3) (n : ℝ)).indicator
            (fun y : ℝ => (y : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / y) : ℝ) : ℂ)) x) -
      (Set.Ioi (1 : ℝ)).indicator
        (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ)) x := by
  unfold smoothedMellinKernel
  rw [if_neg (not_le.mpr hx0)]
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hfl_mono : ⌊3 * x⌋₊ ≤ ⌊3 * B⌋₊ := Nat.floor_mono (by linarith)
  congr 1
  · rw [Finset.mul_sum]
    have hsub : Finset.Icc 2 ⌊3 * x⌋₊ ⊆ Finset.Icc 2 ⌊3 * B⌋₊ :=
      Finset.Icc_subset_Icc_right hfl_mono
    have hext_sum :
        (∑ n ∈ Finset.Icc 2 ⌊3 * x⌋₊,
          (x : ℂ) ^ s₀ *
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀))) =
        ∑ n ∈ Finset.Icc 2 ⌊3 * B⌋₊,
          (x : ℂ) ^ s₀ *
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) := by
      refine Finset.sum_subset hsub fun n hn hnot => ?_
      obtain ⟨hn2, _⟩ := Finset.mem_Icc.mp hn
      have hgt : ⌊3 * x⌋₊ < n := by
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hn2, not_lt.mp hle⟩)
      have h3x_lt : 3 * x < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have h3_le : (3 : ℝ) ≤ (n : ℝ) / x := (le_div_iff₀ hx0).mpr h3x_lt.le
      rw [hge3 _ h3_le, Complex.ofReal_zero, mul_zero, zero_mul, mul_zero]
    rw [hext_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hmem : x ∈ Set.Ioc ((n : ℝ) / 3) (n : ℝ)
    · rw [Set.indicator_of_mem hmem]; ring
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      rw [Set.mem_Ioc, not_and_or] at hmem
      rcases hmem with hle | hgt
      · have h3_le : (3 : ℝ) ≤ (n : ℝ) / x := by
          have : x ≤ (n : ℝ) / 3 := not_lt.mp hle
          rw [le_div_iff₀ hx0]; linarith
        rw [hge3 _ h3_le, Complex.ofReal_zero, mul_zero, zero_mul, mul_zero]
      · have h1_ge : (n : ℝ) / x ≤ 1 := by
          have : (n : ℝ) < x := not_le.mp hgt
          exact (div_le_one hx0).mpr this.le
        rw [hle1 _ h1_ge, Complex.ofReal_zero, mul_zero, zero_mul, mul_zero]
  · by_cases hx1 : 1 < x
    · rw [if_pos hx1, Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from hx1)]
    · rw [if_neg hx1, Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from hx1)]

private lemma locallyIntegrableOn_smoothedMellinKernel (s₀ : ℂ) :
    LocallyIntegrableOn (smoothedMellinKernel s₀) (Set.Ioi 0) := by
  obtain ⟨hw_smooth, _, _, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_cont : Continuous smoothDyadicWindow := hw_smooth.continuous
  intro x hx
  have hx_pos : 0 < x := hx
  set K : Set ℝ := Set.Icc (x / 2) (x + 1)
  have ha_pos : 0 < x / 2 := half_pos hx_pos
  have hK_sub : K ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha_pos hy.1
  have hK_mem : K ∈ 𝓝[Set.Ioi 0] x :=
    Filter.mem_of_superset
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : x / 2 < x) (lt_add_one x)))
      Set.Ioo_subset_Icc_self
  have hsum_int : IntegrableOn
      (fun y : ℝ => ∑ n ∈ Finset.Icc 2 ⌊3 * (x + 1)⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) *
          (Set.Ioc ((n : ℝ) / 3) (n : ℝ)).indicator
            (fun u : ℝ => (u : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / u) : ℝ) : ℂ)) y) K := by
    refine integrable_finsetSum _ fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn3_pos : 0 < (n : ℝ) / 3 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      linarith
    have hc_supp : ContinuousOn
        (fun u : ℝ => (u : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / u) : ℝ) : ℂ))
        (Set.Icc ((n : ℝ) / 3) (n : ℝ)) := by
      refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu =>
        Or.inl (by simp; linarith [hn3_pos, hu.1])).mul ?_
      exact (Complex.continuous_ofReal.comp hw_cont).continuousOn.comp
        (continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hn3_pos hu.1).ne')
        (Set.mapsTo_univ _ _)
    have hint_ind : Integrable
        ((Set.Ioc ((n : ℝ) / 3) (n : ℝ)).indicator
          (fun u : ℝ => (u : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / u) : ℝ) : ℂ))) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
        ((hc_supp.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    exact (hint_ind.integrableOn).const_mul _
  have hlin_int : IntegrableOn
      ((Set.Ioi (1 : ℝ)).indicator
        (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ))) K :=
    (((continuous_const.mul Complex.continuous_ofReal).continuousOn.integrableOn_compact
      isCompact_Icc).indicator measurableSet_Ioi)
  refine ⟨K, hK_mem, (hsum_int.sub hlin_int).congr_fun (fun y hy => ?_) measurableSet_Icc⟩
  exact (smoothedMellinKernel_eq_indicator_sum_on_Ioc s₀ (hK_sub hy) hy.2).symm

private lemma exists_lipschitz_smoothDyadicWindow :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ a b : ℝ, |smoothDyadicWindow a - smoothDyadicWindow b| ≤ C_lip * |a - b| := by
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_c2 : ContDiff ℝ 2 smoothDyadicWindow :=
    (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 2 1 (n := 2)).sub
      (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 1 1 (n := 2))
  have hw_diff : Differentiable ℝ smoothDyadicWindow :=
    (hw_c2.of_le (by norm_num)).differentiable le_rfl
  have hderiv_cont : Continuous (deriv smoothDyadicWindow) :=
    hw_c2.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 3) hderiv_cont.continuousOn
  set C_lip : ℝ := max M 1
  have hClip_pos : 0 < C_lip := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hderiv_bd : ∀ x : ℝ, ‖deriv smoothDyadicWindow x‖ ≤ C_lip := by
    intro x
    by_cases hx1 : x < 1
    · have hev : smoothDyadicWindow =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hx1] with y hy
        exact hle1 y (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, norm_zero]
      exact hClip_pos.le
    · by_cases hx3 : 3 < x
      · have hev : smoothDyadicWindow =ᶠ[𝓝 x] 0 := by
          filter_upwards [Ioi_mem_nhds hx3] with y hy
          exact hge3 y (le_of_lt hy)
        rw [hev.deriv_eq, deriv_const, norm_zero]
        exact hClip_pos.le
      · exact (hM x ⟨not_lt.mp hx1, not_lt.mp hx3⟩).trans (le_max_left M 1)
  refine ⟨C_lip, hClip_pos, fun a b => ?_⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hw_diff x) (fun x _ => hderiv_bd x) (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma smoothedMellinKernel_isBigO_atTop
    {σ α K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω₀ : ℝ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hK : 0 < K)
    (hmode : ∀ X : ℕ, 16 ≤ X →
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
      ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α)) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
    smoothedMellinKernel s₀ =O[atTop] (fun x : ℝ => x ^ (1 - α)) := by
  intro s₀
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  obtain ⟨_, _, hsmooth_cov⟩ := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
  obtain ⟨C_lip, hClip_pos, hlip⟩ := exists_lipschitz_smoothDyadicWindow
  have hs₀_re : s₀.re = 2 * σ := by simp [s₀]
  set C_tot : ℝ := 2 * K + 192 * C_lip + 2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ + 1
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  set X : ℕ := ⌊x⌋₊
  have hX16 : 16 ≤ X := (Nat.le_floor_iff hx_pos.le).mpr (by norm_num; exact hx16)
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_X1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_le_2X : x ≤ 2 * (X : ℝ) := by
    have : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    linarith
  -- Express `smoothedMellinKernel s₀ x` as `(x : ℂ) ^ s₀ * (sum_x - Φ_sm(1 - s₀) * (x : ℂ)^{1 - s₀})`:
  have hker_factor :
      smoothedMellinKernel s₀ x =
        (x : ℂ) ^ s₀ *
          ((∑ n ∈ Finset.Icc X (3 * X + 3),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
            smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ) ^ (1 - s₀)) := by
    unfold smoothedMellinKernel
    rw [if_neg (not_le.mpr hx_pos), if_pos hx1]
    have hfl_le : ⌊3 * x⌋₊ ≤ 3 * X + 3 := by
      have hlt : 3 * x < ((3 * X + 3 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr (by push_cast; linarith))
    have hsum_eq :
        (∑ n ∈ Finset.Icc 2 ⌊3 * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) =
        ∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) := by
      have h1 :
          (∑ n ∈ Finset.Icc 2 ⌊3 * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) =
          ∑ n ∈ Finset.Icc 2 (3 * X + 3),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le) fun n hn hnot => ?_
        obtain ⟨hn2, _⟩ := Finset.mem_Icc.mp hn
        have hgt : ⌊3 * x⌋₊ < n := by
          by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hn2, not_lt.mp hle⟩)
        have h3_le : (3 : ℝ) ≤ (n : ℝ) / x :=
          (le_div_iff₀ hx_pos).mpr ((Nat.floor_lt (by positivity)).mp hgt).le
        rw [hge3 _ h3_le, Complex.ofReal_zero, mul_zero, zero_mul]
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 2 ≤ X)) fun n hn hnot => ?_
      obtain ⟨_, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hn_lt_X : n < X := by
        by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hn_hi⟩)
      have h1_ge : (n : ℝ) / x ≤ 1 := by
        have : (n : ℝ) < x := lt_of_lt_of_le (Nat.cast_lt.mpr hn_lt_X) hX_le_x
        exact (div_le_one hx_pos).mpr this.le
      rw [hle1 _ h1_ge, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hsum_eq, mul_sub]
    congr 1
    have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hcp : (x : ℂ) ^ s₀ * (x : ℂ) ^ (1 - s₀) = (x : ℂ) := by
      rw [← Complex.cpow_add _ _ hxc_ne, show s₀ + (1 - s₀) = (1 : ℂ) by ring, Complex.cpow_one]
    calc smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ)
        = smoothDyadicMellinSymbol (1 - s₀) * ((x : ℂ) ^ s₀ * (x : ℂ) ^ (1 - s₀)) := by rw [hcp]
      _ = (x : ℂ) ^ s₀ * (smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ) ^ (1 - s₀)) := by ring
  -- Express `D_{Λ, sm}(s₀, X) - S_sm(s₀, X)` over the same finite interval `Icc X (3 * X + 3)`:
  have hmode_X_eq :
      smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X =
        (∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
        smoothDyadicMellinSymbol (1 - s₀) * (X : ℂ) ^ (1 - s₀) := by
    rw [hsmooth_cov X hX1 s₀, mul_comm ((X : ℂ) ^ (1 - s₀)) (smoothDyadicMellinSymbol (1 - s₀))]
    congr 1
    unfold smoothedDyadicVonMangoldtMode
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 3 * X ≤ 3 * X + 3))
      fun n hn hnot => ?_
    obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp hn
    have hgt : 3 * X < n := by
      by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hn_lo, not_lt.mp hle⟩)
    have h3_le : (3 : ℝ) ≤ (n : ℝ) / (X : ℝ) := by
      rw [le_div_iff₀ hX_pos]
      have : (3 * X : ℕ) ≤ n := le_of_lt hgt
      exact_mod_cast this
    rw [hge3 _ h3_le, Complex.ofReal_zero, mul_zero, zero_mul]
  -- Bound the sum discretization difference:
  have hsum_diff_le :
      ‖(∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
        (∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀))‖ ≤
      12 * C_lip * Real.log (4 * x) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Icc X (3 * X + 3),
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) -
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)‖ ≤
        Real.log (4 * x) * (4 * C_lip / (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_le_4X : (n : ℝ) ≤ 4 * (X : ℝ) := by
        have : n ≤ 4 * X := by omega
        exact_mod_cast this
      have hn_le_4x : (n : ℝ) ≤ 4 * x := le_trans hn_le_4X (by linarith)
      have hfactor :
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) -
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (((smoothDyadicWindow ((n : ℝ) / x) -
              smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ)) : ℂ) * (n : ℂ) ^ (-s₀) := by
        push_cast; ring
      rw [hfactor, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, hs₀_re]
      have hvm_le : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (4 * x) :=
        le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hn_le_4x)
      have hquot_diff : |(n : ℝ) / x - (n : ℝ) / (X : ℝ)| ≤ 4 / (X : ℝ) := by
        have hq_eq : (n : ℝ) / x - (n : ℝ) / (X : ℝ) = -((n : ℝ) * (x - (X : ℝ)) / (x * (X : ℝ))) := by
          rw [div_sub_div _ _ hx_pos.ne' hX_pos.ne']; ring
        rw [hq_eq, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hn_pos.le (by linarith)) (by positivity)),
          div_le_div_iff₀ (mul_pos hx_pos hX_pos) hX_pos]
        have h1 : (n : ℝ) * (x - (X : ℝ)) ≤ 4 * (X : ℝ) * 1 :=
          mul_le_mul hn_le_4X (by linarith) (by linarith) (by positivity)
        have h2 : (X : ℝ) * (X : ℝ) ≤ x * (X : ℝ) :=
          mul_le_mul_of_nonneg_right hX_le_x hX_pos.le
        nlinarith only [h1, h2, hX_pos]
      have hw_diff_le :
          |smoothDyadicWindow ((n : ℝ) / x) - smoothDyadicWindow ((n : ℝ) / (X : ℝ))| ≤
            4 * C_lip / (X : ℝ) := by
        calc |smoothDyadicWindow ((n : ℝ) / x) - smoothDyadicWindow ((n : ℝ) / (X : ℝ))|
            ≤ C_lip * |(n : ℝ) / x - (n : ℝ) / (X : ℝ)| := hlip _ _
          _ ≤ C_lip * (4 / (X : ℝ)) := mul_le_mul_of_nonneg_left hquot_diff hClip_pos.le
          _ = 4 * C_lip / (X : ℝ) := by ring
      have hpow_le : (n : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos hX_pos (Nat.cast_le.mpr hn_lo) (by linarith)
      exact mul_le_mul
        (mul_le_mul hvm_le hw_diff_le (abs_nonneg _) (Real.log_nonneg (by linarith)))
        hpow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
    have hcard_le : ((Finset.Icc X (3 * X + 3)).card : ℝ) ≤ 3 * (X : ℝ) := by
      rw [Nat.card_Icc]
      have : 3 * X + 3 + 1 - X ≤ 3 * X := by omega
      exact_mod_cast this
    have hconst_nn : 0 ≤ Real.log (4 * x) * (4 * C_lip / (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
      have hlog_nn : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
      positivity
    calc ‖∑ n ∈ Finset.Icc X (3 * X + 3), _‖
        ≤ ∑ _n ∈ Finset.Icc X (3 * X + 3),
            (Real.log (4 * x) * (4 * C_lip / (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = ((Finset.Icc X (3 * X + 3)).card : ℝ) *
            (Real.log (4 * x) * (4 * C_lip / (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (X : ℝ)) * (Real.log (4 * x) * (4 * C_lip / (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hcard_le hconst_nn
      _ = 12 * C_lip * Real.log (4 * x) * (X : ℝ) ^ (-(2 * σ)) := by
          field_simp [hX_pos.ne'] <;> ring
  -- Bound `‖(x : ℂ) ^ (1 - s₀) - (X : ℂ) ^ (1 - s₀)‖ ≤ ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ))` by FTC:
  have hcpow_diff_le :
      ‖(x : ℂ) ^ (1 - s₀) - (X : ℂ) ^ (1 - s₀)‖ ≤ ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ)) := by
    have hd : ∀ u ∈ Set.uIcc (X : ℝ) x,
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s₀)) ((1 - s₀) * (u : ℂ) ^ (-s₀)) u := by
      intro u hu; rw [Set.uIcc_of_le hX_le_x] at hu
      exact (hasDerivAt_ofReal_cpow_pos_bf (c := 1 - s₀) (lt_of_lt_of_le hX_pos hu.1)).congr_deriv
        (by congr 2; ring)
    have hint : IntervalIntegrable (fun u : ℝ => (1 - s₀) * (u : ℂ) ^ (-s₀)) volume (X : ℝ) x := by
      refine (continuousOn_const.mul ?_).intervalIntegrable_of_Icc hX_le_x
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu =>
        Or.inl (by simp; linarith [hX_pos, hu.1])
    rw [← Complex.ofReal_natCast, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (X : ℝ)) (b := x) (f := fun u : ℝ => (1 - s₀) * (u : ℂ) ^ (-s₀))
      (C := ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ))) fun u hu => by
        rw [Set.uIoc_of_le hX_le_x] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hX_pos hu.1.le
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.neg_re, hs₀_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hX_pos hu.1.le (by linarith)) (norm_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr hX_le_x)] at hm
    have hlen : x - (X : ℝ) ≤ 1 := by linarith
    exact hm.trans (mul_le_of_le_one_right (by positivity) hlen)
  -- Combine all three bounds and multiply by `‖(x : ℂ) ^ s₀‖ = x ^ (2 * σ) ≤ 2 * (X : ℝ) ^ (2 * σ)`:
  have hx_pow_le : ‖(x : ℂ) ^ s₀‖ ≤ 2 * (X : ℝ) ^ (2 * σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs₀_re]
    calc x ^ (2 * σ)
        ≤ (2 * (X : ℝ)) ^ (2 * σ) :=
          Real.rpow_le_rpow hx_pos.le hx_le_2X (by positivity)
      _ = (2 : ℝ) ^ (2 * σ) * (X : ℝ) ^ (2 * σ) :=
          Real.mul_rpow zero_le_two hX_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (2 * σ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (Real.rpow_nonneg hX_pos.le _)
      _ = 2 * (X : ℝ) ^ (2 * σ) := by rw [Real.rpow_one]
  have hlog_le_rpow : Real.log (4 * x) ≤ 8 * x ^ (1 - α) := by
    have h4x_pos : 0 < 4 * x := by positivity
    have hu_pos : 0 < (4 * x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h4x_pos _
    have hl1 : Real.log ((4 * x) ^ (1 / 2 : ℝ)) ≤ (4 * x) ^ (1 / 2 : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hu_pos) (by linarith)
    rw [Real.log_rpow h4x_pos] at hl1
    have hl2 : Real.log (4 * x) ≤ 2 * (4 * x) ^ (1 / 2 : ℝ) := by linarith
    calc Real.log (4 * x)
        ≤ 2 * ((4 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
          rwa [Real.mul_rpow (by norm_num) hx_pos.le] at hl2
      _ ≤ 2 * ((4 : ℝ) ^ (1 : ℝ) * x ^ (1 - α)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
            zero_le_two
          · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          · exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      _ = 8 * x ^ (1 - α) := by rw [Real.rpow_one]; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), hker_factor, norm_mul]
  set S_x : ℂ :=
    (∑ n ∈ Finset.Icc X (3 * X + 3),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
    smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ) ^ (1 - s₀)
  set S_X : ℂ := smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X
  have hSx_le :
      ‖S_x‖ ≤ K * (X : ℝ) ^ (1 - 2 * σ - α) +
        12 * C_lip * Real.log (4 * x) * (X : ℝ) ^ (-(2 * σ)) +
        ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ)) := by
    have hsplit :
        S_x = S_X +
          ((∑ n ∈ Finset.Icc X (3 * X + 3),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
            (∑ n ∈ Finset.Icc X (3 * X + 3),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀))) -
          smoothDyadicMellinSymbol (1 - s₀) * ((x : ℂ) ^ (1 - s₀) - (X : ℂ) ^ (1 - s₀)) := by
      dsimp only [S_x, S_X]
      rw [hmode_X_eq]
      ring
    rw [hsplit]
    have ht1 := norm_sub_le
      (S_X + ((∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
        (∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀))))
      (smoothDyadicMellinSymbol (1 - s₀) * ((x : ℂ) ^ (1 - s₀) - (X : ℂ) ^ (1 - s₀)))
    have ht2 := norm_add_le S_X
      ((∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) -
        (∑ n ∈ Finset.Icc X (3 * X + 3),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)))
    have hsm_mul :
        ‖smoothDyadicMellinSymbol (1 - s₀) * ((x : ℂ) ^ (1 - s₀) - (X : ℂ) ^ (1 - s₀))‖ ≤
          ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ)) := by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcpow_diff_le (norm_nonneg _)
    have hmX := hmode X hX16
    linarith only [ht1, ht2, hmX, hsum_diff_le, hsm_mul]
  have hcancel1 : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hcancel2 : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) = 1 := by
    rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
  have hX_rpow_le : (X : ℝ) ^ (1 - α) ≤ x ^ (1 - α) :=
    Real.rpow_le_rpow hX_pos.le hX_le_x (by linarith)
  have h1_le_xpow : (1 : ℝ) ≤ x ^ (1 - α) :=
    Real.one_le_rpow hx1.le (by linarith)
  have hxpow_pos : 0 < x ^ (1 - α) := Real.rpow_pos_of_pos hx_pos _
  calc ‖(x : ℂ) ^ s₀‖ * ‖S_x‖
      ≤ (2 * (X : ℝ) ^ (2 * σ)) *
          (K * (X : ℝ) ^ (1 - 2 * σ - α) +
            12 * C_lip * Real.log (4 * x) * (X : ℝ) ^ (-(2 * σ)) +
            ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ * (X : ℝ) ^ (-(2 * σ))) :=
        mul_le_mul hx_pow_le hSx_le (norm_nonneg _) (by positivity)
    _ = 2 * K * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α)) +
          24 * C_lip * Real.log (4 * x) * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ))) +
          2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ *
            ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ))) := by ring
    _ = 2 * K * (X : ℝ) ^ (1 - α) + 24 * C_lip * Real.log (4 * x) +
          2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ := by
        rw [hcancel1, hcancel2]; ring
    _ ≤ 2 * K * x ^ (1 - α) + 24 * C_lip * (8 * x ^ (1 - α)) +
          (2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ + 1) * x ^ (1 - α) := by
        have h3 : 2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ ≤
            (2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ + 1) * x ^ (1 - α) := by
          calc 2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖
              ≤ (2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ + 1) * 1 := by linarith
            _ ≤ (2 * ‖smoothDyadicMellinSymbol (1 - s₀)‖ * ‖1 - s₀‖ + 1) * x ^ (1 - α) :=
                mul_le_mul_of_nonneg_left h1_le_xpow (by positivity)
        have h1 : 2 * K * (X : ℝ) ^ (1 - α) ≤ 2 * K * x ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hX_rpow_le (by positivity)
        have h2 : 24 * C_lip * Real.log (4 * x) ≤ 24 * C_lip * (8 * x ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hlog_le_rpow (by positivity)
        linarith only [h1, h2, h3]
    _ = C_tot * x ^ (1 - α) := by dsimp only [C_tot]; ring

/-- **Exact unclipped Mellin–Landau identity on `Re z > 1`:**
for every `s₀ = 2σ - iω₀` (`0 < σ < 1 / 2`) and every `z ∈ ℂ` with `1 < z.re`,
`mellin (smoothedMellinKernel s₀) (-z) = smoothDyadicMellinSymbol (z - s₀) * (-ζ'(z) / ζ(z)) - smoothDyadicMellinSymbol (1 - s₀) / (z - 1)`. -/
theorem mellin_smoothedMellinKernel_eq_on_gt_one
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω₀ : ℝ)
    {z : ℂ} (hz1 : 1 < z.re)
    (hint_mellin :
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-z - 1) • smoothedMellinKernel s₀ x) (Set.Ioi 0)) :
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
    mellin (smoothedMellinKernel s₀) (-z) =
      smoothDyadicMellinSymbol (z - s₀) * (-deriv riemannZeta z / riemannZeta z) -
        smoothDyadicMellinSymbol (1 - s₀) / (z - 1) := by
  intro s₀
  obtain ⟨hw_smooth, _, _, hw_bounds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_cont : Continuous smoothDyadicWindow := hw_smooth.continuous
  have hs₀_re : s₀.re = 2 * σ := by simp [s₀]
  have hz1_ne : z - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  let g_mellin : ℝ → ℂ := fun x => (x : ℂ) ^ (-z - 1) * smoothedMellinKernel s₀ x
  let S_N : ℕ → Set ℝ := fun m => Set.Ioc 0 ((m + 2 : ℕ) : ℝ)
  have hS_meas : ∀ m : ℕ, MeasurableSet (S_N m) := fun _ => measurableSet_Ioc
  have hS_mono : Monotone S_N := fun m₁ m₂ hm =>
    Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr (by omega))
  have hS_union : (⋃ m : ℕ, S_N m) = Set.Ioi 0 := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi, S_N]
    refine ⟨fun ⟨_, hx0, _⟩ => hx0, fun hx0 => ⟨⌊x⌋₊, hx0, ?_⟩⟩
    push_cast
    linarith [Nat.lt_floor_add_one x]
  have hlim_lhs : Tendsto (fun m : ℕ => ∫ x in S_N m, g_mellin x) atTop
      (𝓝 (mellin (smoothedMellinKernel s₀) (-z))) := by
    unfold mellin
    have hsm : (fun x : ℝ => (x : ℂ) ^ (-z - 1) • smoothedMellinKernel s₀ x) = g_mellin := by
      ext x; simp [g_mellin]
    change IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-z - 1) • smoothedMellinKernel s₀ x) (Set.Ioi 0)
      at hint_mellin
    rw [hsm] at hint_mellin ⊢
    rw [← hS_union] at hint_mellin ⊢
    exact MeasureTheory.tendsto_setIntegral_of_monotone hS_meas hS_mono hint_mellin
  -- Single-`n` unclipped interval integral via `intervalIntegral.integral_deriv_smul_comp'`:
  have hfull_n : ∀ n : ℕ, 2 ≤ n →
      (∫ x in Set.Ioc ((n : ℝ) / 3) (n : ℝ),
        (x : ℂ) ^ (-z - 1) *
          ((x : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ))) =
      smoothDyadicMellinSymbol (z - s₀) * (n : ℂ) ^ (s₀ - z) := by
    intro n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn3_pos : (0 : ℝ) < (n : ℝ) / 3 := by linarith
    have hn3_le : (n : ℝ) / 3 ≤ (n : ℝ) := by linarith
    rw [← intervalIntegral.integral_of_le hn3_le]
    let g_n : ℝ → ℂ := fun x =>
      (x : ℂ) ^ (s₀ - z - 1) * ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ)
    have hcongr_g : Set.EqOn
        (fun x : ℝ => (x : ℂ) ^ (-z - 1) *
          ((x : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / x) : ℝ) : ℂ)))
        g_n (Set.uIcc ((n : ℝ) / 3) (n : ℝ)) := by
      intro x hx; rw [Set.uIcc_of_le hn3_le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hn3_pos hx.1
      have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      dsimp only [g_n]
      rw [← mul_assoc, ← Complex.cpow_add _ _ hxc_ne]
      congr 2; ring
    rw [intervalIntegral.integral_congr hcongr_g]
    -- Apply `y = n / x` (`x = n / y`, `dx = -(n / y^2) dy`) on `y ∈ [1, 3]`:
    let f_cov : ℝ → ℝ := fun y => (n : ℝ) / y
    let f'_cov : ℝ → ℝ := fun y => -(n : ℝ) / y ^ 2
    have hdf : ∀ y ∈ Set.uIcc (1 : ℝ) 3, HasDerivAt f_cov (f'_cov y) y := by
      intro y hy; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
      have hy_ne : y ≠ 0 := (lt_of_lt_of_le zero_lt_one hy.1).ne'
      have hfn : f_cov = fun u : ℝ => (n : ℝ) * u⁻¹ := by
        ext u; dsimp only [f_cov]; rw [div_eq_mul_inv]
      rw [hfn]
      exact ((hasDerivAt_inv hy_ne).const_mul (n : ℝ)).congr_deriv
        (by dsimp only [f'_cov]; ring)
    have hf'_cont : ContinuousOn f'_cov (Set.uIcc (1 : ℝ) 3) := by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
      exact continuousOn_const.div (continuousOn_pow 2) fun y hy =>
        pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hy.1).ne'
    have hg_cont : ContinuousOn g_n (f_cov '' Set.uIcc (1 : ℝ) 3) := by
      have hsub_icc : f_cov '' Set.uIcc (1 : ℝ) 3 ⊆ Set.Icc ((n : ℝ) / 3) (n : ℝ) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
        exact ⟨div_le_div_of_nonneg_left hn_pos.le zero_lt_one hy.2,
          div_le_self hn_pos.le hy.1⟩
      have hc_icc : ContinuousOn g_n (Set.Icc ((n : ℝ) / 3) (n : ℝ)) := by
        refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun u hu =>
          Or.inl (by simp; linarith [hn3_pos, hu.1])).mul ?_
        exact (Complex.continuous_ofReal.comp hw_cont).continuousOn.comp
          (continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hn3_pos hu.1).ne')
          (Set.mapsTo_univ _ _)
      exact hc_icc.mono hsub_icc
    have hcov := intervalIntegral.integral_deriv_smul_comp' hdf hf'_cont hg_cont
    have hf1 : f_cov 1 = (n : ℝ) := by dsimp only [f_cov]; exact div_one (n : ℝ)
    have hf3 : f_cov 3 = (n : ℝ) / 3 := rfl
    rw [hf1, hf3, intervalIntegral.integral_symm ((n : ℝ) / 3) (n : ℝ)] at hcov
    have hneg_cov :
        (∫ x in ((n : ℝ) / 3)..(n : ℝ), g_n x) =
          ∫ y in (1 : ℝ)..(3 : ℝ), -(f'_cov y • (g_n ∘ f_cov) y) := by
      rw [intervalIntegral.integral_neg]
      linear_combination -hcov
    rw [hneg_cov]
    have hcongr_y : Set.EqOn
        (fun y : ℝ => -(f'_cov y • (g_n ∘ f_cov) y))
        (fun y : ℝ => (n : ℂ) ^ (s₀ - z) *
          (((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ ((z - s₀) - 1)))
        (Set.uIcc (1 : ℝ) 3) := by
      intro y hy; rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
      have hq_pos : 0 < (n : ℝ) / y := div_pos hn_pos hy_pos
      have hqc_ne : (((n : ℝ) / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      dsimp only [Function.comp_apply, f_cov, f'_cov, g_n]
      rw [Complex.real_smul, ← neg_mul, Complex.ofReal_neg, neg_neg,
        div_div_cancel₀ hn_pos.ne',
        show (n : ℝ) / y ^ 2 = ((n : ℝ) / y) / y by rw [sq, div_div],
        Complex.ofReal_div (((n : ℝ) / y : ℝ)) y]
      have hq_pow :
          (((n : ℝ) / y : ℝ) : ℂ) * (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z - 1) =
            (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z) := by
        calc (((n : ℝ) / y : ℝ) : ℂ) * (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z - 1)
            = (((n : ℝ) / y : ℝ) : ℂ) ^ (1 : ℂ) * (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z - 1) := by
              rw [Complex.cpow_one]
          _ = (((n : ℝ) / y : ℝ) : ℂ) ^ ((1 : ℂ) + (s₀ - z - 1)) :=
              (Complex.cpow_add _ _ hqc_ne).symm
          _ = (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z) := by congr 1; ring
      have hy_pow : (y : ℂ) ^ ((z - s₀) - 1) * (y : ℂ) = (y : ℂ) ^ (z - s₀) := by
        calc (y : ℂ) ^ ((z - s₀) - 1) * (y : ℂ)
            = (y : ℂ) ^ ((z - s₀) - 1) * (y : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
          _ = (y : ℂ) ^ (((z - s₀) - 1) + 1) := (Complex.cpow_add _ _ hyc_ne).symm
          _ = (y : ℂ) ^ (z - s₀) := by congr 1; ring
      have hy_inv_pow : ((y : ℂ) ^ (s₀ - z))⁻¹ = (y : ℂ) ^ (z - s₀) := by
        rw [← Complex.cpow_neg]; congr 1; ring
      calc ((((n : ℝ) / y : ℝ) : ℂ) / (y : ℂ)) *
              ((((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z - 1) * ((smoothDyadicWindow y : ℝ) : ℂ))
          = ((((n : ℝ) / y : ℝ) : ℂ) * (((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z - 1)) / (y : ℂ) *
              ((smoothDyadicWindow y : ℝ) : ℂ) := by ring
        _ = ((((n : ℝ) / y : ℝ) : ℂ) ^ (s₀ - z)) / (y : ℂ) *
              ((smoothDyadicWindow y : ℝ) : ℂ) := by rw [hq_pow]
        _ = ((n : ℂ) ^ (s₀ - z) * ((y : ℂ) ^ (s₀ - z))⁻¹) / (y : ℂ) *
              ((smoothDyadicWindow y : ℝ) : ℂ) := by
            rw [ofReal_div_cpow_bf hn_pos hy_pos (s₀ - z), Complex.ofReal_natCast, div_eq_mul_inv]
        _ = (n : ℂ) ^ (s₀ - z) * (((y : ℂ) ^ (z - s₀)) / (y : ℂ)) *
              ((smoothDyadicWindow y : ℝ) : ℂ) := by rw [hy_inv_pow]; ring
        _ = (n : ℂ) ^ (s₀ - z) *
              (((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ ((z - s₀) - 1)) := by
            rw [← hy_pow, mul_div_cancel_right₀ _ hyc_ne]; ring
    rw [intervalIntegral.integral_congr hcongr_y, intervalIntegral.integral_const_mul]
    unfold smoothDyadicMellinSymbol
    ring
  -- Summability of the von Mangoldt L-series on `Re z > 1`:
  have hL_summable : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hz1
  have hL_norm_summable : Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by
    have hn := summable_norm_iff.mpr hL_summable
    refine hn.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  -- Show `∫_{S_N m} g_mellin` tends to the target RHS as `m → ∞` (`N = m + 2`):
  have hlim_rhs : Tendsto (fun m : ℕ => ∫ x in S_N m, g_mellin x) atTop
      (𝓝 (smoothDyadicMellinSymbol (z - s₀) * (-deriv riemannZeta z / riemannZeta z) -
        smoothDyadicMellinSymbol (1 - s₀) / (z - 1))) := by
    let main_seq (m : ℕ) : ℂ :=
      smoothDyadicMellinSymbol (z - s₀) *
        ∑ n ∈ Finset.range (m + 3),
          LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z n
    let smooth_seq (m : ℕ) : ℂ :=
      smoothDyadicMellinSymbol (1 - s₀) *
        ((1 - (((m + 2 : ℕ) : ℝ) : ℂ) ^ (1 - z)) / (z - 1))
    let clip_seq (m : ℕ) : ℂ :=
      (∫ x in S_N m, g_mellin x) - (main_seq m - smooth_seq m)
    have hmain_lim : Tendsto main_seq atTop
        (𝓝 (smoothDyadicMellinSymbol (z - s₀) * (-deriv riemannZeta z / riemannZeta z))) := by
      have htsum := hL_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
      have hl : Tendsto main_seq atTop
          (𝓝 (smoothDyadicMellinSymbol (z - s₀) *
            LSeries (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z)) :=
        htsum.const_mul (smoothDyadicMellinSymbol (z - s₀))
      rwa [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1] at hl
    have hsmooth_lim : Tendsto smooth_seq atTop
        (𝓝 (smoothDyadicMellinSymbol (1 - s₀) / (z - 1))) := by
      have hpow0 : Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun m => ?_)
          ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re]
        dsimp only [Function.comp_apply]
        exact le_of_eq (by congr 1; ring)
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ)).sub hpow0).div_const (z - 1)).const_mul
        (smoothDyadicMellinSymbol (1 - s₀))
      simpa [smooth_seq, sub_zero, div_eq_mul_inv] using h1
    have hclip_lim : Tendsto clip_seq atTop (𝓝 0) := by
      set C_clip : ℝ := (3 : ℝ) ^ (z.re + 1)
      have htail_zero : Tendsto (fun m : ℕ =>
          C_clip * ∑' k : ℕ,
            (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) := by
        have hrem : Tendsto (fun N : ℕ =>
            ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + N) : ℝ) * ((k + N : ℕ) : ℝ) ^ (-z.re))
            atTop (𝓝 0) := by
          have h1 := hL_norm_summable.hasSum.tendsto_sum_nat
          have h2 : ∀ N : ℕ,
              (∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + N) : ℝ) * ((k + N : ℕ) : ℝ) ^ (-z.re)) =
                (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) -
                  ∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re) :=
            fun N => by linarith [hL_norm_summable.sum_add_tsum_nat_add N]
          simp_rw [h2]
          have hsub := (tendsto_const_nhds
            (x := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re))).sub h1
          rwa [sub_self] at hsub
        simpa using (hrem.comp (tendsto_add_atTop_nat 3)).const_mul C_clip
      refine squeeze_zero_norm (fun m => ?_) htail_zero
      set N : ℕ := m + 2
      have hfl_3N : ⌊(3 : ℝ) * (N : ℝ)⌋₊ = 3 * N := by
        have : (3 : ℝ) * (N : ℝ) = ((3 * N : ℕ) : ℝ) := by push_cast; rfl
        rw [this]; exact Nat.floor_natCast (3 * N)
      let ψ_sm (n : ℕ) (y : ℝ) : ℂ :=
        (y : ℂ) ^ s₀ * ((smoothDyadicWindow ((n : ℝ) / y) : ℝ) : ℂ)
      have hpt_N : Set.EqOn g_mellin
          (fun x : ℝ =>
            (∑ n ∈ Finset.Icc 2 (3 * N),
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                (Set.Ioc ((n : ℝ) / 3) (n : ℝ)).indicator
                  (fun y => (y : ℂ) ^ (-z - 1) * ψ_sm n y) x) -
            (Set.Ioi (1 : ℝ)).indicator
              (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ) ^ (-z)) x)
          (Set.Ioc 0 (N : ℝ)) := by
        intro x hx_m
        dsimp only [g_mellin, ψ_sm]
        rw [smoothedMellinKernel_eq_indicator_sum_on_Ioc s₀ hx_m.1 hx_m.2, hfl_3N,
          mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hm_n : x ∈ Set.Ioc ((n : ℝ) / 3) (n : ℝ)
          · rw [Set.indicator_of_mem hm_n, Set.indicator_of_mem hm_n]; ring
          · rw [Set.indicator_of_notMem hm_n, Set.indicator_of_notMem hm_n]; ring
        · by_cases hx1 : x ∈ Set.Ioi (1 : ℝ)
          · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx1]
            have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_m.1.ne'
            have hcp : (x : ℂ) ^ (-z - 1) * (x : ℂ) = (x : ℂ) ^ (-z) := by
              calc (x : ℂ) ^ (-z - 1) * (x : ℂ)
                  = (x : ℂ) ^ (-z - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
                _ = (x : ℂ) ^ ((-z - 1) + 1) := (Complex.cpow_add _ _ hxc_ne).symm
                _ = (x : ℂ) ^ (-z) := by congr 1; ring
            calc (x : ℂ) ^ (-z - 1) * (smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ))
                = smoothDyadicMellinSymbol (1 - s₀) * ((x : ℂ) ^ (-z - 1) * (x : ℂ)) := by ring
              _ = smoothDyadicMellinSymbol (1 - s₀) * (x : ℂ) ^ (-z) := by rw [hcp]
          · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx1, mul_zero]
      have hterm_ioc_int : ∀ n ∈ Finset.Icc 2 (3 * N),
          IntegrableOn
            (fun x : ℝ => (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
              (Set.Ioc ((n : ℝ) / 3) (n : ℝ)).indicator
                (fun y => (y : ℂ) ^ (-z - 1) * ψ_sm n y) x)
            (Set.Ioc 0 (N : ℝ)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn3_pos : (0 : ℝ) < (n : ℝ) / 3 := by
          have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
        have hc_K : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (-z - 1) * ψ_sm n y)
            (Set.Icc ((n : ℝ) / 3) (n : ℝ)) := by
          dsimp only [ψ_sm]
          refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
            Or.inl (by simp; linarith [hn3_pos, hy.1])).mul ?_
          refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
            Or.inl (by simp; linarith [hn3_pos, hy.1])).mul ?_
          exact (Complex.continuous_ofReal.comp hw_cont).continuousOn.comp
            (continuousOn_const.div continuousOn_id fun y hy => (lt_of_lt_of_le hn3_pos hy.1).ne')
            (Set.mapsTo_univ _ _)
        have hf_ioc : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-z - 1) * ψ_sm n y)
            (Set.Ioc ((n : ℝ) / 3) (n : ℝ)) :=
          (hc_K.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        exact (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
          hf_ioc).integrableOn).const_mul _
      have hsmooth_ioc_int : IntegrableOn
          ((Set.Ioi (1 : ℝ)).indicator
            (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ) ^ (-z)))
          (Set.Ioc 0 (N : ℝ)) := by
        have hc_s : ContinuousOn
            (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ) ^ (-z))
            (Set.Icc (1 : ℝ) (N : ℝ)) :=
          continuousOn_const.mul
            (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
              Or.inl (by simp; linarith [hy.1]))
        have hf_ioc : IntegrableOn
            (fun y : ℝ => smoothDyadicMellinSymbol (1 - s₀) * (y : ℂ) ^ (-z))
            (Set.Ioc (1 : ℝ) (N : ℝ)) :=
          (hc_s.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        refine (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
          hf_ioc).integrableOn).congr_fun (fun y hy => ?_) measurableSet_Ioc
        by_cases hy1 : 1 < y
        · rw [Set.indicator_of_mem (show y ∈ Set.Ioc (1 : ℝ) (N : ℝ) from ⟨hy1, hy.2⟩),
            Set.indicator_of_mem (show y ∈ Set.Ioi (1 : ℝ) from hy1)]
        · rw [Set.indicator_of_notMem (fun h : y ∈ Set.Ioc (1 : ℝ) (N : ℝ) => hy1 h.1),
            Set.indicator_of_notMem (fun h : y ∈ Set.Ioi (1 : ℝ) => hy1 h)]
      have hint_decomp :
          (∫ x in S_N m, g_mellin x) =
            (∑ n ∈ Finset.Icc 2 (3 * N),
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_sm n x) -
            smooth_seq m := by
        dsimp only [S_N]
        rw [show ((m + 2 : ℕ) : ℝ) = (N : ℝ) from rfl,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt_N,
          MeasureTheory.integral_sub (integrable_finsetSum _ hterm_ioc_int) hsmooth_ioc_int,
          MeasureTheory.integral_finsetSum _ hterm_ioc_int]
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        · rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi]
          have hinter_1 : Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
          have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by dsimp only [N]; omega)
          rw [hinter_1, ← intervalIntegral.integral_of_le h1N,
            intervalIntegral.integral_const_mul]
          have hint_xz : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-z)) volume 1 (N : ℝ) :=
            (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
              Or.inl (by simp; linarith [hy.1])).intervalIntegrable_of_Icc h1N
          have hd_xz : ∀ y ∈ Set.uIcc (1 : ℝ) (N : ℝ),
              HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - z) / (1 - z)) ((y : ℂ) ^ (-z)) y := by
            intro y hy; rw [Set.uIcc_of_le h1N] at hy
            have h1z_ne : (1 : ℂ) - z ≠ 0 := fun h => hz1_ne (by linear_combination -h)
            exact ((hasDerivAt_ofReal_cpow_pos_bf (c := 1 - z)
              (lt_of_lt_of_le zero_lt_one hy.1)).div_const (1 - z)).congr_deriv
              (by rw [show (1 : ℂ) - z - 1 = -z by ring, mul_div_cancel_left₀ _ h1z_ne])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_xz hint_xz,
            Complex.ofReal_one, Complex.one_cpow]
          dsimp only [smooth_seq, N]
          have h1z_ne : (1 : ℂ) - z ≠ 0 := fun h => hz1_ne (by linear_combination -h)
          field_simp [hz1_ne, h1z_ne] <;> ring
      have hunion_N : Finset.Icc 2 N ∪ Finset.Icc (N + 1) (3 * N) = Finset.Icc 2 (3 * N) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; dsimp only [N]; omega
      have hdisj_N : Disjoint (Finset.Icc 2 N) (Finset.Icc (N + 1) (3 * N)) := by
        rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Icc] at a b; omega
      have hmain_eq_sum :
          (∑ n ∈ Finset.Icc 2 N,
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_sm n x) =
            main_seq m := by
        have hhead_congr : ∀ n ∈ Finset.Icc 2 N,
            (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
              (∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                (x : ℂ) ^ (-z - 1) * ψ_sm n x) =
            smoothDyadicMellinSymbol (z - s₀) *
              LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z n := by
          intro n hn
          obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
          have hn3_pos : 0 < (n : ℝ) / 3 := by
            have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
          have hinter_full :
              Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ) =
                Set.Ioc ((n : ℝ) / 3) (n : ℝ) :=
            Set.inter_eq_right.mpr fun x hx =>
              ⟨lt_trans hn3_pos hx.1, hx.2.trans (Nat.cast_le.mpr hnN)⟩
          have hn_comb : (n : ℂ) ^ (-s₀) * (n : ℂ) ^ (s₀ - z) = (n : ℂ) ^ (-z) := by
            rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega))]
            congr 1; ring
          dsimp only [ψ_sm]
          rw [hinter_full, hfull_n n hn2, LSeries.term_of_ne_zero (by omega),
            Complex.cpow_neg (n : ℂ) z, div_eq_mul_inv]
          calc (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                  (smoothDyadicMellinSymbol (z - s₀) * (n : ℂ) ^ (s₀ - z))
              = smoothDyadicMellinSymbol (z - s₀) *
                  (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                    ((n : ℂ) ^ (-s₀) * (n : ℂ) ^ (s₀ - z))) := by ring
            _ = smoothDyadicMellinSymbol (z - s₀) *
                  (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((n : ℂ) ^ z)⁻¹) := by
                rw [hn_comb, Complex.cpow_neg]
        rw [Finset.sum_congr rfl hhead_congr, ← Finset.mul_sum]
        dsimp only [main_seq]
        congr 1
        have hrange_eq : Finset.range (m + 3) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; dsimp only [N]; omega
        rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp [LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
      have hclip_eq :
          clip_seq m =
            ∑ n ∈ Finset.Icc (N + 1) (3 * N),
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_sm n x := by
        dsimp only [clip_seq]
        rw [hint_decomp, ← hunion_N, Finset.sum_union hdisj_N, hmain_eq_sum]
        ring
      rw [hclip_eq]
      have hclip_term : ∀ n ∈ Finset.Icc (N + 1) (3 * N),
          ‖(((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
              ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                (x : ℂ) ^ (-z - 1) * ψ_sm n x‖ ≤
            C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by
        intro n hn
        obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by dsimp only [N] at hn_lo; omega)
        have hn3_pos : 0 < (n : ℝ) / 3 := by linarith
        have hsub_sub :
            Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ) ⊆
              Set.Icc ((n : ℝ) / 3) (n : ℝ) := fun x hx => ⟨hx.2.1.le, hx.2.2⟩
        have hpt_x : ∀ x ∈ Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
            ‖(x : ℂ) ^ (-z - 1) * ψ_sm n x‖ ≤
              (3 : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) := by
          intro x hx_m
          have hx0 : 0 < x := lt_trans hn3_pos hx_m.2.1
          dsimp only [ψ_sm]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
            Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.neg_re,
            Complex.one_re, hs₀_re, Complex.norm_real,
            Real.norm_of_nonneg (hw_bounds _).1]
          have hw_le1 : smoothDyadicWindow ((n : ℝ) / x) ≤ 1 := (hw_bounds _).2
          have hxrpow : x ^ (-z.re - 1) * x ^ (2 * σ) = x ^ (-(z.re - 2 * σ + 1)) := by
            rw [← Real.rpow_add hx0]; congr 1; ring
          have hexp_neg : -(z.re - 2 * σ + 1) ≤ 0 := by linarith
          calc x ^ (-z.re - 1) * (x ^ (2 * σ) * smoothDyadicWindow ((n : ℝ) / x))
              ≤ x ^ (-z.re - 1) * (x ^ (2 * σ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hw_le1 (Real.rpow_nonneg hx0.le _))
                  (Real.rpow_nonneg hx0.le _)
            _ = x ^ (-(z.re - 2 * σ + 1)) := by rw [mul_one, hxrpow]
            _ ≤ ((n : ℝ) / 3) ^ (-(z.re - 2 * σ + 1)) :=
                Real.rpow_le_rpow_of_nonpos hn3_pos hx_m.2.1.le hexp_neg
            _ = (3 : ℝ) ^ (z.re - 2 * σ + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) := by
                rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_inv_mul,
                  ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
            _ ≤ (3 : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (Real.rpow_nonneg hn_pos.le _)
        set S_int := Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ)
        have hS_m : MeasurableSet S_int := measurableSet_Ioc.inter measurableSet_Ioc
        have hmaj_S : IntegrableOn
            (fun _ : ℝ => (3 : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))) S_int := by
          have hfin : volume S_int < ⊤ :=
            lt_of_le_of_lt (measure_mono hsub_sub) isCompact_Icc.measure_lt_top
          exact integrableOn_const (hs := hfin.ne)
        have hint_n := norm_integral_le_of_norm_le hmaj_S
          ((ae_restrict_mem hS_m).mono fun x hx => hpt_x x hx)
        rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hint_n
        have hvol_le : volume.real S_int ≤ (n : ℝ) := by
          have hle_icc : volume.real S_int ≤ volume.real (Set.Icc ((n : ℝ) / 3) (n : ℝ)) :=
            MeasureTheory.measureReal_mono hsub_sub isCompact_Icc.measure_lt_top.ne
          rw [Real.volume_real_Icc_of_le (by linarith : (n : ℝ) / 3 ≤ (n : ℝ))] at hle_icc
          linarith [hle_icc, hn3_pos]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re, hs₀_re]
        have hn_mul :
            (n : ℝ) ^ (-(2 * σ)) * ((n : ℝ) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))) =
              (n : ℝ) ^ (-z.re) := by
          calc (n : ℝ) ^ (-(2 * σ)) * ((n : ℝ) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)))
              = (n : ℝ) ^ (-(2 * σ)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))) := by
                rw [Real.rpow_one]
            _ = (n : ℝ) ^ (-(2 * σ) + (1 + -(z.re - 2 * σ + 1))) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            _ = (n : ℝ) ^ (-z.re) := by congr 1; ring
        calc ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(2 * σ))) *
                ‖∫ x in S_int, (x : ℂ) ^ (-z - 1) * ψ_sm n x‖
            ≤ ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(2 * σ))) *
                ((n : ℝ) * ((3 : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)))) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
              exact hint_n.trans (mul_le_mul_of_nonneg_right hvol_le (by positivity))
          _ = C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) *
                ((n : ℝ) ^ (-(2 * σ)) * ((n : ℝ) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))))) := by
              dsimp only [C_clip]; ring
          _ = C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by
              rw [hn_mul]
      have hshift_sum :
          (∑ n ∈ Finset.Icc (N + 1) (3 * N),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) ≤
            ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) := by
        have hbij_range :
            (∑ n ∈ Finset.Icc (N + 1) (3 * N),
                (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) =
              ∑ k ∈ Finset.range (3 * N - N),
                (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
                  ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) := by
          refine Finset.sum_nbij' (fun n => n - (N + 1)) (fun k => k + (N + 1)) ?_ ?_ ?_ ?_ ?_
          · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
          · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro n hn; have := (Finset.mem_Icc.mp hn).1; omega
          · intro _ _; omega
          · intro n hn
            have hlo := (Finset.mem_Icc.mp hn).1
            have heq : n - (N + 1) + (m + 3) = n := by dsimp only [N] at hlo ⊢; omega
            rw [heq]
        rw [hbij_range]
        exact (hL_norm_summable.comp_injective (add_left_injective (m + 3))).sum_le_tsum
          (Finset.range (3 * N - N)) fun k _ =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc ‖∑ n ∈ Finset.Icc (N + 1) (3 * N),
              (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioc ((n : ℝ) / 3) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_sm n x‖
          ≤ ∑ n ∈ Finset.Icc (N + 1) (3 * N),
              C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hclip_term)
        _ = C_clip * ∑ n ∈ Finset.Icc (N + 1) (3 * N),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_clip * ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) :=
            mul_le_mul_of_nonneg_left hshift_sum (by dsimp only [C_clip]; positivity)
    have hsum_3 := (hmain_lim.sub hsmooth_lim).add hclip_lim
    rw [add_zero] at hsum_3
    refine hsum_3.congr fun m => ?_
    dsimp only [clip_seq]; ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Pole-cleared zero-order pinning for `smoothedDyadicVonMangoldtMode` (`0 < σ < 1 / 2`):**
if `‖smoothedDyadicVonMangoldtMode (2σ - iω₀) X - smoothedDyadicSmoothMode (2σ - iω₀) X‖ ≤ K X^{1 - 2σ - α}`
across all `X ≥ 16` (`0 < α < 1 / 2`), then every zero `ρ` of `riemannZeta` with `Re ρ > 1 - α`
forces `smoothDyadicMellinSymbol (ρ - (2σ - iω₀)) = 0`. -/
lemma smoothDyadicMellinSymbol_eq_zero_of_modeBound_and_zeta_eq_zero
    {σ α K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω₀ : ℝ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hK : 0 < K)
    (hmode : ∀ X : ℕ, 16 ≤ X →
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
      ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α))
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0) :
    smoothDyadicMellinSymbol (ρ - (((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I)) = 0 := by
  have hρ_ne1 : ρ ≠ 1 := by
    intro rfl
    exact riemannZeta_ne_zero_of_one_le_re (s := 1) (by simp) hζ
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I
  let H_k : ℝ → ℂ := smoothedMellinKernel s₀
  let Φ_w : ℂ → ℂ := fun z => smoothDyadicMellinSymbol (z - s₀)
  have hloc : LocallyIntegrableOn H_k (Set.Ioi 0) :=
    locallyIntegrableOn_smoothedMellinKernel s₀
  have hbigO_top : H_k =O[atTop] (fun x : ℝ => x ^ (-(α - 1))) := by
    simpa only [neg_sub] using
      smoothedMellinKernel_isBigO_atTop hσ0 hσ1 ω₀ hα0 hα_half hK hmode
  have hbigO_bot : ∀ b : ℝ, H_k =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
    intro b
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3))]
      with x hx
    exact (smoothedMellinKernel_eq_zero_of_le_two_thirds s₀ (le_of_lt hx)).symm
  have hmellin_diff : ∀ {z : ℂ}, 1 - α < z.re →
      DifferentiableAt ℂ (fun w : ℂ => mellin H_k (-w)) z := by
    intro z hz
    have hm : DifferentiableAt ℂ (mellin H_k) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := α - 1) (b := -z.re - 1)
        hloc hbigO_top (by simp; linarith) (hbigO_bot _) (by simp)
    exact DifferentiableAt.comp (g := mellin H_k) (f := fun w : ℂ => -w) z hm (differentiable_neg z)
  have hmellin_conv : ∀ {z : ℂ}, 1 - α < z.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-z - 1) • H_k x) (Set.Ioi 0) := by
    intro z hz
    exact mellinConvergent_of_isBigO_rpow (a := α - 1) (b := -z.re - 1)
      hloc hbigO_top (by simp; linarith) (hbigO_bot _) (by simp)
  obtain ⟨hΦ_entire, _, _⟩ := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
  have hΦw_diff : Differentiable ℂ Φ_w :=
    hΦ_entire.comp (differentiable_id.sub (differentiable_const s₀))
  have hZ_diff : Differentiable ℂ _root_.RHTower.zetaResidueUnit :=
    fun z => (_root_.RHTower.analyticAt_zetaResidueUnit z).differentiableAt
  let Q_clear : ℂ → ℂ := fun z => mellin H_k (-z) - dslope Φ_w 1 z
  set U : Set ℂ := {z : ℂ | 1 - α < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hQ_diffOn : DifferentiableOn ℂ Q_clear U := by
    intro z hz
    have hd_ds : DifferentiableAt ℂ (dslope Φ_w 1) z :=
      ((Complex.differentiableOn_dslope univ_mem).mpr hΦw_diff.differentiableOn).differentiableAt univ_mem
    exact ((hmellin_diff hz).sub hd_ds).differentiableWithinAt
  let F_id : ℂ → ℂ := fun z =>
    -(Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) - _root_.RHTower.zetaResidueUnit z * Q_clear z
  have hF_an : AnalyticOnNhd ℂ F_id U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hdZ_d : DifferentiableAt ℂ (deriv _root_.RHTower.zetaResidueUnit) z :=
      (_root_.RHTower.analyticAt_zetaResidueUnit z).deriv.differentiableAt
    exact ((((hΦw_diff z).mul hdZ_d).neg).differentiableWithinAt).sub
      ((hZ_diff z).differentiableWithinAt.mul (hQ_diffOn z hz))
  have h2_mem : (2 : ℂ) ∈ U := by show 1 - α < (2 : ℂ).re; norm_num; linarith
  have hev_zero : F_id =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz1
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz1; exact lt_irrefl 1 hz1
    have hζ_ne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz1
    have hZ_eq : _root_.RHTower.zetaResidueUnit z = (z - 1) * riemannZeta z :=
      (_root_.RHTower.zetaResidueUnit_eventuallyEq hz_ne1).eq_of_nhds
    have hdZ_eq : deriv _root_.RHTower.zetaResidueUnit z =
        riemannZeta z + (z - 1) * deriv riemannZeta z := by
      rw [(_root_.RHTower.zetaResidueUnit_eventuallyEq hz_ne1).deriv_eq]
      have hd : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
          (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
        ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz_ne1).hasDerivAt
      rw [hd.deriv, one_mul]
    have hm_eq : mellin H_k (-z) =
        Φ_w z * (-deriv riemannZeta z / riemannZeta z) - Φ_w 1 / (z - 1) :=
      mellin_smoothedMellinKernel_eq_on_gt_one hσ0 hσ1 ω₀ hz1
        (hmellin_conv (by linarith : 1 - α < z.re))
    dsimp only [F_id, Q_clear, Pi.zero_apply]
    rw [dslope_of_ne _ hz_ne1, slope_def_field, hm_eq, hZ_eq, hdZ_eq]
    have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    field_simp [hz1_ne, hζ_ne] <;> ring
  have hEqOn := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt (1 - α)).isPreconnected h2_mem hev_zero
  change Φ_w ρ = 0
  by_contra hΦ_ne
  have hZ0 : _root_.RHTower.zetaResidueUnit ρ = 0 := by
    rw [(_root_.RHTower.zetaResidueUnit_eventuallyEq hρ_ne1).eq_of_nhds, hζ, mul_zero]
  have hZa := _root_.RHTower.analyticAt_zetaResidueUnit ρ
  have hdZa : AnalyticAt ℂ (deriv _root_.RHTower.zetaResidueUnit) ρ := hZa.deriv
  have hΦa : AnalyticAt ℂ Φ_w ρ :=
    (hΦw_diff.differentiableOn.analyticOnNhd isOpen_univ) ρ (Set.mem_univ ρ)
  have hQa : AnalyticAt ℂ Q_clear ρ := (hQ_diffOn.analyticOnNhd hUo) ρ hρ_re
  have hev_ρ : (fun z : ℂ => Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) =ᶠ[𝓝 ρ]
      -(_root_.RHTower.zetaResidueUnit * Q_clear) := by
    filter_upwards [hUo.mem_nhds hρ_re] with z hz
    have hid := sub_eq_zero.mp (hEqOn hz)
    simp only [Pi.neg_apply, Pi.mul_apply] at hid ⊢
    linear_combination -hid
  have hord := analyticOrderAt_congr hev_ρ
  have hleft : analyticOrderAt (fun z : ℂ => Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) ρ =
      analyticOrderAt (deriv _root_.RHTower.zetaResidueUnit) ρ := by
    have h := analyticOrderAt_mul (𝕜 := ℂ) hΦa hdZa
    rw [hΦa.analyticOrderAt_eq_zero.mpr hΦ_ne, zero_add] at h
    exact h
  have hright : analyticOrderAt (-(_root_.RHTower.zetaResidueUnit * Q_clear)) ρ =
      analyticOrderAt _root_.RHTower.zetaResidueUnit ρ + analyticOrderAt Q_clear ρ := by
    rw [analyticOrderAt_neg, analyticOrderAt_mul hZa hQa]
  have hstep : analyticOrderAt (deriv _root_.RHTower.zetaResidueUnit) ρ + 1 =
      analyticOrderAt _root_.RHTower.zetaResidueUnit ρ := by
    simpa [hZ0] using hZa.analyticOrderAt_deriv_add_one
  have htop : analyticOrderAt _root_.RHTower.zetaResidueUnit ρ ≠ ⊤ := by
    intro htop_eq
    have hev := analyticOrderAt_eq_top.mp htop_eq
    have hZ_all : AnalyticOnNhd ℂ _root_.RHTower.zetaResidueUnit Set.univ :=
      fun z _ => _root_.RHTower.analyticAt_zetaResidueUnit z
    have h1 := hZ_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev (Set.mem_univ 1)
    simp at h1
  rw [hleft, hright] at hord
  rw [hord] at hstep
  generalize analyticOrderAt _root_.RHTower.zetaResidueUnit ρ = m at hstep htop
  generalize analyticOrderAt Q_clear ρ = q at hstep
  induction m using ENat.recTopCoe with
  | top => exact htop rfl
  | coe m =>
    induction q using ENat.recTopCoe with
    | top => simp at hstep
    | coe q => norm_cast at hstep; omega

/-- **Single-ordinate zero-forcing theorem across `|ρ.im + ω| ≤ 1` (`0 < σ < 1 / 2`, `T = 0`):**
every zero `ρ` of `riemannZeta` with `Re ρ > 1 - α` (`0 < α < 1 / 2`) forces **every** ordinate
`ω ∈ [-ρ.im - 1, -ρ.im + 1]` (so `|ρ.im + ω| ≤ 1`, including `ω = -ρ.im`) to violate
`O(X^{1 - 2σ - α})` decay of `smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X`
across `X ≥ 16`, for **every** `0 < σ < 1 / 2` (with zero blind points). -/
theorem not_smoothedDyadicMode_bound_of_zeta_zero_abs_im_le_one
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0)
    {ω : ℝ} (hω : |ρ.im + ω| ≤ 1) :
    ¬ ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 16 ≤ X →
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α) := by
  rintro ⟨K, hK, hmode⟩
  have hΦ0 := smoothDyadicMellinSymbol_eq_zero_of_modeBound_and_zeta_eq_zero
    hσ0 hσ1 ω hα0 hα_half hK hmode hρ_re hζ
  have him_le : |(ρ - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)).im| ≤ 1 := by
    have him_eq : (ρ - (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I)).im = ρ.im + ω := by
      simp
    rwa [him_eq]
  exact smoothDyadicMellinSymbol_ne_zero_of_abs_im_le_one him_le hΦ0

/-- **Adjacent-integer zero-forcing theorem (`m = ⌊-ρ.im⌋ ∈ ℤ` and `m = ⌊-ρ.im⌋ + 1 ∈ ℤ`):**
every zero `ρ` of `riemannZeta` with `Re ρ > 1 - α` (`0 < α < 1 / 2`) forces **both** adjacent
integer ordinates `m₀ = ⌊-ρ.im⌋` and `m₀ + 1` on `ℤ` to violate `O(X^{1 - 2σ - α})` decay of
`smoothedDyadicVonMangoldtMode (2σ - i m) X - smoothedDyadicSmoothMode (2σ - i m) X` across
`0 < σ < 1 / 2`. -/
theorem not_smoothedDyadicMode_bound_at_floor_and_ceil_of_zeta_zero
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0) :
    let m₀ : ℤ := ⌊-ρ.im⌋
    (¬ ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 16 ≤ X →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m₀ : ℝ) : ℂ) * Complex.I
        ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
          K * (X : ℝ) ^ (1 - 2 * σ - α)) ∧
    (¬ ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 16 ≤ X →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - (((m₀ + 1 : ℤ) : ℝ) : ℂ) * Complex.I
        ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
          K * (X : ℝ) ^ (1 - 2 * σ - α)) := by
  intro m₀
  have hfl_le : (m₀ : ℝ) ≤ -ρ.im := Int.floor_le (-ρ.im)
  have hlt_fl : -ρ.im < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (-ρ.im)
  refine ⟨not_smoothedDyadicMode_bound_of_zeta_zero_abs_im_le_one hσ0 hσ1 hα0 hα_half hρ_re hζ ?_,
    not_smoothedDyadicMode_bound_of_zeta_zero_abs_im_le_one hσ0 hσ1 hα0 hα_half hρ_re hζ ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

/-- **Blind-free discrete `1`-separated integer-lattice `zeroReSup` ruler (`0 < σ < 1 / 2`):**
if for every integer `m ∈ ℤ` there exists `K_m > 0` bounding
`‖smoothedDyadicVonMangoldtMode (2σ - i m) X - smoothedDyadicSmoothMode (2σ - i m) X‖ ≤ K_m X^{1 - 2σ - α}`
across all `X ≥ 16`, then `zeroReSup ≤ 1 - α`. -/
theorem zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hlat : ∀ m : ℤ, ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 16 ≤ X →
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
      ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α)) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  by_contra hgt
  obtain ⟨ρ, hρ_re, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup
    (b := 1 - α) (by linarith) (not_le.mp hgt)
  exact (not_smoothedDyadicMode_bound_at_floor_and_ceil_of_zeta_zero
    hσ0 hσ1 hα0 hα_half hρ_re hζ).1 (hlat ⌊-ρ.im⌋)

/-- **Blind-free discrete `1`-separated integer-lattice `RiemannHypothesis` ruler (`0 < σ < 1 / 2`):**
across **every** `0 < σ < 1 / 2` (including `σ = 1 / 4`), `O_{m, α}(X^{1 - 2σ - α})` decay of
`smoothedDyadicVonMangoldtMode (2σ - i m) X - smoothedDyadicSmoothMode (2σ - i m) X` on the
discrete `1`-separated integer lattice `m ∈ ℤ` across all `0 < α < 1 / 2` implies
`zetaZeroWidth = 0` and `RiemannHypothesis`. -/
theorem riemannHypothesis_of_integerLattice_smoothedDyadicMode_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hlat : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∀ m : ℤ, ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 16 ≤ X →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
        ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
          K * (X : ℝ) ^ (1 - 2 * σ - α)) :
    zetaZeroWidth = 0 ∧ RiemannHypothesis := by
  have hsup_le_half : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    by_contra hgt
    replace hgt : 1 / 2 < _root_.RHTower.zeroReSup := not_le.mp hgt
    set α : ℝ := 1 - (1 / 2 + _root_.RHTower.zeroReSup) / 2
    have hle1 := _root_.RHTower.zeroReSup_le_one
    have hα0 : 0 < α := by dsimp only [α]; linarith
    have hα_half : α < 1 / 2 := by dsimp only [α]; linarith
    have hsup_le := zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
      hσ0 hσ1 hα0 hα_half (hlat α hα0 hα_half)
    dsimp only [α] at hsup_le
    linarith
  have hw0 : zetaZeroWidth = 0 := by
    apply le_antisymm _ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    linarith
  exact ⟨hw0, riemannHypothesis_iff_zetaZeroWidth_eq_zero.mpr hw0⟩

/-! ### Part 3: Sharp `X^α` Multi-Harmonic Bilinear Wavepacket Barrier -/

private lemma smoothDyadicWindow_pos_on_core_band :
    ∃ c_w : ℝ, 0 < c_w ∧
      ∀ y ∈ Set.Icc (25 / 16 : ℝ) (169 / 64 : ℝ), c_w ≤ smoothDyadicWindow y := by
  obtain ⟨_, _, _, _, _, hmono, hanti, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have h_eq : ∀ y : ℝ,
      smoothDyadicWindow y = Real.smoothTransition (y - 1) - Real.smoothTransition (y - 2) :=
    fun y => by
      unfold smoothDyadicWindow GaloisForLFunctions.HTGeometry.smoothWeight
      have h1 : (1 : ℝ)⁻¹ * (y + -1) = y - 1 := by ring
      have h2 : (1 : ℝ)⁻¹ * (y + -2) = y - 2 := by ring
      rw [h1, h2]; ring
  have hlo_pos : 0 < smoothDyadicWindow (25 / 16) := by
    rw [h_eq, Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  have hhi_pos : 0 < smoothDyadicWindow (169 / 64) := by
    rw [h_eq, Real.smoothTransition.one_of_one_le (by norm_num)]
    linarith [Real.smoothTransition.lt_one_of_lt_one (show (169 / 64 : ℝ) - 2 < 1 by norm_num)]
  refine ⟨min (smoothDyadicWindow (25 / 16)) (smoothDyadicWindow (169 / 64)),
    lt_min hlo_pos hhi_pos, fun y hy => ?_⟩
  rcases le_or_gt y 2 with hy2 | hy2
  · exact (min_le_left _ _).trans
      (hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hy.1], hy2⟩ hy.1)
  · exact (min_le_right _ _).trans
      (hanti ⟨le_of_lt hy2, by linarith [hy.2]⟩ ⟨by norm_num, by norm_num⟩ hy.2)

private lemma conj_nat_cpow_bf {m : ℕ} (hm1 : 1 ≤ m) (z : ℂ) :
    starRingEnd ℂ ((m : ℂ) ^ z) = (m : ℂ) ^ (starRingEnd ℂ z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [← Complex.ofReal_natCast,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hm_pos.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

private lemma norm_dirichletSubblock_sigma_kuzminLandau
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {t : ℝ} (ht : t ≠ 0)
    {N a b : ℕ} (hN : 1 ≤ N) (hNa : N ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * N)
    (htN : 3 * |t| ≤ 4 * Real.pi * (N : ℝ)) :
    ‖∑ m ∈ Finset.Ico a b, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * (6 * Real.pi * (N : ℝ) / |t| + 1) * (N : ℝ) ^ (-sigma) := by
  have hpref : ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
      ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (6 * Real.pi * (N : ℝ) / |t| + 1) * (N : ℝ) ^ (-sigma) := by
    intro M hNM hM2N
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have habs : |t| = -t := abs_of_neg hneg
      have hrw :
          (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)) =
            ∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|t| : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1; rw [habs]; push_cast; ring
      rw [hrw]
      exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
        hsigma |t| ht_pos N M hN hNM hM2N htN
    · have habs : |t| = t := abs_of_pos hpos
      have hconj_eq :
          ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)‖ =
            ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|t| : ℝ) : ℂ))‖ := by
        rw [← Complex.norm_conj
          (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)), map_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := le_trans hN (Finset.mem_Ico.mp hm).1
        rw [conj_nat_cpow_bf hm1]
        congr 1
        rw [habs]
        simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj_eq]
      exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
        hsigma |t| ht_pos N M hN hNM hM2N htN
  have hsplit := Finset.sum_Ico_consecutive
    (fun m : ℕ => (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)) hNa hab
  have hsub_eq :
      (∑ m ∈ Finset.Ico a b, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)) =
        (∑ m ∈ Finset.Ico N b, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)) -
          (∑ m ∈ Finset.Ico N a, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I)) := by
    linear_combination hsplit
  rw [hsub_eq]
  have htri := norm_sub_le
    (∑ m ∈ Finset.Ico N b, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I))
    (∑ m ∈ Finset.Ico N a, (m : ℂ) ^ (-(sigma : ℂ) + (t : ℂ) * Complex.I))
  have hb1 := hpref b (le_trans hNa hab) hb
  have ha1 := hpref a hNa (le_trans hab hb)
  linarith only [htri, hb1, ha1]

private def symHarmonicSet (M : ℕ) : Finset ℤ :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0

private lemma card_symHarmonicSet (M : ℕ) : (symHarmonicSet M).card = 2 * M := by
  unfold symHarmonicSet
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  omega

private lemma cos_sum_eq_half_symHarmonicSet
    {M R₀ m : ℕ} (hm1 : 1 ≤ m) :
    (((∑ r ∈ Finset.Icc 1 M,
        Real.cos ((r : ℝ) * (R₀ : ℝ) * Real.log (m : ℝ))) : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        ∑ k ∈ symHarmonicSet M,
          (m : ℂ) ^ ((((k : ℝ) * (R₀ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let pos_set : Finset ℤ := (Finset.Icc 1 M).image (fun r : ℕ => (r : ℤ))
  let neg_set : Finset ℤ := (Finset.Icc 1 M).image (fun r : ℕ => -(r : ℤ))
  have hdisj : Disjoint pos_set neg_set := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hk1
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hk2
    have h1 := (Finset.mem_Icc.mp hr₁).1
    have h2 := (Finset.mem_Icc.mp hr₂).1
    omega
  have hunion : pos_set ∪ neg_set = symHarmonicSet M := by
    ext k
    simp only [Finset.mem_union, pos_set, neg_set, symHarmonicSet, Finset.mem_image,
      Finset.mem_erase, Finset.mem_Icc]
    constructor
    · rintro (⟨r, ⟨hr1, hrM⟩, rfl⟩ | ⟨r, ⟨hr1, hrM⟩, rfl⟩) <;> omega
    · rintro ⟨hk0, hk_lo, hk_hi⟩
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · exact Or.inr ⟨(-k).natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun r₁ _ r₂ _ h => by omega),
    Finset.sum_image (fun r₁ _ r₂ _ h => by omega),
    ← Finset.sum_add_distrib, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  set t : ℝ := (r : ℝ) * (R₀ : ℝ)
  have hp : (((r : ℤ) : ℝ) * (R₀ : ℝ)) = t := by dsimp only [t]; push_cast; rfl
  have hn : (((-(r : ℤ) : ℤ) : ℝ) * (R₀ : ℝ)) = -t := by dsimp only [t]; push_cast; ring
  rw [hp, hn, Complex.cpow_def_of_ne_zero hmc_ne, Complex.cpow_def_of_ne_zero hmc_ne,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le]
  have ha1 : (Real.log (m : ℝ) : ℂ) * ((t : ℂ) * Complex.I) =
      ((t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have ha2 : (Real.log (m : ℝ) : ℂ) * (((-t : ℝ) : ℂ) * Complex.I) =
      ((-(t * Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private lemma sum_inv_abs_shift_symHarmonicSet_le
    {M X : ℕ} (hX2 : 2 ≤ X) (hMX : M ≤ X) (k₀ : ℤ) (hk₀ : |k₀| ≤ (M : ℤ)) :
    (∑ k ∈ (symHarmonicSet M).erase (-k₀), (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) ≤
      4 * Real.log (4 * (X : ℝ)) := by
  let S_all := (symHarmonicSet M).erase (-k₀)
  let S_pos := S_all.filter (fun k : ℤ => 0 < k + k₀)
  let S_neg := S_all.filter (fun k : ℤ => k + k₀ ≤ 0)
  have hsplit :
      (∑ k ∈ S_all, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) =
        (∑ k ∈ S_pos, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) +
          (∑ k ∈ S_neg, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) :=
    (Finset.sum_filter_add_sum_filter_not S_all (fun k : ℤ => 0 < k + k₀) _).symm.trans
      (by congr 2; ext k; simp only [S_neg, Finset.mem_filter, not_lt])
  rw [hsplit]
  have hbounds : ∀ k ∈ S_all, k + k₀ ≠ 0 ∧ |(k + k₀ : ℤ)| ≤ (2 * M : ℤ) := by
    intro k hk
    have hne : k ≠ -k₀ := (Finset.mem_erase.mp hk).1
    have hmem := (Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2)
    have h1 := abs_le.mp hk₀
    exact ⟨by omega, abs_le.mpr ⟨by omega, by omega⟩⟩
  have hpos_le :
      (∑ k ∈ S_pos, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) ≤ _root_.RHTower.Sieve.invSum (2 * X) := by
    let φ_p : ℤ → ℕ := fun k => (k + k₀).natAbs
    have hinj : Set.InjOn φ_p (S_pos : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : 0 < k₁ + k₀ := (Finset.mem_filter.mp hk₁).2
      have h2 : 0 < k₂ + k₀ := (Finset.mem_filter.mp hk₂).2
      dsimp only [φ_p] at heq
      omega
    have hsub : S_pos.image φ_p ⊆ Finset.Icc 1 (2 * X) := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hpos : 0 < k + k₀ := (Finset.mem_filter.mp hk).2
      have hhi := (hbounds k (Finset.mem_filter.mp hk).1).2
      have h1 := abs_le.mp hhi
      exact Finset.mem_Icc.mpr ⟨by dsimp only [φ_p]; omega, by dsimp only [φ_p]; omega⟩
    have hrw :
        (∑ k ∈ S_pos, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) =
          ∑ d ∈ S_pos.image φ_p, (1 : ℝ) / (d : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpos : 0 < k + k₀ := (Finset.mem_filter.mp hk).2
      have heq_cast : ((φ_p k : ℕ) : ℝ) = |((k + k₀ : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast]
        congr 1; dsimp only [φ_p]; omega
      rw [heq_cast]
    rw [hrw]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hneg_le :
      (∑ k ∈ S_neg, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) ≤ _root_.RHTower.Sieve.invSum (2 * X) := by
    let φ_n : ℤ → ℕ := fun k => (-(k + k₀)).natAbs
    have hinj : Set.InjOn φ_n (S_neg : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ + k₀ ≤ 0 := (Finset.mem_filter.mp hk₁).2
      have h2 : k₂ + k₀ ≤ 0 := (Finset.mem_filter.mp hk₂).2
      dsimp only [φ_n] at heq
      omega
    have hsub : S_neg.image φ_n ⊆ Finset.Icc 1 (2 * X) := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hle0 : k + k₀ ≤ 0 := (Finset.mem_filter.mp hk).2
      obtain ⟨hne0, hhi⟩ := hbounds k (Finset.mem_filter.mp hk).1
      have h1 := abs_le.mp hhi
      exact Finset.mem_Icc.mpr ⟨by dsimp only [φ_n]; omega, by dsimp only [φ_n]; omega⟩
    have hrw :
        (∑ k ∈ S_neg, (1 : ℝ) / |((k + k₀ : ℤ) : ℝ)|) =
          ∑ d ∈ S_neg.image φ_n, (1 : ℝ) / (d : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle0 : k + k₀ ≤ 0 := (Finset.mem_filter.mp hk).2
      have heq_cast : ((φ_n k : ℕ) : ℝ) = |((k + k₀ : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_natCast]
        congr 1; dsimp only [φ_n]; omega
      rw [heq_cast]
    rw [hrw]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hinv := invSum_two_mul_le_two_mul_log_four_mul hX2
  linarith only [hpos_le, hneg_le, hinv]

private lemma mellin_line_one_tail_le_bf (m : ℕ) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {T_P : ℝ}, 1 ≤ T_P →
        (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) ≤
        C_t / T_P ^ m := by
  obtain ⟨C_m, hCm_pos, hbd⟩ := exists_bound_smoothDyadicMellinSymbol_strip
    (m + 1) (c₀ := 1) (c₁ := 1) zero_lt_one le_rfl
  set I_sq : ℝ := ∫ η : ℝ, (1 + η ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun _ => by positivity
  refine ⟨C_m * (I_sq + 1), by positivity, fun {T_P} hTP1 => ?_⟩
  have hTP_pos : 0 < T_P := lt_of_lt_of_le zero_lt_one hTP1
  have hint_sym : Integrable
      (fun η : ℝ => ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) :=
    (integrable_smoothDyadicMellinSymbol_line zero_lt_one).norm
  have hint_dom : IntegrableOn
      (fun η : ℝ => (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹) ((Set.Icc (-T_P) T_P)ᶜ) :=
    (integrable_inv_one_add_sq.const_mul (C_m / T_P ^ m)).integrableOn
  have hpt : ∀ η ∈ (Set.Icc (-T_P) T_P)ᶜ,
      ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by
    intro η hη
    have h_abs : T_P < |η| := by
      by_contra hle; exact hη (abs_le.mp (not_lt.mp hle))
    have h1 : T_P ^ m ≤ (1 + |η|) ^ m := pow_le_pow_left₀ hTP_pos.le (by linarith) m
    have h2 : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
      have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      nlinarith only [this, abs_nonneg η]
    have hprod : T_P ^ m * (1 + η ^ 2) ≤ (1 + |η|) ^ (m + 2) := by
      rw [pow_add]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
        ≤ C_m / (1 + |η|) ^ (m + 2) := hbd 1 ⟨le_rfl, le_rfl⟩ η
      _ ≤ C_m / (T_P ^ m * (1 + η ^ 2)) :=
          div_le_div_of_nonneg_left hCm_pos.le (by positivity) hprod
      _ = (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hm := MeasureTheory.setIntegral_mono_on
    hint_sym.integrableOn hint_dom measurableSet_Icc.compl hpt
  calc (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖)
      ≤ ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := hm
    _ = (C_m / T_P ^ m) * ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (1 + η ^ 2)⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (C_m / T_P ^ m) * I_sq :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
            (Eventually.of_forall fun _ => by positivity))
          (by positivity)
    _ ≤ C_m * (I_sq + 1) / T_P ^ m := by
        calc (C_m / T_P ^ m) * I_sq ≤ (C_m / T_P ^ m) * (I_sq + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = C_m * (I_sq + 1) / T_P ^ m := by ring

private lemma nat_mul_cpow_bf {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [← Complex.ofReal_natCast, Nat.cast_mul, ofReal_mul_cpow_bf ha_pos hb_pos z,
    Complex.ofReal_natCast, Complex.ofReal_natCast]

/-- **Sharp `X^α` multi-harmonic bilinear wavepacket barrier (`0 < σ < 1 / 2`, `0 < α < 1 / 2`, `α < θ ≤ 1`):**
for every `K > 0`, there exist `c_K > 0` and `X₀ ≥ 16` such that for every integer `X ≥ X₀`,
there exist a dyadic exponent `j_X : ℕ` (`M_X = 2 ^ j_X`, `1 ≤ M_X ≤ 3 X`, `X < 4 M_X ^ 2`,
`M_X ^ 2 < 3 X`), a sub-block `I_X ⊆ Finset.Ico M_X (2 * M_X)`, real block factors
`f₁ f₂ : ℕ → ℝ` satisfying `∑ b ∈ I_X, |f_i b| ≤ 16 (log(4 X))^2 M_X` and
`∑ b ∈ I_X, (f_i b)^2 ≤ 256 (log(4 X))^3 M_X`, and a `1`-separated finite set `W_X ⊆ [0, X^θ]`
of cardinality `W_X.card ≥ c_K X^α` forcing
`K X^{1 - 2σ - α} ≤ ‖∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X, f₁(m₁) f₂(m₂) w₀(m₁ m₂ / X) (m₁ m₂)^{-(2σ - iω)}‖`
at every `ω ∈ W_X`. -/
theorem exists_smoothedBox2_largeValues_wavepacket_barrier
    {σ α θ K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hαθ : α < θ) (_hθ1 : θ ≤ 1) (hK : 0 < K) :
    ∃ (c_K : ℝ) (X₀ : ℕ), 0 < c_K ∧ 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        ∃ (j_X : ℕ) (I_X : Finset ℕ) (f₁ f₂ : ℕ → ℝ) (W_X : Finset ℝ),
          let M_X : ℕ := 2 ^ j_X
          1 ≤ M_X ∧ M_X ≤ 3 * X ∧ X < 4 * M_X ^ 2 ∧ M_X ^ 2 < 3 * X ∧
          I_X ⊆ Finset.Ico M_X (2 * M_X) ∧
          (∑ b ∈ I_X, |f₁ b|) ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M_X : ℝ) ∧
          (∑ b ∈ I_X, (f₁ b) ^ 2) ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M_X : ℝ) ∧
          (∑ b ∈ I_X, |f₂ b|) ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M_X : ℝ) ∧
          (∑ b ∈ I_X, (f₂ b) ^ 2) ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M_X : ℝ) ∧
          (∀ ω ∈ W_X, 0 ≤ ω ∧ ω ≤ (X : ℝ) ^ θ) ∧
          (∀ ω₁ ∈ W_X, ∀ ω₂ ∈ W_X, ω₁ ≠ ω₂ → (1 : ℝ) ≤ |ω₁ - ω₂|) ∧
          c_K * (X : ℝ) ^ α ≤ (W_X.card : ℝ) ∧
          (∀ ω ∈ W_X,
            let s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
            K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
              ‖∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X,
                (((f₁ m₁ * f₂ m₂ : ℝ)) : ℂ) *
                  ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                  ((m₁ * m₂ : ℕ) : ℂ) ^ (-s)‖) := by
  set δ : ℝ := min (θ - α) (1 / 2 - α) / 2
  have hδ0 : 0 < δ := half_pos (lt_min (sub_pos.mpr hαθ) (sub_pos.mpr hα_half))
  have hα2δ_θ : α + 2 * δ ≤ θ := by
    have : 2 * δ ≤ θ - α := by dsimp only [δ]; linarith [min_le_left (θ - α) (1 / 2 - α)]
    linarith
  have hα2δ_half : α + 2 * δ ≤ 1 / 2 := by
    have : 2 * δ ≤ 1 / 2 - α := by dsimp only [δ]; linarith [min_le_right (θ - α) (1 / 2 - α)]
    linarith
  obtain ⟨c_w, hcw_pos, hcw_bd⟩ := smoothDyadicWindow_pos_on_core_band
  set c_step : ℝ := min 1 (c_w / (16384 * K))
  have hc_step_pos : 0 < c_step := lt_min zero_lt_one (by positivity)
  have hc_step_le1 : c_step ≤ 1 := min_le_left _ _
  have hc_step_K : 16384 * K * c_step ≤ c_w := by
    have h : c_step ≤ c_w / (16384 * K) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp h
  set c_K : ℝ := c_step / 2
  have hc_K_pos : 0 < c_K := half_pos hc_step_pos
  set m_ord : ℕ := ⌊2 / δ⌋₊ + 2
  have hm_ord_δ : 2 < (m_ord : ℝ) * δ := by
    have hlt : 2 / δ < (m_ord : ℝ) := by
      dsimp only [m_ord]; push_cast
      linarith [Nat.lt_floor_add_one (2 / δ)]
    exact (div_lt_iff₀ hδ0).mp hlt
  obtain ⟨C_t, hCt_pos, htail_bd⟩ := mellin_line_one_tail_le_bf m_ord
  let Φ₁ : ℝ → ℂ := fun η => smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)
  have hΦ₁_int : Integrable (fun η : ℝ => ‖Φ₁ η‖) :=
    (integrable_smoothDyadicMellinSymbol_line zero_lt_one).norm
  set I_Φ : ℝ := ∫ η : ℝ, ‖Φ₁ η‖
  have hIΦ_nn : 0 ≤ I_Φ := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  set ε_tar : ℝ := min 1 ((2 * Real.pi * c_K * K) / (3 * (I_Φ + 1)))
  have hε_tar_pos : 0 < ε_tar := lt_min zero_lt_one (by positivity)
  -- Asymptotic threshold `X₀` via `Filter.Eventually` along `atTop`:
  have hev_all : ∀ᶠ X : ℕ in atTop,
      1024 ≤ X ∧
      (2 : ℝ) ≤ c_step * (X : ℝ) ^ α ∧
      (9 : ℝ) ≤ (X : ℝ) ^ δ ∧
      ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) +
        8 * (X : ℝ) ^ (-(1 / 2 - α)) ≤ ε_tar ∧
      (5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi)) * (X : ℝ) ^ (-(2 - 2 * α)) ≤ K := by
    have hev1 : ∀ᶠ X : ℕ in atTop, 1024 ≤ X := eventually_ge_atTop 1024
    have hev2 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ c_step * (X : ℝ) ^ α :=
      ((((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hc_step_pos).eventually_ge_atTop 2)
    have hev3 : ∀ᶠ X : ℕ in atTop, (9 : ℝ) ≤ (X : ℝ) ^ δ :=
      (((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 9)
    have hev4 : ∀ᶠ X : ℕ in atTop,
        ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) +
          8 * (X : ℝ) ^ (-(1 / 2 - α)) ≤ ε_tar := by
      have ht1 : Tendsto (fun X : ℕ =>
          ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_rpow_neg_atTop (half_pos hδ0)).comp tendsto_natCast_atTop_atTop).const_mul
            ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2))
      have ht2 : Tendsto (fun X : ℕ => 8 * (X : ℝ) ^ (-(1 / 2 - α))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - α)).comp
            tendsto_natCast_atTop_atTop).const_mul 8
      have hsum0 : Tendsto (fun X : ℕ =>
          ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) +
            8 * (X : ℝ) ^ (-(1 / 2 - α))) atTop (𝓝 0) := by
        simpa only [add_zero] using ht1.add ht2
      exact (hsum0.eventually (ge_mem_nhds hε_tar_pos))
    have hev5 : ∀ᶠ X : ℕ in atTop,
        (5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi)) * (X : ℝ) ^ (-(2 - 2 * α)) ≤ K := by
      have ht5 : Tendsto (fun X : ℕ =>
          (5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi)) * (X : ℝ) ^ (-(2 - 2 * α)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * α)).comp
            tendsto_natCast_atTop_atTop).const_mul
            (5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi))
      exact ht5.eventually (ge_mem_nhds hK)
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X_raw, hX_raw⟩ := Filter.eventually_atTop.mp hev_all
  set X₀ : ℕ := max X_raw 16
  refine ⟨c_K, X₀, hc_K_pos, le_max_right _ _, fun X hXX₀ => ?_⟩
  obtain ⟨hX1024, hcXα_ge2, hXδ_ge9, hε_raw_le, htail_raw_le⟩ :=
    hX_raw X (le_trans (le_max_left _ _) hXX₀)
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hsqrt_ge32 : (32 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (1024 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX1024
    linarith
  have hsqrt_pos : 0 < Real.sqrt (X : ℝ) := lt_of_lt_of_le (by norm_num) hsqrt_ge32
  have hsq_sqrt : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt hX_pos.le
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      have he1 := Real.exp_one_lt_d9
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hX_r : (1024 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX1024
      nlinarith only [he1, h1, hX_r, Real.exp_pos 1]
    have hl := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at hl
  have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) := by linarith
  -- Construct `j_X`, `M_X`, and `I_X = Finset.Ico a_X b_X`:
  set N_hi : ℕ := ⌊(3 / 2 : ℝ) * Real.sqrt (X : ℝ)⌋₊
  have hNhi_ge48 : 48 ≤ N_hi :=
    (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  set j_X : ℕ := Nat.log 2 N_hi
  set M_X : ℕ := 2 ^ j_X
  have hMX_ge1 : 1 ≤ M_X := Nat.one_le_pow j_X 2 (by omega)
  have hMX_pos : (0 : ℝ) < (M_X : ℝ) := Nat.cast_pos.mpr hMX_ge1
  have hMX_le_Nhi : M_X ≤ N_hi := Nat.pow_log_le_self 2 (by omega)
  have hNhi_lt_2MX : N_hi < 2 * M_X := by
    have hlt := Nat.lt_pow_succ_log_self one_lt_two N_hi
    rwa [pow_succ'] at hlt
  have hMX_hi : (M_X : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (X : ℝ) :=
    (Nat.cast_le.mpr hMX_le_Nhi).trans (Nat.floor_le (by positivity))
  have hMX_lo : (3 / 4 : ℝ) * Real.sqrt (X : ℝ) < (M_X : ℝ) := by
    have h1 : (N_hi : ℝ) + 1 ≤ 2 * (M_X : ℝ) := by
      have : N_hi + 1 ≤ 2 * M_X := by omega
      exact_mod_cast this
    have h2 : (3 / 2 : ℝ) * Real.sqrt (X : ℝ) < (N_hi : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hMX_le_3X : M_X ≤ 3 * X := by
    have hsqrt_le_X : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      nlinarith only [hsq_sqrt, hsqrt_ge32]
    have hr : (M_X : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hr
  have hX_lt_4MX2 : X < 4 * M_X ^ 2 := by
    have hr : (X : ℝ) < ((4 * M_X ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hMX_lo, hsq_sqrt, hsqrt_pos]
    exact Nat.cast_lt.mp hr
  have hMX2_lt_3X : M_X ^ 2 < 3 * X := by
    have hr : ((M_X ^ 2 : ℕ) : ℝ) < ((3 * X : ℕ) : ℝ) := by
      push_cast; nlinarith only [hMX_hi, hMX_pos, hsq_sqrt, hX_pos]
    exact Nat.cast_lt.mp hr
  set a_X : ℕ := max M_X (⌊(5 / 4 : ℝ) * Real.sqrt (X : ℝ)⌋₊ + 1)
  set b_X : ℕ := min (2 * M_X) ⌊(13 / 8 : ℝ) * Real.sqrt (X : ℝ)⌋₊
  set I_X : Finset ℕ := Finset.Ico a_X b_X
  have haX_ge_MX : M_X ≤ a_X := le_max_left _ _
  have hbX_le_2MX : b_X ≤ 2 * M_X := min_le_left _ _
  have haX_hi : (a_X : ℝ) ≤ max (M_X : ℝ) ((5 / 4 : ℝ) * Real.sqrt (X : ℝ) + 1) := by
    dsimp only [a_X]; rw [Nat.cast_max]; push_cast
    exact max_le_max_left _ (by linarith [Nat.floor_le (by positivity : 0 ≤ (5 / 4 : ℝ) * Real.sqrt (X : ℝ))])
  have hbX_lo : min (2 * (M_X : ℝ)) ((13 / 8 : ℝ) * Real.sqrt (X : ℝ) - 1) ≤ (b_X : ℝ) := by
    dsimp only [b_X]; rw [Nat.cast_min]; push_cast
    exact min_le_min_left _ (by linarith [Nat.lt_floor_add_one ((13 / 8 : ℝ) * Real.sqrt (X : ℝ))])
  have hba_diff : (1 / 16 : ℝ) * Real.sqrt (X : ℝ) ≤ (b_X : ℝ) - (a_X : ℝ) := by
    have hmin_ge :
        (1 / 16 : ℝ) * Real.sqrt (X : ℝ) +
          max (M_X : ℝ) ((5 / 4 : ℝ) * Real.sqrt (X : ℝ) + 1) ≤
        min (2 * (M_X : ℝ)) ((13 / 8 : ℝ) * Real.sqrt (X : ℝ) - 1) := by
      refine le_min ?_ ?_
      · rw [add_comm, ← le_sub_iff_add_le']
        refine max_le (by linarith) (by linarith)
      · rw [add_comm, ← le_sub_iff_add_le']
        refine max_le (by linarith) (by linarith)
    linarith only [haX_hi, hbX_lo, hmin_ge]
  have hab_le : a_X ≤ b_X := by
    have : (a_X : ℝ) ≤ (b_X : ℝ) := by linarith [hba_diff, hsqrt_pos]
    exact Nat.cast_le.mp this
  have hIX_sub : I_X ⊆ Finset.Ico M_X (2 * M_X) :=
    Finset.Ico_subset_Ico haX_ge_MX hbX_le_2MX
  have hIX_card_lo : (1 / 16 : ℝ) * Real.sqrt (X : ℝ) ≤ (I_X.card : ℝ) := by
    dsimp only [I_X]
    rw [Nat.card_Ico, Nat.cast_sub hab_le]
    exact hba_diff
  have hIX_card_hi : (I_X.card : ℝ) ≤ (M_X : ℝ) := by
    have : I_X.card ≤ M_X := by
      dsimp only [I_X]; rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hIX_band : ∀ m₁ ∈ I_X, ∀ m₂ ∈ I_X,
      (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) ∈ Set.Icc (25 / 16 : ℝ) (169 / 64 : ℝ) := by
    have hm_bounds : ∀ m ∈ I_X,
        (5 / 4 : ℝ) * Real.sqrt (X : ℝ) ≤ (m : ℝ) ∧
          (m : ℝ) ≤ (13 / 8 : ℝ) * Real.sqrt (X : ℝ) := by
      intro m hm
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
      have h1 : ⌊(5 / 4 : ℝ) * Real.sqrt (X : ℝ)⌋₊ + 1 ≤ m :=
        le_trans (le_max_right _ _) hm_lo
      have h2 : m ≤ ⌊(13 / 8 : ℝ) * Real.sqrt (X : ℝ)⌋₊ :=
        (le_of_lt hm_hi).trans (min_le_right _ _)
      refine ⟨?_, (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))⟩
      have h1_r : (⌊(5 / 4 : ℝ) * Real.sqrt (X : ℝ)⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one ((5 / 4 : ℝ) * Real.sqrt (X : ℝ))]
    intro m₁ hm₁ m₂ hm₂
    obtain ⟨h1_lo, h1_hi⟩ := hm_bounds m₁ hm₁
    obtain ⟨h2_lo, h2_hi⟩ := hm_bounds m₂ hm₂
    rw [Set.mem_Icc, le_div_iff₀ hX_pos, div_le_iff₀ hX_pos, Nat.cast_mul]
    refine ⟨?_, ?_⟩
    · calc (25 / 16 : ℝ) * (X : ℝ)
          = ((5 / 4 : ℝ) * Real.sqrt (X : ℝ)) * ((5 / 4 : ℝ) * Real.sqrt (X : ℝ)) := by
            nlinarith only [hsq_sqrt]
        _ ≤ (m₁ : ℝ) * (m₂ : ℝ) := mul_le_mul h1_lo h2_lo (by positivity) (by linarith)
    · calc (m₁ : ℝ) * (m₂ : ℝ)
          ≤ ((13 / 8 : ℝ) * Real.sqrt (X : ℝ)) * ((13 / 8 : ℝ) * Real.sqrt (X : ℝ)) :=
            mul_le_mul h1_hi h2_hi (by linarith) (by positivity)
        _ = (169 / 64 : ℝ) * (X : ℝ) := by nlinarith only [hsq_sqrt]
  -- Construct `M`, `R₀`, `W_X`, and `f_X`:
  set M : ℕ := ⌊c_step * (X : ℝ) ^ α⌋₊
  have hM_ge2 : 2 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hcXα_ge2
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM_hi : (M : ℝ) ≤ c_step * (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hM_le_Xα : (M : ℝ) ≤ (X : ℝ) ^ α :=
    hM_hi.trans (mul_le_of_le_one_left (Real.rpow_nonneg hX_pos.le _) hc_step_le1)
  have hM_le_X : M ≤ X := by
    have hr : (M : ℝ) ≤ (X : ℝ) :=
      hM_le_Xα.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith : α ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact Nat.cast_le.mp hr
  have hM_lo : c_K * (X : ℝ) ^ α ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c_step * (X : ℝ) ^ α)
    dsimp only [c_K]
    linarith only [hlt, hcXα_ge2]
  set R₀ : ℕ := ⌊(X : ℝ) ^ δ⌋₊ + 1
  have hR₀_ge2 : 2 ≤ R₀ := by dsimp only [R₀]; omega
  have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀_lo : (X : ℝ) ^ δ < (R₀ : ℝ) := by
    dsimp only [R₀]; push_cast; exact Nat.lt_floor_add_one _
  have hR₀_hi : (R₀ : ℝ) ≤ 2 * (X : ℝ) ^ δ := by
    have hfl : (⌊(X : ℝ) ^ δ⌋₊ : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (by positivity)
    dsimp only [R₀]; push_cast
    linarith only [hfl, hXδ_ge9]
  set W_X : Finset ℝ := (Finset.Icc 1 M).image (fun r : ℕ => (r : ℝ) * (R₀ : ℝ))
  have hW_card : c_K * (X : ℝ) ^ α ≤ (W_X.card : ℝ) := by
    have hinj : Set.InjOn (fun r : ℕ => (r : ℝ) * (R₀ : ℝ)) (Finset.Icc 1 M : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      exact Nat.cast_injective (mul_right_cancel₀ hR₀_pos.ne' heq)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, show M + 1 - 1 = M by omega]
    exact hM_lo
  have hW_range : ∀ ω ∈ W_X, 0 ≤ ω ∧ ω ≤ (X : ℝ) ^ θ := by
    intro ω hω
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hω
    have hrM : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hr).2
    refine ⟨by positivity, ?_⟩
    calc (r : ℝ) * (R₀ : ℝ)
        ≤ (M : ℝ) * (R₀ : ℝ) := mul_le_mul_of_nonneg_right hrM hR₀_pos.le
      _ ≤ (X : ℝ) ^ α * (2 * (X : ℝ) ^ δ) :=
          mul_le_mul hM_le_Xα hR₀_hi hR₀_pos.le (Real.rpow_nonneg hX_pos.le _)
      _ ≤ (X : ℝ) ^ α * ((X : ℝ) ^ δ * (X : ℝ) ^ δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX_pos.le _)
          nlinarith only [hXδ_ge9]
      _ = (X : ℝ) ^ (α + 2 * δ) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ (X : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hX_ge1 hα2δ_θ
  have hW_sep : ∀ ω₁ ∈ W_X, ∀ ω₂ ∈ W_X, ω₁ ≠ ω₂ → (1 : ℝ) ≤ |ω₁ - ω₂| := by
    intro ω₁ hω₁ ω₂ hω₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hω₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hω₂
    have hr_ne : r₁ ≠ r₂ := fun h => hne (by rw [h])
    have hr_diff : (1 : ℝ) ≤ |(r₁ : ℝ) - (r₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hR₀_ge1 : (1 : ℝ) ≤ (R₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
    rw [← sub_mul, abs_mul, abs_of_pos hR₀_pos]
    nlinarith only [hr_diff, hR₀_ge1]
  -- Define `f_X` and verify the `L²` and `L¹` bounds:
  let S_cos : ℕ → ℝ := fun m =>
    ∑ r ∈ Finset.Icc 1 M, Real.cos ((r : ℝ) * (R₀ : ℝ) * Real.log (m : ℝ))
  let f_X : ℕ → ℝ := fun m =>
    ((m : ℝ) / (M_X : ℝ)) ^ (2 * σ) * (1 / Real.sqrt (M : ℝ)) * S_cos m
  -- Kuzmin–Landau frequency bound `9 * M * R₀ ≤ 4 * π * M_X`:
  have hKL_freq_9 : 9 * (M : ℝ) * (R₀ : ℝ) ≤ 4 * Real.pi * (M_X : ℝ) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hMR_le : 9 * (M : ℝ) * (R₀ : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc 9 * (M : ℝ) * (R₀ : ℝ)
          ≤ 9 * (X : ℝ) ^ α * (2 * (X : ℝ) ^ δ) := by
            have := mul_le_mul hM_le_Xα hR₀_hi hR₀_pos.le (Real.rpow_nonneg hX_pos.le _)
            linarith
        _ = 2 * ((X : ℝ) ^ α * (9 * (X : ℝ) ^ δ)) := by ring
        _ ≤ 2 * ((X : ℝ) ^ α * ((X : ℝ) ^ δ * (X : ℝ) ^ δ)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hX_pos.le _)) zero_le_two
            nlinarith only [hXδ_ge9]
        _ = 2 * (X : ℝ) ^ (α + 2 * δ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 2; ring
        _ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 hα2δ_half) zero_le_two
    have hsqrt_eq : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
    rw [hsqrt_eq] at hMR_le
    nlinarith only [hMR_le, hMX_lo, hpi3, hsqrt_pos]
  have hf_l2 : (∑ b ∈ I_X, (f_X b) ^ 2) ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M_X : ℝ) := by
    -- Pointwise `0 ≤ (b / M_X)^{2σ} ≤ 2` on `I_X ⊆ Ico M_X (2 * M_X)`:
    have hpt_sq : ∀ b ∈ I_X, (f_X b) ^ 2 ≤ (4 / (M : ℝ)) * (S_cos b) ^ 2 := by
      intro b hb
      obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hIX_sub hb)
      have hb_nn : 0 ≤ (b : ℝ) / (M_X : ℝ) := by positivity
      have hb_le2 : (b : ℝ) / (M_X : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hMX_pos]
        have : b ≤ 2 * M_X := le_of_lt hb_hi
        exact_mod_cast this
      have hpow_le2 : ((b : ℝ) / (M_X : ℝ)) ^ (2 * σ) ≤ 2 := by
        calc ((b : ℝ) / (M_X : ℝ)) ^ (2 * σ)
            ≤ (2 : ℝ) ^ (2 * σ) := Real.rpow_le_rpow hb_nn hb_le2 (by positivity)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      have hpow_nn : 0 ≤ ((b : ℝ) / (M_X : ℝ)) ^ (2 * σ) := Real.rpow_nonneg hb_nn _
      have hpow_sq : (((b : ℝ) / (M_X : ℝ)) ^ (2 * σ)) ^ 2 ≤ 4 := by
        nlinarith only [hpow_nn, hpow_le2]
      have hsqrt_M : (1 / Real.sqrt (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt hM_pos.le]
      dsimp only [f_X]
      calc (((b : ℝ) / (M_X : ℝ)) ^ (2 * σ) * (1 / Real.sqrt (M : ℝ)) * S_cos b) ^ 2
          = (((b : ℝ) / (M_X : ℝ)) ^ (2 * σ)) ^ 2 * ((1 / Real.sqrt (M : ℝ)) ^ 2 * (S_cos b) ^ 2) := by
            ring
        _ ≤ 4 * ((1 / (M : ℝ)) * (S_cos b) ^ 2) := by
            rw [hsqrt_M]
            exact mul_le_mul_of_nonneg_right hpow_sq (by positivity)
        _ = (4 / (M : ℝ)) * (S_cos b) ^ 2 := by ring
    -- Expand `4 * ∑_{b ∈ I_X} (S_cos b)^2` into symmetric harmonic pairs `(k₁, k₂)`:
    have hcos_sq_expand :
        4 * (∑ b ∈ I_X, (S_cos b) ^ 2) ≤
          ∑ k₁ ∈ symHarmonicSet M, ∑ k₂ ∈ symHarmonicSet M,
            ‖∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I)‖ := by
      have hid_c :
          (((4 * ∑ b ∈ I_X, (S_cos b) ^ 2 : ℝ)) : ℂ) =
            ∑ k₁ ∈ symHarmonicSet M, ∑ k₂ ∈ symHarmonicSet M,
              ∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I) := by
        have hpt_c : ∀ b ∈ I_X,
            (((4 * (S_cos b) ^ 2 : ℝ)) : ℂ) =
              ∑ k₁ ∈ symHarmonicSet M, ∑ k₂ ∈ symHarmonicSet M,
                (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I) := by
          intro b hb
          have hb1 : 1 ≤ b := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hb)).1
          have hbc_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcs := cos_sum_eq_half_symHarmonicSet (M := M) (R₀ := R₀) hb1
          have h2cs : ((2 * S_cos b : ℝ) : ℂ) =
              ∑ k ∈ symHarmonicSet M, (b : ℂ) ^ ((((k : ℝ) * (R₀ : ℝ) : ℝ) : ℂ) * Complex.I) := by
            have : (2 : ℂ) * ((S_cos b : ℝ) : ℂ) = _ := by
              dsimp only [S_cos]; rw [hcs]; ring
            simpa [Complex.ofReal_mul] using this
          have hconj_2cs : ((2 * S_cos b : ℝ) : ℂ) =
              ∑ k ∈ symHarmonicSet M,
                (b : ℂ) ^ ((((-(k : ℝ)) * (R₀ : ℝ) : ℝ) : ℂ) * Complex.I) := by
            have hc := congrArg (starRingEnd ℂ) h2cs
            rw [Complex.conj_ofReal, map_sum] at hc
            rw [hc]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [conj_nat_cpow_bf hb1]
            congr 1; simp; ring
          have hsq4 : (((4 * (S_cos b) ^ 2 : ℝ)) : ℂ) =
              ((2 * S_cos b : ℝ) : ℂ) * ((2 * S_cos b : ℝ) : ℂ) := by
            push_cast; ring
          rw [hsq4]
          nth_rw 1 [h2cs]
          rw [hconj_2cs, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [← Complex.cpow_add _ _ hbc_ne]
          congr 1; push_cast; ring
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_congr rfl hpt_c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
      have hnorm_lhs :
          4 * (∑ b ∈ I_X, (S_cos b) ^ 2) = ‖(((4 * ∑ b ∈ I_X, (S_cos b) ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      rw [hnorm_lhs, hid_c]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ _ => norm_sum_le _ _)
    -- Bound the inner `k₂`-sum for each `k₁ ∈ symHarmonicSet M`:
    have hrow_le : ∀ k₁ ∈ symHarmonicSet M,
        (∑ k₂ ∈ symHarmonicSet M,
          ‖∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I)‖) ≤
        (M_X : ℝ) + 48 * Real.pi * Real.log (4 * (X : ℝ)) * (M_X : ℝ) + 4 * (M : ℝ) := by
      intro k₁ hk₁
      rw [← Finset.add_sum_erase _ _ hk₁]
      have hdiag :
          ‖∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₁ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I)‖ ≤ (M_X : ℝ) := by
        simp only [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.cpow_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
        exact hIX_card_hi
      -- Reindex `k₂ ∈ (symHarmonicSet M).erase k₁` to `-k₂ ∈ (symHarmonicSet M).erase (-k₁)`:
      have hoff_pt : ∀ k₂ ∈ (symHarmonicSet M).erase k₁,
          ‖∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I)‖ ≤
            12 * Real.pi * (M_X : ℝ) * ((1 : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)|) + 2 := by
        intro k₂ hk₂
        have hk₂_ne : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂).1
        have hk₁_bd := Finset.mem_Icc.mp (Finset.mem_erase.mp hk₁).2
        have hk₂_bd := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).2
        set t : ℝ := ((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ)
        have hd_ne : (k₁ - k₂ : ℤ) ≠ 0 := sub_ne_zero.mpr hk₂_ne.symm
        have ht_ne : t ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd_ne) hR₀_pos.ne'
        have hd_hi : |((k₁ - k₂ : ℤ) : ℝ)| ≤ 2 * (M : ℝ) := by
          rw [← Int.cast_abs]
          have : |(k₁ - k₂ : ℤ)| ≤ (2 * M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        have ht_freq : 3 * |t| ≤ 4 * Real.pi * (M_X : ℝ) := by
          dsimp only [t]
          rw [abs_mul, abs_of_pos hR₀_pos]
          calc 3 * (|((k₁ - k₂ : ℤ) : ℝ)| * (R₀ : ℝ))
              ≤ 3 * ((2 * (M : ℝ)) * (R₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hd_hi hR₀_pos.le) (by norm_num)
            _ ≤ 9 * (M : ℝ) * (R₀ : ℝ) := by nlinarith only [hM_pos, hR₀_pos]
            _ ≤ 4 * Real.pi * (M_X : ℝ) := hKL_freq_9
        have hkl := norm_dirichletSubblock_sigma_kuzminLandau (sigma := 0) le_rfl ht_ne
          hMX_ge1 haX_ge_MX hab_le hbX_le_2MX ht_freq
        simp only [Complex.ofReal_zero, neg_zero, zero_add, Real.rpow_zero, mul_one] at hkl
        have hR₀_ge1 : (1 : ℝ) ≤ (R₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hden_ge : |(((-k₂) + k₁ : ℤ) : ℝ)| ≤ |t| := by
          dsimp only [t]
          rw [abs_mul, abs_of_pos hR₀_pos, show (-k₂ + k₁ : ℤ) = k₁ - k₂ by omega]
          exact le_mul_of_one_le_right (abs_nonneg _) hR₀_ge1
        have hd_pos : 0 < |(((-k₂) + k₁ : ℤ) : ℝ)| :=
          abs_pos.mpr (Int.cast_ne_zero.mpr (by omega))
        calc ‖∑ b ∈ I_X, (b : ℂ) ^ ((t : ℂ) * Complex.I)‖
            ≤ 2 * (6 * Real.pi * (M_X : ℝ) / |t| + 1) := hkl
          _ = 12 * Real.pi * (M_X : ℝ) / |t| + 2 := by ring
          _ ≤ 12 * Real.pi * (M_X : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)| + 2 :=
              add_le_add_right (div_le_div_of_nonneg_left (by positivity) hd_pos hden_ge) 2
          _ = 12 * Real.pi * (M_X : ℝ) * ((1 : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)|) + 2 := by ring
      have hneg_bij :
          (∑ k₂ ∈ (symHarmonicSet M).erase k₁, ((1 : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)|)) =
            ∑ k ∈ (symHarmonicSet M).erase (-k₁), ((1 : ℝ) / |((k + k₁ : ℤ) : ℝ)|) := by
        refine Finset.sum_nbij' (fun k₂ => -k₂) (fun k => -k) ?_ ?_
          (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)
        · intro k₂ hk₂
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk₂
          obtain ⟨h0, hlo⟩ := Finset.mem_erase.mp hmem
          rw [Finset.mem_Icc] at hlo
          exact Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
        · intro k hk
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
          obtain ⟨h0, hlo⟩ := Finset.mem_erase.mp hmem
          rw [Finset.mem_Icc] at hlo
          exact Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      have hk₁_abs : |k₁| ≤ (M : ℤ) :=
        abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hk₁).2)
      have hinv_bd := sum_inv_abs_shift_symHarmonicSet_le hX2 hM_le_X k₁ hk₁_abs
      have hcard_er : (((symHarmonicSet M).erase k₁).card : ℝ) ≤ 2 * (M : ℝ) := by
        have hle : ((symHarmonicSet M).erase k₁).card ≤ 2 * M :=
          (Finset.card_erase_le).trans_eq (card_symHarmonicSet M)
        exact_mod_cast hle
      have hoff_sum :
          (∑ k₂ ∈ (symHarmonicSet M).erase k₁,
            ‖∑ b ∈ I_X, (b : ℂ) ^ ((((k₁ - k₂ : ℤ) : ℝ) * (R₀ : ℝ) : ℂ) * Complex.I)‖) ≤
          48 * Real.pi * Real.log (4 * (X : ℝ)) * (M_X : ℝ) + 4 * (M : ℝ) := by
        calc _ ≤ ∑ k₂ ∈ (symHarmonicSet M).erase k₁,
                (12 * Real.pi * (M_X : ℝ) * ((1 : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)|) + 2) :=
              Finset.sum_le_sum hoff_pt
          _ = 12 * Real.pi * (M_X : ℝ) *
                (∑ k₂ ∈ (symHarmonicSet M).erase k₁, ((1 : ℝ) / |(((-k₂) + k₁ : ℤ) : ℝ)|)) +
              (((symHarmonicSet M).erase k₁).card : ℝ) * 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          _ ≤ 12 * Real.pi * (M_X : ℝ) * (4 * Real.log (4 * (X : ℝ))) + (2 * (M : ℝ)) * 2 := by
              rw [hneg_bij]
              exact add_le_add
                (mul_le_mul_of_nonneg_left hinv_bd (by positivity))
                (mul_le_mul_of_nonneg_right hcard_er zero_le_two)
          _ = 48 * Real.pi * Real.log (4 * (X : ℝ)) * (M_X : ℝ) + 4 * (M : ℝ) := by ring
      linarith only [hdiag, hoff_sum]
    -- Combine across `2 * M` rows and divide by `M`:
    have hM_le_2MX : (M : ℝ) ≤ 2 * (M_X : ℝ) := by
      have hsqrt_eq : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow (X : ℝ)).symm
      have h1 : (M : ℝ) ≤ Real.sqrt (X : ℝ) :=
        hM_le_Xα.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 hα_half.le).trans_eq hsqrt_eq)
      linarith only [h1, hMX_lo]
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    calc (∑ b ∈ I_X, (f_X b) ^ 2)
        ≤ ∑ b ∈ I_X, (4 / (M : ℝ)) * (S_cos b) ^ 2 := Finset.sum_le_sum hpt_sq
      _ = (1 / (M : ℝ)) * (4 * ∑ b ∈ I_X, (S_cos b) ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / (M : ℝ)) *
            ∑ k₁ ∈ symHarmonicSet M,
              ((M_X : ℝ) + 48 * Real.pi * Real.log (4 * (X : ℝ)) * (M_X : ℝ) + 4 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (hcos_sq_expand.trans (Finset.sum_le_sum hrow_le)) (by positivity)
      _ = 2 * (M_X : ℝ) + 96 * Real.pi * Real.log (4 * (X : ℝ)) * (M_X : ℝ) + 8 * (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_symHarmonicSet]
          push_cast
          field_simp [hM_pos.ne'] <;> ring
      _ ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M_X : ℝ) := by
          set L : ℝ := Real.log (4 * (X : ℝ))
          have hL2 : 4 ≤ L ^ 2 := by nlinarith only [hlog4X_ge2]
          have hcoef : 18 + 96 * Real.pi * L ≤ 256 * L ^ 3 := by
            have h1 : 96 * Real.pi * L ≤ 384 * L := by nlinarith only [hpi_lt4, hlog4X_ge2]
            have h2 : 18 + 384 * L ≤ 256 * L * L ^ 2 := by nlinarith only [hlog4X_ge2, hL2]
            have h3 : 256 * L * L ^ 2 = 256 * L ^ 3 := by ring
            linarith only [h1, h2, h3]
          have hmul := mul_le_mul_of_nonneg_right hcoef hMX_pos.le
          nlinarith only [hmul, hM_le_2MX, hMX_pos]
  -- Deduce the `L¹` bound from `hf_l2` by AM-GM at `u = 16 * (log(4 X))^2`:
  have hf_l1 : (∑ b ∈ I_X, |f_X b|) ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M_X : ℝ) := by
    set L : ℝ := Real.log (4 * (X : ℝ))
    set u : ℝ := 16 * L ^ 2
    have hu_pos : 0 < u := by dsimp only [u]; nlinarith only [hlog4X_ge2]
    have hpt_l1 : ∀ b ∈ I_X, |f_X b| ≤ u / 2 + (f_X b) ^ 2 / (2 * u) := by
      intro b _
      have h2u_pos : 0 < 2 * u := by positivity
      apply le_of_mul_le_mul_left _ h2u_pos
      have hrhs : (2 * u) * (u / 2 + (f_X b) ^ 2 / (2 * u)) = u ^ 2 + (f_X b) ^ 2 := by
        rw [mul_add, mul_div_cancel₀ _ h2u_pos.ne']; ring
      rw [hrhs]
      have hsq_abs : |f_X b| ^ 2 = (f_X b) ^ 2 := sq_abs (f_X b)
      have hnn : 0 ≤ (|f_X b| - u) ^ 2 := sq_nonneg _
      nlinarith only [hsq_abs, hnn]
    calc (∑ b ∈ I_X, |f_X b|)
        ≤ ∑ b ∈ I_X, (u / 2 + (f_X b) ^ 2 / (2 * u)) := Finset.sum_le_sum hpt_l1
      _ = (I_X.card : ℝ) * (u / 2) + (∑ b ∈ I_X, (f_X b) ^ 2) / (2 * u) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      _ ≤ (M_X : ℝ) * (u / 2) + (256 * L ^ 3 * (M_X : ℝ)) / (2 * u) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hIX_card_hi (by positivity))
            (div_le_div_of_nonneg_right hf_l2 (by positivity))
      _ = (8 * L ^ 2 + 8 * L) * (M_X : ℝ) := by
          dsimp only [u]
          have hL_ne : L ≠ 0 := by linarith only [hlog4X_ge2]
          field_simp [hL_ne] <;> ring
      _ ≤ 16 * L ^ 2 * (M_X : ℝ) := by
          have : 8 * L ≤ 8 * L ^ 2 := by nlinarith only [hlog4X_ge2]
          exact mul_le_mul_of_nonneg_right (by linarith) hMX_pos.le
  -- Package witness `(j_X, I_X, f_X, f_X, W_X)` and prove the bilinear lower bound on `W_X`:
  refine ⟨j_X, I_X, f_X, f_X, W_X, hMX_ge1, hMX_le_3X, hX_lt_4MX2, hMX2_lt_3X, hIX_sub,
    hf_l1, hf_l2, hf_l1, hf_l2, hW_range, hW_sep, hW_card, ?_⟩
  intro ω hω s
  obtain ⟨r₀, hr₀_mem, rfl⟩ := Finset.mem_image.mp hω
  obtain ⟨hr₀_lo, hr₀_hi⟩ := Finset.mem_Icc.mp hr₀_mem
  set B_sum : ℂ :=
    ∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X,
      (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) *
        ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        ((m₁ * m₂ : ℕ) : ℂ) ^ (-s)
  set α_pref : ℝ := (M_X : ℝ) ^ (-(4 * σ)) / (4 * (M : ℝ))
  have hα_pref_pos : 0 < α_pref := by dsimp only [α_pref]; positivity
  set D_diag : ℝ :=
    α_pref * ∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X, smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ))
  -- 1. Lower bound `4 * K * X^{1 - 2σ - α} ≤ D_diag`:
  have hMX_neg4σ_lo : (1 / 4 : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤ (M_X : ℝ) ^ (-(4 * σ)) := by
    have hMX_le_2sqrt : (M_X : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; linarith only [hMX_hi, hsqrt_pos]
    calc (1 / 4 : ℝ) * (X : ℝ) ^ (-(2 * σ))
        = (2 : ℝ) ^ (-(2 : ℝ)) * ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4 * σ)) := by
          rw [show ((2 : ℝ) ^ (-(2 : ℝ))) = (1 / 4 : ℝ) by
            rw [Real.rpow_neg zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_cast]
            norm_num,
            ← Real.rpow_mul hX_pos.le]
          congr 2; ring
      _ ≤ (2 : ℝ) ^ (-(4 * σ)) * ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4 * σ)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (Real.rpow_nonneg (by positivity) _)
      _ = (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4 * σ)) :=
          (Real.mul_rpow zero_le_two (by positivity)).symm
      _ ≤ (M_X : ℝ) ^ (-(4 * σ)) :=
          Real.rpow_le_rpow_of_nonpos hMX_pos hMX_le_2sqrt (by linarith)
  have hMX_neg4σ_hi : (M_X : ℝ) ^ (-(4 * σ)) ≤ 4 * (X : ℝ) ^ (-(2 * σ)) := by
    have hMX_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M_X : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; linarith only [hMX_lo, hsqrt_pos]
    calc (M_X : ℝ) ^ (-(4 * σ))
        ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4 * σ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMX_ge_half (by linarith)
      _ = (1 / 2 : ℝ) ^ (-(4 * σ)) * ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (-(4 * σ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (4 * σ) * (X : ℝ) ^ (-(2 * σ)) := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
            ← Real.rpow_mul hX_pos.le]
          congr 2; ring
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
            (Real.rpow_nonneg hX_pos.le _)
      _ = 4 * (X : ℝ) ^ (-(2 * σ)) := by
          rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_cast]; norm_num
  have hD_diag_lo : 4 * K * (X : ℝ) ^ (1 - 2 * σ - α) ≤ D_diag := by
    have hsum_w :
        (1 / 256 : ℝ) * (X : ℝ) * c_w ≤
          ∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X, smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) := by
      have hcard_sq : (1 / 256 : ℝ) * (X : ℝ) ≤ (I_X.card : ℝ) * (I_X.card : ℝ) := by
        calc (1 / 256 : ℝ) * (X : ℝ)
            = ((1 / 16 : ℝ) * Real.sqrt (X : ℝ)) * ((1 / 16 : ℝ) * Real.sqrt (X : ℝ)) := by
              nlinarith only [hsq_sqrt]
          _ ≤ (I_X.card : ℝ) * (I_X.card : ℝ) :=
              mul_le_mul hIX_card_lo hIX_card_lo (by positivity) (by positivity)
      calc (1 / 256 : ℝ) * (X : ℝ) * c_w
          ≤ ((I_X.card : ℝ) * (I_X.card : ℝ)) * c_w :=
            mul_le_mul_of_nonneg_right hcard_sq hcw_pos.le
        _ = ∑ _m₁ ∈ I_X, ∑ _m₂ ∈ I_X, c_w := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X, smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) :=
            Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ =>
              hcw_bd _ (hIX_band m₁ hm₁ m₂ hm₂)
    have hpref_lo :
        ((1 / 16 : ℝ) * (X : ℝ) ^ (-(2 * σ) - α) / c_step) ≤ α_pref := by
      dsimp only [α_pref]
      rw [Real.rpow_sub hX_pos]
      calc (1 / 16 : ℝ) * ((X : ℝ) ^ (-(2 * σ)) / (X : ℝ) ^ α) / c_step
          = ((1 / 4 : ℝ) * (X : ℝ) ^ (-(2 * σ))) / (4 * (c_step * (X : ℝ) ^ α)) := by ring
        _ ≤ (M_X : ℝ) ^ (-(4 * σ)) / (4 * (M : ℝ)) :=
            div_le_div₀ (by positivity) hMX_neg4σ_lo (by positivity)
              (mul_le_mul_of_nonneg_left hM_hi (by norm_num))
    have hX_exp : (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ) = (X : ℝ) ^ (1 - 2 * σ - α) := by
      calc (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ)
          = (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((-(2 * σ) - α) + 1) := (Real.rpow_add hX_pos _ _).symm
        _ = (X : ℝ) ^ (1 - 2 * σ - α) := by congr 1; ring
    have hc_ratio : 4 * K ≤ (c_w / 4096) / c_step := by
      rw [le_div_iff₀ hc_step_pos]
      linarith only [hc_step_K]
    dsimp only [D_diag]
    calc 4 * K * (X : ℝ) ^ (1 - 2 * σ - α)
        ≤ ((c_w / 4096) / c_step) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right hc_ratio (Real.rpow_nonneg hX_pos.le _)
      _ = ((1 / 16 : ℝ) * (X : ℝ) ^ (-(2 * σ) - α) / c_step) * ((1 / 256 : ℝ) * (X : ℝ) * c_w) := by
          rw [← hX_exp]; ring
      _ ≤ α_pref * ∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X, smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) :=
          mul_le_mul hpref_lo hsum_w (by positivity) hα_pref_pos.le
  -- 2. Fixed-abscissa `c = 1` Mellin representation of `B_sum - D_diag`:
  let X_η : ℝ → ℂ := fun η => (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I)
  let G₀ : ℝ → ℂ := fun η =>
    ∑ m ∈ I_X, (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))
  let G_off : ℝ → ℂ := fun η =>
    ∑ k ∈ (symHarmonicSet M).erase (-(r₀ : ℤ)),
      ∑ m ∈ I_X,
        (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun η => G₀ η + G_off η
  have hXη_norm : ∀ η : ℝ, ‖X_η η‖ = (X : ℝ) := fun η => by
    dsimp only [X_η]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    simp
  have hG₀_le1 : ∀ η : ℝ, ‖G₀ η‖ ≤ 1 := fun η => by
    dsimp only [G₀]
    calc ‖∑ m ∈ I_X, (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))‖
        ≤ ∑ m ∈ I_X, ‖(m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ I_X, (M_X : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_ge : M_X ≤ m := (Finset.mem_Ico.mp (hIX_sub hm)).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans hMX_ge1 hm_ge)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
          simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re,
            Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Real.rpow_neg_one]
          exact inv_anti₀ hMX_pos (Nat.cast_le.mpr hm_ge)
      _ = (I_X.card : ℝ) * (M_X : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M_X : ℝ) * (M_X : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hIX_card_hi (by positivity)
      _ = 1 := mul_inv_cancel₀ hMX_pos.ne'
  have hG_eq_sym : ∀ η : ℝ,
      G η =
        ∑ k ∈ symHarmonicSet M,
          ∑ m ∈ I_X,
            (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I) := by
    intro η
    have hmem_neg : (-(r₀ : ℤ)) ∈ symHarmonicSet M := by
      unfold symHarmonicSet
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem_neg]
    dsimp only [G, G₀, G_off]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp; ring
  have hG_le_2M : ∀ η : ℝ, ‖G η‖ ≤ 2 * (M : ℝ) := fun η => by
    rw [hG_eq_sym η]
    calc ‖∑ k ∈ symHarmonicSet M, _‖
        ≤ ∑ _k ∈ symHarmonicSet M, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          calc ‖∑ m ∈ I_X, _‖
              ≤ ∑ _m ∈ I_X, (M_X : ℝ)⁻¹ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
                have hm_ge : M_X ≤ m := (Finset.mem_Ico.mp (hIX_sub hm)).1
                have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans hMX_ge1 hm_ge)
                rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
                simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
                  Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
                  mul_one, sub_self, add_zero, Real.rpow_neg_one]
                exact inv_anti₀ hMX_pos (Nat.cast_le.mpr hm_ge)
            _ = (I_X.card : ℝ) * (M_X : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M_X : ℝ) * (M_X : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hIX_card_hi (by positivity)
            _ = 1 := mul_inv_cancel₀ hMX_pos.ne'
      _ = 2 * (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_symHarmonicSet]; push_cast; rfl
  -- Integrability of each Mellin mode `(m₁ * m₂)^{-(1 + iη)}`:
  obtain ⟨hΦ_diff, _, _⟩ := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
  have hcont_Φ₁ : Continuous Φ₁ := hΦ_diff.continuous.comp (by fun_prop)
  have hcont_X : Continuous X_η :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hint_pair : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
      Integrable (fun η : ℝ =>
        X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
    intro m₁ m₂ hm₁1 hm₂1
    have hprod_pos : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm₁1 hm₂1)
    have hcont_m : Continuous (fun η : ℝ =>
        ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) :=
      Continuous.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.mpr (Nat.mul_pos hm₁1 hm₂1).ne'))
    refine Integrable.mono'
      (hΦ₁_int.const_mul ((X : ℝ) * (((m₁ * m₂ : ℕ) : ℝ) ^ (-1 : ℝ))))
      (((hcont_X.mul hcont_Φ₁).mul hcont_m).aestronglyMeasurable)
      (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, hXη_norm, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hprod_pos]
    have hre : (-((1 : ℂ) + (η : ℂ) * Complex.I)).re = -1 := by simp
    rw [hre]
    exact le_of_eq (by ring)
  -- Single-factor identity `∑_{m ∈ I_X} f_X(m) m^{-s} m^{-(1 + iη)} = (M_X^{-2σ} / (2 √M)) * G(η)`:
  have hsingle_G : ∀ η : ℝ,
      (∑ m ∈ I_X,
        ((f_X m : ℝ) : ℂ) * (m : ℂ) ^ (-s) *
          (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) =
      ((((M_X : ℝ) ^ (-(2 * σ)) / (2 * Real.sqrt (M : ℝ)) : ℝ)) : ℂ) * G η := by
    intro η
    rw [hG_eq_sym η]
    have hterm_m : ∀ m ∈ I_X,
        ((f_X m : ℝ) : ℂ) * (m : ℂ) ^ (-s) *
            (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) =
          ((((M_X : ℝ) ^ (-(2 * σ)) / (2 * Real.sqrt (M : ℝ)) : ℝ)) : ℂ) *
            ∑ k ∈ symHarmonicSet M,
              (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm)).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hmc_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcs := cos_sum_eq_half_symHarmonicSet (M := M) (R₀ := R₀) hm1
      have hdiv_pow :
          ((((m : ℝ) / (M_X : ℝ)) ^ (2 * σ) : ℝ) : ℂ) =
            (((M_X : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (m : ℂ) ^ (((2 * σ : ℝ) : ℂ)) := by
        rw [Real.div_rpow hm_pos.le hMX_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hMX_pos.le, Complex.ofReal_mul,
          Complex.ofReal_cpow hm_pos.le, Complex.ofReal_natCast]
        ring
      dsimp only [f_X, S_cos]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hdiv_pow, hcs]
      have hpref_c :
          (((M_X : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (1 / 2 : ℂ) =
            ((((M_X : ℝ) ^ (-(2 * σ)) / (2 * Real.sqrt (M : ℝ)) : ℝ)) : ℂ) := by
        push_cast; ring
      have hexp_base :
          (m : ℂ) ^ (((2 * σ : ℝ) : ℂ)) * (m : ℂ) ^ (-s) *
              (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) =
            (m : ℂ) ^ (-(1 : ℂ) + (((((r₀ : ℝ) * (R₀ : ℝ) - η : ℝ)) : ℂ) * Complex.I)) := by
        rw [← Complex.cpow_add _ _ hmc_ne, ← Complex.cpow_add _ _ hmc_ne]
        congr 1; dsimp only [s]; push_cast; ring
      calc ((((M_X : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (m : ℂ) ^ (((2 * σ : ℝ) : ℂ)) *
                ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
                ((1 / 2 : ℂ) * ∑ k ∈ symHarmonicSet M,
                  (m : ℂ) ^ ((((k : ℝ) * (R₀ : ℝ) : ℝ) : ℂ) * Complex.I))) *
              (m : ℂ) ^ (-s) * (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))
          = ((((M_X : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (1 / 2 : ℂ)) *
              ((∑ k ∈ symHarmonicSet M,
                  (m : ℂ) ^ ((((k : ℝ) * (R₀ : ℝ) : ℝ) : ℂ) * Complex.I)) *
                ((m : ℂ) ^ (((2 * σ : ℝ) : ℂ)) * (m : ℂ) ^ (-s) *
                  (m : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)))) := by ring
        _ = ((((M_X : ℝ) ^ (-(2 * σ)) / (2 * Real.sqrt (M : ℝ)) : ℝ)) : ℂ) *
              ∑ k ∈ symHarmonicSet M,
                (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I) := by
            rw [hpref_c, hexp_base, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Complex.cpow_add _ _ hmc_ne]
            congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum, Finset.sum_comm]
  -- Deduce the Mellin difference formula for `B_sum - D_diag`:
  have hB_mellin :
      B_sum = (((α_pref / (2 * Real.pi) : ℝ)) : ℂ) *
        ∫ η : ℝ, X_η η * Φ₁ η * (G η) ^ 2 := by
    dsimp only [B_sum]
    have hpt1 : ∀ m₁ ∈ I_X,
        (∑ m₂ ∈ I_X,
          (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) *
            ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            ((m₁ * m₂ : ℕ) : ℂ) ^ (-s)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ η : ℝ,
            ∑ m₂ ∈ I_X,
              (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) * ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) *
                (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
      intro m₁ hm₁
      have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
      have hterm2 : ∀ m₂ ∈ I_X,
          (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) *
              ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ η : ℝ,
                (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) * ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) *
                  (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
        intro m₂ hm₂
        have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
        rw [smoothDyadicWindow_eq_mellin_integral (Nat.mul_pos hm₁1 hm₂1) hX1
          (c := 1) zero_lt_one, MeasureTheory.integral_const_mul]
        dsimp only [X_η, Φ₁]; ring
      rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum]
      intro m₂ hm₂
      have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
      exact (hint_pair m₁ m₂ hm₁1 hm₂1).const_mul _
    rw [Finset.sum_congr rfl hpt1, ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum]
    · have hcongr_η : ∀ η : ℝ,
          (∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X,
            (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) * ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) *
              (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)))) =
          (((α_pref : ℝ)) : ℂ) * (X_η η * Φ₁ η * (G η) ^ 2) := by
        intro η
        have hfac :
            (∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X,
              (((f_X m₁ * f_X m₂ : ℝ)) : ℂ) * ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) *
                (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)))) =
            (X_η η * Φ₁ η) *
              (∑ m₁ ∈ I_X, ((f_X m₁ : ℝ) : ℂ) * (m₁ : ℂ) ^ (-s) *
                  (m₁ : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              (∑ m₂ ∈ I_X, ((f_X m₂ : ℝ) : ℂ) * (m₂ : ℂ) ^ (-s) *
                  (m₂ : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
          rw [mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
          have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
          have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
          rw [Complex.ofReal_mul (f_X m₁) (f_X m₂),
            nat_mul_cpow_bf hm₁1 hm₂1 (-s),
            nat_mul_cpow_bf hm₁1 hm₂1 (-((1 : ℂ) + (η : ℂ) * Complex.I))]
          ring
        rw [hfac, hsingle_G η]
        have hsq_pref :
            (((M_X : ℝ) ^ (-(2 * σ)) / (2 * Real.sqrt (M : ℝ))) ^ 2 : ℝ) = α_pref := by
          dsimp only [α_pref]
          rw [div_pow, mul_pow, Real.sq_sqrt hM_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hMX_pos.le]
          norm_num; ring
        rw [← hsq_pref]
        push_cast; ring
      simp_rw [hcongr_η]
      rw [MeasureTheory.integral_const_mul]
      push_cast; ring
    · intro m₁ hm₁
      have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
      refine integrable_finsetSum _ fun m₂ hm₂ => ?_
      have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
      exact (hint_pair m₁ m₂ hm₁1 hm₂1).const_mul _
  have hD_mellin :
      ((D_diag : ℝ) : ℂ) = (((α_pref / (2 * Real.pi) : ℝ)) : ℂ) *
        ∫ η : ℝ, X_η η * Φ₁ η * (G₀ η) ^ 2 := by
    dsimp only [D_diag]
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    have hpt1 : ∀ m₁ ∈ I_X,
        ((∑ m₂ ∈ I_X, smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ η : ℝ,
              ∑ m₂ ∈ I_X,
                (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
      intro m₁ hm₁
      have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
      rw [Complex.ofReal_sum]
      have hterm2 : ∀ m₂ ∈ I_X,
          ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) =
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ η : ℝ,
                (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) := by
        intro m₂ hm₂
        have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
        exact smoothDyadicWindow_eq_mellin_integral (Nat.mul_pos hm₁1 hm₂1) hX1
          (c := 1) zero_lt_one
      rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum]
      intro m₂ hm₂
      have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
      exact hint_pair m₁ m₂ hm₁1 hm₂1
    rw [Finset.sum_congr rfl hpt1, ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum]
    · have hcongr_η : ∀ η : ℝ,
          (∑ m₁ ∈ I_X, ∑ m₂ ∈ I_X,
            (X_η η * Φ₁ η * ((m₁ * m₂ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)))) =
          X_η η * Φ₁ η * (G₀ η) ^ 2 := by
        intro η
        dsimp only [G₀]
        rw [sq, mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
        have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
        have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
        rw [nat_mul_cpow_bf hm₁1 hm₂1 (-((1 : ℂ) + (η : ℂ) * Complex.I))]
        ring
      simp_rw [hcongr_η]
      push_cast; ring
    · intro m₁ hm₁
      have hm₁1 : 1 ≤ m₁ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₁)).1
      refine integrable_finsetSum _ fun m₂ hm₂ => ?_
      have hm₂1 : 1 ≤ m₂ := le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm₂)).1
      exact hint_pair m₁ m₂ hm₁1 hm₂1
  -- Integrability of `X_η η * Φ₁ η * (G η)^2` and `X_η η * Φ₁ η * (G₀ η)^2`:
  have hcont_G₀ : Continuous G₀ :=
    continuous_finsetSum _ fun m hm =>
      Continuous.const_cpow (by fun_prop)
        (Or.inl (Nat.cast_ne_zero.mpr
          (lt_of_lt_of_le Nat.zero_lt_one (le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm)).1)).ne'))
  have hcont_G : Continuous G := by
    have hfn : G = fun η =>
        ∑ k ∈ symHarmonicSet M, ∑ m ∈ I_X,
          (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I) :=
      funext hG_eq_sym
    rw [hfn]
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun m hm => ?_
    exact Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.mpr
        (lt_of_lt_of_le Nat.zero_lt_one (le_trans hMX_ge1 (Finset.mem_Ico.mp (hIX_sub hm)).1)).ne'))
  have hint_G2 : Integrable (fun η : ℝ => X_η η * Φ₁ η * (G η) ^ 2) := by
    refine Integrable.mono' (hΦ₁_int.const_mul ((X : ℝ) * (4 * (M : ℝ) ^ 2)))
      (((hcont_X.mul hcont_Φ₁).mul (hcont_G.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, hXη_norm, norm_pow]
    have hsq : ‖G η‖ ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
      have h1 := hG_le_2M η
      have h0 := norm_nonneg (G η)
      nlinarith only [h1, h0]
    calc (X : ℝ) * ‖Φ₁ η‖ * ‖G η‖ ^ 2
        ≤ (X : ℝ) * ‖Φ₁ η‖ * (4 * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((X : ℝ) * (4 * (M : ℝ) ^ 2)) * ‖Φ₁ η‖ := by ring
  have hint_G02 : Integrable (fun η : ℝ => X_η η * Φ₁ η * (G₀ η) ^ 2) := by
    refine Integrable.mono' (hΦ₁_int.const_mul (X : ℝ))
      (((hcont_X.mul hcont_Φ₁).mul (hcont_G₀.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, hXη_norm, norm_pow]
    have hsq : ‖G₀ η‖ ^ 2 ≤ 1 := by
      have h1 := hG₀_le1 η
      have h0 := norm_nonneg (G₀ η)
      nlinarith only [h1, h0]
    calc (X : ℝ) * ‖Φ₁ η‖ * ‖G₀ η‖ ^ 2
        ≤ (X : ℝ) * ‖Φ₁ η‖ * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (X : ℝ) * ‖Φ₁ η‖ := mul_one _
  let h_diff : ℝ → ℂ := fun η => X_η η * Φ₁ η * ((G η) ^ 2 - (G₀ η) ^ 2)
  have hint_hdiff : Integrable h_diff := by
    refine (hint_G2.sub hint_G02).congr (Eventually.of_forall fun η => ?_)
    dsimp only [h_diff]; ring
  set T_P : ℝ := (R₀ : ℝ) / 2
  have hTP_ge1 : 1 ≤ T_P := by
    dsimp only [T_P]
    have : (2 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₀_ge2
    linarith
  have hdiff_split :
      B_sum - ((D_diag : ℝ) : ℂ) =
        (((α_pref / (2 * Real.pi) : ℝ)) : ℂ) *
          ((∫ η in Set.Icc (-T_P) T_P, h_diff η) +
            (∫ η in (Set.Icc (-T_P) T_P)ᶜ, h_diff η)) := by
    rw [hB_mellin, hD_mellin, ← mul_sub, ← MeasureTheory.integral_sub hint_G2 hint_G02]
    congr 1
    have hcongr :
        (∫ η : ℝ, (X_η η * Φ₁ η * (G η) ^ 2 - X_η η * Φ₁ η * (G₀ η) ^ 2)) =
          ∫ η : ℝ, h_diff η :=
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => by dsimp only [h_diff]; ring)
    rw [hcongr, ← MeasureTheory.integral_add_compl measurableSet_Icc hint_hdiff]
  -- 3. Bound the `|η| > R₀ / 2` Mellin tail by `K * X^{1 - 2σ - α}`:
  have htail_err :
      (α_pref / (2 * Real.pi)) * ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, h_diff η‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α) := by
    have hpt_tail : ∀ η : ℝ, ‖h_diff η‖ ≤ (5 * (X : ℝ) * (M : ℝ) ^ 2) * ‖Φ₁ η‖ := fun η => by
      dsimp only [h_diff]
      rw [norm_mul, norm_mul, hXη_norm]
      have htri := norm_sub_le ((G η) ^ 2) ((G₀ η) ^ 2)
      rw [norm_pow, norm_pow] at htri
      have h1 := hG_le_2M η
      have h2 := hG₀_le1 η
      have hM1_r : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
      have h5 : ‖(G η) ^ 2 - (G₀ η) ^ 2‖ ≤ 5 * (M : ℝ) ^ 2 := by
        nlinarith only [htri, h1, h2, norm_nonneg (G η), norm_nonneg (G₀ η), hM1_r]
      calc (X : ℝ) * ‖Φ₁ η‖ * ‖(G η) ^ 2 - (G₀ η) ^ 2‖
          ≤ (X : ℝ) * ‖Φ₁ η‖ * (5 * (M : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (5 * (X : ℝ) * (M : ℝ) ^ 2) * ‖Φ₁ η‖ := by ring
    have hint_norm_tail := norm_integral_le_of_norm_le
      (hΦ₁_int.const_mul (5 * (X : ℝ) * (M : ℝ) ^ 2)).integrableOn
      (Eventually.of_forall hpt_tail)
    rw [MeasureTheory.integral_const_mul] at hint_norm_tail
    have hΦ_tail := htail_bd hTP_ge1
    have hTP_pow_lo : (X : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m_ord ≤ T_P ^ m_ord := by
      have h1 : (X : ℝ) ^ δ / 2 ≤ T_P := by dsimp only [T_P]; linarith only [hR₀_lo]
      calc (X : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m_ord
          ≤ (X : ℝ) ^ ((m_ord : ℝ) * δ) / (2 : ℝ) ^ m_ord :=
            div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 hm_ord_δ.le) (by positivity)
        _ = ((X : ℝ) ^ δ / 2) ^ m_ord := by
            rw [div_pow, mul_comm (m_ord : ℝ) δ, Real.rpow_mul hX_pos.le, Real.rpow_natCast]
        _ ≤ T_P ^ m_ord := pow_le_pow_left₀ (by positivity) h1 m_ord
    have hdiv_TP : C_t / T_P ^ m_ord ≤ (C_t * (2 : ℝ) ^ m_ord) * (X : ℝ) ^ (-(2 : ℝ)) := by
      have hX2_pos : 0 < (X : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      calc C_t / T_P ^ m_ord
          ≤ C_t / ((X : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ m_ord) :=
            div_le_div_of_nonneg_left hCt_pos.le (by positivity) hTP_pow_lo
        _ = (C_t * (2 : ℝ) ^ m_ord) * ((X : ℝ) ^ (2 : ℝ))⁻¹ := by
            rw [div_div_eq_mul_div, div_eq_mul_inv]
        _ = (C_t * (2 : ℝ) ^ m_ord) * (X : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hX_pos.le]
    have hpref_M : (α_pref / (2 * Real.pi)) * (5 * (X : ℝ) * (M : ℝ) ^ 2) ≤
        (5 / (2 * Real.pi)) * (X : ℝ) ^ (1 - 2 * σ + α) := by
      dsimp only [α_pref]
      have hsimp :
          ((M_X : ℝ) ^ (-(4 * σ)) / (4 * (M : ℝ)) / (2 * Real.pi)) * (5 * (X : ℝ) * (M : ℝ) ^ 2) =
            (5 / (8 * Real.pi)) * (M_X : ℝ) ^ (-(4 * σ)) * (X : ℝ) * (M : ℝ) := by
        field_simp [hM_pos.ne', Real.pi_pos.ne'] <;> ring
      rw [hsimp]
      have hexp_comb : (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) * (X : ℝ) ^ α = (X : ℝ) ^ (1 - 2 * σ + α) := by
        calc (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) * (X : ℝ) ^ α
            = (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ α := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ (-(2 * σ) + 1 + α) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          _ = (X : ℝ) ^ (1 - 2 * σ + α) := by congr 1; ring
      calc (5 / (8 * Real.pi)) * (M_X : ℝ) ^ (-(4 * σ)) * (X : ℝ) * (M : ℝ)
          ≤ (5 / (8 * Real.pi)) * (4 * (X : ℝ) ^ (-(2 * σ))) * (X : ℝ) * (X : ℝ) ^ α := by
            have h1 : (5 / (8 * Real.pi)) * (M_X : ℝ) ^ (-(4 * σ)) * (X : ℝ) ≤
                (5 / (8 * Real.pi)) * (4 * (X : ℝ) ^ (-(2 * σ))) * (X : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMX_neg4σ_hi (by positivity)) hX_pos.le
            exact mul_le_mul h1 hM_le_Xα hM_pos.le (by positivity)
        _ = (5 / (2 * Real.pi)) * ((X : ℝ) ^ (-(2 * σ)) * (X : ℝ) * (X : ℝ) ^ α) := by ring
        _ = (5 / (2 * Real.pi)) * (X : ℝ) ^ (1 - 2 * σ + α) := by rw [hexp_comb]
    have hexp_tail :
        (X : ℝ) ^ (1 - 2 * σ + α) * (X : ℝ) ^ (-(2 : ℝ)) =
          (X : ℝ) ^ (-(2 - 2 * α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      congr 1; ring
    calc (α_pref / (2 * Real.pi)) * ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, h_diff η‖
        ≤ (α_pref / (2 * Real.pi)) *
            ((5 * (X : ℝ) * (M : ℝ) ^ 2) * (C_t / T_P ^ m_ord)) :=
          mul_le_mul_of_nonneg_left
            (hint_norm_tail.trans (mul_le_mul_of_nonneg_left hΦ_tail (by positivity)))
            (by positivity)
      _ = ((α_pref / (2 * Real.pi)) * (5 * (X : ℝ) * (M : ℝ) ^ 2)) * (C_t / T_P ^ m_ord) := by ring
      _ ≤ ((5 / (2 * Real.pi)) * (X : ℝ) ^ (1 - 2 * σ + α)) *
            ((C_t * (2 : ℝ) ^ m_ord) * (X : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul hpref_M hdiv_TP (by positivity) (by positivity)
      _ = (5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi)) *
            ((X : ℝ) ^ (1 - 2 * σ + α) * (X : ℝ) ^ (-(2 : ℝ))) := by ring
      _ = ((5 * C_t * (2 : ℝ) ^ m_ord / (2 * Real.pi)) * (X : ℝ) ^ (-(2 - 2 * α))) *
            (X : ℝ) ^ (1 - 2 * σ - α) := by rw [hexp_tail]; ring
      _ ≤ K * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right htail_raw_le (Real.rpow_nonneg hX_pos.le _)
  -- 4. Bound the `|η| ≤ R₀ / 2` off-diagonal core integral by `K * X^{1 - 2σ - α}`:
  have hcore_err :
      (α_pref / (2 * Real.pi)) * ‖∫ η in Set.Icc (-T_P) T_P, h_diff η‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α) := by
    -- Uniform Kuzmin–Landau off-diagonal bound `‖G_off η‖ ≤ ε_tar` on `[-T_P, T_P]`:
    have hGoff_le : ∀ η ∈ Set.Icc (-T_P) T_P, ‖G_off η‖ ≤ ε_tar := by
      intro η hη
      have hη_abs : |η| ≤ (R₀ : ℝ) / 2 := abs_le.mpr hη
      have hterm_k : ∀ k ∈ (symHarmonicSet M).erase (-(r₀ : ℤ)),
          ‖∑ m ∈ I_X,
            (m : ℂ) ^ (-(1 : ℂ) + ((((k + (r₀ : ℤ) : ℤ) : ℝ) * (R₀ : ℝ) - η : ℝ) : ℂ) * Complex.I)‖ ≤
          (24 * Real.pi / (R₀ : ℝ)) * ((1 : ℝ) / |((k + (r₀ : ℤ) : ℤ) : ℝ)|) + 2 / (M_X : ℝ) := by
        intro k hk
        obtain ⟨hk_ne, hk_mem⟩ := Finset.mem_erase.mp hk
        obtain ⟨_, hk_lo⟩ := Finset.mem_erase.mp hk_mem
        rw [Finset.mem_Icc] at hk_lo
        set d : ℤ := k + (r₀ : ℤ)
        have hd_ne : d ≠ 0 := by dsimp only [d]; omega
        have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd_ne
        have hd_hi : |(d : ℝ)| ≤ 2 * (M : ℝ) := by
          rw [← Int.cast_abs]
          have : |d| ≤ (2 * M : ℤ) := abs_le.mpr ⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩
          exact_mod_cast this
        set t : ℝ := (d : ℝ) * (R₀ : ℝ) - η
        have ht_lo : (1 / 2 : ℝ) * |(d : ℝ)| * (R₀ : ℝ) ≤ |t| := by
          have htri := abs_sub_abs_le_abs_sub ((d : ℝ) * (R₀ : ℝ)) η
          rw [abs_mul, abs_of_pos hR₀_pos] at htri
          have hhalf : |η| ≤ (1 / 2 : ℝ) * |(d : ℝ)| * (R₀ : ℝ) := by
            nlinarith only [hη_abs, hd_ge1, hR₀_pos]
          dsimp only [t]
          linarith only [htri, hhalf]
        have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht_lo
        have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
        have ht_freq : 3 * |t| ≤ 4 * Real.pi * (M_X : ℝ) := by
          have htri := abs_sub ((d : ℝ) * (R₀ : ℝ)) η
          rw [abs_mul, abs_of_pos hR₀_pos] at htri
          have hM_ge1_r : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_ge1
          have h1 : 3 * |t| ≤ 9 * (M : ℝ) * (R₀ : ℝ) := by
            dsimp only [t]
            nlinarith only [htri, hd_hi, hη_abs, hM_ge1_r, hR₀_pos]
          exact h1.trans hKL_freq_9
        have hkl := norm_dirichletSubblock_sigma_kuzminLandau (sigma := 1) zero_le_one ht_ne
          hMX_ge1 haX_ge_MX hab_le hbX_le_2MX ht_freq
        rw [Complex.ofReal_one, Real.rpow_neg_one] at hkl
        calc ‖∑ m ∈ I_X, (m : ℂ) ^ (-(1 : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ 2 * (6 * Real.pi * (M_X : ℝ) / |t| + 1) * (M_X : ℝ)⁻¹ := hkl
          _ = 12 * Real.pi / |t| + 2 / (M_X : ℝ) := by
              field_simp [hMX_pos.ne', ht_pos.ne'] <;> ring
          _ ≤ 12 * Real.pi / ((1 / 2 : ℝ) * |(d : ℝ)| * (R₀ : ℝ)) + 2 / (M_X : ℝ) :=
              add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) ht_lo) _
          _ = (24 * Real.pi / (R₀ : ℝ)) * ((1 : ℝ) / |(d : ℝ)|) + 2 / (M_X : ℝ) := by
              field_simp [hR₀_pos.ne', (lt_of_lt_of_le zero_lt_one hd_ge1).ne'] <;> ring
      have hr₀_abs : |(r₀ : ℤ)| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hinv_bd := sum_inv_abs_shift_symHarmonicSet_le hX2 hM_le_X (r₀ : ℤ) hr₀_abs
      have hcard_er : (((symHarmonicSet M).erase (-(r₀ : ℤ))).card : ℝ) ≤ 2 * (M : ℝ) := by
        have hle : ((symHarmonicSet M).erase (-(r₀ : ℤ))).card ≤ 2 * M :=
          (Finset.card_erase_le).trans_eq (card_symHarmonicSet M)
        exact_mod_cast hle
      have hlog_div_R₀ :
          96 * Real.pi * Real.log (4 * (X : ℝ)) / (R₀ : ℝ) ≤
            ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) := by
        have h4X_pos : 0 < 4 * (X : ℝ) := by positivity
        have hu_pos : 0 < (4 * (X : ℝ)) ^ (δ / 2) := Real.rpow_pos_of_pos h4X_pos _
        have hl1 : Real.log ((4 * (X : ℝ)) ^ (δ / 2)) ≤ (4 * (X : ℝ)) ^ (δ / 2) :=
          le_trans (Real.log_le_sub_one_of_pos hu_pos) (by linarith)
        rw [Real.log_rpow h4X_pos] at hl1
        have hl2 : Real.log (4 * (X : ℝ)) ≤ (2 / δ) * ((4 : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2)) := by
          rw [← Real.mul_rpow (by norm_num) hX_pos.le]
          calc Real.log (4 * (X : ℝ))
              = (2 / δ) * ((δ / 2) * Real.log (4 * (X : ℝ))) := by
                rw [← mul_assoc, div_mul_div_cancel₀ hδ0.ne', div_self two_ne_zero, one_mul]
            _ ≤ (2 / δ) * (4 * (X : ℝ)) ^ (δ / 2) :=
                mul_le_mul_of_nonneg_left hl1 (by positivity)
        have hpow_div : (X : ℝ) ^ (δ / 2) / (X : ℝ) ^ δ = (X : ℝ) ^ (-(δ / 2)) := by
          rw [← Real.rpow_sub hX_pos]; congr 1; ring
        calc 96 * Real.pi * Real.log (4 * (X : ℝ)) / (R₀ : ℝ)
            ≤ 96 * Real.pi * Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX_pos _) hR₀_lo.le
          _ ≤ 96 * Real.pi * ((2 / δ) * ((4 : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2))) / (X : ℝ) ^ δ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hl2 (by positivity))
                (Real.rpow_nonneg hX_pos.le _)
          _ = ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * ((X : ℝ) ^ (δ / 2) / (X : ℝ) ^ δ) := by ring
          _ = ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) := by rw [hpow_div]
      have hM_div_MX : 4 * (M : ℝ) / (M_X : ℝ) ≤ 8 * (X : ℝ) ^ (-(1 / 2 - α)) := by
        have hMX_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (M_X : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; linarith only [hMX_lo, hsqrt_pos]
        have hpow_div : (X : ℝ) ^ α / (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (-(1 / 2 - α)) := by
          rw [← Real.rpow_sub hX_pos]; congr 1; ring
        calc 4 * (M : ℝ) / (M_X : ℝ)
            ≤ 4 * (X : ℝ) ^ α / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hM_le_Xα (by norm_num))
                (by positivity) hMX_ge_half
          _ = 8 * ((X : ℝ) ^ α / (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 8 * (X : ℝ) ^ (-(1 / 2 - α)) := by rw [hpow_div]
      dsimp only [G_off]
      calc ‖∑ k ∈ (symHarmonicSet M).erase (-(r₀ : ℤ)), _‖
          ≤ ∑ k ∈ (symHarmonicSet M).erase (-(r₀ : ℤ)),
              ((24 * Real.pi / (R₀ : ℝ)) * ((1 : ℝ) / |((k + (r₀ : ℤ) : ℤ) : ℝ)|) + 2 / (M_X : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_k)
        _ = (24 * Real.pi / (R₀ : ℝ)) *
              (∑ k ∈ (symHarmonicSet M).erase (-(r₀ : ℤ)), ((1 : ℝ) / |((k + (r₀ : ℤ) : ℤ) : ℝ)|)) +
            (((symHarmonicSet M).erase (-(r₀ : ℤ))).card : ℝ) * (2 / (M_X : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (24 * Real.pi / (R₀ : ℝ)) * (4 * Real.log (4 * (X : ℝ))) +
              (2 * (M : ℝ)) * (2 / (M_X : ℝ)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hinv_bd (by positivity))
              (mul_le_mul_of_nonneg_right hcard_er (by positivity))
        _ = 96 * Real.pi * Real.log (4 * (X : ℝ)) / (R₀ : ℝ) + 4 * (M : ℝ) / (M_X : ℝ) := by ring
        _ ≤ ((192 * Real.pi / δ) * (4 : ℝ) ^ (δ / 2)) * (X : ℝ) ^ (-(δ / 2)) +
              8 * (X : ℝ) ^ (-(1 / 2 - α)) := add_le_add hlog_div_R₀ hM_div_MX
        _ ≤ ε_tar := hε_raw_le
    -- Pointwise `‖h_diff η‖ ≤ (3 * ε_tar * X) * ‖Φ₁ η‖` on `[-T_P, T_P]`:
    have hpt_core : ∀ η ∈ Set.Icc (-T_P) T_P,
        ‖h_diff η‖ ≤ (3 * ε_tar * (X : ℝ)) * ‖Φ₁ η‖ := by
      intro η hη
      dsimp only [h_diff]
      rw [norm_mul, norm_mul, hXη_norm]
      have hfac_sq : (G η) ^ 2 - (G₀ η) ^ 2 = G_off η * (2 * G₀ η + G_off η) := by
        dsimp only [G]; ring
      rw [hfac_sq, norm_mul]
      have hgoff := hGoff_le η hη
      have hε_le1 : ε_tar ≤ 1 := min_le_left _ _
      have h2g0 : ‖2 * G₀ η + G_off η‖ ≤ 3 := by
        have ht := norm_add_le (2 * G₀ η) (G_off η)
        rw [norm_mul, Complex.norm_ofNat] at ht
        have hg0 := hG₀_le1 η
        linarith only [ht, hg0, hgoff, hε_le1]
      have hprod : ‖G_off η‖ * ‖2 * G₀ η + G_off η‖ ≤ 3 * ε_tar := by
        calc ‖G_off η‖ * ‖2 * G₀ η + G_off η‖
            ≤ ε_tar * 3 := mul_le_mul hgoff h2g0 (norm_nonneg _) hε_tar_pos.le
          _ = 3 * ε_tar := by ring
      calc (X : ℝ) * ‖Φ₁ η‖ * (‖G_off η‖ * ‖2 * G₀ η + G_off η‖)
          ≤ (X : ℝ) * ‖Φ₁ η‖ * (3 * ε_tar) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (3 * ε_tar * (X : ℝ)) * ‖Φ₁ η‖ := by ring
    have hint_norm_core := norm_integral_le_of_norm_le
      (hΦ₁_int.const_mul (3 * ε_tar * (X : ℝ))).integrableOn
      ((ae_restrict_mem measurableSet_Icc).mono hpt_core)
    rw [MeasureTheory.integral_const_mul] at hint_norm_core
    have hI_le : (∫ η in Set.Icc (-T_P) T_P, ‖Φ₁ η‖) ≤ I_Φ + 1 := by
      have h1 : (∫ η in Set.Icc (-T_P) T_P, ‖Φ₁ η‖) ≤ I_Φ :=
        MeasureTheory.setIntegral_le_integral hΦ₁_int (Eventually.of_forall fun _ => norm_nonneg _)
      linarith only [h1]
    have hpref_hi :
        α_pref / (2 * Real.pi) ≤
          (1 / (2 * Real.pi * c_K)) * (X : ℝ) ^ (-(2 * σ) - α) := by
      dsimp only [α_pref]
      rw [Real.rpow_sub hX_pos]
      calc (M_X : ℝ) ^ (-(4 * σ)) / (4 * (M : ℝ)) / (2 * Real.pi)
          ≤ (4 * (X : ℝ) ^ (-(2 * σ))) / (4 * (c_K * (X : ℝ) ^ α)) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right
              (div_le_div₀ (by positivity) hMX_neg4σ_hi (by positivity)
                (mul_le_mul_of_nonneg_left hM_lo (by norm_num)))
              (by positivity)
        _ = (1 / (2 * Real.pi * c_K)) * ((X : ℝ) ^ (-(2 * σ)) / (X : ℝ) ^ α) := by
            field_simp [hc_K_pos.ne', Real.pi_pos.ne', (Real.rpow_pos_of_pos hX_pos α).ne'] <;> ring
    have hX_exp : (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ) = (X : ℝ) ^ (1 - 2 * σ - α) := by
      calc (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ)
          = (X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (X : ℝ) ^ ((-(2 * σ) - α) + 1) := (Real.rpow_add hX_pos _ _).symm
        _ = (X : ℝ) ^ (1 - 2 * σ - α) := by congr 1; ring
    have hε_K : (3 * (I_Φ + 1) / (2 * Real.pi * c_K)) * ε_tar ≤ K := by
      have h : ε_tar ≤ (2 * Real.pi * c_K * K) / (3 * (I_Φ + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * (I_Φ + 1) / (2 * Real.pi * c_K))
      have hcancel :
          (3 * (I_Φ + 1) / (2 * Real.pi * c_K)) * ((2 * Real.pi * c_K * K) / (3 * (I_Φ + 1))) = K := by
        field_simp [hc_K_pos.ne', Real.pi_pos.ne', (by positivity : (0 : ℝ) < 3 * (I_Φ + 1)).ne']
      rwa [hcancel] at hmul
    calc (α_pref / (2 * Real.pi)) * ‖∫ η in Set.Icc (-T_P) T_P, h_diff η‖
        ≤ (α_pref / (2 * Real.pi)) * ((3 * ε_tar * (X : ℝ)) * (I_Φ + 1)) :=
          mul_le_mul_of_nonneg_left
            (hint_norm_core.trans (mul_le_mul_of_nonneg_left hI_le (by positivity)))
            (by positivity)
      _ ≤ ((1 / (2 * Real.pi * c_K)) * (X : ℝ) ^ (-(2 * σ) - α)) *
            ((3 * ε_tar * (X : ℝ)) * (I_Φ + 1)) :=
          mul_le_mul_of_nonneg_right hpref_hi (by positivity)
      _ = ((3 * (I_Φ + 1) / (2 * Real.pi * c_K)) * ε_tar) *
            ((X : ℝ) ^ (-(2 * σ) - α) * (X : ℝ)) := by ring
      _ = ((3 * (I_Φ + 1) / (2 * Real.pi * c_K)) * ε_tar) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          rw [hX_exp]
      _ ≤ K * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right hε_K (Real.rpow_nonneg hX_pos.le _)
  -- 5. Combine `D_diag ≥ 4 K X^{1 - 2σ - α}` with core + tail errors `≤ 2 K X^{1 - 2σ - α}`:
  have herr_tot : ‖B_sum - ((D_diag : ℝ) : ℂ)‖ ≤ 2 * K * (X : ℝ) ^ (1 - 2 * σ - α) := by
    rw [hdiff_split, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ α_pref / (2 * Real.pi))]
    have htri := norm_add_le
      (∫ η in Set.Icc (-T_P) T_P, h_diff η)
      (∫ η in (Set.Icc (-T_P) T_P)ᶜ, h_diff η)
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ α_pref / (2 * Real.pi))
    linarith only [hmul, hcore_err, htail_err]
  have hD_nn : 0 ≤ D_diag := le_trans (by positivity) hD_diag_lo
  have hrev : D_diag - ‖B_sum - ((D_diag : ℝ) : ℂ)‖ ≤ ‖B_sum‖ := by
    have h1 := norm_sub_le ((D_diag : ℝ) : ℂ) (((D_diag : ℝ) : ℂ) - B_sum)
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hD_nn,
      norm_sub_rev ((D_diag : ℝ) : ℂ) B_sum] at h1
    linarith only [h1]
  have hpow_nn : 0 ≤ K * (X : ℝ) ^ (1 - 2 * σ - α) := by positivity
  linarith only [hD_diag_lo, herr_tot, hrev, hpow_nn]

/-! ### Axiom Verification -/

#print axioms cos_log_three_pos
#print axioms re_smoothDyadicMellinSymbol_ge_cos_log_three_mul
#print axioms smoothDyadicMellinSymbol_ne_zero_of_abs_im_le_one
#print axioms mellin_smoothedMellinKernel_eq_on_gt_one
#print axioms not_smoothedDyadicMode_bound_of_zeta_zero_abs_im_le_one
#print axioms not_smoothedDyadicMode_bound_at_floor_and_ceil_of_zeta_zero
#print axioms zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
#print axioms riemannHypothesis_of_integerLattice_smoothedDyadicMode_bound
#print axioms exists_smoothedBox2_largeValues_wavepacket_barrier

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
