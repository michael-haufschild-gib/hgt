import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.TwistedPerronOverHeightAndPowerBandwidthRulers

/-!
# Sieve-Free Sparse-Resonance Exception Law, Smooth–Rough Sign Opposition of `jetClearedDualFactor`, and the Bilinear Sign-Destruction Barrier

This module establishes the unconditional frequency-dispersion exception bounds and arithmetic
sign-cancellation barriers governing the polynomial-bandwidth sliding-window `IsRuler`s of
`TwistedPerronOverHeightAndPowerBandwidthRulers`:

1. **Sieve-free `ζ`-free `(log(4 X))²` all-height full-mode energy, direct super-critical (`2α < θ`)
   vanishing, and the sparse-resonance exception law
   (`integral_normSq_fullDyadicVonMangoldt_le_allHeight`,
   `zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_direct`,
   `card_badSlidingWindows_fullMode_le_zetaFree`,
   `card_badSlidingWindows_typeII_le_zetaFree`,
   `rh_iff_zero_badSlidingWindows_powerBandwidth`)**:
   - Because `dyadicSmoothMode (2σ - i k₀ t) X` is globally `L²(ℝ)`-integrable in `t` with
     `T`-independent norm `≤ 20 X^{2 - 4σ}`, applying `interval_integral_normSq_expSum_le` directly
     to `dyadicVonMangoldtMode` yields
     `∫_{-T}^T ‖D_Λ(2σ - i k₀ t, X) - S_dyad(2σ - i k₀ t, X)‖² dt ≤ C_full (log(4 X))² (T + X) X^{1 - 4σ}`
     for all `T ≥ 1` without `riemannZeta`, `zeroReSup`, PNT, or Vaughan's identity.
   - Across `0 ≤ θ ≤ 1` and `0 ≤ α < 1 / 2`, any finite `2`-separated set `S ⊆ [-X^θ, X^θ]` of
     exceptional unit-window centers where `SlideMS_full(τ) ≥ K X^{2(1 - 2σ - α)}` satisfies
     `S.card ≤ (C_exc / K) (log(4 X))² X^{2α}` (`S.card / X^θ → 0` across `2α < θ ≤ 1`), while
     `RiemannHypothesis` (`0 ≤ θ < 1`) is unconditionally equivalent to the finite-threshold
     emptiness of the exceptional window set across all `0 < α < 1 / 2`.

2. **Exact smooth–rough sign-opposition trichotomy of `jetClearedDualFactor V` and semiprime formula
   for `jetClearedTypeIICoeff` (`jetClearedDualFactor_mul_rough_eq`,
   `jetClearedDualFactor_sign_opposition_trichotomy`,
   `jetClearedTypeIICoeff_semiprime_eq_neg_log`)**:
   - Multiplying by any `32 V`-rough integer `r ≥ 1` (`∀ p prime, p ∣ r → 32 V < p`) leaves
     `(ζ * μ̂_V)(m r) = (ζ * μ̂_V)(m)` invariant, partitioning `jetClearedDualFactor V` above `1`
     into the negative rough sheet `τ̂_V(r) = -1` (`r > 1`), the annihilated smooth-head sheet
     `τ̂_V(m r) = 0` (`2 ≤ m ≤ V`), and positive semiprime-seeded sheets `τ̂_V(p₁ p₂ r) = +1`
     (`p₁ ≠ p₂ ≤ V` prime with `32 V < p₁ p₂`).
   - On every semiprime `n = p q` with distinct primes `p, q > max(U, 32 V)`, the collapsed Type-II
     coefficient evaluates identically to `jetClearedTypeIICoeff U V (p * q) = -log(p * q)`.

3. **The bilinear sign-destruction barrier and unconditional over-height signed-to-modulus power
   cancellation (`eventually_sum_abs_jetClearedTypeIICoeff_rpow_ge`,
   `tendsto_atTop_signStripped_jetClearedTypeII`,
   `unconditional_stage3_typeII_cancellation_ratio_tendsto_zero`)**:
   - Across the entire critical-line Dirichlet-hyperbola triangle `u > 0, v > 0, u + v < 1 / 2` and
     all `0 < σ < 1 / 2`, the sign-stripped coefficient `L¹` envelope
     `jetClearedTypeIICoeffAbsMode U_X V_X σ X := ∑_{X ≤ n < 2 X} |a_II(U_X, V_X; n)| n^{-2σ}`
     satisfies `jetClearedTypeIICoeffAbsMode U_X V_X σ X ≥ X^{1 - 2σ} / (32 log(4 X))` eventually,
     diverging relative to `X^{1 - 2σ - α}` for every `α > 0`, whereas the signed over-height ratio
     `X^α · ‖jetClearedDyadicTypeIIMode U_X V_X (2σ + iω(X)) X‖ / jetClearedTypeIICoeffAbsMode U_X V_X σ X`
     converges to `0` unconditionally across all `0 ≤ α < 10007 / 80000`.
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

/-! ### Part 1: Sieve-Free `ζ`-Free `(log(4 X))²` All-Height Full-Mode Energy and Sparse-Resonance Exception Law -/

private lemma ofReal_mul_cpow_exc {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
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

private lemma hasDerivAt_ofReal_cpow_const_pos_exc {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma continuousOn_ofReal_cpow_Ici_pos_exc (c : ℂ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.Ici a) :=
  ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
    Or.inl (by simp; linarith [Set.mem_Ici.mp hy])

private lemma log_sub_log_ge_inv_two_mul_exc {X m n : ℕ} (hX1 : 1 ≤ X)
    (hm_lo : X ≤ m) (hmn : m + 1 ≤ n) (hn_hi : n < 2 * X) :
    1 / (2 * (X : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm1 : 1 ≤ m := le_trans hX1 hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have h1_sub : 1 - u = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    dsimp only [u]; push_cast; field_simp [hm1_pos.ne']; try ring
  have hexp_neg := Real.add_one_le_exp (-u)
  have h1_sub' : -u + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by linarith
  rw [h1_sub'] at hexp_neg
  have hexp_u : Real.exp u ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hm_mul := mul_le_mul_of_nonneg_left hexp_neg
      (by positivity : 0 ≤ Real.exp u * ((m + 1 : ℕ) : ℝ))
    have hlhs : Real.exp u * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
        Real.exp u * (m : ℝ) := by field_simp [hm1_pos.ne']
    have hrhs : Real.exp u * ((m + 1 : ℕ) : ℝ) * Real.exp (-u) = ((m + 1 : ℕ) : ℝ) := by
      have : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp u * ((m + 1 : ℕ) : ℝ) * Real.exp (-u)
          = (Real.exp u * Real.exp (-u)) * ((m + 1 : ℕ) : ℝ) := by ring
        _ = ((m + 1 : ℕ) : ℝ) := by rw [this, one_mul]
    linarith
  have hmn_div : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (n : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hm_pos.le
  have hlog := Real.log_le_log (Real.exp_pos u) (hexp_u.trans hmn_div)
  rw [Real.log_exp, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog
  have hu_ge : 1 / (2 * (X : ℝ)) ≤ u := by
    dsimp only [u]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : m + 1 ≤ 2 * X := by omega
    exact_mod_cast this
  exact hu_ge.trans hlog

private lemma integral_normSq_dyadicSmoothMode_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {X : ℕ} (hX2 : 2 ≤ X)
    {T : ℝ} (hT1 : 1 ≤ T) :
    (∫ t in (-T)..T,
      ‖CriticalBorn.dyadicSmoothMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
      20 * (X : ℝ) ^ (2 - 4 * σ) := by
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  let g_sm (t : ℝ) : ℝ :=
    ‖CriticalBorn.dyadicSmoothMode
      (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  have hg_cont : Continuous g_sm := by
    dsimp only [g_sm]
    have hfun : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    simp_rw [hfun]
    exact ((continuous_dyadicSmoothMode_line hσ1
      (continuous_const.mul continuous_id).neg hX1).norm).pow 2
  have hint : ∀ a b : ℝ, IntervalIntegrable g_sm volume a b :=
    fun a b => hg_cont.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, g_sm t) =
      (∫ t in (-T)..(-1), g_sm t) + (∫ t in (-1 : ℝ)..1, g_sm t) +
        (∫ t in (1 : ℝ)..T, g_sm t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hint (-T) (-1)) (hint (-1) 1),
      intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hint (-T) 1) (hint 1 T)]
  rw [hsplit]
  have hpow_sq : ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 = (X : ℝ) ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hX_pos.le]
    congr 1; push_cast; ring
  have hmid : (∫ t in (-1 : ℝ)..1, g_sm t) ≤ 2 * (X : ℝ) ^ (2 - 4 * σ) := by
    have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g_sm t ≤ (X : ℝ) ^ (2 - 4 * σ) := by
      intro t _
      set s_t : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
      have hs_re : s_t.re = 2 * σ := by simp [s_t]
      have hs_ne1 : s_t ≠ 1 := fun h => by
        have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
      have h1s_ne : (1 : ℂ) - s_t ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
      have hcont : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-s_t)) volume (X : ℝ) (2 * (X : ℝ)) :=
        ((continuousOn_ofReal_cpow_Ici_pos_exc (-s_t) hX_pos).mono
          Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
      have hd : ∀ y ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
          HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s_t) / (1 - s_t)) ((y : ℂ) ^ (-s_t)) y := by
        intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
        exact ((hasDerivAt_ofReal_cpow_const_pos_exc (c := 1 - s_t)
          (lt_of_lt_of_le hX_pos hy.1)).div_const (1 - s_t)).congr_deriv
          (by rw [show (1 : ℂ) - s_t - 1 = -s_t by ring, mul_div_cancel_left₀ _ h1s_ne])
      have hint_eq : (∫ y in (X : ℝ)..(2 * (X : ℝ)), (y : ℂ) ^ (-s_t)) =
          CriticalBorn.dyadicSmoothMode s_t X := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
          ofReal_mul_cpow_exc zero_lt_two hX_pos (1 - s_t)]
        simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
        field_simp [h1s_ne]; try ring
      have hsm_le : ‖CriticalBorn.dyadicSmoothMode s_t X‖ ≤ (X : ℝ) ^ (1 - 2 * σ) := by
        rw [← hint_eq]
        have hm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-s_t))
          (C := (X : ℝ) ^ (-(2 * σ))) fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1.le
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hs_re]
            exact Real.rpow_le_rpow_of_nonpos hX_pos hy.1.le (by linarith)
        rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
        refine hm.trans_eq ?_
        rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) hsm_le 2).trans_eq hpow_sq
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hint (-1) 1) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hsm_tail : ∀ {t : ℝ}, 1 ≤ |t| →
      g_sm t ≤ (9 * (X : ℝ) ^ (2 - 4 * σ)) * (t ^ 2)⁻¹ := by
    intro t ht_abs
    set ω : ℝ := -((k₀ : ℝ) * t)
    have hω_ge : |t| ≤ |ω| := by
      dsimp only [ω]; rw [abs_neg, abs_mul]
      calc |t| = 1 * |t| := (one_mul _).symm
        _ ≤ |(k₀ : ℝ)| * |t| := mul_le_mul_of_nonneg_right hk0_ge1 (abs_nonneg t)
    have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one (ht_abs.trans hω_ge)
    set s_t : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    have hden_ge : |t| ≤ ‖(1 : ℂ) - s_t‖ := by
      have h := Complex.abs_im_le_norm ((1 : ℂ) - s_t)
      have him : ((1 : ℂ) - s_t).im = -ω := by dsimp only [s_t, ω]; simp
      rw [him, abs_neg] at h
      exact hω_ge.trans h
    have hnum2_le : ‖(2 : ℂ) ^ (1 - s_t) - 1‖ ≤ 3 := by
      have htri := norm_sub_le ((2 : ℂ) ^ (1 - s_t)) 1
      have h2_norm : ‖(2 : ℂ) ^ (1 - s_t)‖ = (2 : ℝ) ^ (1 - 2 * σ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re,
          Complex.one_re, show s_t.re = 2 * σ by simp [s_t]]
      have h2_le : (2 : ℝ) ^ (1 - 2 * σ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
      rw [h2_norm, norm_one] at htri
      linarith
    have hX_norm : ‖(X : ℂ) ^ (1 - s_t)‖ = (X : ℝ) ^ (1 - 2 * σ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
        Complex.sub_re, Complex.one_re, show s_t.re = 2 * σ by simp [s_t]]
    have hsm_norm : ‖CriticalBorn.dyadicSmoothMode s_t X‖ ≤ 3 * (X : ℝ) ^ (1 - 2 * σ) / |t| := by
      unfold CriticalBorn.dyadicSmoothMode
      rw [norm_div, norm_mul, hX_norm]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnum2_le (Real.rpow_nonneg hX_pos.le _))
        (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le zero_lt_one ht_abs) hden_ge)
    dsimp only [g_sm]
    refine (pow_le_pow_left₀ (norm_nonneg _) hsm_norm 2).trans_eq ?_
    rw [div_pow, mul_pow, hpow_sq, sq_abs t, div_eq_mul_inv]
    ring
  have hright : (∫ t in (1 : ℝ)..T, g_sm t) ≤ 9 * (X : ℝ) ^ (2 - 4 * σ) := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
      intro t ht; rw [Set.uIcc_of_le hT1] at ht
      exact ((hasDerivAt_inv (lt_of_lt_of_le zero_lt_one ht.1).ne').neg).congr_deriv (neg_neg _)
    have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume 1 T :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT1] at ht
        exact pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one ht.1).ne').intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (μ := volume) hT1 (hint 1 T)
      (hci.const_mul (9 * (X : ℝ) ^ (2 - 4 * σ))) fun t ht =>
        hsm_tail (by rw [abs_of_pos (lt_of_lt_of_le zero_lt_one ht.1)]; exact ht.1)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci] at hm
    have hT_inv : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : -(T⁻¹) - -((1 : ℝ)⁻¹) ≤ 1 := by norm_num; linarith
    exact hm.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _))
  have hleft : (∫ t in (-T)..(-1), g_sm t) ≤ 9 * (X : ℝ) ^ (2 - 4 * σ) := by
    have hTle : (-T : ℝ) ≤ -1 := by linarith
    have hd : ∀ t ∈ Set.uIcc (-T) (-1 : ℝ), HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
      intro t ht; rw [Set.uIcc_of_le hTle] at ht
      have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (by norm_num)
      exact ((hasDerivAt_inv ht_neg.ne).neg).congr_deriv (neg_neg _)
    have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-T) (-1) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht => by
        rw [Set.uIcc_of_le hTle] at ht
        have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (by norm_num)
        exact pow_ne_zero 2 ht_neg.ne).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (μ := volume) hTle (hint (-T) (-1))
      (hci.const_mul (9 * (X : ℝ) ^ (2 - 4 * σ))) fun t ht =>
        hsm_tail (by
          have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (by norm_num)
          rw [abs_of_neg ht_neg]; linarith [ht.2])
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci] at hm
    have hT_inv : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : -((-1 : ℝ)⁻¹) - -((-T)⁻¹) ≤ 1 := by
      rw [show -((-1 : ℝ)⁻¹) = 1 by norm_num, inv_neg, neg_neg]
      linarith
    exact hm.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _))
  linarith

/-- **Sieve-free `ζ`-free `(log(4 X))²` all-height energy bound for the full dyadic von Mangoldt
mode (`0 < σ < 1 / 2`, `k₀ ≠ 0`, `X ≥ 2`, `T ≥ 1`):**
proved without `riemannZeta`, `zeroReSup`, PNT, or Vaughan's decomposition, upgrading `(log(4 X))⁵`
to the sharp prime-logarithm power `(log(4 X))²`. -/
theorem integral_normSq_fullDyadicVonMangoldt_le_allHeight
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_full : ℝ, 0 < C_full ∧
      ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ {X : ℕ}, 2 ≤ X → ∀ {T : ℝ}, 1 ≤ T →
        (∫ t in (-T)..T,
          ‖CriticalBorn.dyadicVonMangoldtMode
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
          C_full * (Real.log (4 * (X : ℝ))) ^ 2 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
  set C_full : ℝ := 248
  refine ⟨C_full, by dsimp only [C_full]; positivity, fun {k₀} hk₀ {X} hX2 {T} hT1 => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
  -- 1. Montgomery–Vaughan on `dyadicVonMangoldtMode`:
  let u_freq : (Finset.Ico X (2 * X)) → ℝ := fun r =>
    (k₀ : ℝ) * Real.log ((r : ℕ) : ℝ) / (2 * Real.pi)
  let c_coeff : (Finset.Ico X (2 * X)) → ℂ := fun r =>
    ((((ArithmeticFunction.vonMangoldt (r : ℕ) : ℝ) * (((r : ℕ) : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)
  have hexp_eq : ∀ t : ℝ,
      CriticalBorn.dyadicVonMangoldtMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X =
      ∑ r : Finset.Ico X (2 * X),
        c_coeff r * GaloisForLFunctions.HTGeometry.mvExp (u_freq r) t := by
    intro t
    set s_t : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    rw [Finset.sum_coe_sort (Finset.Ico X (2 * X))
      (fun n => ((((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ) *
        GaloisForLFunctions.HTGeometry.mvExp ((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) t)]
    unfold CriticalBorn.dyadicVonMangoldtMode
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hX1 (Finset.mem_Ico.mp hn).1)
    have hnc_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hcpow : (n : ℂ) ^ (-s_t) =
        (((n : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) *
          GaloisForLFunctions.HTGeometry.mvExp ((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) t := by
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hnc_ne,
        ← Complex.ofReal_log hn_pos.le]
      have hexp_split : -s_t * (Real.log (n : ℝ) : ℂ) =
          ((Real.log (n : ℝ) * (-(2 * σ)) : ℝ) : ℂ) +
            (2 * Real.pi * Complex.I *
              ((((k₀ : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) : ℝ) : ℂ)) * (t : ℂ) := by
        dsimp only [s_t]; push_cast; field_simp [Real.pi_ne_zero]; try ring
      rw [mul_comm (Real.log (n : ℝ) : ℂ) (-s_t), hexp_split, Complex.exp_add,
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]
      rfl
    rw [hcpow]; push_cast; ring
  set D : ℝ := 1 / (4 * Real.pi * (X : ℝ))
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsep : ∀ r₁ r₂ : Finset.Ico X (2 * X), r₁ ≠ r₂ → D ≤ |u_freq r₁ - u_freq r₂| := by
    intro r₁ r₂ hne
    have hnat_ne : (r₁ : ℕ) ≠ (r₂ : ℕ) := fun h => hne (Subtype.ext h)
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ico.mp r₁.2
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ico.mp r₂.2
    have hlog_gap : 1 / (2 * (X : ℝ)) ≤ |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
      · rw [abs_sub_comm]
        exact (log_sub_log_ge_inv_two_mul_exc hX1 h1_lo hlt h2_hi).trans (le_abs_self _)
      · exact (log_sub_log_ge_inv_two_mul_exc hX1 h2_lo hgt h1_hi).trans (le_abs_self _)
    have hdiff : |u_freq r₁ - u_freq r₂| =
        (|(k₀ : ℝ)| / (2 * Real.pi)) * |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| := by
      dsimp only [u_freq]
      rw [show (k₀ : ℝ) * Real.log ((r₁ : ℕ) : ℝ) / (2 * Real.pi) -
            (k₀ : ℝ) * Real.log ((r₂ : ℕ) : ℝ) / (2 * Real.pi) =
          ((k₀ : ℝ) / (2 * Real.pi)) * (Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)) by ring,
        abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [hdiff]
    calc D = (1 / (2 * Real.pi)) * (1 / (2 * (X : ℝ))) := by dsimp only [D]; ring
      _ ≤ (|(k₀ : ℝ)| / (2 * Real.pi)) * |Real.log ((r₁ : ℕ) : ℝ) - Real.log ((r₂ : ℕ) : ℝ)| :=
          mul_le_mul (div_le_div_of_nonneg_right hk0_ge1 (by positivity))
            hlog_gap (by positivity) (by positivity)
  have hmv := GaloisForLFunctions.HTGeometry.interval_integral_normSq_expSum_le
    u_freq c_coeff (a := -T) (ℓ := 2 * T) hD_pos hsep
  rw [show -T + 2 * T = T by ring] at hmv
  simp_rw [← hexp_eq] at hmv
  have hcoeff_sum :
      (∑ r : Finset.Ico X (2 * X), ‖c_coeff r‖ ^ 2) ≤ L ^ 2 * (X : ℝ) ^ (1 - 4 * σ) := by
    rw [Finset.sum_coe_sort (Finset.Ico X (2 * X))
      (fun n => ‖((((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2)]
    have hpow_2σ_sq : ((X : ℝ) ^ (-(2 * σ))) ^ 2 = (X : ℝ) ^ (-(4 * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
    have hpt : ∀ n ∈ Finset.Ico X (2 * X),
        ‖((((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2 ≤
          L ^ 2 * (X : ℝ) ^ (-(4 * σ)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hn1 : 1 ≤ n := le_trans hX1 hn_lo
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))]
      have hvm_L : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ L :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log hn_pos (by
            have : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_hi.le
            linarith))
      have hr : (n : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos hX_pos (Nat.cast_le.mpr hn_lo) (by linarith)
      have hm : (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(2 * σ)) ≤
          L * (X : ℝ) ^ (-(2 * σ)) :=
        mul_le_mul hvm_L hr (Real.rpow_nonneg hn_pos.le _) (by linarith)
      exact (pow_le_pow_left₀
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
        hm 2).trans_eq (by rw [mul_pow, hpow_2σ_sq])
    calc (∑ n ∈ Finset.Ico X (2 * X),
            ‖((((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-(2 * σ)))) : ℝ) : ℂ)‖ ^ 2)
        ≤ ∑ _n ∈ Finset.Ico X (2 * X), (L ^ 2 * (X : ℝ) ^ (-(4 * σ))) :=
          Finset.sum_le_sum hpt
      _ = (X : ℝ) * (L ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]
      _ = L ^ 2 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(4 * σ))) := by rw [Real.rpow_one]; ring
      _ = L ^ 2 * (X : ℝ) ^ (1 - 4 * σ) := by rw [← Real.rpow_add hX_pos, ← sub_eq_add_neg]
  have hvm_int :
      (∫ t in (-T)..T,
        ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
        104 * L ^ 2 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
    have hcoef_D : 2 * T + 26 / (Real.pi * D) ≤ 104 * (T + (X : ℝ)) := by
      have hid : 26 / (Real.pi * D) = 104 * (X : ℝ) := by
        dsimp only [D]; field_simp [Real.pi_ne_zero, hX_pos.ne']; ring
      rw [hid]
      linarith
    refine hmv.trans ?_
    calc (2 * T + 26 / (Real.pi * D)) * (∑ r : Finset.Ico X (2 * X), ‖c_coeff r‖ ^ 2)
        ≤ (104 * (T + (X : ℝ))) * (L ^ 2 * (X : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul hcoef_D hcoeff_sum
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 104 * L ^ 2 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by ring
  -- 2. Combine with global `L²(ℝ)` bound on `dyadicSmoothMode`:
  have hsm_int := integral_normSq_dyadicSmoothMode_le hσ0 hσ1 hk₀ hX2 hT1
  have hsm_int' :
      (∫ t in (-T)..T,
        ‖CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
        20 * L ^ 2 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by
    have hx_split : (X : ℝ) ^ (2 - 4 * σ) = (X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) := by
      rw [show (2 : ℝ) - 4 * σ = 1 + (1 - 4 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
    rw [hx_split] at hsm_int
    refine hsm_int.trans ?_
    have h1 : (X : ℝ) ≤ L ^ 2 * (T + (X : ℝ)) := by nlinarith
    calc 20 * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ))
        ≤ 20 * ((L ^ 2 * (T + (X : ℝ))) * (X : ℝ) ^ (1 - 4 * σ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)) (by norm_num)
      _ = 20 * L ^ 2 * (T + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) := by ring
  let f_diff (t : ℝ) : ℝ :=
    ‖CriticalBorn.dyadicVonMangoldtMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
      CriticalBorn.dyadicSmoothMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  let f_1 (t : ℝ) : ℝ :=
    ‖CriticalBorn.dyadicVonMangoldtMode
      (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  let f_2 (t : ℝ) : ℝ :=
    ‖CriticalBorn.dyadicSmoothMode
      (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  have hfun_s : ∀ t : ℝ,
      (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    intro t; push_cast; ring
  have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
    (continuous_const.mul continuous_id).neg
  have hc_1 : Continuous f_1 := by
    dsimp only [f_1]; simp_rw [hfun_s]
    exact ((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.norm).pow 2
  have hc_2 : Continuous f_2 := by
    dsimp only [f_2]; simp_rw [hfun_s]
    exact ((continuous_dyadicSmoothMode_line hσ1 hω_c hX1).norm).pow 2
  have hc_diff : Continuous f_diff := by
    dsimp only [f_diff]; simp_rw [hfun_s]
    exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
      (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
  have hi_12 : IntervalIntegrable (fun t : ℝ => 2 * f_1 t + 2 * f_2 t) volume (-T) T :=
    ((hc_1.const_mul 2).add (hc_2.const_mul 2)).intervalIntegrable (-T) T
  have hm_split := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hc_diff.intervalIntegrable (-T) T) hi_12 fun t _ => by
      dsimp only [f_diff, f_1, f_2]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
        (CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤
        (‖CriticalBorn.dyadicVonMangoldtMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ -
          ‖CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) ^ 2 := sq_nonneg _
      linarith
  rw [intervalIntegral.integral_add ((hc_1.const_mul 2).intervalIntegrable (-T) T)
      ((hc_2.const_mul 2).intervalIntegrable (-T) T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm_split
  dsimp only [f_diff, f_1, f_2] at hm_split
  dsimp only [C_full, L] at hvm_int hsm_int' ⊢
  linarith

/-- **Direct sieve-free `ζ`-free super-critical (`2α < θ`) growing-clock full-mode vanishing across
all `0 < σ < 1 / 2`, `0 ≤ α < 1 / 2`, and `θ > 2α` (`k₀ ≠ 0`):**
eliminates Vaughan's decomposition, all upper caps on `θ`, and the `(log(4 X))⁵` divisor penalty. -/
theorem zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_direct
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα_half : α < 1 / 2) (hθ_lo : 2 * α < θ) :
    Tendsto (fun X : ℕ =>
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
  obtain ⟨C_full, hCfull_pos, hCfull⟩ :=
    integral_normSq_fullDyadicVonMangoldt_le_allHeight hσ0 hσ1
  set δ : ℝ := min (θ - 2 * α) (1 - 2 * α)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto
      (fun X : ℕ => C_full * ((Real.log (4 * (X : ℝ))) ^ 2 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (half_pos hδ_pos)).tendsto_div_nhds_zero.comp
      h4).pow 2).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at h1
    have h2 : Tendsto
        (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 2 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 2)) 2,
        ← Real.rpow_mul (by positivity), show δ / 2 * (2 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul C_full
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 2] with X _
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
    unfold fullDyadicVonMangoldtGrowingClockMeanSq
    exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
  · filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    set T_X : ℝ := (X : ℝ) ^ θ
    have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hX_ge1 (by linarith)
    have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
    have hb := hCfull hk₀ hX2 hT_ge1
    have hms_le :
        fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X T_X ≤
          (C_full / 2) * (Real.log (4 * (X : ℝ))) ^ 2 *
            ((X : ℝ) ^ (1 - 4 * σ) + (X : ℝ) ^ (2 - 4 * σ - θ)) := by
      unfold fullDyadicVonMangoldtGrowingClockMeanSq
      have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (2 * T_X))
      refine hm.trans_eq ?_
      have hdiv_T : (T_X + (X : ℝ)) / T_X = 1 + (X : ℝ) ^ (1 - θ) := by
        rw [add_div, div_self hT_pos.ne']
        congr 1
        dsimp only [T_X]
        rw [Real.rpow_sub hX_pos, Real.rpow_one]
      have hid : (1 / (2 * T_X)) *
            (C_full * (Real.log (4 * (X : ℝ))) ^ 2 * (T_X + (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ)) =
          (C_full / 2) * (Real.log (4 * (X : ℝ))) ^ 2 *
            (((T_X + (X : ℝ)) / T_X) * (X : ℝ) ^ (1 - 4 * σ)) := by
        field_simp [hT_pos.ne']; try ring
      have hexp_join : (X : ℝ) ^ (1 - θ) * (X : ℝ) ^ (1 - 4 * σ) = (X : ℝ) ^ (2 - 4 * σ - θ) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [hid, hdiv_T, add_mul, one_mul, hexp_join]
    have hexp1 :
        (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ) ≤ 1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ), ← Real.rpow_neg hX_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
      have : δ ≤ 1 - 2 * α := min_le_right _ _
      linarith
    have hexp2 :
        (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 - 4 * σ - θ) ≤ 1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ), ← Real.rpow_neg hX_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_
      have : δ ≤ θ - 2 * α := min_le_left _ _
      linarith
    calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
          fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X T_X
        ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            ((C_full / 2) * (Real.log (4 * (X : ℝ))) ^ 2 *
              ((X : ℝ) ^ (1 - 4 * σ) + (X : ℝ) ^ (2 - 4 * σ - θ))) :=
          mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
      _ = (C_full / 2) * (Real.log (4 * (X : ℝ))) ^ 2 *
            ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ) +
              (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (2 - 4 * σ - θ)) := by ring
      _ ≤ (C_full / 2) * (Real.log (4 * (X : ℝ))) ^ 2 * (1 / (X : ℝ) ^ δ + 1 / (X : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp1 hexp2) (by positivity)
      _ = C_full * ((Real.log (4 * (X : ℝ))) ^ 2 / (X : ℝ) ^ δ) := by ring

private lemma sum_disjoint_unitWindows_le_integral
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t : ℝ, 0 ≤ g t)
    {T : ℝ} (hT0 : 0 ≤ T) (S : Finset ℝ)
    (hS_sub : ∀ τ ∈ S, τ ∈ Set.Icc (-T) T)
    (hS_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 ≤ |a - b|) :
    (∑ τ ∈ S, ∫ t in (τ - 1)..(τ + 1), g t) ≤ ∫ t in (-(T + 1))..(T + 1), g t := by
  have hgen : ∀ (n : ℕ) (F : Finset ℝ) (B : ℝ),
      F.card = n → -(T + 1) ≤ B →
      (∀ τ ∈ F, -(T + 1) ≤ τ - 1 ∧ τ + 1 ≤ B) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 ≤ |a - b|) →
      (∑ τ ∈ F, ∫ t in (τ - 1)..(τ + 1), g t) ≤ ∫ t in (-(T + 1))..B, g t := by
    intro n
    induction n with
    | zero =>
      intro F B hcard hB _ _
      rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg hB fun t _ => hg_nn t
    | succ n ih =>
      intro F B hcard _ hF_bounds hF_sep
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      set τ_m : ℝ := F.max' hne
      have hτ_mem : τ_m ∈ F := Finset.max'_mem F hne
      obtain ⟨hτ_lo, hτ_hi⟩ := hF_bounds τ_m hτ_mem
      set F' : Finset ℝ := F.erase τ_m
      have hF'_card : F'.card = n := by
        have h1 := Finset.card_erase_add_one hτ_mem
        dsimp only [F']
        omega
      have hF'_bounds : ∀ a ∈ F', -(T + 1) ≤ a - 1 ∧ a + 1 ≤ τ_m - 1 := by
        intro a ha
        have ha_mem : a ∈ F := Finset.mem_of_mem_erase ha
        have ha_ne : a ≠ τ_m := Finset.ne_of_mem_erase ha
        have ha_le : a ≤ τ_m := Finset.le_max' F a ha_mem
        have hgap := hF_sep τ_m hτ_mem a ha_mem ha_ne.symm
        rw [abs_of_nonneg (by linarith)] at hgap
        exact ⟨(hF_bounds a ha_mem).1, by linarith⟩
      have hF'_sep : ∀ a ∈ F', ∀ b ∈ F', a ≠ b → 2 ≤ |a - b| :=
        fun a ha b hb => hF_sep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have hrec := ih F' (τ_m - 1) hF'_card hτ_lo hF'_bounds hF'_sep
      rw [← Finset.insert_erase hτ_mem, Finset.sum_insert (Finset.notMem_erase τ_m F)]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-(T + 1)) (τ_m - 1))
        (hg_cont.intervalIntegrable (τ_m - 1) (τ_m + 1))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-(T + 1)) (τ_m + 1))
        (hg_cont.intervalIntegrable (τ_m + 1) B)
      have htail_nn : 0 ≤ ∫ t in (τ_m + 1)..B, g t :=
        intervalIntegral.integral_nonneg hτ_hi fun t _ => hg_nn t
      linarith
  exact hgen S.card S (T + 1) rfl (by linarith)
    (fun τ hτ => ⟨by linarith [(hS_sub τ hτ).1], by linarith [(hS_sub τ hτ).2]⟩) hS_sep

/-- **Unconditional `ζ`-free sparse-resonance exception cardinality bound for the sieve-free full
dyadic von Mangoldt mode (`0 < σ < 1 / 2`, `k₀ ≠ 0`, `0 ≤ α < 1 / 2`, `0 ≤ θ ≤ 1`):**
every finite `2`-separated set `S ⊆ [-X^θ, X^θ]` of exceptional unit-window centers satisfying
`SlideMS_full(σ, k₀, X, τ) ≥ K X^{2(1 - 2σ - α)}` (`K > 0`) has cardinality bounded by
`(C_exc / K) (log(4 X))² X^{2α}` (hence `S.card / X^θ → 0` whenever `2α < θ ≤ 1`). -/
theorem card_badSlidingWindows_fullMode_le_zetaFree
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_exc : ℝ, 0 < C_exc ∧
      ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ {α θ K : ℝ}, 0 ≤ α → α < 1 / 2 → 0 ≤ θ → θ ≤ 1 → 0 < K →
        ∀ {X : ℕ}, 2 ≤ X → ∀ (S : Finset ℝ),
          (∀ τ ∈ S, τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
          (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 ≤ |a - b|) →
          (∀ τ ∈ S,
            K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ≤
              fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ) →
          (S.card : ℝ) ≤ (C_exc / K) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (2 * α) := by
  obtain ⟨C_full, hCfull_pos, hCfull⟩ :=
    integral_normSq_fullDyadicVonMangoldt_le_allHeight hσ0 hσ1
  refine ⟨(3 / 2) * C_full, by positivity,
    fun {k₀} hk₀ {α θ K} _ _ _ hθ1 hK {X} hX2 S hS_sub hS_sep hS_big => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
  have hT_le_X : (X : ℝ) ^ θ ≤ (X : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ1).trans_eq (Real.rpow_one _)
  let g_vm (t : ℝ) : ℝ :=
    ‖CriticalBorn.dyadicVonMangoldtMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
      CriticalBorn.dyadicSmoothMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  have hg_cont : Continuous g_vm := by
    dsimp only [g_vm]
    have hfun : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    simp_rw [hfun]
    have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
      (continuous_const.mul continuous_id).neg
    exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
      (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
  have hdisj := sum_disjoint_unitWindows_le_integral hg_cont (fun _ => sq_nonneg _)
    hT_pos.le S hS_sub hS_sep
  have hsum_lo :
      (S.card : ℝ) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ≤
        ∑ τ ∈ S, fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ := by
    calc (S.card : ℝ) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))
        = ∑ _τ ∈ S, (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ S, fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ :=
          Finset.sum_le_sum hS_big
  have hsum_hi :
      (∑ τ ∈ S, fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ) ≤
        ((3 / 2) * C_full) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (2 - 4 * σ) := by
    unfold fullDyadicVonMangoldtShiftedUnitMeanSq
    rw [← Finset.mul_sum]
    have hmv := hCfull hk₀ hX2 (T := (X : ℝ) ^ θ + 1) (by linarith)
    have hTX_le : ((X : ℝ) ^ θ + 1) + (X : ℝ) ≤ 3 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      linarith
    have hmv' :
        (∫ t in (-((X : ℝ) ^ θ + 1))..((X : ℝ) ^ θ + 1), g_vm t) ≤
          3 * C_full * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (2 - 4 * σ) := by
      calc (∫ t in (-((X : ℝ) ^ θ + 1))..((X : ℝ) ^ θ + 1), g_vm t)
          ≤ C_full * (Real.log (4 * (X : ℝ))) ^ 2 * (3 * (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) :=
            hmv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hTX_le (by positivity))
              (Real.rpow_nonneg hX_pos.le _))
        _ = 3 * C_full * (Real.log (4 * (X : ℝ))) ^ 2 *
              ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 - 4 * σ)) := by rw [Real.rpow_one]; ring
        _ = 3 * C_full * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (2 - 4 * σ) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
    have hm := mul_le_mul_of_nonneg_left (hdisj.trans hmv') (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have htot := hsum_lo.trans hsum_hi
  have hden_pos : 0 < K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
    mul_pos hK (Real.rpow_pos_of_pos hX_pos _)
  rw [← le_div_iff₀ hden_pos] at htot
  refine htot.trans_eq ?_
  have hrpow_id : (X : ℝ) ^ (2 - 4 * σ) =
      (X : ℝ) ^ (2 * α) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  rw [hrpow_id]
  have hXr_ne : (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  field_simp [hK.ne', hXr_ne]; try ring

/-- **Unconditional `ζ`-free sparse-resonance exception cardinality bound for pure Type-II sliding
unit windows (`0 < σ < 1 / 2`, `k₀ ≠ 0`, `V ≥ 1`, `0 ≤ α < 1 / 2`, `0 ≤ θ ≤ 1`):**
every finite `2`-separated set `S ⊆ [-X^θ, X^θ]` where
`SlideMS_II(σ, k₀, U, V, X, τ) ≥ K X^{2(1 - 2σ - α)}` (`K > 0`) satisfies
`S.card ≤ (C_exc_II / K) (log(4 X))⁵ X^{2α}`. -/
theorem card_badSlidingWindows_typeII_le_zetaFree
    {σ : ℝ} (hσ0 : 0 < σ) :
    ∃ C_exc_II : ℝ, 0 < C_exc_II ∧
      ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ (U : ℕ) {V : ℕ}, 1 ≤ V →
        ∀ {α θ K : ℝ}, 0 ≤ α → α < 1 / 2 → 0 ≤ θ → θ ≤ 1 → 0 < K →
          ∀ {X : ℕ}, 2 ≤ X → ∀ (S : Finset ℝ),
            (∀ τ ∈ S, τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
            (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 ≤ |a - b|) →
            (∀ τ ∈ S,
              K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ≤
                jetClearedTypeIIShiftedUnitMeanSq σ k₀ U V X τ) →
            (S.card : ℝ) ≤ (C_exc_II / K) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 * α) := by
  obtain ⟨C_MV, hCMV_pos, hCMV⟩ := jetClearedDyadicTypeIIMode_growingClock_meanSquare_le
  refine ⟨4 * C_MV, by positivity,
    fun {k₀} hk₀ U {V} hV1 {α θ K} _ _ _ hθ1 hK {X} hX2 S hS_sub hS_sep hS_big => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
  have hT_le_X : (X : ℝ) ^ θ ≤ (X : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ1).trans_eq (Real.rpow_one _)
  let g_II (t : ℝ) : ℝ :=
    ‖jetClearedDyadicTypeIIMode U V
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
  have hdisj := sum_disjoint_unitWindows_le_integral hg_cont (fun _ => sq_nonneg _)
    hT_pos.le S hS_sub hS_sep
  have hsum_lo :
      (S.card : ℝ) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ≤
        ∑ τ ∈ S, jetClearedTypeIIShiftedUnitMeanSq σ k₀ U V X τ := by
    calc (S.card : ℝ) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))
        = ∑ _τ ∈ S, (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ S, jetClearedTypeIIShiftedUnitMeanSq σ k₀ U V X τ :=
          Finset.sum_le_sum hS_big
  set T₁ : ℝ := (X : ℝ) ^ θ + 1
  have hT₁_ge1 : 1 ≤ T₁ := by dsimp only [T₁]; linarith
  have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one hT₁_ge1
  have hmv := hCMV hσ0 hk₀ U hV1 hX2 hT₁_ge1
  unfold jetClearedGrowingClockMeanSq at hmv
  have hmv_int :
      (∫ t in (-T₁)..T₁, g_II t) ≤
        8 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 - 4 * σ) := by
    have hm := mul_le_mul_of_nonneg_left hmv (by positivity : 0 ≤ 2 * T₁)
    have hlhs : (2 * T₁) * ((1 / (2 * T₁)) * ∫ t in (-T₁)..T₁, g_II t) =
        ∫ t in (-T₁)..T₁, g_II t := by field_simp [hT₁_pos.ne']
    rw [hlhs] at hm
    have hrhs :
        (2 * T₁) * (C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
            ((X : ℝ) ^ (2 - 4 * σ) / T₁ + (X : ℝ) ^ (1 - 4 * σ))) =
          2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
            ((X : ℝ) ^ (2 - 4 * σ) + T₁ * (X : ℝ) ^ (1 - 4 * σ)) := by
      field_simp [hT₁_pos.ne']; try ring
    rw [hrhs] at hm
    have hT₁_le : T₁ ≤ 3 * (X : ℝ) := by
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      dsimp only [T₁]; linarith
    have hprod_T₁ : T₁ * (X : ℝ) ^ (1 - 4 * σ) ≤ 3 * (X : ℝ) ^ (2 - 4 * σ) := by
      calc T₁ * (X : ℝ) ^ (1 - 4 * σ)
          ≤ (3 * (X : ℝ)) * (X : ℝ) ^ (1 - 4 * σ) :=
            mul_le_mul_of_nonneg_right hT₁_le (Real.rpow_nonneg hX_pos.le _)
        _ = 3 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 - 4 * σ)) := by rw [Real.rpow_one]; ring
        _ = 3 * (X : ℝ) ^ (2 - 4 * σ) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
    exact hm.trans (by
      have hc_nn : 0 ≤ 2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 := by
        have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
        have : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      nlinarith)
  have hsum_hi :
      (∑ τ ∈ S, jetClearedTypeIIShiftedUnitMeanSq σ k₀ U V X τ) ≤
        (4 * C_MV) * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 - 4 * σ) := by
    unfold jetClearedTypeIIShiftedUnitMeanSq
    rw [← Finset.mul_sum]
    have hm := mul_le_mul_of_nonneg_left (hdisj.trans hmv_int) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have htot := hsum_lo.trans hsum_hi
  have hden_pos : 0 < K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
    mul_pos hK (Real.rpow_pos_of_pos hX_pos _)
  rw [← le_div_iff₀ hden_pos] at htot
  refine htot.trans_eq ?_
  have hrpow_id : (X : ℝ) ^ (2 - 4 * σ) =
      (X : ℝ) ^ (2 * α) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  rw [hrpow_id]
  have hXr_ne : (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
  field_simp [hK.ne', hXr_ne]; try ring

/-- **Zero-exception `RiemannHypothesis` equivalence across polynomial bandwidth `0 ≤ θ < 1`
(`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
whereas `ζ`-free dispersion unconditionally bounds the bad unit-window count by
`O((log(4 X))² X^{2α})`, `RiemannHypothesis` holds if and only if for every `0 < α < 1 / 2` there
exists a finite threshold `K > 0` at which the set of bad unit-window centers in `[-X^θ, X^θ]` is
identically empty for all `X ≥ 2`. -/
theorem rh_iff_zero_badSlidingWindows_powerBandwidth
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
          {τ ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) |
            K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) <
              fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X τ} = ∅ := by
  rw [rh_iff_powerBandwidth_slidingFullMode hσ0 hσ1 hθ0 hθ1 hk₀]
  unfold PowerBandwidthSlidingFullModeReading
  simp only [sub_zero]
  constructor
  · intro hread α hα0 hα_half
    obtain ⟨K, hK_pos, hK⟩ := hread α hα0 hα_half
    refine ⟨K, hK_pos, fun X hX2 => Set.eq_empty_iff_forall_notMem.mpr fun τ hτ => ?_⟩
    exact not_lt.mpr (hK X hX2 τ hτ.1) hτ.2
  · intro hemp α hα0 hα_half
    obtain ⟨K, hK_pos, hK⟩ := hemp α hα0 hα_half
    refine ⟨K, hK_pos, fun X hX2 τ hτ => not_lt.mp fun hgt => ?_⟩
    have hmem : τ ∈ {u ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) |
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) <
          fullDyadicVonMangoldtShiftedUnitMeanSq σ k₀ X u} := ⟨hτ, hgt⟩
    rw [hK X hX2] at hmem
    exact hmem

/-! ### Part 2: Smooth–Rough Sign-Opposition Trichotomy of `jetClearedDualFactor` and Semiprime Type-II Formula -/

private lemma jetClearedMoebius_eq_moebius_of_le {V d : ℕ} (hd1 : 1 ≤ d) (hdV : d ≤ V) :
    jetClearedMoebius V d = (ArithmeticFunction.moebius d : ℝ) := by
  unfold jetClearedMoebius
  change (if d = 0 then _ else _) = _
  rw [if_neg (by omega), if_pos hdV]

private lemma jetClearedMoebius_eq_zero_of_gt {V d : ℕ} (hgt : 32 * V < d) :
    jetClearedMoebius V d = 0 := by
  unfold jetClearedMoebius
  change (if d = 0 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **Smooth–rough invariance of `(ζ * μ̂_V)` and `jetClearedDualFactor V` (`V ≥ 1`):**
for every `32 V`-rough integer `r ≥ 1` (`∀ p prime, p ∣ r → 32 V < p`) and every `m ≥ 1`,
`((ζ : ArithmeticFunction ℝ) * jetClearedMoebius V) (m * r) = ((ζ : ArithmeticFunction ℝ) * jetClearedMoebius V) m`,
and whenever `1 < m * r`, `jetClearedDualFactor V (m * r) = -(((ζ : ArithmeticFunction ℝ) * jetClearedMoebius V) m)`. -/
theorem jetClearedDualFactor_mul_rough_eq
    {V m r : ℕ} (_hV : 1 ≤ V) (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ r → 32 * V < p) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) (m * r)) =
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) m) ∧
    (1 < m * r →
      jetClearedDualFactor V (m * r) =
        -(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) m)) := by
  have hconv :
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) (m * r)) =
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) m) := by
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_apply]
    have hsub : m.divisors ⊆ (m * r).divisors := fun d hd => by
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
      exact Nat.mem_divisors.mpr ⟨hd_dvd.trans (dvd_mul_right m r),
        Nat.ne_zero_of_lt (Nat.mul_pos hm1 hr1)⟩
    symm
    refine Finset.sum_subset hsub fun d hd_mr hnot_m => ?_
    by_cases hd_hi : 32 * V < d
    · exact jetClearedMoebius_eq_zero_of_gt hd_hi
    · have hd_hi' : d ≤ 32 * V := not_lt.mp hd_hi
      have hd_dvd_mr : d ∣ m * r := (Nat.mem_divisors.mp hd_mr).1
      have hcop : Nat.Coprime d r := by
        refine Nat.coprime_of_dvd fun p hp hp_d hp_r => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_mr (Nat.mul_pos hm1 hr1)
        have hp_le_d : p ≤ d := Nat.le_of_dvd hd1 hp_d
        have hp_gt : 32 * V < p := hrough p hp hp_r
        omega
      have hd_dvd_m : d ∣ m := hcop.dvd_of_dvd_mul_right hd_dvd_mr
      exact absurd (Nat.mem_divisors.mpr ⟨hd_dvd_m, Nat.ne_zero_of_lt hm1⟩) hnot_m
  refine ⟨hconv, fun hgt1 => ?_⟩
  unfold jetClearedDualFactor
  rw [af_sub_apply, ArithmeticFunction.one_apply, if_neg (by omega),
    hconv, zero_sub]

/-- **Exact smooth–rough sign-opposition trichotomy of `jetClearedDualFactor V` (`V ≥ 1`):**
for every `32 V`-rough integer `r ≥ 1` (`∀ p prime, p ∣ r → 32 V < p`):
1. if `1 < r`, `jetClearedDualFactor V r = -1`;
2. for every `2 ≤ m ≤ V`, `jetClearedDualFactor V (m * r) = 0`;
3. for every pair of distinct primes `p₁ ≠ p₂` with `p₁ ≤ V`, `p₂ ≤ V`, and `32 V < p₁ * p₂`,
   `jetClearedDualFactor V (p₁ * p₂ * r) = 1`. -/
theorem jetClearedDualFactor_sign_opposition_trichotomy
    {V r : ℕ} (hV : 1 ≤ V) (hr1 : 1 ≤ r)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ r → 32 * V < p) :
    (1 < r → jetClearedDualFactor V r = -1) ∧
    (∀ {m : ℕ}, 2 ≤ m → m ≤ V → jetClearedDualFactor V (m * r) = 0) ∧
    (∀ {p₁ p₂ : ℕ}, Nat.Prime p₁ → Nat.Prime p₂ → p₁ ≠ p₂ →
      p₁ ≤ V → p₂ ≤ V → 32 * V < p₁ * p₂ →
      jetClearedDualFactor V (p₁ * p₂ * r) = 1) := by
  refine ⟨fun hgt1 => ?_, fun {m} hm2 hmV => ?_,
    fun {p₁ p₂} hp₁ hp₂ hne hp₁V hp₂V hprod_gt => ?_⟩
  · have h := (jetClearedDualFactor_mul_rough_eq hV (le_rfl : 1 ≤ 1) hr1 hrough).2
      (by simpa only [one_mul] using hgt1)
    rw [one_mul] at h
    rw [h, ArithmeticFunction.coe_zeta_mul_apply, Nat.divisors_one, Finset.sum_singleton,
      jetClearedMoebius_eq_moebius_of_le le_rfl hV, ArithmeticFunction.moebius_apply_one,
      Int.cast_one]
  · have hmr_gt1 : 1 < m * r := by nlinarith
    have h := (jetClearedDualFactor_mul_rough_eq hV (by omega : 1 ≤ m) hr1 hrough).2 hmr_gt1
    obtain ⟨_, _, hprops⟩ := jetClearedDualFactor_properties
    have h0 := (hprops hV).2.1 (by omega : 1 ≤ m) hmV
    unfold jetClearedDualFactor at h0
    rw [af_sub_apply, ArithmeticFunction.one_apply, if_neg (by omega),
      zero_sub] at h0
    rwa [h]
  · have hm1 : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
    have hmr_gt1 : 1 < p₁ * p₂ * r := by
      have : 2 ≤ p₁ := hp₁.two_le
      have : 2 ≤ p₂ := hp₂.two_le
      nlinarith
    have h := (jetClearedDualFactor_mul_rough_eq hV hm1 hr1 hrough).2 hmr_gt1
    rw [h, ArithmeticFunction.coe_zeta_mul_apply]
    have hdivs : (p₁ * p₂).divisors = ({1, p₁, p₂, p₁ * p₂} : Finset ℕ) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hd_dvd, _⟩
        by_cases hp₁_d : p₁ ∣ d
        · obtain ⟨k, rfl⟩ := hp₁_d
          have hk_dvd : k ∣ p₂ := Nat.dvd_of_mul_dvd_mul_left hp₁.pos hd_dvd
          rcases hp₂.eq_one_or_self_of_dvd k hk_dvd with rfl | rfl
          · exact Or.inr (Or.inl (mul_one p₁))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · have hcop_d : Nat.Coprime d p₁ :=
            ((hp₁.coprime_iff_not_dvd).mpr hp₁_d).symm
          have hd_p₂ : d ∣ p₂ := hcop_d.dvd_of_dvd_mul_left hd_dvd
          rcases hp₂.eq_one_or_self_of_dvd d hd_p₂ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
      · rintro (hd | hd | hd | hd) <;> rw [hd]
        · exact ⟨one_dvd _, (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)⟩
        · exact ⟨dvd_mul_right p₁ p₂, (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)⟩
        · exact ⟨dvd_mul_left p₂ p₁, (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)⟩
        · exact ⟨dvd_rfl, (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)⟩
    have h1_not : (1 : ℕ) ∉ ({p₁, p₂, p₁ * p₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hp₁.ne_one.symm, hp₂.ne_one.symm, ?_⟩
      have : 2 ≤ p₁ := hp₁.two_le; have : 2 ≤ p₂ := hp₂.two_le; omega
    have hp₁_not : p₁ ∉ ({p₂, p₁ * p₂} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne, ?_⟩
      have : 2 ≤ p₂ := hp₂.two_le; have : 1 ≤ p₁ := hp₁.pos; nlinarith
    have hp₂_not : p₂ ∉ ({p₁ * p₂} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      have : 2 ≤ p₁ := hp₁.two_le; have : 1 ≤ p₂ := hp₂.pos; nlinarith
    rw [hdivs, Finset.sum_insert h1_not, Finset.sum_insert hp₁_not, Finset.sum_insert hp₂_not,
      Finset.sum_singleton,
      jetClearedMoebius_eq_moebius_of_le le_rfl hV,
      jetClearedMoebius_eq_moebius_of_le hp₁.pos hp₁V,
      jetClearedMoebius_eq_moebius_of_le hp₂.pos hp₂V,
      jetClearedMoebius_eq_zero_of_gt hprod_gt,
      ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp₁,
      ArithmeticFunction.moebius_apply_prime hp₂]
    norm_num

/-- **Exact collapsed Type-II Dirichlet coefficient on rough semiprimes (`V ≥ 1`):**
for every pair of distinct primes `p ≠ q` satisfying `max U (32 V) < p` and `max U (32 V) < q`,
`jetClearedTypeIICoeff U V (p * q) = -Real.log ((p * q : ℕ) : ℝ)`. -/
theorem jetClearedTypeIICoeff_semiprime_eq_neg_log
    (U : ℕ) {V p q : ℕ} (hV : 1 ≤ V)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp_gt : max U (32 * V) < p) (hq_gt : max U (32 * V) < q) :
    jetClearedTypeIICoeff U V (p * q) = -Real.log ((p * q : ℕ) : ℝ) := by
  have hpU : U < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hqU : U < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hp32 : 32 * V < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hq32 : 32 * V < q := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hτ_p : jetClearedDualFactor V p = -1 :=
    (jetClearedDualFactor_sign_opposition_trichotomy hV hp.pos
      (fun r hr hr_p => by
        rcases hp.eq_one_or_self_of_dvd r hr_p with rfl | rfl
        · exact absurd rfl hr.ne_one
        · exact hp32)).1 hp.one_lt
  have hτ_q : jetClearedDualFactor V q = -1 :=
    (jetClearedDualFactor_sign_opposition_trichotomy hV hq.pos
      (fun r hr hr_q => by
        rcases hq.eq_one_or_self_of_dvd r hr_q with rfl | rfl
        · exact absurd rfl hr.ne_one
        · exact hq32)).1 hq.one_lt
  have hτ_1 : jetClearedDualFactor V 1 = 0 := by
    obtain ⟨_, _, hprops⟩ := jetClearedDualFactor_properties
    exact (hprops hV).2.1 le_rfl hV
  have hanti :
      (p * q).divisorsAntidiagonal =
        ({(1, p * q), (p, q), (q, p), (p * q, 1)} : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, _⟩
      have hp_dvd : p ∣ a * b := ⟨q, hab⟩
      rcases hp.dvd_mul.mp hp_dvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hkb : k * b = q :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hab)
        rcases hq.eq_one_or_self_of_dvd b ⟨k, by rw [mul_comm, hkb]⟩ with rfl | rfl
        · rw [mul_one] at hkb; subst hkb; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by rw [hkb, one_mul])
          subst hk1; rw [mul_one]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hak : a * k = q :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hab)
        rcases hq.eq_one_or_self_of_dvd a ⟨k, hak.symm⟩ with rfl | rfl
        · rw [one_mul] at hak; subst hak; exact Or.inl ⟨rfl, rfl⟩
        · have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hak, mul_one])
          subst hk1; rw [mul_one]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
      · exact ⟨one_mul _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨rfl, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨mul_comm q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩
      · exact ⟨mul_one _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hne1 : ((1 : ℕ), p * q) ∉ ({(p, q), (q, p), (p * q, 1)} : Finset (ℕ × ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨fun h _ => absurd h.symm hp.ne_one, fun h _ => absurd h.symm hq.ne_one, fun h _ => ?_⟩
    have : 2 ≤ p := hp.two_le; have : 2 ≤ q := hq.two_le; nlinarith
  have hne2 : (p, q) ∉ ({(q, p), (p * q, 1)} : Finset (ℕ × ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h _ => hpq h, fun _ hq1 => hq.ne_one hq1⟩
  have hne3 : (q, p) ∉ ({(p * q, 1)} : Finset (ℕ × ℕ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    exact fun _ hp1 => hp.ne_one hp1
  unfold jetClearedTypeIICoeff
  rw [ArithmeticFunction.mul_apply, hanti,
    Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
  simp only [af_sub_apply, _root_.RHTower.Sieve.truncAF_apply,
    ArithmeticFunction.vonMangoldt_apply_one, ite_self, sub_self, zero_mul,
    hτ_1, mul_zero, add_zero,
    if_neg (not_le.mpr hpU), if_neg (not_le.mpr hqU), sub_zero,
    ArithmeticFunction.vonMangoldt_apply_prime hp,
    ArithmeticFunction.vonMangoldt_apply_prime hq, hτ_p, hτ_q]
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)]
  ring

/-! ### Part 3: The Bilinear Sign-Destruction Barrier and Unconditional Over-Height Power Cancellation -/

/-- Sign-stripped collapsed Type-II Dirichlet-coefficient `L¹` envelope
`∑_{X ≤ n < 2 X} |jetClearedTypeIICoeff U V n| n^{-2σ}`. -/
def jetClearedTypeIICoeffAbsMode (U V : ℕ) (σ : ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U V n| * (n : ℝ) ^ (-(2 * σ))

private lemma exists_unconditional_dyadic_theta_lower :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ {a b : ℕ}, Y₀ ≤ a → 2 * a ≤ b + 2 → b ≤ 2 * a + 2 →
      (a : ℝ) / 2 ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
  have h78 : _root_.RHTower.zeroReSup < 7 / 8 :=
    lt_of_le_of_lt zeroReSup_le_69993_div_80000 (by norm_num)
  obtain ⟨C_psi, hCpsi_nn, hCpsi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow h78
  obtain ⟨C_pt, hCpt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set K_θ : ℝ := C_psi + max C_pt 0 + 1
  have hK_pos : 0 < K_θ := by
    have : 0 ≤ max C_pt 0 := le_max_right _ _
    linarith
  have hθ_err : ∀ n : ℕ, 2 ≤ n → |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ K_θ * (n : ℝ) ^ (7 / 8 : ℝ) := by
    intro n hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp := hCpsi (n : ℝ) hn1
    have hpt : |Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)| ≤
        max C_pt 0 * (n : ℝ) ^ (7 / 8 : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi (n : ℝ)))]
      calc Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
          ≤ C_pt * Real.sqrt (n : ℝ) := hCpt (n : ℝ)
        _ ≤ max C_pt 0 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _)
        _ ≤ max C_pt 0 * (n : ℝ) ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (le_max_right _ _)
    have htri : |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤
        |Chebyshev.psi (n : ℝ) - (n : ℝ)| + |Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)| := by
      have hsub : Chebyshev.theta (n : ℝ) - (n : ℝ) =
          (Chebyshev.psi (n : ℝ) - (n : ℝ)) + (Chebyshev.theta (n : ℝ) - Chebyshev.psi (n : ℝ)) := by ring
      rw [hsub, abs_sub_comm (Chebyshev.psi (n : ℝ)) (Chebyshev.theta (n : ℝ))]
      exact abs_add_le _ _
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow hn1 (by norm_num)
    dsimp only [K_θ]
    nlinarith
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 16).and (hlim.eventually_ge_atTop (16 * K_θ + 16)))
  refine ⟨Y₀, le_trans (by norm_num) (hY₀ Y₀ le_rfl).1, fun {a b} ha_ge hba_lo hba_hi => ?_⟩
  obtain ⟨hY16, ha_rpow⟩ := hY₀ a ha_ge
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hab : a ≤ b := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have htheta_diff :
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)) =
        Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
    have hu : (Finset.Ioc 0 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime =
        (Finset.Ioc 0 b).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun h => h.elim (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨h0, h1.trans hab⟩, hp⟩)
          (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨by omega, h1⟩, hp⟩),
        fun ⟨⟨h0, h1⟩, hp⟩ => by
          by_cases hpa : p ≤ a
          · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
          · exact Or.inr ⟨⟨Nat.lt_of_not_ge hpa, h1⟩, hp⟩⟩
    have hd : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [← hu, Finset.sum_union hd, add_sub_cancel_left]
  rw [htheta_diff]
  have hea := (abs_le.mp (hθ_err a ha2)).2
  have heb := (abs_le.mp (hθ_err b hb2)).1
  have hb_le_3a : (b : ℝ) ≤ 4 * (a : ℝ) := by
    have : b ≤ 4 * a := by omega
    exact_mod_cast this
  have hb_rpow : (b : ℝ) ^ (7 / 8 : ℝ) ≤ 4 * (a : ℝ) ^ (7 / 8 : ℝ) := by
    calc (b : ℝ) ^ (7 / 8 : ℝ)
        ≤ (4 * (a : ℝ)) ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg b) hb_le_3a (by norm_num)
      _ = (4 : ℝ) ^ (7 / 8 : ℝ) * (a : ℝ) ^ (7 / 8 : ℝ) :=
          Real.mul_rpow (by norm_num) ha_pos.le
      _ ≤ 4 * (a : ℝ) ^ (7 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha_pos.le _)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7 / 8 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 4)
  have hK_small : 5 * K_θ * (a : ℝ) ^ (7 / 8 : ℝ) + 2 ≤ (a : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_right ha_rpow (Real.rpow_nonneg ha_pos.le (7 / 8 : ℝ))
    rw [← Real.rpow_add ha_pos, show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one] at hm
    have ha16 : (16 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hY16
    have ha78_ge1 : (1 : ℝ) ≤ (a : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have hba_cast : 2 * (a : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hba_lo
  have hKb : K_θ * (b : ℝ) ^ (7 / 8 : ℝ) ≤ 4 * (K_θ * (a : ℝ) ^ (7 / 8 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hb_rpow hK_pos.le
    linarith
  linarith

private lemma jetClearedTypeIICoeffAbsMode_ge_of_bounds
    {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {Y₀ X U V B : ℕ} (hY₀4 : 4 ≤ Y₀) (hX16 : 16 ≤ X) (hV1 : 1 ≤ V)
    (hB_gt : max U (32 * V) < B) (hB_ge_Y₀ : Y₀ ≤ B)
    (h16B_sq : 16 * B * B ≤ X)
    (hθ_dyad : ∀ {a b : ℕ}, Y₀ ≤ a → 2 * a ≤ b + 2 → b ≤ 2 * a + 2 →
      (a : ℝ) / 2 ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)) :
    (X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ))) ≤
      jetClearedTypeIICoeffAbsMode U V σ X := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB1 : 1 ≤ B := le_trans (by omega) hB_ge_Y₀
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
  let Q_set : Finset ℕ := (Finset.Ioc B (2 * B)).filter Nat.Prime
  let P_set : ℕ → Finset ℕ := fun q =>
    (Finset.Ioc ((X - 1) / q) ((2 * X - 1) / q)).filter Nat.Prime
  have hmaps_pq : ∀ {q p : ℕ}, q ∈ Q_set → p ∈ P_set q → p * q ∈ Finset.Ico X (2 * X) := by
    intro q p hq_mem hp_mem
    have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq_mem).2
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1
    have hhi : p * q ≤ 2 * X - 1 := (Nat.le_div_iff_mul_le hq_prime.pos).mp hp_hi
    have hlo : ¬(p * q ≤ X - 1) := fun h =>
      not_le.mpr hp_lo ((Nat.le_div_iff_mul_le hq_prime.pos).mpr h)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hp_gt_2B : ∀ {q p : ℕ}, q ∈ Q_set → p ∈ P_set q → 2 * B < p := by
    intro q p hq_mem hp_mem
    obtain ⟨_, hq_hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_mem).1
    have hmul_gt : X ≤ p * q := (Finset.mem_Ico.mp (hmaps_pq hq_mem hp_mem)).1
    have h16_gt : (2 * B) * (2 * B) < 16 * B * B := by nlinarith only [hB1]
    have hp_mul : (2 * B) * (2 * B) < p * (2 * B) :=
      lt_of_lt_of_le h16_gt (le_trans h16B_sq (le_trans hmul_gt (Nat.mul_le_mul_left p hq_hi)))
    exact (Nat.mul_lt_mul_right (by omega : 0 < 2 * B)).mp hp_mul
  have hinj : ∀ z₁ ∈ Q_set.sigma P_set, ∀ z₂ ∈ Q_set.sigma P_set,
      z₁.2 * z₁.1 = z₂.2 * z₂.1 → z₁ = z₂ := by
    rintro ⟨q₁, p₁⟩ hz₁ ⟨q₂, p₂⟩ hz₂ heq
    dsimp only at heq
    obtain ⟨hq₁_m, hp₁_m⟩ := Finset.mem_sigma.mp hz₁
    obtain ⟨hq₂_m, hp₂_m⟩ := Finset.mem_sigma.mp hz₂
    have hq₁_p : Nat.Prime q₁ := (Finset.mem_filter.mp hq₁_m).2
    have hq₂_p : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_m).2
    have hp₂_p : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂_m).2
    have hq₁_hi : q₁ ≤ 2 * B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁_m).1).2
    have hp₂_gt : 2 * B < p₂ := hp_gt_2B hq₂_m hp₂_m
    have hq₁_dvd : q₁ ∣ p₂ * q₂ := ⟨p₁, by rw [← heq, mul_comm]⟩
    have hq_eq : q₁ = q₂ := by
      rcases hq₁_p.dvd_mul.mp hq₁_dvd with hd_p₂ | hd_q₂
      · rcases hp₂_p.eq_one_or_self_of_dvd q₁ hd_p₂ with h1 | hsame
        · exact absurd h1 hq₁_p.ne_one
        · omega
      · rcases hq₂_p.eq_one_or_self_of_dvd q₁ hd_q₂ with h1 | hsame
        · exact absurd h1 hq₁_p.ne_one
        · exact hsame
    subst hq_eq
    have hp_eq : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hq₁_p.pos heq
    subst hp_eq
    rfl
  have himg_sub : (Q_set.sigma P_set).image (fun z => z.2 * z.1) ⊆ Finset.Ico X (2 * X) := by
    intro n hn
    obtain ⟨⟨q, p⟩, hz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hq_m, hp_m⟩ := Finset.mem_sigma.mp hz
    exact hmaps_pq hq_m hp_m
  have hsum_ge_sigma :
      (∑ q ∈ Q_set, ∑ p ∈ P_set q,
          |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ))) ≤
        jetClearedTypeIICoeffAbsMode U V σ X := by
    unfold jetClearedTypeIICoeffAbsMode
    calc (∑ q ∈ Q_set, ∑ p ∈ P_set q,
            |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)))
        = ∑ z ∈ Q_set.sigma P_set,
            |jetClearedTypeIICoeff U V (z.2 * z.1)| * ((z.2 * z.1 : ℕ) : ℝ) ^ (-(2 * σ)) :=
          (Finset.sum_sigma Q_set P_set fun z =>
            |jetClearedTypeIICoeff U V (z.2 * z.1)| * ((z.2 * z.1 : ℕ) : ℝ) ^ (-(2 * σ))).symm
      _ = ∑ n ∈ (Q_set.sigma P_set).image (fun z => z.2 * z.1),
            |jetClearedTypeIICoeff U V n| * (n : ℝ) ^ (-(2 * σ)) :=
          (Finset.sum_image
            (f := fun n : ℕ => |jetClearedTypeIICoeff U V n| * (n : ℝ) ^ (-(2 * σ)))
            (g := fun z : (_ : ℕ) × ℕ => z.2 * z.1)
            fun z₁ hz₁ z₂ hz₂ h => hinj z₁ hz₁ z₂ hz₂ h).symm
      _ ≤ ∑ n ∈ Finset.Ico X (2 * X),
            |jetClearedTypeIICoeff U V n| * (n : ℝ) ^ (-(2 * σ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfiber_ge : ∀ q ∈ Q_set,
      ((1 / 8 : ℝ) * (X : ℝ) ^ (1 - 2 * σ)) * (1 / (q : ℝ)) ≤
        ∑ p ∈ P_set q,
          |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) := by
    intro q hq_m
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_m).1
    have hq_p : Nat.Prime q := (Finset.mem_filter.mp hq_m).2
    have hpt_p : ∀ p ∈ P_set q,
        ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) * Real.log (p : ℝ) ≤
          |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) := by
      intro p hp_m
      have hp_p : Nat.Prime p := (Finset.mem_filter.mp hp_m).2
      have hp_gt : 2 * B < p := hp_gt_2B hq_m hp_m
      have hpq_ne : p ≠ q := by omega
      have hp_max : max U (32 * V) < p := by omega
      have hq_max : max U (32 * V) < q := by omega
      rw [jetClearedTypeIICoeff_semiprime_eq_neg_log U hV1 hp_p hq_p hpq_ne hp_max hq_max, abs_neg]
      have hpq_ico : p * q ∈ Finset.Ico X (2 * X) := hmaps_pq hq_m hp_m
      have hpq_hi : ((p * q : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp hpq_ico).2.le
      have hpq_pos : (0 : ℝ) < ((p * q : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hp_p.pos hq_p.pos)
      have hlog_ge : Real.log (p : ℝ) ≤ |Real.log ((p * q : ℕ) : ℝ)| :=
        (Real.log_le_log (Nat.cast_pos.mpr hp_p.pos)
          (by exact_mod_cast Nat.le_mul_of_pos_right p hq_p.pos)).trans (le_abs_self _)
      have hrpow_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤ ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) := by
        have h1 : (2 * (X : ℝ)) ^ (-(2 * σ)) ≤ ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) :=
          Real.rpow_le_rpow_of_nonpos hpq_pos hpq_hi (by linarith)
        rw [Real.mul_rpow zero_le_two hX_pos.le] at h1
        have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(2 * σ)) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _)).trans h1
      calc ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) * Real.log (p : ℝ)
          = Real.log (p : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) := mul_comm _ _
        _ ≤ |Real.log ((p * q : ℕ) : ℝ)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul hlog_ge hrpow_ge (by positivity) (abs_nonneg _)
    set a_q : ℕ := (X - 1) / q
    set b_q : ℕ := (2 * X - 1) / q
    have ha_ge_Y₀ : Y₀ ≤ a_q := by
      have hBB : B * (2 * B) + 1 ≤ 16 * B * B := by nlinarith only [hB1]
      have h1 : Y₀ * q + 1 ≤ 16 * B * B :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul hB_ge_Y₀ hq_hi) 1) hBB
      have h2 : Y₀ * q + 1 ≤ X := le_trans h1 h16B_sq
      have hmul : Y₀ * q ≤ X - 1 := by omega
      exact (Nat.le_div_iff_mul_le hq_p.pos).mpr hmul
    have hba_lo : 2 * a_q ≤ b_q + 2 := by
      have h1 : a_q * q ≤ X - 1 := Nat.div_mul_le_self (X - 1) q
      have hdm : q * b_q + (2 * X - 1) % q = 2 * X - 1 := Nat.div_add_mod (2 * X - 1) q
      have hmod : (2 * X - 1) % q < q := Nat.mod_lt (2 * X - 1) hq_p.pos
      have h2' : 2 * X ≤ q * b_q + q := by omega
      have hX_sub : 2 * (X - 1) + 2 = 2 * X := by omega
      have h3 : (2 * a_q) * q < (b_q + 3) * q := by
        nlinarith only [h1, h2', hX_sub, hq_p.pos]
      have h4 : 2 * a_q < b_q + 3 := (Nat.mul_lt_mul_right hq_p.pos).mp h3
      omega
    have hba_hi : b_q ≤ 2 * a_q + 2 := by
      have hdm : q * a_q + (X - 1) % q = X - 1 := Nat.div_add_mod (X - 1) q
      have hmod : (X - 1) % q < q := Nat.mod_lt (X - 1) hq_p.pos
      have h1 : X ≤ q * a_q + q := by omega
      have h2 : b_q * q ≤ 2 * X - 1 := Nat.div_mul_le_self (2 * X - 1) q
      have h2X : 2 * X - 1 < 2 * X := by omega
      have h3 : b_q * q < (2 * a_q + 3) * q := by
        nlinarith only [h1, h2, h2X, hq_p.pos]
      have h4 : b_q < 2 * a_q + 3 := (Nat.mul_lt_mul_right hq_p.pos).mp h3
      omega
    have hP_sum := hθ_dyad ha_ge_Y₀ hba_lo hba_hi
    have ha_real_lo : (X : ℝ) / (2 * (q : ℝ)) ≤ (a_q : ℝ) := by
      have hdm : q * a_q + (X - 1) % q = X - 1 := Nat.div_add_mod (X - 1) q
      have hmod : (X - 1) % q < q := Nat.mod_lt (X - 1) hq_p.pos
      have h1 : X ≤ q * a_q + q := by omega
      have h4B : 4 * B ≤ 16 * B * B := by nlinarith only [hB1]
      have h2q_le_X : 2 * q ≤ X := by omega
      have hnat_2qa : X ≤ 2 * (q * a_q) := by omega
      have hr_2qa : (X : ℝ) ≤ ((2 * (q * a_q) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_2qa
      push_cast at hr_2qa
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
      rw [div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))]
      linarith only [hr_2qa]
    have hP_ge : (X : ℝ) / (4 * (q : ℝ)) ≤ ∑ p ∈ P_set q, Real.log (p : ℝ) := by
      dsimp only [P_set]
      dsimp only [a_q, b_q] at hP_sum ha_real_lo
      have hdiv4 : (X : ℝ) / (4 * (q : ℝ)) = ((X : ℝ) / (2 * (q : ℝ))) / 2 := by ring
      linarith only [hP_sum, ha_real_lo, hdiv4]
    calc ((1 / 8 : ℝ) * (X : ℝ) ^ (1 - 2 * σ)) * (1 / (q : ℝ))
        = ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) * ((X : ℝ) / (4 * (q : ℝ))) := by
          have hx : (X : ℝ) ^ (1 - 2 * σ) = (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
            rw [show (1 : ℝ) - 2 * σ = 1 + (-(2 * σ)) by ring, Real.rpow_add hX_pos, Real.rpow_one]
          rw [hx]; ring
      _ ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) * ∑ p ∈ P_set q, Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left hP_ge (by positivity)
      _ = ∑ p ∈ P_set q, ((1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) * Real.log (p : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ P_set q,
            |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) :=
          Finset.sum_le_sum hpt_p
  have hQ_sum := hθ_dyad hB_ge_Y₀ (by omega : 2 * B ≤ 2 * B + 2) (by omega : 2 * B ≤ 2 * B + 2)
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := Real.log_pos (by linarith only [hX16_r])
  have hQ_recip :
      1 / (4 * Real.log (4 * (X : ℝ))) ≤ ∑ q ∈ Q_set, 1 / (q : ℝ) := by
    have hpt_q : ∀ q ∈ Q_set,
        (1 / (2 * (B : ℝ) * Real.log (4 * (X : ℝ)))) * Real.log (q : ℝ) ≤ 1 / (q : ℝ) := by
      intro q hq_m
      have hq_hi : q ≤ 2 * B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq_m).1).2
      have hq_p : Nat.Prime q := (Finset.mem_filter.mp hq_m).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_p.pos
      have hq_le_2B : (q : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hq_hi
      have hq_le_4X : (q : ℝ) ≤ 4 * (X : ℝ) := by
        have h2B : 2 * B ≤ 16 * B * B := by nlinarith only [hB1]
        have hnat : q ≤ 4 * X := by omega
        exact_mod_cast hnat
      have hlog_le : Real.log (q : ℝ) / Real.log (4 * (X : ℝ)) ≤ 1 :=
        (div_le_one hlog4X_pos).mpr (Real.log_le_log hq_pos hq_le_4X)
      have hinv_ge : 1 / (2 * (B : ℝ)) ≤ 1 / (q : ℝ) :=
        one_div_le_one_div_of_le hq_pos hq_le_2B
      calc (1 / (2 * (B : ℝ) * Real.log (4 * (X : ℝ)))) * Real.log (q : ℝ)
          = (1 / (2 * (B : ℝ))) * (Real.log (q : ℝ) / Real.log (4 * (X : ℝ))) := by ring
        _ ≤ (1 / (q : ℝ)) * 1 :=
            mul_le_mul hinv_ge hlog_le
              (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hq_p.one_le)) hlog4X_pos.le)
              (by positivity)
        _ = 1 / (q : ℝ) := mul_one _
    calc 1 / (4 * Real.log (4 * (X : ℝ)))
        = (1 / (2 * (B : ℝ) * Real.log (4 * (X : ℝ)))) * ((B : ℝ) / 2) := by
          field_simp [hB_pos.ne', hlog4X_pos.ne']; ring
      _ ≤ (1 / (2 * (B : ℝ) * Real.log (4 * (X : ℝ)))) * ∑ q ∈ Q_set, Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hQ_sum (by positivity)
      _ = ∑ q ∈ Q_set, (1 / (2 * (B : ℝ) * Real.log (4 * (X : ℝ)))) * Real.log (q : ℝ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ Q_set, 1 / (q : ℝ) := Finset.sum_le_sum hpt_q
  calc (X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ)))
      = ((1 / 8 : ℝ) * (X : ℝ) ^ (1 - 2 * σ)) * (1 / (4 * Real.log (4 * (X : ℝ)))) := by ring
    _ ≤ ((1 / 8 : ℝ) * (X : ℝ) ^ (1 - 2 * σ)) * ∑ q ∈ Q_set, 1 / (q : ℝ) :=
        mul_le_mul_of_nonneg_left hQ_recip (by positivity)
    _ = ∑ q ∈ Q_set, ((1 / 8 : ℝ) * (X : ℝ) ^ (1 - 2 * σ)) * (1 / (q : ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ q ∈ Q_set, ∑ p ∈ P_set q,
          |jetClearedTypeIICoeff U V (p * q)| * ((p * q : ℕ) : ℝ) ^ (-(2 * σ)) :=
        Finset.sum_le_sum hfiber_ge
    _ ≤ jetClearedTypeIICoeffAbsMode U V σ X := hsum_ge_sigma

/-- **Main-term lower bound on the sign-stripped collapsed Type-II coefficient `L¹` envelope across
the critical-line Dirichlet-hyperbola triangle (`u > 0, v > 0, u + v < 1 / 2`, `0 < σ < 1 / 2`):**
eventually in `X`, `jetClearedTypeIICoeffAbsMode U_X V_X σ X ≥ X^{1 - 2σ} / (32 log(4 X))`. -/
theorem eventually_sum_abs_jetClearedTypeIICoeff_rpow_ge
    {u v σ : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ))) ≤
        jetClearedTypeIICoeffAbsMode U_X V_X σ X := by
  obtain ⟨Y₀, hY₀4, hθ_dyad⟩ := exists_unconditional_dyadic_theta_lower
  set m_uv : ℝ := max u v
  have hm_lt_half : m_uv < 1 / 2 := max_lt (by linarith) (by linarith)
  have hlim_U : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu0).comp tendsto_natCast_atTop_atTop
  have hlim_gap : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - 2 * m_uv)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,
    hlim_U.eventually_ge_atTop ((Y₀ : ℝ) + 2),
    hlim_gap.eventually_ge_atTop (16 * 34 ^ 2)] with X hX16 hXU hXgap
  set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
  set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
  set B_X : ℕ := max U_X (32 * V_X) + 1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ m_uv := by
    have h1 : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_max_left u v))
  have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ m_uv := by
    have h1 : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_max_right u v))
  have hB_le : (B_X : ℝ) ≤ 34 * (X : ℝ) ^ m_uv := by
    have hm_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ m_uv :=
      Real.one_le_rpow hX_ge1 (le_trans hu0.le (le_max_left u v))
    have hmax_le : ((max U_X (32 * V_X) : ℕ) : ℝ) ≤ 32 * (X : ℝ) ^ m_uv := by
      rw [Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
      exact max_le (by linarith) (by linarith)
    have hB_cast : (B_X : ℝ) = ((max U_X (32 * V_X) : ℕ) : ℝ) + 1 := by
      dsimp only [B_X]; push_cast; rfl
    rw [hB_cast]; linarith
  have hB_ge_Y₀ : Y₀ ≤ B_X := by
    have hfl : (X : ℝ) ^ u - 1 < (U_X : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ u)
      have hle : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (U_X : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      linarith
    have hB_gt : (Y₀ : ℝ) < (B_X : ℝ) := by
      have : (U_X : ℝ) < (B_X : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le (le_max_left _ _))
      linarith
    exact (Nat.cast_lt.mp hB_gt).le
  have h16B_sq : 16 * B_X * B_X ≤ X := by
    have hr : 16 * (B_X : ℝ) ^ 2 ≤ (X : ℝ) := by
      calc 16 * (B_X : ℝ) ^ 2
          ≤ 16 * (34 * (X : ℝ) ^ m_uv) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2) (by norm_num)
        _ = (16 * 34 ^ 2) * ((X : ℝ) ^ m_uv) ^ 2 := by ring
        _ = (16 * 34 ^ 2) * (X : ℝ) ^ (2 * m_uv) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ m_uv) 2, ← Real.rpow_mul hX_pos.le]
            congr 2; push_cast; ring
        _ ≤ (X : ℝ) ^ (1 - 2 * m_uv) * (X : ℝ) ^ (2 * m_uv) :=
            mul_le_mul_of_nonneg_right hXgap (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos, show 1 - 2 * m_uv + 2 * m_uv = 1 by ring, Real.rpow_one]
    have hnat_r : ((16 * B_X * B_X : ℕ) : ℝ) ≤ (X : ℝ) := by
      push_cast; nlinarith [hr]
    exact Nat.cast_le.mp hnat_r
  exact jetClearedTypeIICoeffAbsMode_ge_of_bounds hσ0 hσ1 hY₀4 hX16 (le_max_left 1 _)
    (Nat.lt_succ_self _) hB_ge_Y₀ h16B_sq hθ_dyad

/-- **No-go for sign-stripped Type-II bounds (`u > 0, v > 0, u + v < 1 / 2`, `0 < σ < 1 / 2`, `α > 0`):**
for every positive saving exponent `α > 0`,
`X^{-(1 - 2σ - α)} · jetClearedTypeIICoeffAbsMode U_X V_X σ X → +∞` as `X → ∞`. -/
theorem tendsto_atTop_signStripped_jetClearedTypeII
    {u v σ α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hα0 : 0 < α) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(1 - 2 * σ - α)) * jetClearedTypeIICoeffAbsMode U_X V_X σ X)
      atTop atTop := by
  obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound 1 (half_pos hα0)
  have hev := eventually_sum_abs_jetClearedTypeIICoeff_rpow_ge hu0 hv0 huv hσ0 hσ1
  have hlim : Tendsto (fun X : ℕ => (1 / (32 * B_log)) * (X : ℝ) ^ (α / 2)) atTop atTop :=
    ((tendsto_rpow_atTop (half_pos hα0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop 2, hev] with X hX2 hge
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4X_pos : 0 < Real.log (4 * (X : ℝ)) := by
    have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
    exact Real.log_pos (by linarith)
  have hlog_le : Real.log (4 * (X : ℝ)) ≤ B_log * (X : ℝ) ^ (α / 2) := by
    simpa only [Real.rpow_one] using hBlog X hX2
  have hinv_log : 1 / (32 * B_log * (X : ℝ) ^ (α / 2)) ≤ 1 / (32 * Real.log (4 * (X : ℝ))) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc (1 / (32 * B_log)) * (X : ℝ) ^ (α / 2)
      = (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ((X : ℝ) ^ (1 - 2 * σ) * (1 / (32 * B_log * (X : ℝ) ^ (α / 2)))) := by
        have hsplit : (X : ℝ) ^ (-(1 - 2 * σ - α)) * (X : ℝ) ^ (1 - 2 * σ) =
            (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
        have hXr_ne : (X : ℝ) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
        calc (1 / (32 * B_log)) * (X : ℝ) ^ (α / 2)
            = ((X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2)) *
                (1 / (32 * B_log * (X : ℝ) ^ (α / 2))) := by
              field_simp [hBlog_pos.ne', hXr_ne]; try ring
          _ = (X : ℝ) ^ (-(1 - 2 * σ - α)) *
                ((X : ℝ) ^ (1 - 2 * σ) * (1 / (32 * B_log * (X : ℝ) ^ (α / 2)))) := by
              rw [← hsplit]; ring
    _ ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) * ((X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ)))) := by
        rw [div_eq_mul_one_div ((X : ℝ) ^ (1 - 2 * σ))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv_log (Real.rpow_nonneg hX_pos.le _))
          (Real.rpow_nonneg hX_pos.le _)
    _ ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          jetClearedTypeIICoeffAbsMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) σ X :=
        mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hX_pos.le _)

/-- **Unconditional Stage-3 over-height signed-to-modulus Type-II power cancellation
(`u > 0, v > 0, u + v < 1 / 2`, `0 < σ < 1 / 2`, `0 ≤ α < 10007 / 80000`):**
along every frequency trajectory `|ω(X)| ≤ min(X / 2, (π / 24) · X / (U_X V_X))`,
`X^α · ‖jetClearedDyadicTypeIIMode U_X V_X (2σ + iω(X)) X‖ / jetClearedTypeIICoeffAbsMode U_X V_X σ X → 0`. -/
theorem unconditional_stage3_typeII_cancellation_ratio_tendsto_zero
    {u v σ α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 / 2)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 ≤ α) (hα_s3 : α < 10007 / 80000)
    (ω : ℕ → ℝ)
    (hω : ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |ω X| ≤ min ((X : ℝ) / 2) ((Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)))) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      let s := ((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I
      (X : ℝ) ^ α *
        (‖jetClearedDyadicTypeIIMode U_X V_X s X‖ /
          jetClearedTypeIICoeffAbsMode U_X V_X σ X))
      atTop (𝓝 0) := by
  set α' : ℝ := (α + 10007 / 80000) / 2
  have hα'0 : 0 < α' := by dsimp only [α']; linarith
  have hα'_s3 : α' < 10007 / 80000 := by dsimp only [α']; linarith
  have hδ_pos : 0 < α' - α := by dsimp only [α']; linarith
  obtain ⟨K_II, hKII_pos, hKII⟩ :=
    unconditional_stage3_overHeight_jetClearedTypeIIMode_bound
      hσ0 hσ1 hα'0 hα'_s3 hu0 hv0 (by linarith)
  have hev_lo := eventually_sum_abs_jetClearedTypeIICoeff_rpow_ge hu0 hv0 huv hσ0 hσ1
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto
      (fun X : ℕ => (32 * K_II) * (Real.log (4 * (X : ℝ)) / (X : ℝ) ^ (α' - α)))
      atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero.comp h4).const_mul
      ((4 : ℝ) ^ (α' - α))
    rw [mul_zero] at h1
    have h2 : Tendsto
        (fun X : ℕ => Real.log (4 * (X : ℝ)) / (X : ℝ) ^ (α' - α)) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ (α' - α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos _).ne']
    simpa only [mul_zero] using h2.const_mul (32 * K_II)
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 2, hev_lo] with X hX2 hlo
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (4 * (X : ℝ)) := by
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      exact Real.log_pos (by linarith)
    have habs_pos : 0 < jetClearedTypeIICoeffAbsMode
        (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) σ X :=
      lt_of_lt_of_le (by positivity) hlo
    exact mul_nonneg (Real.rpow_nonneg hX_pos.le _) (div_nonneg (norm_nonneg _) habs_pos.le)
  · filter_upwards [eventually_ge_atTop 2, hev_lo, hω] with X hX2 hlo hωX
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (4 * (X : ℝ)) := by
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      exact Real.log_pos (by linarith)
    have hlo_pos : 0 < (X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ))) := by positivity
    have hhi := hKII X hX2 (ω X) hωX
    have hquot :
        ‖jetClearedDyadicTypeIIMode U_X V_X (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X‖ /
            jetClearedTypeIICoeffAbsMode U_X V_X σ X ≤
          (K_II * (X : ℝ) ^ (1 - 2 * σ - α')) /
            ((X : ℝ) ^ (1 - 2 * σ) / (32 * Real.log (4 * (X : ℝ)))) :=
      (div_le_div_of_nonneg_right hhi (lt_of_lt_of_le hlo_pos hlo).le).trans
        (div_le_div_of_nonneg_left (by positivity) hlo_pos hlo)
    refine (mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hX_pos.le _)).trans_eq ?_
    have hr1 : (X : ℝ) ^ (1 - 2 * σ - α') =
        (X : ℝ) ^ (1 - 2 * σ) / ((X : ℝ) ^ α * (X : ℝ) ^ (α' - α)) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]; congr 1; ring
    rw [hr1]
    have hX1_ne : (X : ℝ) ^ (1 - 2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hXa_ne : (X : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hXd_ne : (X : ℝ) ^ (α' - α) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    field_simp [hX1_ne, hXa_ne, hXd_ne, hlog_pos.ne']; try ring

#print axioms integral_normSq_fullDyadicVonMangoldt_le_allHeight
#print axioms zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_direct
#print axioms card_badSlidingWindows_fullMode_le_zetaFree
#print axioms card_badSlidingWindows_typeII_le_zetaFree
#print axioms rh_iff_zero_badSlidingWindows_powerBandwidth
#print axioms jetClearedDualFactor_mul_rough_eq
#print axioms jetClearedDualFactor_sign_opposition_trichotomy
#print axioms jetClearedTypeIICoeff_semiprime_eq_neg_log
#print axioms eventually_sum_abs_jetClearedTypeIICoeff_rpow_ge
#print axioms tendsto_atTop_signStripped_jetClearedTypeII
#print axioms unconditional_stage3_typeII_cancellation_ratio_tendsto_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
