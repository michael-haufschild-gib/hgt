import GaloisForLFunctions.RHTower.PrimeShortIntervalsSeventeenThirtiethsUnconditional
import GaloisForLFunctions.RHTower.SemiprimeWindowCount

/-!
# Unconditional Two-Scale Guth–Maynard Short-Interval Binary Goldbach Down to `β > 289 / 900 < 1 / 3` and the Shifted-Window Union Evasion Barrier

Combining the unconditional Guth–Maynard short-interval prime theorem at exponent `17 / 30`
(`RHTower.eventually_exists_prime_short_interval_seventeenThirtieths`,
`RHTower.exists_theta_window_lower_seventeenThirtieths`) with two-scale residual compression yields
both an unconditional sub-cubic-root short-interval Binary Goldbach theorem and a sharp obstruction
explaining why iterated residual compression and shifted-window unions stall before reaching constant
gap `H = O(1)`:

1. **Unconditional two-scale Guth–Maynard short-interval Binary Goldbach down to `β > 289 / 900`
   (`eventually_theta_weighted_goldbach_short_interval_ge`,
   `eventually_exists_even_goldbach_short_interval_two_eighty_ninths`,
   `eventually_exists_even_goldbach_cubic_root_interval`):**
   For every `β ∈ (289 / 900, 1)` (where `289 / 900 = (17 / 30)² < 1 / 3`, crossing the `1 / 3`
   barrier), choosing `α = √((289 / 900 + β) / 2) ∈ (17 / 30, 1)` selects an odd anchor prime
   `p₁ ∈ (x - 2 x^α, x - x^α]` whose residual `y = x - p₁ ∈ (x^α, 2 x^α)` is compressed from scale
   `x` to scale `x^α`. Applying the unconditional `17 / 30` short-interval `θ`-bound a second time at
   the compressed height `y` yields `∑_{y < p₂ ≤ y + x^β} log p₂ ≥ (1 / 4) x^β`, guaranteeing in
   every interval `(x, x + x^β]` — and in particular in every `(x, x + x^(1 / 3)]` — an even sum
   `p₁ + p₂` of two distinct odd primes `5 ≤ p₂ < p₁`.

2. **Two-summand `α₀²` residual floor & shifted-window union rough-semiprime evasion
   (`two_step_residual_compression_floor`,
   `exists_prime_pair_iff_prime_in_shiftedPrimeWindowUnion`, `card_shiftedPrimeWindowUnion_le`,
   `exists_shiftedPrimeWindowUnion_rough_semiprime_evasion`):**
   A binary representation `p₁ + p₂` admits only one anchor and one residual, forcing worst-case
   two-step deterministic short-interval width `> 2^(-α₀²) x^(α₀²)` (`x^(289 / 900)` at
   `α₀ = 17 / 30`, and `x^(1 / 4)` even at `α₀ = 1 / 2`). Taking the union
   `shiftedPrimeWindowUnion M H Y = ⋃_{p₂ ∈ (Y, 2 Y]} (M - p₂, M - p₂ + H]` across all primes
   `p₂ ∈ (Y, 2 Y]` captures at most `H · #(windowPrimes Y (2 Y)) = O(H Y / log Y)` integers; for
   every fixed gap `H` and every fixed roughness threshold `z₀`, its uncovered complement inside
   `(M - 2 Y, M - Y]` contains strictly more `z₀`-rough squarefree semiprimes than the entire
   ambient interval `(M - 2 Y, M - Y + H]` contains primes.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Filter Topology _root_.RHTower _root_.RHTower.PrimeCells
open _root_.RHTower.Sieve (mertensS mertensSecondLowerConst le_mertensS logLog)
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Unconditional Two-Scale Guth–Maynard Short-Interval Binary Goldbach (`β > 289 / 900`) -/

private lemma odd_mod_two_of_prime_ge_three {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p % 2 = 1 := by
  by_contra hmod
  have hdvd : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

/-- **Quantitative two-scale Guth–Maynard short-interval Binary Goldbach theorem:**
for every `β ∈ (289 / 900, 1)`, eventually for all `x : ℝ`, there exists an odd prime `p₁ < x` such
that the `log`-weighted prime sum over odd primes `p₂` with `x < p₁ + p₂ ≤ x + x^β` is at least
`(1 / 4) x^β`, and every such `p₂` satisfies `5 ≤ p₂ < p₁` and `Even (p₁ + p₂)`. -/
theorem eventually_theta_weighted_goldbach_short_interval_ge {β : ℝ}
    (hβ : 289 / 900 < β) (hβ1 : β < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p₁ : ℕ, p₁.Prime ∧ 3 ≤ p₁ ∧ (p₁ : ℝ) < x ∧
      (1 / 4) * x ^ β ≤
        ∑ p₂ ∈ windowPrimes (x - (p₁ : ℝ)) (x - (p₁ : ℝ) + x ^ β), Real.log (p₂ : ℝ) ∧
      ∀ p₂ ∈ windowPrimes (x - (p₁ : ℝ)) (x - (p₁ : ℝ) + x ^ β),
        p₂.Prime ∧ 5 ≤ p₂ ∧ p₂ < p₁ ∧ Even (p₁ + p₂) ∧
          x < ((p₁ + p₂ : ℕ) : ℝ) ∧ ((p₁ + p₂ : ℕ) : ℝ) ≤ x + x ^ β := by
  set α : ℝ := Real.sqrt ((289 / 900 + β) / 2)
  have hmid_pos : 0 < (289 / 900 + β) / 2 := by linarith
  have hα_sq_eq : α * α = (289 / 900 + β) / 2 := Real.mul_self_sqrt hmid_pos.le
  have hα17 : 17 / 30 < α := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 30)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  have hα1 : α < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hmid_pos.le (by linarith)
  have hα_sq : α * α < β := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set γ : ℝ := α * max α β
  have hγ_lt : γ < β := by
    rcases le_total α β with hle | hge
    · simp only [γ, max_eq_right hle]
      nlinarith
    · simp only [γ, max_eq_left hge]
      exact hα_sq
  obtain ⟨X₂, _, hθ_low⟩ := exists_theta_window_lower_seventeenThirtieths hα17 hα1
  obtain ⟨X₁, hX₁⟩ :=
    eventually_atTop.mp (eventually_exists_prime_short_interval_seventeenThirtieths hα17 hα1)
  have hev1 : ∀ᶠ x : ℝ in atTop, (8 : ℝ) ≤ x ^ (1 - α) :=
    (tendsto_rpow_atTop (show 0 < 1 - α by linarith)).eventually_ge_atTop 8
  have hev2 : ∀ᶠ x : ℝ in atTop, (8 : ℝ) ≤ x ^ (1 - β) :=
    (tendsto_rpow_atTop (show 0 < 1 - β by linarith)).eventually_ge_atTop 8
  have hev3 : ∀ᶠ x : ℝ in atTop, max X₂ 5 ≤ x ^ α :=
    (tendsto_rpow_atTop hα0).eventually_ge_atTop (max X₂ 5)
  have hev4 : ∀ᶠ x : ℝ in atTop, (6 : ℝ) ≤ x ^ (β - γ) :=
    (tendsto_rpow_atTop (show 0 < β - γ by linarith)).eventually_ge_atTop 6
  filter_upwards [eventually_ge_atTop (max 16 (2 * max X₁ 6)), hev1, hev2, hev3, hev4] with
    x hx_base hx_1a hx_1b hx_a hx_bg
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx_base
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hX₁_le_half : max X₁ 6 ≤ x / 2 := by
    have h2 : 2 * max X₁ 6 ≤ x := (le_max_right _ _).trans hx_base
    linarith
  have h2xa_le : 2 * x ^ α ≤ x / 4 := by
    have hmul : 8 * x ^ α ≤ x ^ (1 - α) * x ^ α :=
      mul_le_mul_of_nonneg_right hx_1a (Real.rpow_nonneg hx0.le α)
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have hxb_le : x ^ β ≤ x / 8 := by
    have hmul : 8 * x ^ β ≤ x ^ (1 - β) * x ^ β :=
      mul_le_mul_of_nonneg_right hx_1b (Real.rpow_nonneg hx0.le β)
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one] at hmul
    linarith
  have h6xg_le : 6 * x ^ γ ≤ x ^ β := by
    have hmul : 6 * x ^ γ ≤ x ^ (β - γ) * x ^ γ :=
      mul_le_mul_of_nonneg_right hx_bg (Real.rpow_nonneg hx0.le γ)
    rw [← Real.rpow_add hx0, sub_add_cancel] at hmul
    exact hmul
  set z : ℝ := x - 2 * x ^ α
  have hz_ge : 3 * x / 4 ≤ z := by linarith
  have hz_lt_x : z < x := by
    have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    linarith
  have hz_X₁ : X₁ ≤ z := (le_max_left X₁ 6).trans (hX₁_le_half.trans (by linarith))
  have hz_6 : 6 ≤ z := (le_max_right X₁ 6).trans (hX₁_le_half.trans (by linarith))
  obtain ⟨p₁, hp₁, hz_lt_p₁, hp₁_le_z⟩ := hX₁ z hz_X₁
  have hp₁_ge3 : 3 ≤ p₁ := by
    have hp6 : (6 : ℝ) < (p₁ : ℝ) := lt_of_le_of_lt hz_6 hz_lt_p₁
    have hp6_nat : 6 < p₁ := by exact_mod_cast hp6
    omega
  have hza_lt : z ^ α < x ^ α := Real.rpow_lt_rpow (by linarith) hz_lt_x hα0
  have hp₁_lt_upper : (p₁ : ℝ) < x - x ^ α := by linarith
  have hp₁_lt_x : (p₁ : ℝ) < x := by
    have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
    linarith
  set y : ℝ := x - (p₁ : ℝ)
  have hy_gt : x ^ α < y := by linarith
  have hy_lt : y < 2 * x ^ α := by linarith
  have hy_X₂ : X₂ ≤ y := ((le_max_left X₂ 5).trans hx_a).trans hy_gt.le
  have hy_gt5 : 5 < y := lt_of_le_of_lt ((le_max_right X₂ 5).trans hx_a) hy_gt
  have hy0 : 0 < y := by linarith
  have hy_add_pow : (y + x ^ β) ^ α ≤ (1 / 2) * x ^ β := by
    have hxa_max : x ^ α ≤ x ^ max α β := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left α β)
    have hxb_max : x ^ β ≤ x ^ max α β := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right α β)
    have hsum_le : y + x ^ β ≤ 3 * x ^ max α β := by linarith
    have h3a_le : (3 : ℝ) ^ α ≤ 3 := by
      calc
        (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
        _ = 3 := Real.rpow_one 3
    have hpow_max : (x ^ max α β) ^ α = x ^ γ := by
      rw [← Real.rpow_mul hx0.le, mul_comm]
    calc
      (y + x ^ β) ^ α ≤ (3 * x ^ max α β) ^ α :=
        Real.rpow_le_rpow (by positivity) hsum_le hα0.le
      _ = (3 : ℝ) ^ α * (x ^ max α β) ^ α :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _)
      _ = (3 : ℝ) ^ α * x ^ γ := by rw [hpow_max]
      _ ≤ 3 * x ^ γ := mul_le_mul_of_nonneg_right h3a_le (Real.rpow_nonneg hx0.le γ)
      _ ≤ (1 / 2) * x ^ β := by linarith
  have hxb_nn : 0 ≤ x ^ β := Real.rpow_nonneg hx0.le β
  have hθ_step := hθ_low y (x ^ β) hy_X₂ hxb_nn
  have hsum_ge : (1 / 4) * x ^ β ≤ ∑ p₂ ∈ windowPrimes y (y + x ^ β), Real.log (p₂ : ℝ) := by
    rw [sum_log_windowPrimes (show y ≤ y + x ^ β by linarith)]
    linarith
  refine ⟨p₁, hp₁, hp₁_ge3, hp₁_lt_x, hsum_ge, fun p₂ hp₂_mem => ?_⟩
  obtain ⟨hp₂, hy_lt_p₂, hp₂_le⟩ :=
    (mem_windowPrimes (by linarith) (by linarith)).mp hp₂_mem
  have hp₂_ge5 : 5 ≤ p₂ := by
    have hp5 : (5 : ℝ) < (p₂ : ℝ) := lt_of_lt_of_le hy_gt5 hy_lt_p₂.le
    have hp5_nat : 5 < p₂ := by exact_mod_cast hp5
    omega
  have hp₂_lt_p₁ : p₂ < p₁ := by
    have hlt_real : (p₂ : ℝ) < (p₁ : ℝ) := by linarith
    exact_mod_cast hlt_real
  have ho1 := odd_mod_two_of_prime_ge_three hp₁ hp₁_ge3
  have ho2 := odd_mod_two_of_prime_ge_three hp₂ (by omega)
  have heven : Even (p₁ + p₂) := ⟨(p₁ + p₂) / 2, by omega⟩
  refine ⟨hp₂, hp₂_ge5, hp₂_lt_p₁, heven, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- **Unconditional short-interval Binary Goldbach theorem for every `β ∈ (289 / 900, 1)`:**
every interval `(x, x + x^β]` for sufficiently large `x` contains an even sum `p₁ + p₂` of two
distinct odd primes `5 ≤ p₂ < p₁`. -/
theorem eventually_exists_even_goldbach_short_interval_two_eighty_ninths {β : ℝ}
    (hβ : 289 / 900 < β) (hβ1 : β < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p₁ p₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₂ ∧ p₂ < p₁ ∧ Even (p₁ + p₂) ∧
        x < ((p₁ + p₂ : ℕ) : ℝ) ∧ ((p₁ + p₂ : ℕ) : ℝ) ≤ x + x ^ β := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_theta_weighted_goldbach_short_interval_ge hβ hβ1] with
    x hx1 ⟨p₁, hp₁, _, _, hsum, hall⟩
  have hpos : 0 < (1 / 4) * x ^ β := by
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hxb : 0 < x ^ β := Real.rpow_pos_of_pos hx0 β
    linarith
  have hne : windowPrimes (x - (p₁ : ℝ)) (x - (p₁ : ℝ) + x ^ β) ≠ ∅ := by
    intro hemp
    rw [hemp, sum_empty] at hsum
    linarith
  obtain ⟨p₂, hp₂_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hp₂, hp₂5, hp₂_lt, heven, hlo, hhi⟩ := hall p₂ hp₂_mem
  exact ⟨p₁, p₂, hp₁, hp₂, hp₂5, hp₂_lt, heven, hlo, hhi⟩

/-- **Unconditional sub-cubic-root short-interval Binary Goldbach (`β = 1 / 3 > 289 / 900`):**
every interval `(x, x + x^(1 / 3)]` for sufficiently large `x` contains an even sum `p₁ + p₂` of
two distinct odd primes `5 ≤ p₂ < p₁`. -/
theorem eventually_exists_even_goldbach_cubic_root_interval :
    ∀ᶠ x : ℝ in atTop, ∃ p₁ p₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₂ ∧ p₂ < p₁ ∧ Even (p₁ + p₂) ∧
        x < ((p₁ + p₂ : ℕ) : ℝ) ∧ ((p₁ + p₂ : ℕ) : ℝ) ≤ x + x ^ ((1 : ℝ) / 3) :=
  eventually_exists_even_goldbach_short_interval_two_eighty_ninths (by norm_num) (by norm_num)

/-! ## §2. Two-Summand `α₀²` Residual Floor and Shifted-Window Union Rough-Semiprime Evasion -/

/-- **Deterministic two-step `α₀²` residual compression floor:**
for any short-interval prime exponent `α₀ ∈ (0, 1)`, `x ≥ 4`, and first-step target scale `Y`
satisfying `(x - Y)^α₀ < Y ≤ x / 2`, an adversarial placement `p₁ ∈ (x - Y, x - Y + (x - Y)^α₀]`
near the lower edge forces residual `y = x - p₁ > 0` with second-step window width
`y^α₀ > 2^(-α₀²) x^(α₀²)`. -/
theorem two_step_residual_compression_floor {α₀ x Y : ℝ}
    (hα0 : 0 < α₀) (_hα1 : α₀ < 1) (hx4 : 4 ≤ x)
    (hY_safe : (x - Y) ^ α₀ < Y) (hY_half : Y ≤ x / 2) :
    ∃ p₁ : ℝ, x - Y < p₁ ∧ p₁ ≤ x - Y + (x - Y) ^ α₀ ∧ 0 < x - p₁ ∧
      (2 : ℝ) ^ (-(α₀ * α₀)) * x ^ (α₀ * α₀) < (x - p₁) ^ α₀ := by
  have hx0 : 0 < x := by linarith
  have hxY_ge : x / 2 ≤ x - Y := by linarith
  have hpow_le : (x / 2) ^ α₀ ≤ (x - Y) ^ α₀ :=
    Real.rpow_le_rpow (by positivity) hxY_ge hα0.le
  have hgap_pos : 0 < Y - (x / 2) ^ α₀ := by linarith
  have hw_pos : 0 < (x - Y) ^ α₀ := Real.rpow_pos_of_pos (by linarith) α₀
  set δ : ℝ := (1 / 2) * min ((x - Y) ^ α₀) (Y - (x / 2) ^ α₀) with hδ_def
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hw_pos hgap_pos)
  have hδ_le_w : δ ≤ (x - Y) ^ α₀ := by
    have hm : min ((x - Y) ^ α₀) (Y - (x / 2) ^ α₀) ≤ (x - Y) ^ α₀ := min_le_left _ _
    rw [hδ_def]
    linarith
  have hδ_lt_gap : δ < Y - (x / 2) ^ α₀ := by
    have hm : min ((x - Y) ^ α₀) (Y - (x / 2) ^ α₀) ≤ Y - (x / 2) ^ α₀ := min_le_right _ _
    rw [hδ_def]
    linarith
  refine ⟨x - Y + δ, by linarith, by linarith, ?_, ?_⟩
  · have hpos : (x / 2) ^ α₀ < x - (x - Y + δ) := by linarith
    exact lt_trans (Real.rpow_pos_of_pos (by positivity) α₀) hpos
  · have hy_gt : (x / 2) ^ α₀ < x - (x - Y + δ) := by linarith
    have hpow_lt : ((x / 2) ^ α₀) ^ α₀ < (x - (x - Y + δ)) ^ α₀ :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) α₀) hy_gt hα0
    have hsimp : ((x / 2) ^ α₀) ^ α₀ = (2 : ℝ) ^ (-(α₀ * α₀)) * x ^ (α₀ * α₀) := by
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hx0.le (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rwa [hsimp] at hpow_lt

/-- Discrete shifted-window union `⋃_{p₂ ∈ windowPrimes Y (2 Y)} Ioc (M - p₂) (M - p₂ + H)`. -/
def shiftedPrimeWindowUnion (M H : ℕ) (Y : ℝ) : Finset ℕ :=
  (windowPrimes Y (2 * Y)).biUnion fun p₂ => Ioc (M - p₂) (M - p₂ + H)

/-- **Exact shifted-window union characterization (`2 Y ≤ M`):**
a pair `(p₁, p₂)` with `p₁` prime, `p₂ ∈ windowPrimes Y (2 * Y)`, and `M < p₁ + p₂ ≤ M + H` exists
if and only if `shiftedPrimeWindowUnion M H Y` contains a prime `p₁`. -/
theorem exists_prime_pair_iff_prime_in_shiftedPrimeWindowUnion {M H : ℕ} {Y : ℝ}
    (hY0 : 0 ≤ Y) (hYM : 2 * Y ≤ (M : ℝ)) :
    (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂ ∈ windowPrimes Y (2 * Y) ∧
      M < p₁ + p₂ ∧ p₁ + p₂ ≤ M + H) ↔
      ∃ p₁ ∈ shiftedPrimeWindowUnion M H Y, p₁.Prime := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂_mem, hlo, hhi⟩
    obtain ⟨_, _, hp₂_le⟩ := (mem_windowPrimes hY0 (by linarith)).mp hp₂_mem
    have hp₂_le_M : p₂ ≤ M := by
      have hreal : (p₂ : ℝ) ≤ (M : ℝ) := hp₂_le.trans hYM
      exact_mod_cast hreal
    refine ⟨p₁, ?_, hp₁⟩
    unfold shiftedPrimeWindowUnion
    exact mem_biUnion.mpr ⟨p₂, hp₂_mem, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨p₁, hp₁_mem, hp₁⟩
    unfold shiftedPrimeWindowUnion at hp₁_mem
    obtain ⟨p₂, hp₂_mem, hp₁_ioc⟩ := mem_biUnion.mp hp₁_mem
    obtain ⟨_, _, hp₂_le⟩ := (mem_windowPrimes hY0 (by linarith)).mp hp₂_mem
    have hp₂_le_M : p₂ ≤ M := by
      have hreal : (p₂ : ℝ) ≤ (M : ℝ) := hp₂_le.trans hYM
      exact_mod_cast hreal
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hp₁_ioc
    exact ⟨p₁, p₂, hp₁, hp₂_mem, by omega, by omega⟩

/-- **Exact shifted-window union cardinality ceiling:**
`#(shiftedPrimeWindowUnion M H Y) ≤ H · #(windowPrimes Y (2 * Y))`. -/
theorem card_shiftedPrimeWindowUnion_le (M H : ℕ) (Y : ℝ) :
    (shiftedPrimeWindowUnion M H Y).card ≤ H * (windowPrimes Y (2 * Y)).card := by
  unfold shiftedPrimeWindowUnion
  calc
    ((windowPrimes Y (2 * Y)).biUnion fun p₂ => Ioc (M - p₂) (M - p₂ + H)).card
        ≤ ∑ p₂ ∈ windowPrimes Y (2 * Y), (Ioc (M - p₂) (M - p₂ + H)).card := card_biUnion_le
    _ = ∑ _p₂ ∈ windowPrimes Y (2 * Y), H := by
          refine sum_congr rfl fun p₂ _ => ?_
          rw [Nat.card_Ioc]
          omega
    _ = H * (windowPrimes Y (2 * Y)).card := by
          rw [sum_const, smul_eq_mul, mul_comm]

private lemma minFac_mul_prime_lt {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    (q * r).minFac = q := by
  have hne1 : q * r ≠ 1 := by
    have hq2 := hq.two_le
    have hr2 := hr.two_le
    nlinarith
  have hm_pr : (q * r).minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd : (q * r).minFac ∣ q * r := Nat.minFac_dvd (q * r)
  have hm_le : (q * r).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
  rcases hm_pr.dvd_mul.mp hm_dvd with h1 | h2
  · exact (Nat.prime_dvd_prime_iff_eq hm_pr hq).mp h1
  · have hmr := (Nat.prime_dvd_prime_iff_eq hm_pr hr).mp h2
    omega

private lemma exists_rough_prime_band (z₀ : ℕ) (K : ℝ) :
    ∃ Z₁ : ℕ, max z₀ 2 ≤ Z₁ ∧
      K ≤ ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), 1 / (q : ℝ) := by
  have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((eventually_ge_atTop ((max z₀ 2 : ℕ) : ℝ)).and
      (htend.eventually_ge_atTop (K + mertensSecondLowerConst + (z₀ : ℝ))))
  set Z₁ : ℕ := max (max z₀ 2) ⌈X⌉₊
  have hZ_max : max z₀ 2 ≤ Z₁ := le_max_left _ _
  have hZ2 : 2 ≤ Z₁ := (le_max_right z₀ 2).trans hZ_max
  obtain ⟨_, hll⟩ := hX (Z₁ : ℝ) ((Nat.le_ceil X).trans (by exact_mod_cast le_max_right _ _))
  refine ⟨Z₁, hZ_max, ?_⟩
  have hsplit :
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q), 1 / (q : ℝ) +
        ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ) = mertensS Z₁ :=
    sum_filter_add_sum_filter_not (Nat.primesLE Z₁) (fun q => z₀ ≤ q) (fun q => 1 / (q : ℝ))
  have hsmall :
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ) ≤ (z₀ : ℝ) := by
    have hsub : (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q) ⊆ Finset.range z₀ := by
      intro q hq; rw [mem_range]; have hnq := (mem_filter.mp hq).2; omega
    calc
      ∑ q ∈ (Nat.primesLE Z₁).filter (fun q => ¬ z₀ ≤ q), 1 / (q : ℝ)
          ≤ ∑ q ∈ Finset.range z₀, 1 / (q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ _q ∈ Finset.range z₀, (1 : ℝ) := by
            refine sum_le_sum fun q _ => ?_
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · norm_num
            · exact div_le_one_of_le₀ (by exact_mod_cast hqp) (by positivity)
      _ = (z₀ : ℝ) := by simp
  have hm := le_mertensS hZ2
  unfold logLog at hm
  linarith

private lemma exists_div_windowPrimes_ge_half {Z₁ : ℕ} (hZ₁ : 2 ≤ Z₁) :
    ∃ R₀ : ℝ, 3 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ q : ℝ, 2 ≤ q → q ≤ (Z₁ : ℝ) →
      ∀ u v : ℝ, R ≤ u → u ≤ v → v ≤ 2 * R → R / Real.log R ^ (1 : ℝ) ≤ v - u →
      (1 / 2) * (v - u) / (q * Real.log R) ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) := by
  have hZpos : (0 : ℝ) < (Z₁ : ℝ) := by exact_mod_cast (show 0 < Z₁ by omega)
  obtain ⟨C, hC, T, hT, hθ⟩ := exists_abs_theta_sub_le 2
  have hev : ∀ᶠ R : ℝ in atTop,
      (Z₁ : ℝ) * T ≤ R ∧ 1 ≤ Real.log R ∧ 2 * Real.log (Z₁ : ℝ) ≤ Real.log R ∧
        32 * C ≤ Real.log R :=
    (eventually_ge_atTop _).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and
        (Real.tendsto_log_atTop.eventually_ge_atTop _)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨max X 3, le_max_right _ _, fun R hR q hq2 hqZ u v hRu huv hv hgap => ?_⟩
  obtain ⟨hTR, hL1, hLZ, hLC⟩ := hX R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right X 3).trans hR)
  have hL0 : 0 < Real.log R := by linarith
  have hq0 : 0 < q := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le hR0 hRu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hab : u / q ≤ v / q := by gcongr
  have haT : T ≤ u / q := by
    rw [le_div_iff₀ hq0]
    have hTq : T * q ≤ T * (Z₁ : ℝ) := by gcongr
    linarith
  have hinc := abs_theta_increment_le hC.le hT hθ haT hab
  have hloga : Real.log R / 2 ≤ Real.log (u / q) := by
    have h1 : R / (Z₁ : ℝ) ≤ u / q := by
      rw [div_le_div_iff₀ hZpos hq0]; nlinarith
    have h2 : Real.log (R / (Z₁ : ℝ)) ≤ Real.log (u / q) := Real.log_le_log (by positivity) h1
    rw [Real.log_div hR0.ne' hZpos.ne'] at h2
    linarith
  have hlogb : Real.log (v / q) ≤ Real.log R := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hq0]; nlinarith
  have hLA : (Real.log R / 2) ^ 2 ≤ Real.log (u / q) ^ 2 := by gcongr
  have herr : 2 * C * (v / q) / Real.log (u / q) ^ 2 ≤ (1 / 2) * ((v - u) / q) := by
    have h1 : 2 * C * (v / q) / Real.log (u / q) ^ 2 ≤
        (1 / q) * (16 * C * (R / Real.log R ^ 2)) := by
      calc
        2 * C * (v / q) / Real.log (u / q) ^ 2
            ≤ 2 * C * (v / q) / (Real.log R / 2) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hLA
        _ ≤ 2 * C * (2 * R / q) / (Real.log R / 2) ^ 2 := by gcongr
        _ = (1 / q) * (16 * C * (R / Real.log R ^ 2)) := by
              rw [div_pow]; field_simp; ring
    have hgap' : R / Real.log R ≤ v - u := by simpa [Real.rpow_one] using hgap
    have h3 : 16 * C * (R / Real.log R ^ 2) ≤ (1 / 2) * (v - u) := by
      have hsq : R / Real.log R ^ 2 = (R / Real.log R) / Real.log R := by
        rw [sq, div_div]
      rw [hsq, mul_div_assoc', div_le_iff₀ hL0]
      nlinarith
    calc
      2 * C * (v / q) / Real.log (u / q) ^ 2 ≤ (1 / q) * (16 * C * (R / Real.log R ^ 2)) := h1
      _ ≤ (1 / q) * ((1 / 2) * (v - u)) := by gcongr
      _ = (1 / 2) * ((v - u) / q) := by ring
  have hθge : (1 / 2) * ((v - u) / q) ≤ Chebyshev.theta (v / q) - Chebyshev.theta (u / q) := by
    have hlow := (abs_le.mp hinc).1
    have e : v / q - u / q = (v - u) / q := by ring
    rw [e] at hlow
    linarith
  have hcard := theta_sub_le_card_mul_log (show 0 ≤ u / q by positivity) hab
  have hmain : (1 / 2) * ((v - u) / q) ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) * Real.log R :=
    hθge.trans (hcard.trans (mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg _)))
  rw [div_le_iff₀ (by positivity)]
  calc
    (1 / 2) * (v - u) = (1 / 2) * ((v - u) / q) * q := by field_simp
    _ ≤ ((windowPrimes (u / q) (v / q)).card : ℝ) * Real.log R * q := by gcongr
    _ = ((windowPrimes (u / q) (v / q)).card : ℝ) * (q * Real.log R) := by ring

private def roughPrimeBand (z₀ Z₁ : ℕ) : Finset ℕ :=
  (Nat.primesLE Z₁).filter (fun q => z₀ ≤ q)

private def roughSemiprimeImage (z₀ Z₁ : ℕ) (u v : ℝ) : Finset ℕ :=
  (roughPrimeBand z₀ Z₁).biUnion fun q => (windowPrimes (u / q) (v / q)).image (q * ·)

private def roughSemiprimesInWindow (z₀ : ℕ) (u v : ℝ) : Finset ℕ :=
  (Ioc ⌊u⌋₊ ⌊v⌋₊).filter fun n => Squarefree n ∧ n.primeFactors.card = 2 ∧ z₀ ≤ n.minFac

private lemma prime_lt_quotient_of_sq_le {Z₁ q r : ℕ} {u : ℝ}
    (hqZ : q ≤ Z₁) (huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ u) (hlt : u < (r : ℝ) * (q : ℝ)) :
    q < r := by
  have hqR : (q : ℝ) ≤ (Z₁ : ℝ) := by exact_mod_cast hqZ
  have hrR : (Z₁ : ℝ) < (r : ℝ) := by
    by_contra hleZ
    push Not at hleZ
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hZ_nn : (0 : ℝ) ≤ (Z₁ : ℝ) := Nat.cast_nonneg Z₁
    have hprod : (r : ℝ) * (q : ℝ) ≤ (Z₁ : ℝ) * (Z₁ : ℝ) :=
      mul_le_mul hleZ hqR hq_nn hZ_nn
    have hsq_lt : (Z₁ : ℝ) * (Z₁ : ℝ) < ((Z₁ : ℝ) + 1) ^ 2 := by
      have h1 : ((Z₁ : ℝ) + 1) ^ 2 = (Z₁ : ℝ) * (Z₁ : ℝ) + 2 * (Z₁ : ℝ) + 1 := by ring
      linarith
    linarith
  exact_mod_cast lt_of_le_of_lt hqR hrR

private lemma roughSemiprimeImage_subset {z₀ Z₁ : ℕ} {u v : ℝ}
    (hu0 : 0 < u) (huv : u ≤ v) (huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ u) :
    roughSemiprimeImage z₀ Z₁ u v ⊆ roughSemiprimesInWindow z₀ u v := by
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  intro n hn
  obtain ⟨q, hqQ, hn_img⟩ := mem_biUnion.mp hn
  obtain ⟨r, hr_win, rfl⟩ := mem_image.mp hn_img
  obtain ⟨hq_pLE, hqz₀⟩ := mem_filter.mp hqQ
  obtain ⟨hqZ, hqp⟩ := Nat.mem_primesLE.mp hq_pLE
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  obtain ⟨hrp, hlt, hle⟩ :=
    (mem_windowPrimes (div_nonneg hu0.le hq0.le) (div_nonneg hv0.le hq0.le)).mp hr_win
  rw [div_lt_iff₀ hq0] at hlt
  rw [le_div_iff₀ hq0] at hle
  have hqr : q < r := prime_lt_quotient_of_sq_le hqZ huZ hlt
  obtain ⟨hsf, hcard2⟩ := squarefree_card_primeFactors_two_iff.mpr ⟨q, r, hqp, hrp, hqr, rfl⟩
  have hmin : z₀ ≤ (q * r).minFac := by
    rw [minFac_mul_prime_lt hqp hrp hqr]
    exact hqz₀
  have hmem_ioc : q * r ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ := by
    rw [mem_Ioc]
    have hqr_cast : ((q * r : ℕ) : ℝ) = (r : ℝ) * (q : ℝ) := by push_cast; ring
    exact ⟨(Nat.floor_lt hu0.le).mpr (by linarith), Nat.le_floor (by linarith)⟩
  exact mem_filter.mpr ⟨hmem_ioc, hsf, hcard2, hmin⟩

private lemma card_roughSemiprimeImage_eq {z₀ Z₁ : ℕ} {u v : ℝ}
    (hu0 : 0 < u) (huv : u ≤ v) (huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ u) :
    (roughSemiprimeImage z₀ Z₁ u v).card =
      ∑ q ∈ roughPrimeBand z₀ Z₁, (windowPrimes (u / q) (v / q)).card := by
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  unfold roughSemiprimeImage
  rw [card_biUnion]
  · refine sum_congr rfl fun q hq => card_image_of_injOn fun r _ r' _ h => ?_
    exact Nat.eq_of_mul_eq_mul_left (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.pos h
  · intro q hq q' hq' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hn
    obtain ⟨r', hr', h⟩ := mem_image.mp hn'
    obtain ⟨hqZ, hqp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    obtain ⟨hqZ', hqp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq').1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
    have hq0' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hqp'.pos
    obtain ⟨hrp, hlt, -⟩ :=
      (mem_windowPrimes (div_nonneg hu0.le hq0.le) (div_nonneg hv0.le hq0.le)).mp hr
    obtain ⟨hrp', hlt', -⟩ :=
      (mem_windowPrimes (div_nonneg hu0.le hq0'.le) (div_nonneg hv0.le hq0'.le)).mp hr'
    rw [div_lt_iff₀ hq0] at hlt
    rw [div_lt_iff₀ hq0'] at hlt'
    have hqr : q < r := prime_lt_quotient_of_sq_le hqZ huZ hlt
    have hqr' : q' < r' := prime_lt_quotient_of_sq_le hqZ' huZ hlt'
    exact hne (prime_eq_of_mul_eq hqp' hrp' hqp hrp hqr' hqr h).symm

/-- **Arbitrary-roughness complement semiprime surplus over `shiftedPrimeWindowUnion`:**
for every fixed gap `H : ℕ` and every fixed roughness threshold `z₀ : ℕ`, for all sufficiently
large `R`, at dyadic shift scale `Y = R / 4` and any `M` with `3 * R ≤ 2 * M` and `M + H ≤ 2 * R`,
the uncovered complement `(Ioc ⌊M - 2 Y⌋₊ ⌊M - Y⌋₊) \ shiftedPrimeWindowUnion M H Y` contains
strictly more `z₀`-rough squarefree semiprimes than the entire ambient interval
`(M - 2 Y, M - Y + H]` contains primes. -/
theorem exists_shiftedPrimeWindowUnion_rough_semiprime_evasion (H z₀ : ℕ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ M : ℕ, 3 * R ≤ 2 * M → M + H ≤ 2 * R →
      (windowPrimes ((M : ℝ) - 2 * ((R : ℝ) / 4))
        ((M : ℝ) - ((R : ℝ) / 4) + (H : ℝ))).card <
        (((Ioc ⌊(M : ℝ) - 2 * ((R : ℝ) / 4)⌋₊ ⌊(M : ℝ) - ((R : ℝ) / 4)⌋₊) \
            shiftedPrimeWindowUnion M H ((R : ℝ) / 4)).filter
          (fun n => Squarefree n ∧ n.primeFactors.card = 2 ∧ z₀ ≤ n.minFac)).card := by
  obtain ⟨Z₁, hZ₁_max, hQ_sum⟩ := exists_rough_prime_band z₀ (6 * (H : ℝ) + 12)
  have hZ₁2 : 2 ≤ Z₁ := (le_max_right z₀ 2).trans hZ₁_max
  obtain ⟨R₁, -, hup⟩ := exists_card_windowPrimes_le 1 (ε := 1 / 2) (by norm_num)
  obtain ⟨R₂, -, hlow⟩ := exists_div_windowPrimes_ge_half hZ₁2
  have hev : ∀ᶠ R : ℝ in atTop,
      4 * R₁ ≤ R ∧ R₂ ≤ R ∧ ((Z₁ : ℝ) + 1) ^ 2 ≤ R ∧ 12 * (H : ℝ) + 16 ≤ R ∧
        4 ≤ Real.log R ∧ 2 * Real.log 4 ≤ Real.log R :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        ((Real.tendsto_log_atTop.eventually_ge_atTop 4).and
          (Real.tendsto_log_atTop.eventually_ge_atTop _)))))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  refine ⟨⌈X⌉₊, fun R hR M hM_lo hM_hi => ?_⟩
  have hRX : X ≤ (R : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hR)
  obtain ⟨hR1, hR2, hRZ, hRH, hL4, hLlog4⟩ := hX (R : ℝ) hRX
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hL0 : 0 < Real.log (R : ℝ) := by linarith
  let Y : ℝ := (R : ℝ) / 4
  have hY0 : 0 < Y := div_pos hR0 (by norm_num)
  have hM_lo' : (3 : ℝ) * (R : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM_lo
  have hM_hi' : (M : ℝ) + (H : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hM_hi
  let u : ℝ := (M : ℝ) - 2 * Y
  let v : ℝ := (M : ℝ) - Y
  have hRu : (R : ℝ) ≤ u := by dsimp only [u, Y]; linarith
  have huv : u ≤ v := by dsimp only [u, v]; linarith
  have hu0_pos : 0 < u := lt_of_lt_of_le hR0 hRu
  have hv2R : v ≤ 2 * (R : ℝ) := by dsimp only [v]; linarith
  have hvH2R : v + (H : ℝ) ≤ 2 * (R : ℝ) := by dsimp only [v]; linarith
  have hvu_eq : v - u = Y := by dsimp only [u, v]; ring
  have hgap_uv : (R : ℝ) / Real.log (R : ℝ) ^ (1 : ℝ) ≤ v - u := by
    rw [Real.rpow_one, hvu_eq]
    exact div_le_div_of_nonneg_left hR0.le (by norm_num) hL4
  have hlogY : Real.log (R : ℝ) / 2 ≤ Real.log Y := by
    have heq : Real.log Y = Real.log (R : ℝ) - Real.log 4 :=
      Real.log_div hR0.ne' (by norm_num)
    linarith
  have hlogY1 : 1 ≤ Real.log Y := by linarith
  have hcard_Y : ((windowPrimes Y (2 * Y)).card : ℝ) ≤ 3 * Y / Real.log (R : ℝ) := by
    have hgapY : Y / Real.log Y ^ (1 : ℝ) ≤ 2 * Y - Y := by
      rw [Real.rpow_one, show 2 * Y - Y = Y by ring]
      exact div_le_self hY0.le hlogY1
    have h1 := hup Y (by dsimp only [Y]; linarith) Y (2 * Y) le_rfl (by linarith) le_rfl hgapY
    calc
      ((windowPrimes Y (2 * Y)).card : ℝ)
          ≤ (1 + 1 / 2) * (2 * Y - Y) / Real.log Y := h1
      _ = ((3 / 2) * Y) / Real.log Y := by ring
      _ ≤ ((3 / 2) * Y) / (Real.log (R : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogY
      _ = 3 * Y / Real.log (R : ℝ) := by ring
  have hunion_le :
      ((shiftedPrimeWindowUnion M H Y).card : ℝ) ≤ 3 * (H : ℝ) * Y / Real.log (R : ℝ) := by
    have hc : ((shiftedPrimeWindowUnion M H Y).card : ℝ) ≤
        (H : ℝ) * ((windowPrimes Y (2 * Y)).card : ℝ) := by
      exact_mod_cast card_shiftedPrimeWindowUnion_le M H Y
    calc
      ((shiftedPrimeWindowUnion M H Y).card : ℝ)
          ≤ (H : ℝ) * (3 * Y / Real.log (R : ℝ)) :=
            hc.trans (mul_le_mul_of_nonneg_left hcard_Y (Nat.cast_nonneg H))
      _ = 3 * (H : ℝ) * Y / Real.log (R : ℝ) := by ring
  have hamb_primes_le :
      ((windowPrimes u (v + (H : ℝ))).card : ℝ) ≤ 2 * Y / Real.log (R : ℝ) := by
    have hgap_H : (R : ℝ) / Real.log (R : ℝ) ^ (1 : ℝ) ≤ (v + (H : ℝ)) - u :=
      hgap_uv.trans (by linarith [Nat.cast_nonneg (α := ℝ) H])
    have h1 := hup (R : ℝ) (by linarith) u (v + (H : ℝ)) hRu
      (huv.trans (by linarith [Nat.cast_nonneg (α := ℝ) H])) hvH2R hgap_H
    have hHY : (H : ℝ) ≤ Y / 3 := by dsimp only [Y]; linarith
    have hvu : (v + (H : ℝ)) - u ≤ (4 / 3) * Y := by dsimp only [u, v]; linarith
    calc
      ((windowPrimes u (v + (H : ℝ))).card : ℝ)
          ≤ (1 + 1 / 2) * ((v + (H : ℝ)) - u) / Real.log (R : ℝ) := h1
      _ ≤ (1 + 1 / 2) * ((4 / 3) * Y) / Real.log (R : ℝ) := by gcongr
      _ = 2 * Y / Real.log (R : ℝ) := by ring
  have huZ : ((Z₁ : ℝ) + 1) ^ 2 ≤ u := hRZ.trans hRu
  have hS_ge :
      (3 * (H : ℝ) + 6) * Y / Real.log (R : ℝ) ≤
        ((roughSemiprimesInWindow z₀ u v).card : ℝ) := by
    have hT_le_S :
        ((roughSemiprimeImage z₀ Z₁ u v).card : ℝ) ≤
          ((roughSemiprimesInWindow z₀ u v).card : ℝ) := by
      exact_mod_cast card_le_card (roughSemiprimeImage_subset hu0_pos huv huZ)
    refine le_trans ?_ hT_le_S
    rw [card_roughSemiprimeImage_eq hu0_pos huv huZ, Nat.cast_sum]
    have hterm : ∀ q ∈ roughPrimeBand z₀ Z₁,
        ((1 / 2) * Y / Real.log (R : ℝ)) * (1 / (q : ℝ)) ≤
          ((windowPrimes (u / q) (v / q)).card : ℝ) := by
      intro q hq
      obtain ⟨hqZ, hqp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
      have hq_low := hlow (R : ℝ) hR2 q (by exact_mod_cast hqp.two_le) (by exact_mod_cast hqZ)
        u v hRu huv hv2R hgap_uv
      rw [hvu_eq] at hq_low
      have heq : (1 / 2) * Y / (q * Real.log (R : ℝ)) =
          ((1 / 2) * Y / Real.log (R : ℝ)) * (1 / (q : ℝ)) := by ring
      linarith
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hmult :
        ((1 / 2) * Y / Real.log (R : ℝ)) * (6 * (H : ℝ) + 12) ≤
          ((1 / 2) * Y / Real.log (R : ℝ)) * ∑ q ∈ roughPrimeBand z₀ Z₁, 1 / (q : ℝ) := by
      unfold roughPrimeBand
      exact mul_le_mul_of_nonneg_left hQ_sum (by positivity)
    have hbase :
        (3 * (H : ℝ) + 6) * Y / Real.log (R : ℝ) =
          ((1 / 2) * Y / Real.log (R : ℝ)) * (6 * (H : ℝ) + 12) := by ring
    linarith
  have hfilter_eq :
      (((Ioc ⌊u⌋₊ ⌊v⌋₊) \ shiftedPrimeWindowUnion M H Y).filter
          (fun n => Squarefree n ∧ n.primeFactors.card = 2 ∧ z₀ ≤ n.minFac)) =
        roughSemiprimesInWindow z₀ u v \ shiftedPrimeWindowUnion M H Y := by
    ext n
    simp only [roughSemiprimesInWindow, mem_filter, Finset.mem_sdiff]
    tauto
  change (windowPrimes u (v + (H : ℝ))).card <
    (((Ioc ⌊u⌋₊ ⌊v⌋₊) \ shiftedPrimeWindowUnion M H Y).filter
      (fun n => Squarefree n ∧ n.primeFactors.card = 2 ∧ z₀ ≤ n.minFac)).card
  rw [hfilter_eq]
  have hsdiff_nat :
      (roughSemiprimesInWindow z₀ u v).card ≤
        (roughSemiprimesInWindow z₀ u v \ shiftedPrimeWindowUnion M H Y).card +
          (shiftedPrimeWindowUnion M H Y).card := by
    have h1 := card_sdiff_add_card_inter
      (roughSemiprimesInWindow z₀ u v) (shiftedPrimeWindowUnion M H Y)
    have h2 :
        (roughSemiprimesInWindow z₀ u v ∩ shiftedPrimeWindowUnion M H Y).card ≤
          (shiftedPrimeWindowUnion M H Y).card := card_le_card inter_subset_right
    omega
  have hsdiff_real :
      ((roughSemiprimesInWindow z₀ u v).card : ℝ) -
          ((shiftedPrimeWindowUnion M H Y).card : ℝ) ≤
        ((roughSemiprimesInWindow z₀ u v \ shiftedPrimeWindowUnion M H Y).card : ℝ) := by
    have hc : ((roughSemiprimesInWindow z₀ u v).card : ℝ) ≤
        ((roughSemiprimesInWindow z₀ u v \ shiftedPrimeWindowUnion M H Y).card : ℝ) +
          ((shiftedPrimeWindowUnion M H Y).card : ℝ) := by
      exact_mod_cast hsdiff_nat
    linarith
  have hYL_pos : 0 < Y / Real.log (R : ℝ) := div_pos hY0 hL0
  have hlt_real :
      ((windowPrimes u (v + (H : ℝ))).card : ℝ) <
        ((roughSemiprimesInWindow z₀ u v \ shiftedPrimeWindowUnion M H Y).card : ℝ) := by
    have h1 : 6 * (Y / Real.log (R : ℝ)) ≤
        ((roughSemiprimesInWindow z₀ u v).card : ℝ) -
          ((shiftedPrimeWindowUnion M H Y).card : ℝ) := by
      have heq : (3 * (H : ℝ) + 6) * Y / Real.log (R : ℝ) -
          3 * (H : ℝ) * Y / Real.log (R : ℝ) = 6 * (Y / Real.log (R : ℝ)) := by ring
      linarith
    have h2 : 2 * Y / Real.log (R : ℝ) < 6 * (Y / Real.log (R : ℝ)) := by
      have heq2 : 2 * Y / Real.log (R : ℝ) = 2 * (Y / Real.log (R : ℝ)) := by ring
      linarith
    linarith
  exact_mod_cast hlt_real

#print axioms eventually_theta_weighted_goldbach_short_interval_ge
#print axioms eventually_exists_even_goldbach_short_interval_two_eighty_ninths
#print axioms eventually_exists_even_goldbach_cubic_root_interval
#print axioms two_step_residual_compression_floor
#print axioms exists_prime_pair_iff_prime_in_shiftedPrimeWindowUnion
#print axioms card_shiftedPrimeWindowUnion_le
#print axioms exists_shiftedPrimeWindowUnion_rough_semiprime_evasion

end
end GaloisForLFunctions.Goldbach.CircleMethod
