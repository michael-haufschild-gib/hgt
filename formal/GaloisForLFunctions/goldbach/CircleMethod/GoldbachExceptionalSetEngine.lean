import GaloisForLFunctions.PrimeExponentialSums.DyadicPrimeSums
import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction
import GaloisForLFunctions.goldbach.CircleMethod.TruncatedSingularSeries

/-!
# Analytic circle-method assembly for the Binary Goldbach exceptional set

Given the phase-preserving polynomial-modulus major-arc asymptotic
`‖∑_{N < p ≤ Q} (log p) e(p(a/q + θ)) - (μ(q)/φ(q)) ∑_{N < n ≤ Q} e(nθ)‖
  ≤ q (8 + log q) N^{49/50} (1 + 2π |θ| N)` (`1 ≤ q < N`, `N ≤ Q ≤ 2N`),
this module assembles the discrete circle method on `ℤ/(5N)ℤ` to prove an effective power-saving
bound on the Binary Goldbach exceptional set:

1. `exists_norm_sum_primeLog_minor_le`: instantiating Vinogradov's general-denominator majorant at
   power-saving parameter `M = t^{1/1200}` and summing by parts yields
   `‖∑_{N < p ≤ 2N} (log p) e(p(a/q + θ))‖ ≤ N^{2399/2400}` for all coprime `(a, q)` with
   `N^{1/400} ≤ q ≤ N^{399/400}` and `|θ| N ≤ 1`.
2. `exists_norm_dyadicPrimeGridSum_minor_le`: partitioning `range (5N)` into disjoint inner major
   arcs around Farey centers of denominator `q ≤ Q = ⌊N^{1/3000}⌋₊` and width `W / N = N^{-999/1000}`
   gives `‖dyadicPrimeGridSum (5N) N r‖ ≤ 2 N^{5999/6000}` at every complementary grid point `r`.
3. `exists_majorArc_re_ge_div_twelve`: approximating `dyadicPrimeGridSum (5N) N r ^ 2` on each inner
   major arc, completing to `range (5N)` via `sum_tail_dyadicIntervalGridSum_sq_le`, evaluating the
   completed shifted tent kernel identically via `sum_dyadicIntervalGridSum_sq_eq`, and applying
   `exists_truncated_singular_series_ge_half` yields real major-arc main term `≥ N / 12` for every
   even `M` with `5N ≤ 2M ≤ 7N`.
4. `exists_goldbach_exceptional_set_power_saving_of_majorArc`: dual fourth-moment Bessel
   (`card_dyadicPrimeGrid_minorArc_large_le`) bounds exceptional even targets in `[5N/2, 7N/2]` by
   `N^{9999/10000}`, and geometric strong induction with `X' = ⌊11 X / 12⌋` and `N = ⌊X / 3⌋` proves
   `#E(X) ≤ C X^{9999/10000}` for all `X ≥ 1`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex Filter
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.BezoutValuationIncidence RHTower.Sieve
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## Power-saving Vinogradov minor arcs for log-weighted primes -/

/-- General real-parameter evaluation of `vinogradovBound q U N ≤ N / M`. -/
theorem vinogradovBound_le_general {M : ℝ} {q U N : ℕ}
    (hL20 : 20 ≤ Real.log N) (hM1 : 1 ≤ M) (hU2 : 2 ≤ U)
    (hU4 : (U : ℝ) ^ 4 ≤ N) (hUM : 115200 * M ^ 2 * Real.log N ^ 8 ≤ U)
    (hq1 : M ^ 2 * Real.log N ^ 12 ≤ q) (hq2 : (q : ℝ) * (M ^ 2 * Real.log N ^ 12) ≤ N) :
    vinogradovBound q U N ≤ N / M := by
  have hL1 : 1 ≤ Real.log N := by linarith only [hL20]
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hN3 : 3 ≤ N := by
    by_contra h
    have hle : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
    have hlog : Real.log N ≤ Real.log 2 := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by norm_num)
      · exact Real.log_le_log (by exact_mod_cast h0) hle
    have hl2 := Real.log_two_lt_d9
    linarith only [hL20, hlog, hl2]
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hqN : q ≤ N := by
    have hr : (q : ℝ) ≤ N := by
      have h1 : (q : ℝ) ≤ q * (M ^ 2 * Real.log N ^ 12) :=
        le_mul_of_one_le_right hqpos.le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ hL1))
      linarith only [h1, hq2]
    exact_mod_cast hr
  have hW := rootHarmonicSum_le_of_le hqN
  have hW0 := rootHarmonicSum_nonneg q
  have hlogU0 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  have hlogU : Real.log U ≤ Real.log N := by
    refine real_log_natCast_mono ?_
    have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
    have hr : (U : ℝ) ≤ N := (le_self_pow₀ hU1 (by norm_num : 4 ≠ 0)).trans hU4
    exact_mod_cast hr
  have hlog2U : (Nat.log 2 U : ℝ) + 1 ≤ 4 * Real.log N := nat_log_two_add_one_le hU2 |>.trans
    (mul_le_mul_of_nonneg_left hlogU (by norm_num))
  have hlog2N : (Nat.log 2 N : ℝ) + 1 ≤ 4 * Real.log N := nat_log_two_add_one_le (by omega)
  have hinv : invSum N ≤ 1 + Real.log N := invSum_le_one_add_log (by omega)
  have h0 := shortTerm_le hL1 hM1 hUM hU4 hlogU0 hlogU
  have h1 := typeITerms_le hL20 hM1 hUM hU4 hq1 hq2 hW0 hW hlogU0 hlogU
  have h2 := typeIIa_le hL20 hM1 hUM hU4 hq1 hq2 hW0 hW (by positivity) hlog2U
  have h3 := typeIIb_le hL20 hM1 hUM hU4 hq1 hq2 hW0 hW (by positivity) hlog2N
    (invSum_nonneg N) hinv
  unfold vinogradovBound typeIIBlockBound
  have hfin : (N : ℝ) / (5 * M) + 3 * ((N : ℝ) / (10 * M)) +
      (N : ℝ) / (5 * M) + (N : ℝ) / (5 * M) ≤ (N : ℝ) / M := by
    have heq : (N : ℝ) / (5 * M) + 3 * ((N : ℝ) / (10 * M)) +
        (N : ℝ) / (5 * M) + (N : ℝ) / (5 * M) = (9 / 10 : ℝ) * ((N : ℝ) / M) := by
      rw [mul_comm (5 : ℝ) M, ← div_div (N : ℝ) M 5,
        mul_comm (10 : ℝ) M, ← div_div (N : ℝ) M 10]
      ring
    have hNM0 : 0 ≤ (N : ℝ) / M := div_nonneg (Nat.cast_nonneg N) hM0.le
    linarith only [heq, hNM0]
  linarith only [h0, h1, h2, h3, hfin]

/-- Power-saving Vinogradov von Mangoldt bound at rationals of denominator
`t^{1/500} ≤ q ≤ t^{499/500}`. -/
theorem exists_norm_sum_vonMangoldt_pow_le_power_saving :
    ∃ N_v : ℕ, ∀ t : ℕ, N_v ≤ t → ∀ q : ℕ,
      (t : ℝ) ^ (1 / 500 : ℝ) ≤ q → (q : ℝ) ≤ (t : ℝ) ^ (499 / 500 : ℝ) →
      ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
        ‖∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ζ ^ n‖ ≤
          (t : ℝ) ^ (1199 / 1200 : ℝ) := by
  have hev1 : ∀ᶠ t : ℕ in atTop, (20 : ℝ) ≤ Real.log (t : ℝ) :=
    tendsto_log_nat.eventually_ge_atTop 20
  have hev2 : ∀ᶠ t : ℕ in atTop,
      Real.log (t : ℝ) ^ 12 ≤ (t : ℝ) ^ (1 / 3000 : ℝ) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 36000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      eventually_ge_atTop 3] with t ht ht3
    have htr : (3 : ℝ) ≤ t := by exact_mod_cast ht3
    have hl0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith only [htr])
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [htr]) _)] at ht
    calc
      Real.log (t : ℝ) ^ 12
        ≤ ((t : ℝ) ^ (1 / 36000 : ℝ)) ^ (12 : ℕ) := pow_le_pow_left₀ hl0 ht 12
      _ = (t : ℝ) ^ (1 / 3000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [htr])]
          norm_num
  have hev3 : ∀ᶠ t : ℕ in atTop,
      (16 * (115200 : ℝ) ^ 4) * (t : ℝ) ^ (4 / 500 : ℝ) ≤ (t : ℝ) := by
    have ht_grow : Tendsto (fun t : ℕ => (t : ℝ) ^ (496 / 500 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht_grow.eventually_ge_atTop (16 * (115200 : ℝ) ^ 4),
      eventually_ge_atTop 1] with t ht ht1
    have htr : (0 : ℝ) < t := by exact_mod_cast ht1
    calc
      (16 * (115200 : ℝ) ^ 4) * (t : ℝ) ^ (4 / 500 : ℝ)
        ≤ (t : ℝ) ^ (496 / 500 : ℝ) * (t : ℝ) ^ (4 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg htr.le _)
      _ = (t : ℝ) := by
          rw [← Real.rpow_add htr]
          norm_num
  obtain ⟨N_v, hN_v⟩ := eventually_atTop.mp (hev1.and (hev2.and (hev3.and (eventually_ge_atTop 3))))
  refine ⟨N_v, fun t ht q hq1 hq2 ζ hζ => ?_⟩
  rcases hN_v t ht with ⟨hL20, hlog12, hU_grow, ht3⟩
  have htr : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hM1 : 1 ≤ (t : ℝ) ^ (1 / 1200 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hL1 : 1 ≤ Real.log (t : ℝ) := by linarith only [hL20]
  have hML12 : ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 12 ≤
      (t : ℝ) ^ (1 / 500 : ℝ) := by
    have hM2 : ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 = (t : ℝ) ^ (1 / 600 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htr.le]
      norm_num
    calc
      ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 12
        ≤ (t : ℝ) ^ (1 / 600 : ℝ) * (t : ℝ) ^ (1 / 3000 : ℝ) := by
          rw [hM2]
          exact mul_le_mul_of_nonneg_left hlog12 (Real.rpow_nonneg htr.le _)
      _ = (t : ℝ) ^ (1 / 500 : ℝ) := by
          rw [← Real.rpow_add htr]
          norm_num
  have hU4 : ((Nat.sqrt (Nat.sqrt t) : ℕ) : ℝ) ^ 4 ≤ t := by
    have h1 : Nat.sqrt (Nat.sqrt t) * Nat.sqrt (Nat.sqrt t) ≤ Nat.sqrt t :=
      Nat.sqrt_le (Nat.sqrt t)
    have h2 : Nat.sqrt t * Nat.sqrt t ≤ t := Nat.sqrt_le t
    have hnat : Nat.sqrt (Nat.sqrt t) ^ 4 ≤ t := by
      calc
        Nat.sqrt (Nat.sqrt t) ^ 4
          = (Nat.sqrt (Nat.sqrt t) * Nat.sqrt (Nat.sqrt t)) *
              (Nat.sqrt (Nat.sqrt t) * Nat.sqrt (Nat.sqrt t)) := by ring
        _ ≤ Nat.sqrt t * Nat.sqrt t := Nat.mul_le_mul h1 h1
        _ ≤ t := h2
    exact_mod_cast hnat
  have htU : (t : ℝ) < (((Nat.sqrt (Nat.sqrt t) : ℕ) : ℝ) + 1) ^ 4 := by
    have h1 : Nat.sqrt t < (Nat.sqrt (Nat.sqrt t) + 1) * (Nat.sqrt (Nat.sqrt t) + 1) :=
      Nat.lt_succ_sqrt (Nat.sqrt t)
    have h2 : t < (Nat.sqrt t + 1) * (Nat.sqrt t + 1) := Nat.lt_succ_sqrt t
    have hnat : t < (Nat.sqrt (Nat.sqrt t) + 1) ^ 4 := by
      have h3 : Nat.sqrt t + 1 ≤ (Nat.sqrt (Nat.sqrt t) + 1) * (Nat.sqrt (Nat.sqrt t) + 1) := h1
      calc
        t < (Nat.sqrt t + 1) * (Nat.sqrt t + 1) := h2
        _ ≤ ((Nat.sqrt (Nat.sqrt t) + 1) * (Nat.sqrt (Nat.sqrt t) + 1)) *
              ((Nat.sqrt (Nat.sqrt t) + 1) * (Nat.sqrt (Nat.sqrt t) + 1)) := Nat.mul_le_mul h3 h3
        _ = (Nat.sqrt (Nat.sqrt t) + 1) ^ 4 := by ring
    exact_mod_cast hnat
  have hUM : 115200 * ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 8 ≤
      (Nat.sqrt (Nat.sqrt t) : ℝ) := by
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have hL8_le : Real.log (t : ℝ) ^ 8 ≤ Real.log (t : ℝ) ^ 12 :=
      pow_le_pow_right₀ hL1 (by norm_num)
    have hML8 :
        115200 * ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 8 ≤
          115200 * (t : ℝ) ^ (1 / 500 : ℝ) := by
      calc
        115200 * ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 8
          ≤ 115200 * (((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 12) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL8_le (sq_nonneg _)) (by norm_num)
        _ ≤ 115200 * (t : ℝ) ^ (1 / 500 : ℝ) :=
            mul_le_mul_of_nonneg_left hML12 (by norm_num)
    have h1_le : (1 : ℝ) ≤ 115200 * (t : ℝ) ^ (1 / 500 : ℝ) := by
      have := Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 1 / 500)
      linarith only [this]
    have hU1_le : (Nat.sqrt (Nat.sqrt t) : ℝ) + 1 ≤ 2 * (115200 * (t : ℝ) ^ (1 / 500 : ℝ)) := by
      linarith only [hlt', hML8, h1_le]
    have hpow4 :
        ((Nat.sqrt (Nat.sqrt t) : ℝ) + 1) ^ 4 ≤
          (16 * (115200 : ℝ) ^ 4) * (t : ℝ) ^ (4 / 500 : ℝ) := by
      calc
        ((Nat.sqrt (Nat.sqrt t) : ℝ) + 1) ^ 4
          ≤ (2 * (115200 * (t : ℝ) ^ (1 / 500 : ℝ))) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hU1_le 4
        _ = (16 * (115200 : ℝ) ^ 4) * ((t : ℝ) ^ (1 / 500 : ℝ)) ^ (4 : ℕ) := by ring
        _ = (16 * (115200 : ℝ) ^ 4) * (t : ℝ) ^ (4 / 500 : ℝ) := by
            rw [← Real.rpow_natCast ((t : ℝ) ^ (1 / 500 : ℝ)) 4, ← Real.rpow_mul htr.le]
            norm_num
    linarith only [htU, hpow4, hU_grow]
  have hU2 : 2 ≤ Nat.sqrt (Nat.sqrt t) := by
    have h2r : (2 : ℝ) ≤ (Nat.sqrt (Nat.sqrt t) : ℝ) := by
      have h1 : (2 : ℝ) ≤ 115200 * ((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 8 := by
        have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1 (n := 2)) (one_le_pow₀ hL1 (n := 8))
        linarith only [this]
      linarith only [h1, hUM]
    exact_mod_cast h2r
  have hq_pos : 0 < q := by
    have hqr : (0 : ℝ) < q := lt_of_lt_of_le (Real.rpow_pos_of_pos htr _) hq1
    exact_mod_cast hqr
  have hq2' : (q : ℝ) * (((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 12) ≤ t := by
    calc
      (q : ℝ) * (((t : ℝ) ^ (1 / 1200 : ℝ)) ^ 2 * Real.log (t : ℝ) ^ 12)
        ≤ (t : ℝ) ^ (499 / 500 : ℝ) * (t : ℝ) ^ (1 / 500 : ℝ) :=
          mul_le_mul hq2 hML12 (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.log_nonneg ht1) 12))
            (Real.rpow_nonneg htr.le _)
      _ = (t : ℝ) := by
          rw [← Real.rpow_add htr]
          norm_num
  have hvb := (norm_sum_vonMangoldt_pow_le hq_pos hζ (show 1 ≤ Nat.sqrt (Nat.sqrt t) by omega) ht3).trans
    (vinogradovBound_le_general hL20 hM1 hU2 hU4 hUM (hML12.trans hq1) hq2')
  have hdiv : (t : ℝ) / (t : ℝ) ^ (1 / 1200 : ℝ) = (t : ℝ) ^ (1199 / 1200 : ℝ) := by
    calc
      (t : ℝ) / (t : ℝ) ^ (1 / 1200 : ℝ)
        = (t : ℝ) ^ (1 : ℝ) / (t : ℝ) ^ (1 / 1200 : ℝ) := by rw [Real.rpow_one]
      _ = (t : ℝ) ^ (1199 / 1200 : ℝ) := by rw [← Real.rpow_sub htr]; norm_num
  rwa [hdiv] at hvb

/-- Total variation bound `‖e(Qθ)‖ + ∑_{N ≤ n < Q} ‖e((n+1)θ) - e(nθ)‖ ≤ 1 + 2π |θ| (Q - N)`. -/
private lemma ex_total_variation_le {N Q : ℕ} (hNQ : N ≤ Q) (θ : ℝ) :
    ‖ex ((Q : ℝ) * θ)‖ +
        ∑ n ∈ Ico N Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
      1 + 2 * Real.pi * |θ| * ((Q : ℝ) - N) := by
  rw [norm_ex]
  have hstep : ∀ n ∈ Ico N Q,
      ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤ 2 * Real.pi * |θ| := by
    intro n _
    have h := norm_ex_add_sub_le ((n : ℝ) * θ) θ
    have hexp : (n : ℝ) * θ + θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rwa [hexp] at h
  calc
    1 + ∑ n ∈ Ico N Q, ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖
      ≤ 1 + ∑ _n ∈ Ico N Q, (2 * Real.pi * |θ|) := add_le_add_right (sum_le_sum hstep) 1
    _ = 1 + 2 * Real.pi * |θ| * ((Q : ℝ) - N) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNQ]
        ring

/-- **Dyadic power-saving minor-arc bound for log-weighted primes.** For sufficiently large `N`,
all coprime `(a, q)` with `N^{1/400} ≤ q ≤ N^{399/400}`, and all `|θ| N ≤ 1`,
`‖∑_{N < p ≤ 2N, p prime} (log p) e(p(a/q + θ))‖ ≤ N^{2399/2400}`. -/
theorem exists_norm_sum_primeLog_minor_le :
    ∃ N_min : ℕ, ∀ N : ℕ, N_min ≤ N → ∀ a q : ℕ, Nat.Coprime a q →
      (N : ℝ) ^ (1 / 400 : ℝ) ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) →
      ∀ θ : ℝ, |θ| * N ≤ 1 →
        ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ))‖ ≤
          (N : ℝ) ^ (2399 / 2400 : ℝ) := by
  obtain ⟨N_v, hv⟩ := exists_norm_sum_vonMangoldt_pow_le_power_saving
  have hev_2N : ∀ᶠ N : ℕ in atTop,
      (2 * (N : ℝ)) ^ (1 / 500 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ (1 / 500 : ℝ)),
      eventually_ge_atTop 1] with N hN hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    calc
      (2 * (N : ℝ)) ^ (1 / 500 : ℝ)
        = (2 : ℝ) ^ (1 / 500 : ℝ) * (N : ℝ) ^ (1 / 500 : ℝ) :=
          Real.mul_rpow (by norm_num) hNr.le
      _ ≤ (N : ℝ) ^ (1 / 2000 : ℝ) * (N : ℝ) ^ (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNr.le _)
      _ = (N : ℝ) ^ (1 / 400 : ℝ) := by
          rw [← Real.rpow_add hNr]
          norm_num
  have hev_pp : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound
      (c := (1 / 8 : ℝ)) (by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      eventually_ge_atTop 4] with N hlog hN4
    have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith only [hNr])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hNr]) _)] at hlog
    have hl2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith only [hNr])]
      have h2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by linarith only [hNr])
      linarith only [h2]
    have hs2 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith only [hNr])]
      linarith only [hNr]
    calc
      2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ))
        ≤ 2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log (N : ℝ)) := by
          have h2s : 2 * Real.sqrt (2 * (N : ℝ)) ≤ 2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
            linarith only [hs2]
          exact mul_le_mul h2s hl2 (Real.log_nonneg (by linarith only [hNr])) (by positivity)
      _ = 8 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by ring
      _ ≤ 8 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
          have hmul : 8 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) =
              (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
          rw [hmul, ← Real.rpow_add (by linarith only [hNr])]
          norm_num
      _ ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hNr]) (by norm_num)
  have hev_const : ∀ᶠ N : ℕ in atTop,
      4 * (1 + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ) ≤ (N : ℝ) ^ (2399 / 2400 : ℝ) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2400 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (4 * (1 + 2 * Real.pi)),
      eventually_ge_atTop 1] with N hN hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    calc
      4 * (1 + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ)
        ≤ (N : ℝ) ^ (1 / 2400 : ℝ) * (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNr.le _)
      _ = (N : ℝ) ^ (2399 / 2400 : ℝ) := by
          rw [← Real.rpow_add hNr]
          norm_num
  obtain ⟨N_min, hN_min⟩ := eventually_atTop.mp
    (hev_2N.and (hev_pp.and (hev_const.and (eventually_ge_atTop (max N_v 4)))))
  refine ⟨N_min, fun N hN a q hcop hq1 hq2 θ hθ => ?_⟩
  rcases hN_min N hN with ⟨h2N_500, hpp, hconst, hNv4⟩
  have hNv : N_v ≤ N := (le_max_left _ _).trans hNv4
  have hN4 : 4 ≤ N := (le_max_right _ _).trans hNv4
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr1
  have hq_pos_r : (0 : ℝ) < q := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hq1
  have hq0 : q ≠ 0 := by
    have : 0 < q := by exact_mod_cast hq_pos_r
    exact this.ne'
  have hζ : IsPrimitiveRoot (ex ((a : ℝ) / q)) q := by
    have h := Complex.isPrimitiveRoot_exp_of_coprime a q hq0 hcop
    have heq : ex ((a : ℝ) / q) = Complex.exp (2 * Real.pi * Complex.I * (a / q)) := by
      rw [ex, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rwa [heq]
  have hend : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
        2 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    intro t hNt ht2
    have htr : (N : ℝ) ≤ t := by exact_mod_cast hNt
    have ht2r : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ht2
    have ht1 : (1 : ℝ) ≤ t := hNr1.trans htr
    have hqt1 : (t : ℝ) ^ (1 / 500 : ℝ) ≤ q := by
      calc
        (t : ℝ) ^ (1 / 500 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 500 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg t) ht2r (by norm_num)
        _ ≤ (N : ℝ) ^ (1 / 400 : ℝ) := h2N_500
        _ ≤ q := hq1
    have hqt2 : (q : ℝ) ≤ (t : ℝ) ^ (499 / 500 : ℝ) := by
      calc
        (q : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) := hq2
        _ ≤ (t : ℝ) ^ (399 / 400 : ℝ) := Real.rpow_le_rpow hNpos.le htr (by norm_num)
        _ ≤ (t : ℝ) ^ (499 / 500 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    refine (hv t (hNv.trans hNt) q hqt1 hqt2 _ hζ).trans ?_
    calc
      (t : ℝ) ^ (1199 / 1200 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1199 / 1200 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg t) ht2r (by norm_num)
      _ = (2 : ℝ) ^ (1199 / 1200 : ℝ) * (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          Real.mul_rpow (by norm_num) hNpos.le
      _ ≤ 2 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
          have h2pow : (2 : ℝ) ^ (1199 / 1200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2pow
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hNpos.le _)
  have hpart : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0)‖ ≤
        4 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    intro t hNt ht2
    have hdecomp :
        ∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) =
          (∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n -
            ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n) -
          ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n := by
      rw [← sum_Ioc_eq_sub_Icc _ hNt,
        ← sum_filter_add_sum_filter_not (Ioc N t) Nat.Prime
          (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)]
      have hpr :
          ∑ n ∈ (Ioc N t).filter Nat.Prime,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n =
            ∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hnp : n.Prime
        · rw [if_pos hnp, if_pos hnp, ArithmeticFunction.vonMangoldt_apply_prime hnp]
        · rw [if_neg hnp, if_neg hnp]
      rw [hpr, add_sub_cancel_right]
    have h1 := hend t hNt ht2
    have h3 :
        ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
          (N : ℝ) ^ (1199 / 1200 : ℝ) := by
      have h2N1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
      calc
        ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖
          ≤ ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
              rw [norm_mul, norm_pow, norm_ex, one_pow, mul_one, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ ∑ n ∈ (Ioc 0 (2 * N)).filter (fun n => ¬ n.Prime),
              ArithmeticFunction.vonMangoldt n :=
              sum_le_sum_of_subset_of_nonneg
                (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le N) ht2))
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Chebyshev.psi ((2 * N : ℕ) : ℝ) - Chebyshev.theta ((2 * N : ℕ) : ℝ) :=
              sum_vonMangoldt_not_prime_eq (2 * N)
        _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) := by
              simpa only [Nat.cast_mul, Nat.cast_ofNat] using Chebyshev.psi_sub_theta_le h2N1
        _ ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) := hpp
    have h2_tight :
        ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
          (N : ℝ) ^ (1199 / 1200 : ℝ) := by
      have hqN1 : (N : ℝ) ^ (1 / 500 : ℝ) ≤ q :=
        (Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)).trans hq1
      have hqN2 : (q : ℝ) ≤ (N : ℝ) ^ (499 / 500 : ℝ) :=
        hq2.trans (Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num))
      exact hv N hNv q hqN1 hqN2 _ hζ
    rw [hdecomp]
    calc
      ‖(∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n -
          ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n) -
        ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖
        ≤ ‖∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n -
            ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ +
          ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ :=
          norm_sub_le _ _
      _ ≤ (‖∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ +
            ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖) +
          ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 4 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by linarith only [h1, h2_tight, h3]
  have hrw :
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) =
        ∑ n ∈ Ioc N (2 * N),
          (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) *
            ex ((n : ℝ) * θ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hnp : n.Prime
    · rw [if_pos hnp, if_pos hnp, ← ex_nat_mul, mul_assoc, ex_mul_ex_eq]
    · rw [if_neg hnp, if_neg hnp, zero_mul]
  rw [hrw]
  have hvar : ‖ex (((2 * N : ℕ) : ℝ) * θ)‖ +
      ∑ n ∈ Ico N (2 * N), ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖ ≤
        1 + 2 * Real.pi := by
    refine (ex_total_variation_le (by omega : N ≤ 2 * N) θ).trans ?_
    have hdiff : ((2 * N : ℕ) : ℝ) - (N : ℝ) = (N : ℝ) := by push_cast; ring
    rw [hdiff]
    have hpiθ : 2 * Real.pi * |θ| * (N : ℝ) ≤ 2 * Real.pi := by
      calc
        2 * Real.pi * |θ| * (N : ℝ) = 2 * Real.pi * (|θ| * (N : ℝ)) := by ring
        _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hθ (by positivity)
        _ = 2 * Real.pi := mul_one _
    linarith only [hpiθ]
  refine ((norm_sum_mul_le_of_partial
    (fun n => if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0)
    (fun n => ex ((n : ℝ) * θ)) (by omega : N ≤ 2 * N) hpart).trans ?_).trans hconst
  calc
    4 * (N : ℝ) ^ (1199 / 1200 : ℝ) *
        (‖ex (((2 * N : ℕ) : ℝ) * θ)‖ +
          ∑ n ∈ Ico N (2 * N), ‖ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)‖)
      ≤ 4 * (N : ℝ) ^ (1199 / 1200 : ℝ) * (1 + 2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = 4 * (1 + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ) := by ring

/-! ## Disjoint inner major arcs on `ℤ/(5N)ℤ` and uniform minor-arc `L^∞` bound -/

/-- Inner major arc on `range (5N)` around reduced Farey center `(q, a)` of half-width
`N^{1/1000} / N`. -/
def innerMajorArc (N q a : ℕ) : Finset ℕ :=
  (range (5 * N)).filter (fun r : ℕ =>
    |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ))

/-- Union of all inner major arcs of denominator `1 ≤ q ≤ ⌊N^{1/3000}⌋₊` on `range (5N)`. -/
def majorArcGrid (N : ℕ) : Finset ℕ :=
  (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).biUnion (fun qa => innerMajorArc N qa.1 qa.2)

theorem majorArcGrid_subset (N : ℕ) : majorArcGrid N ⊆ range (5 * N) := by
  intro r hr
  rcases mem_biUnion.mp hr with ⟨qa, _, hqa⟩
  exact (mem_filter.mp hqa).1

private lemma abs_moebius_le_one (q : ℕ) : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree q
  · have h1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    have hr : ((ArithmeticFunction.moebius q : ℝ)) ^ 2 = 1 := by exact_mod_cast h1
    have habs : |(ArithmeticFunction.moebius q : ℝ)| ^ 2 = 1 := by rw [sq_abs, hr]
    nlinarith only [habs, abs_nonneg (ArithmeticFunction.moebius q : ℝ)]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

private lemma moebius_sq_le_one (q : ℕ) : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
  rw [← sq_abs]
  have h := abs_moebius_le_one q
  nlinarith only [h, abs_nonneg (ArithmeticFunction.moebius q : ℝ)]

/-- Uniform `2 N^{5999/6000}` upper bound on `dyadicPrimeGridSum (5N) N r` outside
`majorArcGrid N`. -/
theorem exists_norm_dyadicPrimeGridSum_minor_le
    (hmaj : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N)) :
    ∃ N_sup : ℕ, ∀ N : ℕ, N_sup ≤ N →
      ∀ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
        ‖dyadicPrimeGridSum (5 * N) N r‖ ≤ 2 * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
  obtain ⟨N₀, hM⟩ := hmaj
  obtain ⟨N_min, hmin⟩ := exists_norm_sum_primeLog_minor_le
  have hev_rpow : ∀ᶠ N : ℕ in atTop,
      (3 : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) ∧
        (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ)) ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
    have ht1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (399 / 400 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 200 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (59 / 6000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht1.eventually_ge_atTop 3,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht2.eventually_ge_atTop (18 * (1 + 2 * Real.pi)),
      eventually_ge_atTop 3] with N h3 hlog hgrow hN3
    refine ⟨h3, ?_⟩
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
    have h8log : 8 + Real.log (N : ℝ) ≤ 9 * (N : ℝ) ^ (1 / 200 : ℝ) := by
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith only [hlog, h1r]
    have h1pi : 1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ) ≤
        (1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 400 : ℝ) := by
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith only [h1r]
    calc
      (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ))
        ≤ (N : ℝ) ^ (1 / 400 : ℝ) * (9 * (N : ℝ) ^ (1 / 200 : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            ((1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 400 : ℝ)) := by
          have hm1 : (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) ≤
              (N : ℝ) ^ (1 / 400 : ℝ) * (9 * (N : ℝ) ^ (1 / 200 : ℝ)) *
                (N : ℝ) ^ (49 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h8log (Real.rpow_nonneg hNpos.le _))
              (Real.rpow_nonneg hNpos.le _)
          exact mul_le_mul hm1 h1pi (by positivity) (by positivity)
      _ = (9 * (1 + 2 * Real.pi)) *
            ((N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) *
              (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (18 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (99 / 100 : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
            show (1 / 400 : ℝ) + 1 / 200 + 49 / 50 + 1 / 400 = 99 / 100 by norm_num]
          ring
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (59 / 6000 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrow (by norm_num))
            (Real.rpow_nonneg hNpos.le _)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
          congr 2
          norm_num
  obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp hev_rpow
  refine ⟨max (max N₀ N_min) (max N_r 4), fun N hN r hr_mem => ?_⟩
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNmin : N_min ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNr_idx : N_r ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rcases hN_r N hNr_idx with ⟨h3_399, hmaj_err⟩
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr1
  have hr_not_maj : r ∉ majorArcGrid N := (mem_filter.mp hr_mem).2
  have hK_pos : 0 < ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ := by
    have h3K : 3 ≤ ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ :=
      (show 3 = ⌊(3 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono h3_399
    omega
  obtain ⟨m, a', q', hq'1, hq'K, hcop, hdir⟩ :=
    exists_coprime_approx ((r : ℝ) / ((5 * N : ℕ) : ℝ)) hK_pos
  have hq'r_pos : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hq'r_1 : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
  have hK_gt : (N : ℝ) ^ (399 / 400 : ℝ) < (⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hq'le : (q' : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) :=
    (show (q' : ℝ) ≤ ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ by exact_mod_cast hq'K).trans
      (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
  set θ : ℝ := (r : ℝ) / ((5 * N : ℕ) : ℝ) - (m : ℝ) - (a' : ℝ) / q'
  have hθ_le : |θ| ≤ 1 / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ)) :=
    hdir.trans (one_div_le_one_div_of_le
      (mul_pos hq'r_pos (Real.rpow_pos_of_pos hNpos _))
      (mul_le_mul_of_nonneg_left hK_gt.le hq'r_pos.le))
  have hsum_eq :
      dyadicPrimeGridSum (5 * N) N r =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          (Real.log p : ℂ) * ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) := by
    unfold dyadicPrimeGridSum
    refine sum_congr rfl fun p _ => ?_
    congr 1
    rw [mul_div_assoc]
    exact ex_natCast_mul_of_eq_add_int p m (by dsimp only [θ]; ring)
  rw [hsum_eq]
  by_cases hq'_case : (N : ℝ) ^ (1 / 400 : ℝ) ≤ (q' : ℝ)
  · have hθN : |θ| * (N : ℝ) ≤ 1 := by
      have hprod : (N : ℝ) ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) := by
        calc
          (N : ℝ) = (N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
            mul_le_mul_of_nonneg_right hq'_case (Real.rpow_nonneg hNpos.le _)
      calc
        |θ| * (N : ℝ)
          ≤ (1 / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hθ_le hNpos.le
        _ = (N : ℝ) / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ)) := one_div_mul_eq_div _ _
        _ ≤ 1 := (div_le_one (mul_pos hq'r_pos (Real.rpow_pos_of_pos hNpos _))).mpr hprod
    refine (hmin N hNmin a' q' hcop hq'_case hq'le θ hθN).trans ?_
    calc
      (N : ℝ) ^ (2399 / 2400 : ℝ)
        ≤ (N : ℝ) ^ (5999 / 6000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)
      _ ≤ 2 * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
          have := Real.rpow_nonneg hNpos.le (5999 / 6000 : ℝ)
          linarith only [this]
  · have hq'_lt : (q' : ℝ) < (N : ℝ) ^ (1 / 400 : ℝ) := lt_of_not_ge hq'_case
    have hq'N : q' < N := by
      have hr : (q' : ℝ) < (N : ℝ) :=
        hq'_lt.trans_le ((Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)).trans_eq
          (Real.rpow_one _))
      exact_mod_cast hr
    have hθN : |θ| * (N : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := by
      have h1_le_q : (N : ℝ) ^ (399 / 400 : ℝ) ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hq'r_1
      calc
        |θ| * (N : ℝ)
          ≤ (1 / ((N : ℝ) ^ (399 / 400 : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (hθ_le.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos _) h1_le_q))
              hNpos.le
        _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (399 / 400 : ℝ) := by
            rw [Real.rpow_one, one_div_mul_eq_div]
        _ = (N : ℝ) ^ (1 / 400 : ℝ) := by
            rw [← Real.rpow_sub hNpos]; norm_num
    have hrem :
        ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) -
          (((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
            ∑ n ∈ Ioc N (2 * N), ex ((n : ℝ) * θ)‖ ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
      refine (hM N hN0 a' q' hcop hq'1 hq'N θ (2 * N)
        (Nat.le_mul_of_pos_left N zero_lt_two) le_rfl).trans ?_
      have hlogq' : Real.log (q' : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq'r_pos (by exact_mod_cast hq'N.le)
      have hbr1 : (q' : ℝ) * (8 + Real.log q') ≤
          (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) :=
        mul_le_mul hq'_lt.le (by linarith only [hlogq'])
          (add_nonneg (by norm_num) (Real.log_nonneg hq'r_1)) (Real.rpow_nonneg hNpos.le _)
      have hbr2 : 1 + 2 * Real.pi * |θ| * (N : ℝ) ≤
          1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ) := by
        have hmul : 2 * Real.pi * (|θ| * (N : ℝ)) ≤ 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ) :=
          mul_le_mul_of_nonneg_left hθN (by positivity)
        linarith only [hmul]
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hNpos.le _))
        hbr2 (by positivity) (by positivity)).trans hmaj_err
    have hmain_le :
        ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
            dyadicIntervalGridSum N θ‖ ≤
          (3 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
      by_cases hq'Q : q' ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊
      · have ha₀_lt : a' % q' < q' := Nat.mod_lt a' hq'1
        have ha₀_cop : (a' % q').Coprime q' := by
          rw [Nat.Coprime, ← Nat.gcd_rec q' a', Nat.gcd_comm]
          exact hcop
        have hqa_mem : (q', a' % q') ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
          simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range]
          exact ⟨⟨⟨hq'1, hq'Q⟩, lt_of_lt_of_le ha₀_lt (hq'Q.trans (Nat.le_succ _))⟩,
            ha₀_lt, ha₀_cop⟩
        have hr_not_arc : r ∉ innerMajorArc N q' (a' % q') := fun h =>
          hr_not_maj (mem_biUnion.mpr ⟨(q', a' % q'), hqa_mem, h⟩)
        have hcirc_gt :
            (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q' (a' % q') r| := by
          by_contra hle
          exact hr_not_arc (mem_filter.mpr ⟨(mem_filter.mp hr_mem).1, le_of_not_gt hle⟩)
        have hθ_lt_half : |θ| < 1 / 2 := by
          have hle_third : |θ| ≤ 1 / 3 := by
            refine hθ_le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
            calc
              (3 : ℝ) = 1 * 3 := by ring
              _ ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
                mul_le_mul hq'r_1 h3_399 (by norm_num) hq'r_pos.le
          linarith only [hle_third]
        have hcirc_eq : circOffset (5 * N) q' (a' % q') r = θ := by
          unfold circOffset
          refine fractSym_eq_of_abs_lt_half (m + ((a' / q' : ℕ) : ℤ)) ?_ hθ_lt_half
          have hdiv_a : (a' : ℝ) = (q' : ℝ) * ((a' / q' : ℕ) : ℝ) + ((a' % q' : ℕ) : ℝ) := by
            have hn : a' = q' * (a' / q') + a' % q' := (Nat.div_add_mod a' q').symm
            exact_mod_cast hn
          have ha_frac : (a' : ℝ) / q' = ((a' / q' : ℕ) : ℝ) + ((a' % q' : ℕ) : ℝ) / q' := by
            rw [hdiv_a, add_div, mul_div_cancel_left₀ _ hq'r_pos.ne']
          simp only [θ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
          linarith only [ha_frac]
        rw [hcirc_eq] at hcirc_gt
        have hθ_pos : 0 < |θ| := lt_trans (div_pos (Real.rpow_pos_of_pos hNpos _) hNpos) hcirc_gt
        have hθ_ne : θ ≠ 0 := abs_pos.mp hθ_pos
        have hgeom := norm_dyadicIntervalGridSum_le_inv_two_abs N hθ_ne hθ_lt_half.le
        have hcoeff_le1 :
            ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ))‖ ≤ 1 := by
          rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have htot1 : (1 : ℝ) ≤ q'.totient := by exact_mod_cast Nat.totient_pos.mpr hq'1
          exact (div_le_one (lt_of_lt_of_le zero_lt_one htot1)).mpr
            ((abs_moebius_le_one q').trans htot1)
        rw [norm_mul]
        calc
          ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ))‖ *
              ‖dyadicIntervalGridSum N θ‖
            ≤ 1 * (1 / (2 * |θ|)) :=
              mul_le_mul hcoeff_le1 hgeom (norm_nonneg _) zero_le_one
          _ ≤ (N : ℝ) / (2 * (N : ℝ) ^ (1 / 1000 : ℝ)) := by
              rw [one_mul, div_le_div_iff₀ (by positivity)
                (mul_pos two_pos (Real.rpow_pos_of_pos hNpos _))]
              have hmul := (div_lt_iff₀ hNpos).mp hcirc_gt
              linarith only [hmul]
          _ = (1 / 2 : ℝ) * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
              rw [Real.rpow_one, mul_comm (2 : ℝ), ← div_div]
              ring
          _ = (1 / 2 : ℝ) * (N : ℝ) ^ (999 / 1000 : ℝ) := by
              rw [← Real.rpow_sub hNpos]; norm_num
          _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
              have hexp := Real.rpow_le_rpow_of_exponent_le hNr1
                (by norm_num : (999 / 1000 : ℝ) ≤ 5999 / 6000)
              have hnn := Real.rpow_nonneg hNpos.le (999 / 1000 : ℝ)
              linarith only [hexp, hnn]
      · by_cases hsq : Squarefree q'
        · have hq'_gt : (N : ℝ) ^ (1 / 3000 : ℝ) < (q' : ℝ) :=
            (Nat.floor_lt (Real.rpow_nonneg hNpos.le _)).mp (Nat.lt_of_not_ge hq'Q)
          have htot_sq : (q' : ℝ) ≤ 2 * (q'.totient : ℝ) ^ 2 := by
            exact_mod_cast le_two_mul_totient_sq_of_squarefree hsq
          have htot_pos : (0 : ℝ) < q'.totient := by
            exact_mod_cast Nat.totient_pos.mpr hq'1
          have htot_ge : (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 ≤ (q'.totient : ℝ) := by
            have hlt2 : (N : ℝ) ^ (1 / 3000 : ℝ) / 2 ≤ (q'.totient : ℝ) ^ 2 := by
              linarith only [hq'_gt, htot_sq]
            have hsq_le := Real.sqrt_le_sqrt hlt2
            rw [Real.sqrt_sq htot_pos.le, Real.sqrt_div (Real.rpow_nonneg hNpos.le _),
              Real.sqrt_eq_rpow ((N : ℝ) ^ (1 / 3000 : ℝ)), ← Real.rpow_mul hNpos.le] at hsq_le
            norm_num at hsq_le
            exact hsq_le
          have hmu1 : ‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact abs_moebius_le_one q'
          rw [norm_mul, norm_div, Complex.norm_natCast]
          have hdiv_tot :
              ‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ / (q'.totient : ℝ) ≤
                1 / ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2) :=
            (div_le_div_of_nonneg_right hmu1 htot_pos.le).trans
              (one_div_le_one_div_of_le
                (div_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr zero_lt_two))
                htot_ge)
          have hsqrt2_le : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
            refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
            norm_num
          calc
            (‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ / (q'.totient : ℝ)) *
                ‖dyadicIntervalGridSum N θ‖
              ≤ (1 / ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2)) * (N : ℝ) :=
                mul_le_mul hdiv_tot (norm_dyadicIntervalGridSum_le N θ)
                  (norm_nonneg _) (by positivity)
            _ = Real.sqrt 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 6000 : ℝ)) := by
                rw [Real.rpow_one, one_div_div]
                ring
            _ = Real.sqrt 2 * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
                rw [← Real.rpow_sub hNpos]; norm_num
            _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) :=
                mul_le_mul_of_nonneg_right hsqrt2_le (Real.rpow_nonneg hNpos.le _)
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp only [Int.cast_zero, zero_div, zero_mul, norm_zero]
          positivity
    have htri := norm_add_le
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
        (Real.log p : ℂ) * ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) -
        (((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
          dyadicIntervalGridSum N θ)
      ((((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
        dyadicIntervalGridSum N θ)
    rw [sub_add_cancel] at htri
    unfold dyadicIntervalGridSum at htri hmain_le
    linarith only [htri, hrem, hmain_le]

/-! ## Major-arc real lower bound `≥ N / 12` across `[5N/2, 7N/2]` -/

/-- Trivial upper bound `‖dyadicPrimeGridSum R N r‖ ≤ N log (2N)` (`N ≥ 1`). -/
private lemma norm_dyadicPrimeGridSum_le_mul_log {R N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    ‖dyadicPrimeGridSum R N r‖ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  unfold dyadicPrimeGridSum
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hNr]
  calc
    ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * r / R)‖
      ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg hp_pos)]
    _ ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) := by
        refine (sum_le_sum fun p hp => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Real.log_nonneg h2N1)
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
        have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
        exact Real.log_le_log hp_pos hp_le
    _ = (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have hsub : 2 * N - N = N := by omega
        rw [hsub]

/-- Major-arc local main-term integrand at Farey center `(q, a)` and grid index `r`. -/
private def majorArcModelTerm (N M q a r : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
    dyadicIntervalGridSum N (circOffset (5 * N) q a r) ^ 2 *
    ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))

private lemma sum_fareyCenters_eq_sum_Icc (Q : ℕ) (F : ℕ × ℕ → ℂ) :
    ∑ qa ∈ fareyCenters Q, F qa =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), F (q, a) := by
  rw [← Finset.sum_sigma (s := Icc 1 Q) (t := fun q => (range q).filter (·.Coprime q))
    (f := fun x => F (x.1, x.2))]
  refine sum_bij (fun qa _ => ⟨qa.1, qa.2⟩) ?_ ?_ ?_ ?_
  · intro qa hqa
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range, mem_sigma] at hqa ⊢
    exact ⟨hqa.1.1, hqa.2.1, hqa.2.2⟩
  · intro qa₁ _ qa₂ _ h
    cases qa₁; cases qa₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro s hs
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hs
    refine ⟨(s.1, s.2), ?_, rfl⟩
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨hs.1, lt_of_lt_of_le hs.2.1 (hs.1.2.trans (Nat.le_succ Q))⟩, hs.2.1, hs.2.2⟩
  · intro _ _; rfl

private lemma norm_majorArc_approx_sub_le {N M : ℕ} (hN6 : 6 ≤ N)
    (hQ2W : 2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) < (N : ℝ))
    (hM_approx : ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N → ∀ θ : ℝ,
      ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
          ∑ n ∈ Ioc N (2 * N), ex ((n : ℝ) * θ)‖ ≤
        (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * |θ| * N)) :
    ‖(1 / ((5 * N : ℕ) : ℂ)) *
        (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2,
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2,
              majorArcModelTerm N M qa.1 qa.2 r)‖ ≤
      (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
        (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
        ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
          (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hW1 : 1 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hNr1 (by norm_num)
  have hQ_le : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  rw [← sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hqa_err : ∀ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
      ‖∑ r ∈ innerMajorArc N qa.1 qa.2,
            dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
          ∑ r ∈ innerMajorArc N qa.1 qa.2, majorArcModelTerm N M qa.1 qa.2 r‖ ≤
        (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
          ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
    intro qa hqa
    rcases qa with ⟨q, a⟩
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa
    rcases hqa with ⟨⟨⟨hq1, hqQ⟩, _⟩, _, hcop⟩
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqr_1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqr_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
      (show (q : ℝ) ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ by exact_mod_cast hqQ).trans hQ_le
    have hqN : q < N := by
      have hr : (q : ℝ) < N := by
        have h2q : 2 * (q : ℝ) ≤ 2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 *
            (N : ℝ) ^ (1 / 1000 : ℝ) := by
          have hq_sq : (q : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 := by
            have hnat : q ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ :=
              hqQ.trans (Nat.le_mul_self _)
            have hcast : (q : ℝ) ≤
                ((⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℕ) : ℝ) := by
              exact_mod_cast hnat
            simpa only [Nat.cast_mul, sq] using hcast
          nlinarith only [hq_sq, hW1]
        linarith only [hqr_pos, h2q, hQ2W]
      exact_mod_cast hr
    rw [← sum_sub_distrib]
    have hr_err : ∀ r ∈ innerMajorArc N q a,
        ‖dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            majorArcModelTerm N M q a r‖ ≤
          (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) := by
      intro r hr
      have hθW : |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) :=
        (mem_filter.mp hr).2
      have hθN : |circOffset (5 * N) q a r| * (N : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
        (le_div_iff₀ hNpos).mp hθW
      obtain ⟨m, hm_eq⟩ := eq_int_add_fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)
      have hgrid_eq :
          dyadicPrimeGridSum (5 * N) N r =
            ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
              (Real.log p : ℂ) *
                ex ((p : ℝ) * ((a : ℝ) / q + circOffset (5 * N) q a r)) := by
        unfold dyadicPrimeGridSum
        refine sum_congr rfl fun p _ => ?_
        congr 1
        rw [mul_div_assoc]
        refine ex_natCast_mul_of_eq_add_int p m ?_
        unfold circOffset
        linarith only [hm_eq]
      have hdiff_AB :
          ‖dyadicPrimeGridSum (5 * N) N r -
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
            (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) := by
        rw [hgrid_eq]
        unfold dyadicIntervalGridSum
        refine (hM_approx a q hcop hq1 hqN (circOffset (5 * N) q a r)).trans ?_
        have hlogq : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hqr_pos (by exact_mod_cast hqN.le)
        have hbr1 : (q : ℝ) * (8 + Real.log q) ≤
            (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) :=
          mul_le_mul hqr_le (by linarith only [hlogq])
            (add_nonneg (by norm_num) (Real.log_nonneg hqr_1)) (Real.rpow_nonneg hNpos.le _)
        have hbr2 : 1 + 2 * Real.pi * |circOffset (5 * N) q a r| * (N : ℝ) ≤
            1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hθN (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith only [this]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hNpos.le _))
          hbr2 (by positivity) (by positivity)
      have hsum_AB :
          ‖dyadicPrimeGridSum (5 * N) N r +
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
            2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        have hA : ‖dyadicPrimeGridSum (5 * N) N r‖ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) :=
          norm_dyadicPrimeGridSum_le_mul_log (by omega) r
        have hB :
            ‖(((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ≤
              (N : ℝ) * Real.log (2 * (N : ℝ)) := by
          rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
          have hdiv1 : |(ArithmeticFunction.moebius q : ℝ)| / (q.totient : ℝ) ≤ 1 :=
            (div_le_one (lt_of_lt_of_le zero_lt_one htot1)).mpr
              ((abs_moebius_le_one q).trans htot1)
          have hl2N_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
            rw [← Real.log_exp 1]
            refine Real.log_le_log (Real.exp_pos 1) ?_
            have he1 := Real.exp_one_lt_d9
            have hN6r : (6 : ℝ) ≤ N := by exact_mod_cast hN6
            linarith only [he1, hN6r]
          calc
            (|(ArithmeticFunction.moebius q : ℝ)| / (q.totient : ℝ)) *
                ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖
              ≤ 1 * (N : ℝ) :=
                mul_le_mul hdiv1 (norm_dyadicIntervalGridSum_le N _)
                  (norm_nonneg _) zero_le_one
            _ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
                rw [one_mul]
                exact le_mul_of_one_le_right hNpos.le hl2N_ge1
        exact (norm_add_le _ _).trans (by linarith only [hA, hB])
      have hfactor :
          dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
              majorArcModelTerm N M q a r =
            (dyadicPrimeGridSum (5 * N) N r -
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)) *
            (dyadicPrimeGridSum (5 * N) N r +
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                dyadicIntervalGridSum N (circOffset (5 * N) q a r)) *
            ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) := by
        unfold majorArcModelTerm
        ring
      rw [hfactor, norm_mul, norm_mul, norm_ex, mul_one]
      exact mul_le_mul hdiff_AB hsum_AB (norm_nonneg _) (by positivity)
    have hcard_arc : ((innerMajorArc N q a).card : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have hc := card_innerMajorArc_le (rfl : 5 * N = 5 * N) (by omega)
        (Real.rpow_nonneg hNpos.le (1 / 1000 : ℝ)) q a
      unfold innerMajorArc
      linarith only [hc, hW1]
    refine ((norm_sum_le _ _).trans (sum_le_sum hr_err)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hNr1]
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) (Real.log_nonneg hNr1)
    exact mul_le_mul_of_nonneg_right hcard_arc (by positivity)
  have hcard_fc : ((fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card : ℝ) ≤
      (N : ℝ) ^ (2 / 3000 : ℝ) := by
    have hsub : fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ ⊆
        (Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) ×ˢ (range ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) := by
      intro qa hqa
      simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa ⊢
      exact ⟨hqa.1.1, lt_of_lt_of_le hqa.2.1 hqa.1.1.2⟩
    have hnat : (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card ≤
        ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
      simpa [card_product, Nat.card_Icc, card_range] using card_le_card hsub
    have hcr : ((fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card : ℝ) ≤
        (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 := by
      have hr : ((fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card : ℝ) ≤
          ((⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, sq] using hr
    refine hcr.trans ?_
    calc
      (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2
        ≤ ((N : ℝ) ^ (1 / 3000 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
      _ = (N : ℝ) ^ (2 / 3000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hNr1]
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) (Real.log_nonneg hNr1)
  have hsum_fc :
      ‖∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          (∑ r ∈ innerMajorArc N qa.1 qa.2,
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            ∑ r ∈ innerMajorArc N qa.1 qa.2,
              majorArcModelTerm N M qa.1 qa.2 r)‖ ≤
        (N : ℝ) ^ (2 / 3000 : ℝ) *
          ((11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))) := by
    refine ((norm_sum_le _ _).trans (sum_le_sum hqa_err)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_fc (by positivity)
  have hR_cast : ((5 * N : ℕ) : ℝ) = 5 * (N : ℝ) := by push_cast; rfl
  calc
    (1 / ((5 * N : ℕ) : ℝ)) *
        ‖∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            (∑ r ∈ innerMajorArc N qa.1 qa.2,
                dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                majorArcModelTerm N M qa.1 qa.2 r)‖
      ≤ (1 / ((5 * N : ℕ) : ℝ)) *
          ((N : ℝ) ^ (2 / 3000 : ℝ) *
            ((11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
                (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))))) :=
        mul_le_mul_of_nonneg_left hsum_fc (by positivity)
    _ = (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
          (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
          ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
        rw [hR_cast]
        ring

private lemma norm_majorArc_completion_sub_le {N M : ℕ} (hN1 : 1 ≤ N) :
    ‖(1 / ((5 * N : ℕ) : ℂ)) *
        (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ range (5 * N), majorArcModelTerm N M qa.1 qa.2 r -
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2, majorArcModelTerm N M qa.1 qa.2 r)‖ ≤
      (N : ℝ) ^ (2998 / 3000 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hW1 : 1 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hNr1 (by norm_num)
  have hQ_le : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  rw [sum_fareyCenters_eq_sum_Icc, sum_fareyCenters_eq_sum_Icc, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have hq_tail : ∀ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
      ‖(1 / ((5 * N : ℕ) : ℂ)) *
          (∑ a ∈ (range q).filter (·.Coprime q),
              ∑ r ∈ range (5 * N), majorArcModelTerm N M q a r -
            ∑ a ∈ (range q).filter (·.Coprime q),
              ∑ r ∈ innerMajorArc N q a, majorArcModelTerm N M q a r)‖ ≤
        (N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    rw [← sum_sub_distrib, mul_sum]
    have ha_each : ∀ a ∈ (range q).filter (·.Coprime q),
        ‖(1 / ((5 * N : ℕ) : ℂ)) *
            (∑ r ∈ range (5 * N), majorArcModelTerm N M q a r -
              ∑ r ∈ innerMajorArc N q a, majorArcModelTerm N M q a r)‖ ≤
          ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
      intro a _
      have hcompl :
          ∑ r ∈ range (5 * N), majorArcModelTerm N M q a r -
              ∑ r ∈ innerMajorArc N q a, majorArcModelTerm N M q a r =
            ∑ r ∈ (range (5 * N)).filter
                (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
              majorArcModelTerm N M q a r := by
        have hpart := sum_filter_add_sum_filter_not (range (5 * N))
          (fun r : ℕ => |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ))
          (majorArcModelTerm N M q a)
        have hnot :
            (range (5 * N)).filter
                (fun r : ℕ => ¬ |circOffset (5 * N) q a r| ≤
                  (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ)) =
              (range (5 * N)).filter
                (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) <
                  |circOffset (5 * N) q a r|) := by
          ext r; simp only [mem_filter, not_le]
        rw [hnot] at hpart
        unfold innerMajorArc
        rw [← hpart, add_sub_cancel_left]
      rw [hcompl, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hterm_norm : ∀ r,
          ‖majorArcModelTerm N M q a r‖ =
            ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2 := by
        intro r
        unfold majorArcModelTerm
        rw [norm_mul, norm_ex, mul_one, norm_mul, norm_div, norm_pow, norm_pow, norm_pow,
          Complex.norm_intCast, Complex.norm_natCast, sq_abs]
      calc
        (1 / ((5 * N : ℕ) : ℝ)) *
            ‖∑ r ∈ (range (5 * N)).filter
                (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
              majorArcModelTerm N M q a r‖
          ≤ (1 / ((5 * N : ℕ) : ℝ)) *
              ∑ r ∈ (range (5 * N)).filter
                  (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
                ‖majorArcModelTerm N M q a r‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ((1 / ((5 * N : ℕ) : ℝ)) *
                ∑ r ∈ (range (5 * N)).filter
                    (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
                  ‖dyadicIntervalGridSum N (circOffset (5 * N) q a r)‖ ^ 2) := by
            simp_rw [hterm_norm, ← mul_sum]
            ring
        _ ≤ ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (sum_tail_dyadicIntervalGridSum_sq_le rfl hN1 hW1 ((a : ℝ) / q))
                (by positivity)
    have hcard_cop : ((range q).filter (·.Coprime q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [mem_filter, Nat.coprime_comm]
    refine ((norm_sum_le _ _).trans (sum_le_sum ha_each)).trans ?_
    rw [sum_const, hcard_cop, nsmul_eq_mul]
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcoeff_le1 :
        (q.totient : ℝ) * ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) ≤ 1 := by
      rw [sq (q.totient : ℝ), ← div_div, mul_comm, div_mul_cancel₀ _ htot_pos.ne']
      exact (div_le_one htot_pos).mpr ((moebius_sq_le_one q).trans htot1)
    calc
      (q.totient : ℝ) *
          (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
            ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)))
        = ((q.totient : ℝ) *
            ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2)) *
          ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
      _ ≤ 1 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity)
      _ = (N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ) := one_mul _
  calc
    ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        ‖(1 / ((5 * N : ℕ) : ℂ)) *
            (∑ a ∈ (range q).filter (·.Coprime q),
                ∑ r ∈ range (5 * N), majorArcModelTerm N M q a r -
              ∑ a ∈ (range q).filter (·.Coprime q),
                ∑ r ∈ innerMajorArc N q a, majorArcModelTerm N M q a r)‖
      ≤ ∑ _q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊, ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) :=
        sum_le_sum hq_tail
    _ = (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (1 / 3000 : ℝ) * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ = (N : ℝ) ^ (2998 / 3000 : ℝ) := by
        rw [← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]
        norm_num

private lemma majorArc_completed_eq {N M : ℕ} (hN1 : 1 ≤ N) (hMR : M < 5 * N) :
    (1 / ((5 * N : ℕ) : ℂ)) *
        ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          ∑ r ∈ range (5 * N), majorArcModelTerm N M qa.1 qa.2 r =
      (dyadicTentCount N M : ℂ) *
        ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M := by
  have h4NR : 4 * N < 5 * N := by omega
  rw [sum_fareyCenters_eq_sum_Icc, mul_sum]
  have hq_eval : ∀ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
      (1 / ((5 * N : ℕ) : ℂ)) *
          ∑ a ∈ (range q).filter (·.Coprime q),
            ∑ r ∈ range (5 * N), majorArcModelTerm N M q a r =
        (dyadicTentCount N M : ℂ) *
          ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M) := by
    intro q _
    rw [mul_sum]
    have ha_eval : ∀ a ∈ (range q).filter (·.Coprime q),
        (1 / ((5 * N : ℕ) : ℂ)) * ∑ r ∈ range (5 * N), majorArcModelTerm N M q a r =
          (dyadicTentCount N M : ℂ) *
            (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ex (-((a : ℝ) * M / q)) := by
      intro a _
      have hr_rw : ∀ r ∈ range (5 * N),
          majorArcModelTerm N M q a r =
            ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ex (-((a : ℝ) * M / q))) *
            (dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
              ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) := by
        intro r _
        unfold majorArcModelTerm
        rw [dyadicIntervalGridSum_circOffset]
        have hphase :
            ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
              ex (-((a : ℝ) * M / q)) *
                ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))) := by
          rw [← ex_add]
          congr 1
          ring
        rw [hphase]
        ring
      rw [sum_congr rfl hr_rw, ← mul_sum,
        show (1 / ((5 * N : ℕ) : ℂ)) *
            (((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ex (-((a : ℝ) * M / q))) *
              ∑ r ∈ range (5 * N),
                dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
                  ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) =
          ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ex (-((a : ℝ) * M / q))) *
            ((1 / ((5 * N : ℕ) : ℂ)) *
              ∑ r ∈ range (5 * N),
                dyadicIntervalGridSum N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
                  ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) by ring,
        sum_dyadicIntervalGridSum_sq_eq h4NR hMR ((a : ℝ) / q)]
      ring
    rw [sum_congr rfl ha_eval, ← mul_sum, ← mul_assoc]
    rfl
  rw [sum_congr rfl hq_eval, ← mul_sum]

/-- For sufficiently large `N` and every even `M` with `5N ≤ 2M ≤ 7N`, the real part of the
discrete major-arc integral on `majorArcGrid N` is at least `N / 12`. -/
theorem exists_majorArc_re_ge_div_twelve
    (hmaj : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N)) :
    ∃ N_maj : ℕ, ∀ N : ℕ, N_maj ≤ N → ∀ M : ℕ, Even M →
      5 * N ≤ 2 * M → 2 * M ≤ 7 * N →
        (N : ℝ) / 12 ≤
          ((1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ majorArcGrid N,
              dyadicPrimeGridSum (5 * N) N r ^ 2 *
                ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))).re := by
  obtain ⟨N₀, hM⟩ := hmaj
  obtain ⟨N_ss, hss⟩ := exists_truncated_singular_series_ge_half
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (1 / 600 : ℝ) < (N : ℝ) ∧
        (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
          (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
          ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) ≤ (N : ℝ) / 24 ∧
        (N : ℝ) ^ (2998 / 3000 : ℝ) ≤ (N : ℝ) / 24 := by
    have ht_disj : Tendsto (fun N : ℕ => (N : ℝ) ^ (599 / 600 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht_tail : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 / 3000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 1000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht_err : Tendsto (fun N : ℕ => (N : ℝ) ^ (15 / 1000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht_disj.eventually_gt_atTop 2,
      ht_tail.eventually_ge_atTop 24,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht_err.eventually_ge_atTop (24 * 80 * (1 + 2 * Real.pi)),
      eventually_ge_atTop 6] with N hdisj htail hlog herr hN6
    have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN6
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    refine ⟨?_, ?_, ?_⟩
    · calc
        2 * (N : ℝ) ^ (1 / 600 : ℝ)
          < (N : ℝ) ^ (599 / 600 : ℝ) * (N : ℝ) ^ (1 / 600 : ℝ) :=
            mul_lt_mul_of_pos_right hdisj (Real.rpow_pos_of_pos hNpos _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    · have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
        abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have h8log : 8 + Real.log (N : ℝ) ≤ 9 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        linarith only [hlog, h1r]
      have hl2N : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        have hl2 : Real.log 2 ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith only [hNr])
        linarith only [hl2, hlog]
      have h1pi : 1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ) ≤
          (1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        linarith only [h1r]
      have hinner :
          (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) ≤
            (36 * (1 + 2 * Real.pi)) * (N : ℝ) * (N : ℝ) ^ (2950 / 3000 : ℝ) := by
        have hm1 : (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) ≤
            (N : ℝ) ^ (1 / 3000 : ℝ) * (9 * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h8log (Real.rpow_nonneg hNpos.le _)
        have hm2 : 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) ≤
            2 * (N : ℝ) * (2 * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2N (by positivity)
        calc
          (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))
            ≤ ((N : ℝ) ^ (1 / 3000 : ℝ) * (9 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (N : ℝ) ^ (49 / 50 : ℝ) *
                ((1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 1000 : ℝ))) *
                (2 * (N : ℝ) * (2 * (N : ℝ) ^ (1 / 1000 : ℝ))) :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hNpos.le _))
                  h1pi (by positivity) (by positivity))
                hm2
                (mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hNr])))
                (by positivity)
          _ = (36 * (1 + 2 * Real.pi)) * (N : ℝ) *
                ((N : ℝ) ^ (1 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
          _ = (36 * (1 + 2 * Real.pi)) * (N : ℝ) * (N : ℝ) ^ (2950 / 3000 : ℝ) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
                ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
              congr 2
              norm_num
      calc
        (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
            (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            ((N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))
          ≤ (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
              (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              ((36 * (1 + 2 * Real.pi)) * (N : ℝ) * (N : ℝ) ^ (2950 / 3000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = ((396 / 5 : ℝ) * (1 + 2 * Real.pi)) * ((N : ℝ) / (N : ℝ)) *
              ((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                (N : ℝ) ^ (2950 / 3000 : ℝ)) := by
            rw [← div_div (1 : ℝ) 5 (N : ℝ)]
            ring
        _ = ((396 / 5 : ℝ) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (985 / 1000 : ℝ) := by
            rw [div_self hNpos.ne', mul_one, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            congr 2
            norm_num
        _ ≤ (80 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (985 / 1000 : ℝ) := by
            have hc : (396 / 5 : ℝ) ≤ 80 := by norm_num
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc (by positivity))
              (Real.rpow_nonneg hNpos.le _)
        _ ≤ ((N : ℝ) ^ (15 / 1000 : ℝ) / 24) * (N : ℝ) ^ (985 / 1000 : ℝ) := by
            have herr' : 80 * (1 + 2 * Real.pi) ≤ (N : ℝ) ^ (15 / 1000 : ℝ) / 24 := by
              linarith only [herr]
            exact mul_le_mul_of_nonneg_right herr' (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) / 24 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hNpos,
              show (15 / 1000 : ℝ) + 985 / 1000 = 1 by norm_num, Real.rpow_one]
    · calc
        (N : ℝ) ^ (2998 / 3000 : ℝ)
          ≤ ((N : ℝ) ^ (2 / 3000 : ℝ) / 24) * (N : ℝ) ^ (2998 / 3000 : ℝ) := by
            have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3000 : ℝ) / 24 := by linarith only [htail]
            exact le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) h1
        _ = (N : ℝ) / 24 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add hNpos,
              show (2 / 3000 : ℝ) + 2998 / 3000 = 1 by norm_num, Real.rpow_one]
  obtain ⟨N_e, hN_e⟩ := eventually_atTop.mp hev
  refine ⟨max (max N₀ N_ss) (max N_e 6), fun N hN M hMeven hM1 hM2 => ?_⟩
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNss : N_ss ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : N_e ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6 : 6 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rcases hN_e N hNe with ⟨hdisj_bound, herr_bound, htail_bound⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ_le : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hQ2W : 2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) < (N : ℝ) := by
    have hQ2_le : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / 3000 : ℝ) := by
      calc
        (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2
          ≤ ((N : ℝ) ^ (1 / 3000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = (N : ℝ) ^ (2 / 3000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc
      2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ)
        ≤ 2 * (N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ2_le zero_le_two) (Real.rpow_nonneg hNpos.le _)
      _ = 2 * (N : ℝ) ^ (1 / 600 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
      _ < (N : ℝ) := hdisj_bound
  have hpw_disj : Set.PairwiseDisjoint
      (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : Set (ℕ × ℕ))
      (fun qa => innerMajorArc N qa.1 qa.2) :=
    fun qa₁ h₁ qa₂ h₂ hne => disjoint_innerMajorArc (by omega : 0 < N) hQ2W h₁ h₂ hne
  rw [show majorArcGrid N =
      (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).biUnion (fun qa => innerMajorArc N qa.1 qa.2)
    from rfl, sum_biUnion hpw_disj]
  have happrox_err :
      ‖(1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                majorArcModelTerm N M qa.1 qa.2 r)‖ ≤
        (N : ℝ) / 24 :=
    (norm_majorArc_approx_sub_le hN6 hQ2W fun a q hcop hq1 hqN θ =>
      hM N hN0 a q hcop hq1 hqN θ (2 * N) (by omega) le_rfl).trans herr_bound
  have hcomplete_err :
      ‖(1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ range (5 * N), majorArcModelTerm N M qa.1 qa.2 r -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2, majorArcModelTerm N M qa.1 qa.2 r)‖ ≤
        (N : ℝ) / 24 :=
    (norm_majorArc_completion_sub_le (by omega : 1 ≤ N)).trans htail_bound
  have hcompleted_re :
      (N : ℝ) / 6 ≤
        ((1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ range (5 * N), majorArcModelTerm N M qa.1 qa.2 r).re := by
    rw [majorArc_completed_eq (by omega) (by omega),
      show (dyadicTentCount N M : ℂ) = ((dyadicTentCount N M : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have htent := div_three_le_dyadicTentCount hN6 hM1 hM2
    have hsing := hss N hNss M hMeven (by omega) (by omega)
    calc
      (N : ℝ) / 6 = ((N : ℝ) / 3) * (1 / 2 : ℝ) := by ring
      _ ≤ (dyadicTentCount N M : ℝ) *
            (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
                ramanujanSum q M).re :=
          mul_le_mul htent hsing (by norm_num) (Nat.cast_nonneg _)
  have hre1 :
      (((1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2, majorArcModelTerm N M qa.1 qa.2 r) -
        ((1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2,
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).re ≤
        (N : ℝ) / 24 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev, ← mul_sub]
    exact happrox_err
  have hre2 :
      (((1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ range (5 * N), majorArcModelTerm N M qa.1 qa.2 r) -
        ((1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ innerMajorArc N qa.1 qa.2, majorArcModelTerm N M qa.1 qa.2 r)).re ≤
        (N : ℝ) / 24 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← mul_sub]
    exact hcomplete_err
  simp only [Complex.sub_re] at hre1 hre2
  linarith only [hcompleted_re, hre1, hre2]

/-! ## Fourth-moment dyadic exceptional-set bound and geometric strong induction -/

/-- Dyadic exceptional set of even targets `M` in `[5N/2, 7N/2]` lacking a Goldbach prime pair. -/
private def dyadicExceptionalSet (N : ℕ) : Finset ℕ :=
  (range (5 * N)).filter (fun M : ℕ =>
    Even M ∧ 5 * N ≤ 2 * M ∧ 2 * M ≤ 7 * N ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)

private lemma exists_card_dyadicExceptionalSet_le
    (hmaj : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N)) :
    ∃ N_star : ℕ, 100 ≤ N_star ∧ ∀ N : ℕ, N_star ≤ N →
      ((dyadicExceptionalSet N).card : ℝ) ≤ (N : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨N_sup, hsup⟩ := exists_norm_dyadicPrimeGridSum_minor_le hmaj
  obtain ⟨N_maj, hmaj_re⟩ := exists_majorArc_re_ge_div_twelve hmaj
  have hev : ∀ᶠ N : ℕ in atTop,
      576 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 ≤
        (N : ℝ) ^ (9999 / 10000 : ℝ) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 12000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 / 30000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht.eventually_ge_atTop (576 * 4),
      eventually_ge_atTop 4] with N hlog hgrow hN4
    have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith only [hNr])
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
    have hl2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have h2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by linarith only [hNr])
      linarith only [h2]
    have hl2_sq : Real.log (2 * (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ (1 / 6000 : ℝ) := by
      have hle : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 12000 : ℝ) := by
        linarith only [hl2, hlog]
      calc
        Real.log (2 * (N : ℝ)) ^ 2
          ≤ (2 * (N : ℝ) ^ (1 / 12000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hNr])) hle 2
        _ = 4 * ((N : ℝ) ^ (1 / 12000 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 4 * (N : ℝ) ^ (1 / 6000 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 12000 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
            norm_num
    calc
      576 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2
        ≤ 576 * (N : ℝ) ^ (2999 / 3000 : ℝ) * (4 * (N : ℝ) ^ (1 / 6000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2_sq (by positivity)
      _ = (576 * 4) * ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ (1 / 6000 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (2 / 30000 : ℝ) *
            ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ (1 / 6000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hgrow (by positivity)
      _ = (N : ℝ) ^ (9999 / 10000 : ℝ) := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
          norm_num
  obtain ⟨N_b, hN_b⟩ := eventually_atTop.mp hev
  refine ⟨max (max N_sup N_maj) (max N_b 100),
    (le_max_right _ _).trans (le_max_right _ _), fun N hN => ?_⟩
  have hNsup : N_sup ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNmaj : N_maj ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNb : N_b ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN100 : 100 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2NR : 2 * N < 5 * N := by omega
  have h4NR : 4 * N < 5 * N := by omega
  have hE_sub : dyadicExceptionalSet N ⊆ range (5 * N) := by
    unfold dyadicExceptionalSet
    exact filter_subset _ _
  have hlarge : ∀ M ∈ dyadicExceptionalSet N,
      (N : ℝ) / 12 ≤
        ‖(1 / ((5 * N : ℕ) : ℂ)) *
          ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
            dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))‖ := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMR_mem, hMeven, hM1, hM2, hno_pair⟩
    have hMR : M < 5 * N := mem_range.mp hMR_mem
    have hgw0 : dyadicGoldbachWeight N M = 0 := by
      have hnn : 0 ≤ dyadicGoldbachWeight N M := by
        unfold dyadicGoldbachWeight
        refine sum_nonneg fun p₁ hp₁ => sum_nonneg fun p₂ hp₂ => ?_
        exact mul_nonneg
          (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp₁).2.one_lt.le))
          (Real.log_nonneg (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp₂).1).2.one_lt.le))
      by_contra hne0
      exact hno_pair (dyadicGoldbachWeight_pos_imp_exists_prime_pair
        (lt_of_le_of_ne hnn (Ne.symm hne0)))
    have hfour := dyadicGoldbach_eq_grid_fourier h4NR hMR
    rw [hgw0, Complex.ofReal_zero] at hfour
    have hpart_grid :
        ∑ r ∈ range (5 * N),
            dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
          ∑ r ∈ majorArcGrid N,
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) +
            ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              dyadicPrimeGridSum (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) := by
      have hfl := (sum_filter_add_sum_filter_not (range (5 * N))
        (fun r : ℕ => r ∈ majorArcGrid N)
        (fun r => dyadicPrimeGridSum (5 * N) N r ^ 2 *
          ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).symm
      have hmaj_eq : (range (5 * N)).filter (fun r : ℕ => r ∈ majorArcGrid N) = majorArcGrid N := by
        ext r
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hr => majorArcGrid_subset N hr
      rwa [hmaj_eq] at hfl
    rw [hpart_grid, mul_add] at hfour
    have hm_re := hmaj_re N hNmaj M hMeven hM1 hM2
    have hzero_re := congrArg Complex.re hfour.symm
    simp only [Complex.add_re, Complex.zero_re] at hzero_re
    have hneg_re :
        (N : ℝ) / 12 ≤
          (-((1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              dyadicPrimeGridSum (5 * N) N r ^ 2 *
                ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).re := by
      rw [Complex.neg_re]
      linarith only [hm_re, hzero_re]
    exact hneg_re.trans ((Complex.re_le_norm _).trans_eq (norm_neg _))
  have hfourth := card_dyadicPrimeGrid_minorArc_large_le h2NR
    (fun r : ℕ => r ∉ majorArcGrid N)
    (B := 2 * (N : ℝ) ^ (5999 / 6000 : ℝ))
    (Δ := (N : ℝ) / 12)
    (by positivity) (by positivity)
    (hsup N hNsup) hE_sub hlarge
  have hlog_sq_sum :
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 ≤
        (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
    calc
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2
        ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) ^ 2 := by
          refine (sum_le_sum fun p hp => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
          have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          exact pow_le_pow_left₀ (Real.log_nonneg hp_1) (Real.log_le_log hp_pos hp_le) 2
      _ = (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have hsub : 2 * N - N = N := by omega
          rw [hsub]
  have hrhs_le :
      (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 ≤
        ((N : ℝ) ^ (9999 / 10000 : ℝ)) * ((N : ℝ) / 12) ^ 2 := by
    calc
      (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2
        ≤ (4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ)) *
            ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
          have heq : (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 =
              4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hlog_sq_sum (by positivity)
      _ = (576 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) *
            ((N : ℝ) / 12) ^ 2 := by
          have hpow : ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) =
              (N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (5999 / 6000 : ℝ)) 2,
              ← Real.rpow_mul hNpos.le,
              show (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) =
                (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hNpos,
              ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
            norm_num
          calc
            (4 * ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ)) *
                ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2)
              = 4 * (((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ)) *
                  Real.log (2 * (N : ℝ)) ^ 2 := by ring
            _ = 4 * ((N : ℝ) ^ (2999 / 3000 : ℝ) * (N : ℝ) ^ 2) *
                  Real.log (2 * (N : ℝ)) ^ 2 := by rw [hpow]
            _ = (576 * (N : ℝ) ^ (2999 / 3000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) *
                  ((N : ℝ) / 12) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ (9999 / 10000 : ℝ)) * ((N : ℝ) / 12) ^ 2 :=
          mul_le_mul_of_nonneg_right (hN_b N hNb) (sq_nonneg _)
  have hΔ_pos : 0 < ((N : ℝ) / 12) ^ 2 := by positivity
  exact le_of_mul_le_mul_right (hfourth.trans hrhs_le) hΔ_pos

/-- **Power-saving Binary Goldbach exceptional-set theorem** from the polynomial-modulus major-arc
estimate. -/
theorem exists_goldbach_exceptional_set_power_saving_of_majorArc
    (hmaj : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ, ∀ Q : ℕ, N ≤ Q → Q ≤ 2 * N →
        ‖∑ p ∈ (Ioc N Q).filter Nat.Prime,
            (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ n ∈ Ioc N Q, ex ((n : ℝ) * θ)‖ ≤
          (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨N_star, hN_star100, hdyad⟩ := exists_card_dyadicExceptionalSet_le hmaj
  have h11_lt1 : (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) < 1 := by
    have hlt := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (by norm_num : (11 / 12 : ℝ) < 1) (by norm_num : (0 : ℝ) < 9999 / 10000)
    rwa [Real.one_rpow] at hlt
  have hδ_pos : 0 < 1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) := by linarith only [h11_lt1]
  have hδ_le1 : 1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) := Real.rpow_nonneg (by norm_num) _
    linarith only [hnn]
  have hC_pos : 0 < (4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) :=
    div_pos (by positivity) hδ_pos
  have hC_ge :
      4 * (N_star : ℝ) + 1 ≤ (4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) := by
    rw [le_div_iff₀ hδ_pos]
    have hpos : 0 ≤ 4 * (N_star : ℝ) + 1 := by positivity
    nlinarith only [hδ_le1, hpos]
  refine ⟨(4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)), hC_pos, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
      intro hX1
      have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      have hXr_pos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hXr1
      by_cases hsmall : X < 4 * N_star
      · have hsub :
            (Icc 4 X).filter (fun M : ℕ =>
              Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M) ⊆ Icc 1 X :=
          (filter_subset _ _).trans (Icc_subset_Icc (by norm_num) le_rfl)
        have hcard_le :
            ((Icc 4 X).filter (fun M : ℕ =>
              Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card ≤ X := by
          simpa [Nat.card_Icc] using card_le_card hsub
        have hcr :
            (((Icc 4 X).filter (fun M : ℕ =>
              Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) ≤
              4 * (N_star : ℝ) := by
          have h1 :
              (((Icc 4 X).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast hcard_le
          have h2 : (X : ℝ) ≤ 4 * (N_star : ℝ) := by exact_mod_cast hsmall.le
          linarith only [h1, h2]
        have h1_rpow : (1 : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) :=
          Real.one_le_rpow hXr1 (by norm_num)
        calc
          (((Icc 4 X).filter (fun M : ℕ =>
              Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ)
            ≤ 4 * (N_star : ℝ) := hcr
          _ ≤ (4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) := by
              linarith only [hC_ge]
          _ = ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) * 1 :=
              (mul_one _).symm
          _ ≤ ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                (X : ℝ) ^ (9999 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_left h1_rpow hC_pos.le
      · have hX_large : 4 * N_star ≤ X := le_of_not_gt hsmall
        have hX'1 : 1 ≤ (11 * X) / 12 := by omega
        have hX'_lt : (11 * X) / 12 < X := by omega
        have hN_ge : N_star ≤ X / 3 := by omega
        have hN_le_X : X / 3 ≤ X := Nat.div_le_self X 3
        have hunion :
            (Icc 4 X).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M) ⊆
              ((Icc 4 ((11 * X) / 12)).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)) ∪
                dyadicExceptionalSet (X / 3) := by
          intro M hM
          rcases mem_filter.mp hM with ⟨hMIcc, hMP⟩
          rcases mem_Icc.mp hMIcc with ⟨h4M, hMX⟩
          by_cases hMX' : M ≤ (11 * X) / 12
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h4M, hMX'⟩, hMP⟩)
          · refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ?_, hMP.1, ?_, ?_, hMP.2⟩)
            · omega
            · omega
            · omega
        have hcard_split :
            (((Icc 4 X).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) ≤
              (((Icc 4 ((11 * X) / 12)).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) +
                ((dyadicExceptionalSet (X / 3)).card : ℝ) := by
          have hnat := (card_le_card hunion).trans (card_union_le _ _)
          exact_mod_cast hnat
        have hX'_le : (((11 * X) / 12 : ℕ) : ℝ) ≤ (11 / 12 : ℝ) * (X : ℝ) := by
          have hnat : 12 * ((11 * X) / 12) ≤ 11 * X := Nat.mul_div_le (11 * X) 12
          have hr : (12 : ℝ) * (((11 * X) / 12 : ℕ) : ℝ) ≤ (11 : ℝ) * (X : ℝ) := by
            exact_mod_cast hnat
          linarith only [hr]
        have hX'_rpow :
            (((11 * X) / 12 : ℕ) : ℝ) ^ (9999 / 10000 : ℝ) ≤
              (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
          calc
            (((11 * X) / 12 : ℕ) : ℝ) ^ (9999 / 10000 : ℝ)
              ≤ ((11 / 12 : ℝ) * (X : ℝ)) ^ (9999 / 10000 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hX'_le (by norm_num)
            _ = (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
                Real.mul_rpow (by norm_num) hXr_pos.le
        have hN_rpow :
            ((dyadicExceptionalSet (X / 3)).card : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) :=
          (hdyad (X / 3) hN_ge).trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN_le_X) (by norm_num))
        have hih_X' := (ih ((11 * X) / 12) hX'_lt hX'1).trans
          (mul_le_mul_of_nonneg_left hX'_rpow hC_pos.le)
        have hCδ :
            ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) =
              4 * (N_star : ℝ) + 1 :=
          div_mul_cancel₀ _ hδ_pos.ne'
        have hNstar_nn : (0 : ℝ) ≤ N_star := Nat.cast_nonneg N_star
        have hcoeff :
            ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) + 1 ≤
              (4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) := by
          linarith only [hCδ, hNstar_nn]
        calc
          (((Icc 4 X).filter (fun M : ℕ =>
              Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ)
            ≤ (((Icc 4 ((11 * X) / 12)).filter (fun M : ℕ =>
                Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) +
                ((dyadicExceptionalSet (X / 3)).card : ℝ) := hcard_split
          _ ≤ ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                ((11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ)) +
              (X : ℝ) ^ (9999 / 10000 : ℝ) := add_le_add hih_X' hN_rpow
          _ = (((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) + 1) *
              (X : ℝ) ^ (9999 / 10000 : ℝ) := by ring
          _ ≤ ((4 * (N_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))) *
                (X : ℝ) ^ (9999 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hXr_pos.le _)

end

end GaloisForLFunctions.Goldbach.CircleMethod
