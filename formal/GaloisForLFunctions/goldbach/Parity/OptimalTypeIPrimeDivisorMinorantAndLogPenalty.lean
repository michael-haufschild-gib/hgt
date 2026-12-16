import GaloisForLFunctions.goldbach.CircleMethod.BilinearTorsionFejerDualityAndPrimorialBuchstabThreshold

/-!
# Variational Extremality of the `N^(1 / (2 e))` Type-I Minorant Threshold, Middle-Half-Octave Escape, and the `N^(1 / 4)` Logarithmic Weight Penalty

Can optimizing the prime-divisor subtraction weights `w : ℕ → ℝ` in a rough Type-I prime minorant
`V_{N, z₀, w}(n) = 1_{z₀ < n.minFac} (1 - ∑_{z₀ < p ≤ ⌊√(2 N)⌋, p ∣ n} w(p))` — subject only to
dyadic composite nonpositivity `V_{N, z₀, w}(n) ≤ 0` on composites in `(N, 2 N]` — push the
positive-mean threshold strictly below `N^(1 / (2 e))` (for instance via logarithmic GPY/Chebyshev
weights `w_c(p) = c log p` that down-weight small primes `p ≈ z₀`)?

This module solves the variational problem across `(z₀, ⌊√(2 N)⌋]` and establishes both the
universal `N^(1 / (2 e))` harmonic lower bound and the strict `N^(1 / 4)` degradation of logarithmic
weighting:

1. **Unconditional pointwise rigidity outside the middle half-octave and exact middle-octave escape
   (`weight_ge_one_of_le_sqrt_half`, `weight_ge_one_of_sqrt_lt_le_sqrt_two`,
   `exists_middle_octave_zero_weight_composite_nonpos`):**
   - With **no** sign assumption on `w`, composite nonpositivity on `(N, 2 N]` forces `1 ≤ w(p)` on
     every prime `p ∈ (z₀, ⌊√(N / 2)⌋]` (via Bertrand mixed semiprimes `p q ∈ (N, 2 N]` with
     `q > ⌊√(2 N)⌋`) and on every prime `p ∈ (max z₀ ⌊√N⌋, ⌊√(2 N)⌋]` (via prime squares `p² ∈ (N, 2 N]`).
   - Sharpness on the middle half-octave `(⌊√(N / 2)⌋, ⌊√N⌋]`: at `N = 27, z₀ = 2`, setting
     `w(5) = 0 < 1` on `5 ∈ (3, 5]` and `w(p) = 1` for `p ≠ 5` satisfies composite nonpositivity on
     all composites in `(27, 54]` because every `2`-rough composite multiple of `5` in `(27, 54]`
     (`35 = 5 · 7` and `45 = 3² · 5`) shares a prime factor `3` or `7` in `(2, 7]`.

2. **Exact weighted periodic density & variational extremality of `N^(1 / (2 e))`
   (`sum_weightedPrimorialTypeIMinorant_period_eq`,
   `weighted_shell_harmonic_ge_mertens_suboctave`,
   `weighted_primorialTypeIMinorant_period_neg_of_subthreshold`):**
   - Across `range (Q₀ * ∏_{p ∈ S} p)` (`∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`), the weighted periodic
     minorant `W_{Q₀, S, w}` sums identically to `φ(Q₀) P_S (1 - ∑_{p ∈ S} w(p) / p)`.
   - Every nonnegative dyadically composite-nonpositive weight `w` satisfies
     `∑_{z₀ < p ≤ ⌊√(2 N)⌋} w(p) / p ≥ logLog ⌊√(N / 2)⌋ - logLog z₀ - (3 C₁ + 1) / log z₀`,
     forcing strictly negative periodic mean throughout the sub-`N^(1 / (2 e))` regime.

3. **Strict `N^(1 / 4)` logarithmic weight penalty via Mertens' first theorem
   (`vonMangoldt_typeI_coeff_lower_bound`, `vonMangoldt_typeI_harmonic_penalty_gt_one`):**
   - For `w_c(p) = c log p` with `1 ≤ z₀` and `8 z₀² ≤ N`, composite nonpositivity forces
     `1 / log(2 z₀) ≤ c`, and Mertens' first theorem forces `∑_{z₀ < p ≤ ⌊√(2 N)⌋} (c log p) / p > 1`
     whenever `2 log z₀ + log 2 + 2 C₁ < log ⌊√(2 N)⌋` (`z₀ ≪ (2 N)^(1 / 4)`).
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open GaloisForLFunctions.Goldbach.CircleMethod
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Pointwise Rigidity Outside the Middle Half-Octave & Middle-Octave Escape Witness -/

/-- Dyadic weighted Type-I prime-divisor minorant on `(N, 2 N]`: `0` when `n.minFac ≤ z₀`, and
`1 - ∑_{p ∈ (z₀, ⌊√(2 N)⌋] prime, p ∣ n} w(p)` when `z₀ < n.minFac`. -/
def dyadicWeightedTypeIMinorant (N z₀ : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if z₀ < n.minFac then
    1 - ∑ p ∈ ((Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ n), w p
  else 0

/-- Periodic primorial-filtered weighted Type-I sum: `0` when `¬ n.Coprime Q₀`, and
`1 - ∑_{p ∈ S, p ∣ n} w(p)` when `n.Coprime Q₀`. -/
def weightedPrimorialTypeIMinorant (Q₀ : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n.Coprime Q₀ then 1 - ∑ p ∈ S.filter (fun p => p ∣ n), w p else 0

private lemma minFac_mul_prime_of_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hgt1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hm_pr : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
  have hm_le : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hdvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd _
  rcases hm_pr.dvd_mul.mp hdvd with h1 | h2
  · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp h1
  · have heq := (Nat.prime_dvd_prime_iff_eq hm_pr hq).mp h2
    omega

/-- **Pointwise Bertrand mixed-semiprime rigidity (`z₀ < p ≤ ⌊√(N / 2)⌋`):**
any real weight `w` (with no sign hypothesis) making `dyadicWeightedTypeIMinorant N z₀ w` nonpositive
on composites in `(N, 2 N]` satisfies `1 ≤ w(p)` on every prime `p ∈ (z₀, ⌊√(N / 2)⌋]`. -/
theorem weight_ge_one_of_le_sqrt_half {N z₀ p : ℕ} {w : ℕ → ℝ}
    (hp : p.Prime) (hzp : z₀ < p) (hp_hi : p ≤ Nat.sqrt (N / 2))
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime → dyadicWeightedTypeIMinorant N z₀ w n ≤ 0) :
    1 ≤ w p := by
  have hp_sq_half : p * p ≤ N / 2 := Nat.le_sqrt.mp hp_hi
  let D : ℕ := Nat.sqrt (2 * N)
  have hD_sq : D * D ≤ 2 * N := Nat.sqrt_le (2 * N)
  have _hN_ge8 : 8 ≤ N := by
    have _hp4 : 4 ≤ p * p := Nat.mul_le_mul hp.two_le hp.two_le
    omega
  have hpD_le_N : D * p ≤ N := by
    have hsq : (D * p) * (D * p) ≤ N * N := by
      calc
        (D * p) * (D * p) = (p * p) * (D * D) := by ring
        _ ≤ (N / 2) * (2 * N) := Nat.mul_le_mul hp_sq_half hD_sq
        _ = (2 * (N / 2)) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N (by omega)
    nlinarith
  have hD_le_div : D ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr hpD_le_N
  have _hD_pos : 0 < D := by
    dsimp only [D]
    exact Nat.sqrt_pos.mpr (by omega)
  obtain ⟨q, hq, hdiv_lt_q, hq_le_two⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / p) (by omega)
  have hDq : D < q := lt_of_le_of_lt hD_le_div hdiv_lt_q
  have hp_le_D : p ≤ D := hp_hi.trans (Nat.sqrt_le_sqrt (by omega))
  have hp_lt_q : p < q := lt_of_le_of_lt hp_le_D hDq
  have hN_lt_pq : N < p * q := by
    have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
    have hmod_lt : N % p < p := Nat.mod_lt N hp.pos
    calc
      N = p * (N / p) + N % p := hdm.symm
      _ < p * (N / p) + p := Nat.add_lt_add_left hmod_lt _
      _ = p * (N / p + 1) := by ring
      _ ≤ p * q := Nat.mul_le_mul_left p hdiv_lt_q
  have hpq_le_2N : p * q ≤ 2 * N := by
    have hmd : p * (N / p) ≤ N := Nat.mul_div_le N p
    calc
      p * q ≤ p * (2 * (N / p)) := Nat.mul_le_mul_left p hq_le_two
      _ = 2 * (p * (N / p)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hmd
  have hnp : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  have hle0 := hcomp (p * q) (mem_Ioc.mpr ⟨hN_lt_pq, hpq_le_2N⟩) hnp
  unfold dyadicWeightedTypeIMinorant at hle0
  have hmin : (p * q).minFac = p := minFac_mul_prime_of_le hp hq hp_lt_q.le
  rw [if_pos (hmin.symm ▸ hzp)] at hle0
  have hsing :
      (((Ioc z₀ D).filter Nat.Prime).filter (fun r => r ∣ p * q)) = {p} := by
    ext r
    simp only [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hrD⟩, hr_pr⟩, hrdvd⟩
      rcases hr_pr.dvd_mul.mp hrdvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h1
      · have hrq := (Nat.prime_dvd_prime_iff_eq hr_pr hq).mp h2
        omega
    · intro hrp
      rw [hrp]
      exact ⟨⟨⟨hzp, hp_le_D⟩, hp⟩, dvd_mul_right p q⟩
  change 1 - ∑ r ∈ (((Ioc z₀ D).filter Nat.Prime).filter (fun r => r ∣ p * q)), w r ≤ 0 at hle0
  rw [hsing, sum_singleton] at hle0
  linarith

/-- **Pointwise prime-square rigidity (`max z₀ ⌊√N⌋ < p ≤ ⌊√(2 N)⌋`):**
any real weight `w` making `dyadicWeightedTypeIMinorant N z₀ w` nonpositive on composites in
`(N, 2 N]` satisfies `1 ≤ w(p)` on every prime `p ∈ (max z₀ ⌊√N⌋, ⌊√(2 N)⌋]`. -/
theorem weight_ge_one_of_sqrt_lt_le_sqrt_two {N z₀ p : ℕ} {w : ℕ → ℝ}
    (hp : p.Prime) (hzp : z₀ < p) (hlo : Nat.sqrt N < p) (hhi : p ≤ Nat.sqrt (2 * N))
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime → dyadicWeightedTypeIMinorant N z₀ w n ≤ 0) :
    1 ≤ w p := by
  have hN_lt_sq : N < p * p := by
    by_contra hnot
    exact not_le_of_gt hlo (Nat.le_sqrt.mpr (by omega))
  have hsq_le_2N : p * p ≤ 2 * N :=
    (Nat.mul_le_mul hhi hhi).trans (Nat.sqrt_le (2 * N))
  have hnp : ¬ (p * p).Prime := Nat.not_prime_mul hp.ne_one hp.ne_one
  have hle0 := hcomp (p * p) (mem_Ioc.mpr ⟨hN_lt_sq, hsq_le_2N⟩) hnp
  unfold dyadicWeightedTypeIMinorant at hle0
  have hmin : (p * p).minFac = p := minFac_mul_prime_of_le hp hp le_rfl
  rw [if_pos (hmin.symm ▸ hzp)] at hle0
  have hsing :
      (((Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun r => r ∣ p * p)) = {p} := by
    ext r
    simp only [mem_filter, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨⟨_, hr_pr⟩, hrdvd⟩
      rcases hr_pr.dvd_mul.mp hrdvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h1
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h2
    · intro hrp
      rw [hrp]
      exact ⟨⟨⟨hzp, hhi⟩, hp⟩, dvd_mul_right p p⟩
  rw [hsing, sum_singleton] at hle0
  linarith

/-- **Exact middle-half-octave zero-weight escape witness (`N = 27, z₀ = 2`):**
on `(27, 54]`, the prime `5 ∈ (⌊√(27 / 2)⌋, ⌊√27⌋] = (3, 5]` admits weight `w(5) = 0 < 1` while
preserving `w ≥ 0` and composite nonpositivity across all composites in `(27, 54]`. -/
theorem exists_middle_octave_zero_weight_composite_nonpos :
    ∃ w : ℕ → ℝ,
      (∀ p : ℕ, 0 ≤ w p) ∧
      5 ∈ Ioc (Nat.sqrt (27 / 2)) (Nat.sqrt 27) ∧
      Nat.Prime 5 ∧
      w 5 = 0 ∧
      ∀ n ∈ Ioc 27 (2 * 27), ¬ n.Prime → dyadicWeightedTypeIMinorant 27 2 w n ≤ 0 := by
  let w : ℕ → ℝ := fun p => if p = 5 then 0 else 1
  have hsqrt13 : Nat.sqrt (27 / 2) = 3 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hsqrt27 : Nat.sqrt 27 = 5 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hsqrt54 : Nat.sqrt (2 * 27) = 7 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hwnn : ∀ p : ℕ, 0 ≤ w p := fun p => by dsimp only [w]; split_ifs <;> norm_num
  refine ⟨w, hwnn, ?_, Nat.prime_five, rfl, ?_⟩
  · rw [hsqrt13, hsqrt27]
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn hnp
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hn
    unfold dyadicWeightedTypeIMinorant
    rw [hsqrt54]
    by_cases hrough : 2 < n.minFac
    · rw [if_pos hrough]
      -- Show `3 ∣ n ∨ 7 ∣ n` for every composite `n ∈ (27, 54]` with `n.minFac > 2`.
      have h37 : 3 ∣ n ∨ 7 ∣ n := by
        by_contra hneither
        push_neg at hneither
        rcases hneither with ⟨hnot3, hnot7⟩
        have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
        obtain ⟨k, hk⟩ := Nat.minFac_dvd n
        have _hk_gt1 : 1 < k := by
          rcases lt_trichotomy k 1 with hk0 | rfl | hgt
          · have hk_z : k = 0 := by omega
            rw [hk_z, mul_zero] at hk; omega
          · rw [mul_one] at hk; exact False.elim (hnp (hk.symm ▸ hm_pr))
          · exact hgt
        have hkp : k.minFac.Prime := Nat.minFac_prime (by omega)
        have hkdvd : k.minFac ∣ n := (Nat.minFac_dvd k).trans ⟨n.minFac, hk.trans (mul_comm _ _)⟩
        have hmin_le_k : n.minFac ≤ k :=
          (Nat.minFac_le_of_dvd hkp.two_le hkdvd).trans (Nat.minFac_le (by omega))
        have hmin_sq : n.minFac * n.minFac ≤ 54 := by
          have h1 : n.minFac * n.minFac ≤ n.minFac * k := Nat.mul_le_mul_left n.minFac hmin_le_k
          omega
        have hmin_le7 : n.minFac ≤ 7 := by nlinarith
        have hnot2 : ¬ 2 ∣ n := fun h2 =>
          not_le_of_gt hrough (Nat.minFac_le_of_dvd (by omega) h2)
        have hmin_eq5 : n.minFac = 5 := by
          have hcases : n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 ∨ n.minFac = 7 := by
            omega
          rcases hcases with h3 | h4 | h5 | h6 | h7
          · exfalso; exact hnot3 (h3 ▸ Nat.minFac_dvd n)
          · exfalso; exact hnot2 (⟨2, by omega⟩ |> fun hd : 2 ∣ n.minFac => hd.trans (Nat.minFac_dvd n))
          · exact h5
          · exfalso; exact hnot2 (⟨3, by omega⟩ |> fun hd : 2 ∣ n.minFac => hd.trans (Nat.minFac_dvd n))
          · exfalso; exact hnot7 (h7 ▸ Nat.minFac_dvd n)
        rw [hmin_eq5] at hk
        have hk_cases : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl
        · exact hnot2 ⟨15, by omega⟩
        · exact hnot7 ⟨5, by omega⟩
        · exact hnot2 ⟨20, by omega⟩
        · exact hnot3 ⟨15, by omega⟩
        · exact hnot2 ⟨25, by omega⟩
      rcases h37 with h3 | h7
      · have hmem3 : 3 ∈ ((Ioc 2 7).filter Nat.Prime).filter (fun p => p ∣ n) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, Nat.prime_three⟩, h3⟩
        have hge1 : (1 : ℝ) ≤ ∑ p ∈ ((Ioc 2 7).filter Nat.Prime).filter (fun p => p ∣ n), w p := by
          have hw3 : (1 : ℝ) = w 3 := by dsimp only [w]; norm_num
          rw [hw3]
          exact Finset.single_le_sum (fun p _ => hwnn p) hmem3
        linarith
      · have hp7 : Nat.Prime 7 := by norm_num
        have hmem7 : 7 ∈ ((Ioc 2 7).filter Nat.Prime).filter (fun p => p ∣ n) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp7⟩, h7⟩
        have hge1 : (1 : ℝ) ≤ ∑ p ∈ ((Ioc 2 7).filter Nat.Prime).filter (fun p => p ∣ n), w p := by
          have hw7 : (1 : ℝ) = w 7 := by dsimp only [w]; norm_num
          rw [hw7]
          exact Finset.single_le_sum (fun p _ => hwnn p) hmem7
        linarith
    · rw [if_neg hrough]

/-! ## §2. Exact Weighted Periodic Density & Variational Extremality of the `N^(1 / (2 e))` Threshold -/

private lemma card_range_mul_coprime_eq_aux {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (K : ℕ) :
    ((range (Q₀ * K)).filter (fun n => n.Coprime Q₀)).card = Q₀.totient * K := by
  have hQ0 : 0 < Q₀ := by omega
  have hbij :
      ((range (Q₀ * K)).filter (fun n => n.Coprime Q₀)).card =
        (range K ×ˢ ((range Q₀).filter (fun r => r.Coprime Q₀))).card := by
    refine Finset.card_bij
      (fun n _ => (n / Q₀, n % Q₀))
      (fun n hn => by
        obtain ⟨hn_lt, hcop⟩ := mem_filter.mp hn
        have hlt := mem_range.mp hn_lt
        have hq_lt : n / Q₀ < K := (Nat.div_lt_iff_lt_mul hQ0).mpr (by linarith)
        have hr_lt : n % Q₀ < Q₀ := Nat.mod_lt n hQ0
        have hr_cop : (n % Q₀).Coprime Q₀ := by
          rw [Nat.Coprime, ← Nat.gcd_rec Q₀ n, Nat.gcd_comm]
          exact hcop
        exact mem_product.mpr ⟨mem_range.mpr hq_lt, mem_filter.mpr ⟨mem_range.mpr hr_lt, hr_cop⟩⟩)
      (fun n₁ _ n₂ _ heq => by
        have h1 := Prod.mk.inj heq
        have hd1 := (Nat.div_add_mod n₁ Q₀).symm
        have hd2 := (Nat.div_add_mod n₂ Q₀).symm
        rw [h1.1, h1.2] at hd1
        exact hd1.trans hd2.symm)
      (fun ⟨q, r⟩ hqr => by
        obtain ⟨hq, hr_f⟩ := mem_product.mp hqr
        obtain ⟨hr, hr_cop⟩ := mem_filter.mp hr_f
        dsimp only at hq hr hr_cop
        have hq_lt := mem_range.mp hq
        have hr_lt := mem_range.mp hr
        have hn_lt : Q₀ * q + r < Q₀ * K := by
          have h1 : Q₀ * (q + 1) ≤ Q₀ * K := Nat.mul_le_mul_left Q₀ (by omega)
          linarith
        have hdiv : (Q₀ * q + r) / Q₀ = q := by
          rw [Nat.mul_add_div hQ0, Nat.div_eq_of_lt hr_lt, add_zero]
        have hmod : (Q₀ * q + r) % Q₀ = r := by
          rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        have hn_cop : (Q₀ * q + r).Coprime Q₀ := by
          rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
          exact hr_cop
        exact ⟨Q₀ * q + r, mem_filter.mpr ⟨mem_range.mpr hn_lt, hn_cop⟩,
          Prod.ext hdiv hmod⟩)
  rw [hbij, card_product, card_range, mul_comm]
  congr 1
  rw [Nat.totient]
  congr 1
  ext r
  simp only [mem_filter, Nat.coprime_comm]

private lemma card_range_mul_coprime_dvd_prime_eq_aux {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) {p : ℕ} (hpS : p ∈ S) :
    ((range (Q₀ * ∏ q ∈ S, q)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card =
      Q₀.totient * ∏ q ∈ S.erase p, q := by
  obtain ⟨hp_pr, hp_ndvd⟩ := hS p hpS
  have hp0 : 0 < p := hp_pr.pos
  have hp_cop : Nat.Coprime p Q₀ := hp_pr.coprime_iff_not_dvd.mpr hp_ndvd
  let P' : ℕ := ∏ q ∈ S.erase p, q
  have hP_split : (∏ q ∈ S, q) = p * P' := (Finset.mul_prod_erase S id hpS).symm
  have hbij :
      ((range (Q₀ * ∏ q ∈ S, q)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card =
        ((range (Q₀ * P')).filter (fun m => m.Coprime Q₀)).card := by
    refine Finset.card_bij
      (fun n _ => n / p)
      (fun n hn => by
        obtain ⟨hn_r, hcop, hdvd⟩ := mem_filter.mp hn
        have hn_lt := mem_range.mp hn_r
        rw [hP_split, show Q₀ * (p * P') = p * (Q₀ * P') by ring] at hn_lt
        obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_right m hp0]
        have hm_lt : m < Q₀ * P' := (Nat.mul_lt_mul_left hp0).mp hn_lt
        have hm_cop : m.Coprime Q₀ := (Nat.coprime_mul_iff_left.mp hcop).2
        exact mem_filter.mpr ⟨mem_range.mpr hm_lt, hm_cop⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        obtain ⟨_, _, k₁, rfl⟩ := mem_filter.mp hn₁
        obtain ⟨_, _, k₂, rfl⟩ := mem_filter.mp hn₂
        rw [Nat.mul_div_right k₁ hp0, Nat.mul_div_right k₂ hp0] at heq
        rw [heq])
      (fun m hm => by
        obtain ⟨hm_r, hm_cop⟩ := mem_filter.mp hm
        have hm_lt := mem_range.mp hm_r
        have hpm_lt : p * m < Q₀ * ∏ q ∈ S, q := by
          rw [hP_split, show Q₀ * (p * P') = p * (Q₀ * P') by ring]
          exact (Nat.mul_lt_mul_left hp0).mpr hm_lt
        have hpm_cop : (p * m).Coprime Q₀ := Nat.coprime_mul_iff_left.mpr ⟨hp_cop, hm_cop⟩
        exact ⟨p * m, mem_filter.mpr ⟨mem_range.mpr hpm_lt, hpm_cop, dvd_mul_right p m⟩,
          Nat.mul_div_right m hp0⟩)
  rw [hbij, card_range_mul_coprime_eq_aux hQ₀ P']

/-- **Exact single-period sum of `weightedPrimorialTypeIMinorant` (`Q₀ ≥ 1`):**
for arbitrary weights `w : ℕ → ℝ` and `∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`,
`∑_{n < Q₀ P_S} W_{Q₀, S, w}(n) = φ(Q₀) P_S (1 - ∑_{p ∈ S} w(p) / p)`. -/
theorem sum_weightedPrimorialTypeIMinorant_period_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) (w : ℕ → ℝ) :
    ∑ n ∈ range (Q₀ * ∏ p ∈ S, p), weightedPrimorialTypeIMinorant Q₀ S w n =
      (Q₀.totient : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) *
        (1 - ∑ p ∈ S, w p / (p : ℝ)) := by
  let P_S : ℕ := ∏ p ∈ S, p
  change ∑ n ∈ range (Q₀ * P_S), weightedPrimorialTypeIMinorant Q₀ S w n =
    (Q₀.totient : ℝ) * (P_S : ℝ) * (1 - ∑ p ∈ S, w p / (p : ℝ))
  unfold weightedPrimorialTypeIMinorant
  rw [← sum_filter]
  let C := (range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀)
  have hrw : ∀ n ∈ C,
      (1 : ℝ) - ∑ p ∈ S.filter (fun p => p ∣ n), w p =
        (1 : ℝ) - ∑ p ∈ S, (if p ∣ n then w p else 0) := by
    intro n _
    rw [← sum_filter]
  rw [sum_congr rfl hrw, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  have hC_card : (C.card : ℝ) = (Q₀.totient : ℝ) * (P_S : ℝ) := by
    exact_mod_cast card_range_mul_coprime_eq_aux hQ₀ P_S
  have hp_each : ∀ p ∈ S,
      ∑ n ∈ C, (if p ∣ n then w p else 0) =
        (Q₀.totient : ℝ) * (P_S : ℝ) * (w p / (p : ℝ)) := by
    intro p hp
    have hp_pr : p.Prime := (hS p hp).1
    have hpr_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
    have hcnt := card_range_mul_coprime_dvd_prime_eq_aux hQ₀ hS hp
    change (((range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀ ∧ p ∣ n)).card : ℝ) * w p = _
    rw [hcnt]
    have hsplit : (P_S : ℝ) = (p : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) := by
      have hn : P_S = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hp).symm
      exact_mod_cast hn
    rw [Nat.cast_mul, hsplit]
    calc
      (Q₀.totient : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) * w p
        = (Q₀.totient : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ) * ((p : ℝ) * (w p / (p : ℝ))) := by
            rw [mul_div_cancel₀ _ hpr_ne]
      _ = (Q₀.totient : ℝ) * ((p : ℝ) * ((∏ q ∈ S.erase p, q : ℕ) : ℝ)) * (w p / (p : ℝ)) := by
            ring
  rw [hC_card, sum_congr rfl hp_each, ← mul_sum]
  ring

/-- **Variational harmonic lower bound across all nonnegative composite-nonpositive Type-I weights:**
every nonnegative weight `w` on `(z₀, ⌊√(2 N)⌋]` making `dyadicWeightedTypeIMinorant N z₀ w ≤ 0` on
composites in `(N, 2 N]` satisfies `∑_{z₀ < p ≤ ⌊√(2 N)⌋} w(p) / p ≥ logLog ⌊√(N / 2)⌋ - logLog z₀ - (3 C₁ + 1) / log z₀`. -/
theorem weighted_shell_harmonic_ge_mertens_suboctave {N z₀ : ℕ} {w : ℕ → ℝ}
    (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ Nat.sqrt (N / 2))
    (hwnn : ∀ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime, 0 ≤ w p)
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime → dyadicWeightedTypeIMinorant N z₀ w n ≤ 0) :
    RHTower.Sieve.logLog (Nat.sqrt (N / 2)) - RHTower.Sieve.logLog z₀ -
        (3 * RHTower.Sieve.mertensFirstConst + 1) / Real.log (z₀ : ℝ) ≤
      ∑ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime, w p / (p : ℝ) := by
  let S_lo := (Ioc z₀ (Nat.sqrt (N / 2))).filter Nat.Prime
  let S_hi := (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime
  have hsqrt_le : Nat.sqrt (N / 2) ≤ Nat.sqrt (2 * N) := Nat.sqrt_le_sqrt (by omega)
  have hsub : S_lo ⊆ S_hi := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2.trans hsqrt_le⟩, hpr⟩
  have hstep1 : ∑ p ∈ S_lo, (1 / (p : ℝ)) ≤ ∑ p ∈ S_lo, w p / (p : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨hzp, hp_hi⟩ := mem_Ioc.mp hI
    have hw1 : 1 ≤ w p := weight_ge_one_of_le_sqrt_half hpr hzp hp_hi hcomp
    have hpr_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    exact div_le_div_of_nonneg_right hw1 hpr_pos.le
  have hstep2 : ∑ p ∈ S_lo, w p / (p : ℝ) ≤ ∑ p ∈ S_hi, w p / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      div_nonneg (hwnn p hp) (Nat.cast_nonneg p)
  exact ((mertens_shell_reciprocal_sandwich hz₀ hle).1).trans (hstep1.trans hstep2)

/-- **Universal sub-`N^(1 / (2 e))` periodic negativity across all nonnegative composite-nonpositive
Type-I weights:**
no reweighting `w ≥ 0` can achieve nonnegative periodic mean when
`1 + (3 C₁ + 1) / log z₀ < logLog ⌊√(N / 2)⌋ - logLog z₀`. -/
theorem weighted_primorialTypeIMinorant_period_neg_of_subthreshold {Q₀ N z₀ : ℕ} {w : ℕ → ℝ}
    (hQ₀ : 1 ≤ Q₀) (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ Nat.sqrt (N / 2))
    (hndvd : ∀ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime, ¬ p ∣ Q₀)
    (hwnn : ∀ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime, 0 ≤ w p)
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime → dyadicWeightedTypeIMinorant N z₀ w n ≤ 0)
    (hsub :
      1 + (3 * RHTower.Sieve.mertensFirstConst + 1) / Real.log (z₀ : ℝ) <
        RHTower.Sieve.logLog (Nat.sqrt (N / 2)) - RHTower.Sieve.logLog z₀) :
    ∑ n ∈ range (Q₀ * ∏ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime, p),
        weightedPrimorialTypeIMinorant Q₀ ((Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime) w n < 0 := by
  let S := (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀ :=
    fun p hp => ⟨(mem_filter.mp hp).2, hndvd p hp⟩
  rw [sum_weightedPrimorialTypeIMinorant_period_eq hQ₀ hS w]
  have hφ_pos : (0 : ℝ) < (Q₀.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < Q₀)
  have hP_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hS p hp).1.pos)
  have hlo := weighted_shell_harmonic_ge_mertens_suboctave hz₀ hle hwnn hcomp
  have hneg : 1 - ∑ p ∈ S, w p / (p : ℝ) < 0 := by
    dsimp only [S]
    linarith [hlo, hsub]
  exact mul_neg_of_pos_of_neg (mul_pos hφ_pos hP_pos) hneg

/-! ## §3. Strict `N^(1 / 4)` Logarithmic Weight Penalty via Mertens' First Theorem -/

/-- **Forced coefficient lower bound `1 / log(2 z₀) ≤ c` for logarithmic Type-I weights `w(p) = c log p`:**
whenever `1 ≤ z₀` and `8 * z₀ ^ 2 ≤ N`, Bertrand's prime `p₀ ∈ (z₀, 2 z₀] ⊆ (z₀, ⌊√(N / 2)⌋]`
forces `1 / log(2 z₀) ≤ c` and `0 < c`. -/
theorem vonMangoldt_typeI_coeff_lower_bound {N z₀ : ℕ} {c : ℝ}
    (hz₀ : 1 ≤ z₀) (hNz : 8 * z₀ ^ 2 ≤ N)
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime →
      dyadicWeightedTypeIMinorant N z₀ (fun p => c * Real.log (p : ℝ)) n ≤ 0) :
    1 / Real.log (2 * (z₀ : ℝ)) ≤ c ∧ 0 < c := by
  obtain ⟨p₀, hp₀, hzp₀, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul z₀ (by omega)
  have hp₀_sqrt : p₀ ≤ Nat.sqrt (N / 2) := by
    refine Nat.le_sqrt.mpr ?_
    have h1 : p₀ * p₀ ≤ (2 * z₀) * (2 * z₀) := Nat.mul_le_mul hp₀_le hp₀_le
    omega
  have hw1 : 1 ≤ c * Real.log (p₀ : ℝ) :=
    weight_ge_one_of_le_sqrt_half hp₀ hzp₀ hp₀_sqrt hcomp
  have hlogp_pos : 0 < Real.log (p₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have h2z_gt1 : (1 : ℝ) < 2 * (z₀ : ℝ) := by
    have hzR : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
    linarith
  have hlog2z_pos : 0 < Real.log (2 * (z₀ : ℝ)) := Real.log_pos h2z_gt1
  have hlog_le : Real.log (p₀ : ℝ) ≤ Real.log (2 * (z₀ : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hp₀.pos) (by exact_mod_cast hp₀_le)
  have hc_pos : 0 < c := by
    by_contra hc_np
    have hmul_np : c * Real.log (p₀ : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc_np) hlogp_pos.le
    linarith
  have hc_mul : 1 ≤ c * Real.log (2 * (z₀ : ℝ)) :=
    hw1.trans (mul_le_mul_of_nonneg_left hlog_le hc_pos.le)
  exact ⟨(div_le_iff₀ hlog2z_pos).mpr hc_mul, hc_pos⟩

private lemma sum_shell_log_div_eq_mertensA_sub {z₀ D : ℕ} (hle : z₀ ≤ D) :
    ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      RHTower.Sieve.mertensA D - RHTower.Sieve.mertensA z₀ := by
  unfold RHTower.Sieve.mertensA
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range]
  have hsub : (range (z₀ + 1)).filter Nat.Prime ⊆ (range (D + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hpr; omega), hpp⟩
  have hsdiff :
      ((range (D + 1)).filter Nat.Prime) \ ((range (z₀ + 1)).filter Nat.Prime) =
        (Ioc z₀ D).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨hD, hpr⟩, hnz⟩
      refine ⟨⟨?_, by omega⟩, hpr⟩
      by_contra hle_z
      exact hnz ⟨by omega, hpr⟩
    · rintro ⟨⟨hgt, hleD⟩, hpr⟩
      exact ⟨⟨by omega, hpr⟩, fun ⟨hlt, _⟩ => by omega⟩
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

/-- **Strict `N^(1 / 4)` logarithmic Type-I harmonic penalty (`2 log z₀ + log 2 + 2 C₁ < log ⌊√(2 N)⌋`):**
throughout `z₀ ≪ (2 N)^(1 / 4)` (including `N^(1 / (2 e)) < z₀ < N^(1 / 4)` where unweighted Buchstab
already has positive mean), any composite-nonpositive logarithmic weight `w_c(p) = c log p` forces
`∑_{z₀ < p ≤ ⌊√(2 N)⌋} (c log p) / p > 1`. -/
theorem vonMangoldt_typeI_harmonic_penalty_gt_one {N z₀ : ℕ} {c : ℝ}
    (hz₀ : 1 ≤ z₀) (hNz : 8 * z₀ ^ 2 ≤ N)
    (hcomp : ∀ n ∈ Ioc N (2 * N), ¬ n.Prime →
      dyadicWeightedTypeIMinorant N z₀ (fun p => c * Real.log (p : ℝ)) n ≤ 0)
    (hsub :
      2 * Real.log (z₀ : ℝ) + Real.log 2 + 2 * RHTower.Sieve.mertensFirstConst <
        Real.log ((Nat.sqrt (2 * N) : ℕ) : ℝ)) :
    1 < ∑ p ∈ (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime,
      (c * Real.log (p : ℝ)) / (p : ℝ) := by
  obtain ⟨hc_ge, hc_pos⟩ := vonMangoldt_typeI_coeff_lower_bound hz₀ hNz hcomp
  let D : ℕ := Nat.sqrt (2 * N)
  have hD_ge_z : z₀ ≤ D := by
    dsimp only [D]
    refine Nat.le_sqrt.mpr ?_
    have hz1 : z₀ * z₀ = z₀ ^ 2 := by ring
    nlinarith
  have hD_ge1 : 1 ≤ D := hz₀.trans hD_ge_z
  have hmD := (abs_le.mp (RHTower.Sieve.abs_mertensA_sub_log_le hD_ge1)).1
  have hmz := (abs_le.mp (RHTower.Sieve.abs_mertensA_sub_log_le hz₀)).2
  have hshell_ge :
      Real.log (D : ℝ) - Real.log (z₀ : ℝ) - 2 * RHTower.Sieve.mertensFirstConst ≤
        ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [sum_shell_log_div_eq_mertensA_sub hD_ge_z]
    linarith [hmD, hmz]
  have hpull :
      ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, (c * Real.log (p : ℝ)) / (p : ℝ) =
        c * ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring
  change 1 < ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, (c * Real.log (p : ℝ)) / (p : ℝ)
  rw [hpull]
  have hzR_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast hz₀
  have hlog2z : Real.log (2 * (z₀ : ℝ)) = Real.log 2 + Real.log (z₀ : ℝ) :=
    Real.log_mul two_ne_zero hzR_pos.ne'
  have hlog2z_pos : 0 < Real.log (2 * (z₀ : ℝ)) := by
    have hzR1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
    exact Real.log_pos (by linarith)
  have hnum_gt : Real.log (2 * (z₀ : ℝ)) <
      Real.log (D : ℝ) - Real.log (z₀ : ℝ) - 2 * RHTower.Sieve.mertensFirstConst := by
    rw [hlog2z]
    dsimp only [D]
    linarith
  have hsum_gt : Real.log (2 * (z₀ : ℝ)) <
      ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
    lt_of_lt_of_le hnum_gt hshell_ge
  calc
    (1 : ℝ) = (1 / Real.log (2 * (z₀ : ℝ))) * Real.log (2 * (z₀ : ℝ)) :=
      (one_div_mul_cancel hlog2z_pos.ne').symm
    _ ≤ c * Real.log (2 * (z₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hc_ge hlog2z_pos.le
    _ < c * ∑ p ∈ (Ioc z₀ D).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
      mul_lt_mul_of_pos_left hsum_gt hc_pos

#print axioms weight_ge_one_of_le_sqrt_half
#print axioms weight_ge_one_of_sqrt_lt_le_sqrt_two
#print axioms exists_middle_octave_zero_weight_composite_nonpos
#print axioms sum_weightedPrimorialTypeIMinorant_period_eq
#print axioms weighted_shell_harmonic_ge_mertens_suboctave
#print axioms weighted_primorialTypeIMinorant_period_neg_of_subthreshold
#print axioms vonMangoldt_typeI_coeff_lower_bound
#print axioms vonMangoldt_typeI_harmonic_penalty_gt_one

end
end GaloisForLFunctions.Goldbach.Parity
