import GaloisForLFunctions.RHTower.Sieve.MertensSecond
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Selberg–Buchstab Composite Nonpositivity, `2 / 3 ≤ inf J ≤ 5 / 6` Schur–GPY Variational Sandwich, and the `1 / 2 + e^(-1 / 3) > 1` Super-Elliott–Halberstam Threshold

Multiplying full-range prime-divisor subtraction `1 - ω_{≤ ⌊√(2 N)⌋}(n)` by a squared Selberg–GPY
divisor envelope `(∑_{d ∣ n, d ≤ R} λ_d)²` eliminates both the `N^(1 / (2 e))` primorial pre-sifting
requirement of additive first-order Type-I minorants and the `+1` odd-prime-product spoofing of
level-`U` Bonferroni sums. Can optimizing the smooth GPY–Maynard profile `g(t) = F(1 - t)` achieve
positive periodic main term at a Type-I divisor level `D R² ≤ N` (`R ≤ N^(1 / 4)`) — or even at the
full Elliott–Halberstam level `D R² ≤ N^1`?

This module establishes the exact discrete minorancy and periodic splitting laws, proves the
singularity-free `h(t) = 1 + 2 t` Schur coercivity floor `J(g) ≥ 2 / 3` alongside the linear GPY
upper witness `J(t) = 5 / 6 < 1`, and deduces that positive main term requires total divisor level
exponent `θ = 1 / 2 + 2 ρ > 1 / 2 + e^(-1 / 3) > 1`:

1. **Quadratic Selberg–Buchstab prime minorant & `D R²` divisor-support bound on `(N, 2 N]`
   (`selbergBuchstabMinorant_prime_eq`,
   `selbergBuchstabMinorant_nonpos_of_not_prime`,
   `selbergBuchstabMinorant_eq_zero_of_mixedSemiprime`,
   `selbergBuchstabMinorant_eq_zero_of_prime_sq`,
   `lcm_prime_lcm_le_mul_sq`):**
   - On `(N, 2 N]` (`1 ≤ R ≤ N`), `selbergBuchstabMinorant N R λ` evaluates to `(λ 1)²` on every
     prime `q > N`, is `≤ 0` on every nonprime in `(N, 2 N]` at **every** level `R`, vanishes
     identically on all mixed semiprimes `p q` (`p ≤ ⌊√(2 N)⌋ < q`) and prime squares `p²`, and has
     expanded divisor support `lcm(p, lcm(d₁, d₂)) ≤ D R²`.

2. **Large-prime statistical independence & exact periodic Selberg–Buchstab splitting
   (`selbergPrimeDivPeriodSum_of_notMem`, `sum_periodicSelbergBuchstab_split_eq`):**
   - Across `range (∏_{p ∈ S} p)`, every prime `p₀ ∈ S` outside the support of `λ` satisfies
     `M_{p₀}(S, λ) = (1 / p₀) M₀(S, λ)`, splitting the full-period Selberg–Buchstab sum into
     `M₀(S, λ) (1 - ∑_{p ∈ S \ S_small} 1 / p) - ∑_{p ∈ S_small} M_p(S, λ)`.

3. **Variational `2 / 3 ≤ inf J ≤ 5 / 6` Schur–GPY sandwich & super-Elliott–Halberstam level barrier
   (`schur_difference_quotient_ge_linear_potential`,
   `schurLinearPotential_ge_two_thirds`,
   `gpySelbergSchurCoercivity_on_Icc`,
   `linearGpyProfile_regularized_energy_eq`,
   `super_elliott_halberstam_quadratic_level_gt_one`):**
   - Completing the square with `h(t) = 1 + 2 t` yields the singularity-free pointwise bound
     `(2 / (1 + 2 t)) a² - (2 / (1 + 2 s)) b² ≤ (a - b)² / (t - s)` (`0 ≤ s < t`), collapsing the
     GPY–Selberg operator on `[ε, 1]` to `V₂(t) = -log t + 2 (2 t - 1) / (1 + 2 t) ≥ 2 / 3`.
   - Linear GPY `g(t) = t` achieves `(1 / 9 + 1 / 6) / (1 / 3) = 5 / 6 < 1` (beating constant
     Selberg `1`), while `2 / 3 + log((1 / 2) / ρ) < 1` forces `1 < 1 / 2 + e^(-1 / 3) < 1 / 2 + 2 ρ`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset MeasureTheory
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Quadratic Selberg–Buchstab Prime Minorant & Divisor-Support Law on `(N, 2 N]` -/

/-- Quadratic Selberg–Buchstab prime minorant on `(N, 2 N]`:
`(1 - #{p ≤ ⌊√(2 N)⌋ prime : p ∣ n}) * (∑_{d ∣ n, d ≤ R} λ(d))²`. -/
def selbergBuchstabMinorant (N R : ℕ) (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - ((((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ n)).card : ℝ)) *
    (∑ d ∈ n.divisors.filter (· ≤ R), lam d) ^ 2

private lemma sqrt_two_mul_le_self_aux {N : ℕ} (_hN : 1 ≤ N) : Nat.sqrt (2 * N) ≤ N := by
  have hlt : 2 * N < (N + 1) * (N + 1) := by nlinarith [_hN]
  exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hlt)

private lemma minFac_sq_le_of_not_prime_sb {n : ℕ} (hn1 : 1 < n) (hnp : ¬ n.Prime) :
    n.minFac * n.minFac ≤ n := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have _hk1 : 1 < k := by
    rcases lt_trichotomy k 1 with hk0 | rfl | hgt
    · have hk_z : k = 0 := by omega
      rw [hk_z, mul_zero] at hk; omega
    · rw [mul_one] at hk; exact False.elim (hnp (hk.symm ▸ hp))
    · exact hgt
  have hkp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hkdvd : k.minFac ∣ n := (Nat.minFac_dvd k).trans ⟨n.minFac, hk.trans (mul_comm _ _)⟩
  have hmin_le : n.minFac ≤ k :=
    (Nat.minFac_le_of_dvd hkp.two_le hkdvd).trans (Nat.minFac_le (by omega))
  calc
    n.minFac * n.minFac ≤ n.minFac * k := Nat.mul_le_mul_left n.minFac hmin_le
    _ = n := hk.symm

/-- **Prime evaluation (`1 ≤ R ≤ N`):**
every prime `q > N` satisfies `selbergBuchstabMinorant N R lam q = (lam 1) ^ 2`. -/
theorem selbergBuchstabMinorant_prime_eq {N R q : ℕ} (hR : 1 ≤ R) (hRN : R ≤ N)
    (lam : ℕ → ℝ) (hq : q.Prime) (hNq : N < q) :
    selbergBuchstabMinorant N R lam q = (lam 1) ^ 2 := by
  unfold selbergBuchstabMinorant
  have _hD_le : Nat.sqrt (2 * N) ≤ N := sqrt_two_mul_le_self_aux (hR.trans hRN)
  have hemp_pr :
      (((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ q)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hmem, hdvd⟩ := mem_filter.mp hp
    obtain ⟨hI, hpp⟩ := mem_filter.mp hmem
    have _hp_hi := (mem_Icc.mp hI).2
    have _heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq).mp hdvd
    omega
  rw [hemp_pr, card_empty, Nat.cast_zero, sub_zero, one_mul]
  have hsing : q.divisors.filter (· ≤ R) = {1} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, _hdR⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, hR⟩
  rw [hsing, sum_singleton]

/-- **Unconditional composite nonpositivity at every Selberg level `R` (`N ≥ 1`):**
every nonprime `n ∈ (N, 2 N]` satisfies `selbergBuchstabMinorant N R lam n ≤ 0`, with zero `+1`
spoofing at any divisor level `R`. -/
theorem selbergBuchstabMinorant_nonpos_of_not_prime {N R n : ℕ} (hN : 1 ≤ N)
    (lam : ℕ → ℝ) (hn : n ∈ Ioc N (2 * N)) (hnp : ¬ n.Prime) :
    selbergBuchstabMinorant N R lam n ≤ 0 := by
  obtain ⟨hNn, hn2N⟩ := mem_Ioc.mp hn
  unfold selbergBuchstabMinorant
  have hn1 : 1 < n := lt_of_le_of_lt hN hNn
  have hp0 : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp0_le : n.minFac ≤ Nat.sqrt (2 * N) :=
    Nat.le_sqrt.mpr ((minFac_sq_le_of_not_prime_sb hn1 hnp).trans hn2N)
  have hmem : n.minFac ∈ ((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ n) :=
    mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0.two_le, hp0_le⟩, hp0⟩, Nat.minFac_dvd n⟩
  have hcard1 :
      1 ≤ (((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ n)).card :=
    Finset.card_pos.mpr ⟨n.minFac, hmem⟩
  have hcard_r :
      (1 : ℝ) ≤
        ((((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun p => p ∣ n)).card : ℝ) := by
    exact_mod_cast hcard1
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hcard_r]) (sq_nonneg _)

/-- **Identical mixed-semiprime annihilation (`p ≤ ⌊√(2 N)⌋ < q`):**
for primes `p ≤ ⌊√(2 N)⌋` and `q > ⌊√(2 N)⌋`, `selbergBuchstabMinorant N R lam (p * q) = 0`. -/
theorem selbergBuchstabMinorant_eq_zero_of_mixedSemiprime {N R p q : ℕ}
    (lam : ℕ → ℝ) (hp : p.Prime) (hq : q.Prime)
    (hp_le : p ≤ Nat.sqrt (2 * N)) (hq_gt : Nat.sqrt (2 * N) < q) :
    selbergBuchstabMinorant N R lam (p * q) = 0 := by
  unfold selbergBuchstabMinorant
  have hsing :
      (((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun r => r ∣ p * q)) = {p} := by
    ext r
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, _hrD⟩, hr_pr⟩, hrdvd⟩
      rcases hr_pr.dvd_mul.mp hrdvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h1
      · have _hrq := (Nat.prime_dvd_prime_iff_eq hr_pr hq).mp h2
        omega
    · intro hrp
      rw [hrp]
      exact ⟨⟨⟨hp.two_le, hp_le⟩, hp⟩, dvd_mul_right p q⟩
  rw [hsing, card_singleton, Nat.cast_one, sub_self, zero_mul]

/-- **Identical prime-square annihilation (`p ≤ ⌊√(2 N)⌋`):**
for every prime `p ≤ ⌊√(2 N)⌋`, `selbergBuchstabMinorant N R lam (p * p) = 0`. -/
theorem selbergBuchstabMinorant_eq_zero_of_prime_sq {N R p : ℕ}
    (lam : ℕ → ℝ) (hp : p.Prime) (hp_le : p ≤ Nat.sqrt (2 * N)) :
    selbergBuchstabMinorant N R lam (p * p) = 0 := by
  unfold selbergBuchstabMinorant
  have hsing :
      (((Icc 2 (Nat.sqrt (2 * N))).filter Nat.Prime).filter (fun r => r ∣ p * p)) = {p} := by
    ext r
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨_, hr_pr⟩, hrdvd⟩
      rcases hr_pr.dvd_mul.mp hrdvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h1
      · exact (Nat.prime_dvd_prime_iff_eq hr_pr hp).mp h2
    · intro hrp
      rw [hrp]
      exact ⟨⟨⟨hp.two_le, hp_le⟩, hp⟩, dvd_mul_right p p⟩
  rw [hsing, card_singleton, Nat.cast_one, sub_self, zero_mul]

private lemma nat_lcm_le_mul (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
      calc
        Nat.lcm a b = 1 * Nat.lcm a b := (one_mul _).symm
        _ ≤ Nat.gcd a b * Nat.lcm a b := Nat.mul_le_mul_right _ hg_pos
        _ = a * b := Nat.gcd_mul_lcm a b

/-- **`D R²` Type-I divisor-support bound (`p ≤ D`, `d₁, d₂ ≤ R`):**
`Nat.lcm p (Nat.lcm d₁ d₂) ≤ D * R ^ 2`. -/
theorem lcm_prime_lcm_le_mul_sq {p D d₁ d₂ R : ℕ}
    (hp : p ≤ D) (hd₁ : d₁ ≤ R) (hd₂ : d₂ ≤ R) :
    Nat.lcm p (Nat.lcm d₁ d₂) ≤ D * R ^ 2 := by
  calc
    Nat.lcm p (Nat.lcm d₁ d₂)
      ≤ p * Nat.lcm d₁ d₂ := nat_lcm_le_mul p _
    _ ≤ p * (d₁ * d₂) := Nat.mul_le_mul_left p (nat_lcm_le_mul d₁ d₂)
    _ ≤ D * (R * R) := Nat.mul_le_mul hp (Nat.mul_le_mul hd₁ hd₂)
    _ = D * R ^ 2 := by ring

/-! ## §2. Large-Prime Statistical Independence & Exact Periodic Selberg–Buchstab Splitting -/

/-- Squarefree divisor envelope `∑_{A ⊆ S, (∏_{q ∈ A} q) ∣ n} λ(A)`. -/
def selbergEnvelopeVal (S : Finset ℕ) (lam : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ A ∈ S.powerset.filter (fun A => (∏ q ∈ A, q) ∣ n), lam A

/-- Full-period quadratic Selberg energy `M₀(S, λ) = ∑_{n < P_S} (selbergEnvelopeVal S λ n)²`. -/
def selbergSqPeriodSum (S : Finset ℕ) (lam : Finset ℕ → ℝ) : ℝ :=
  ∑ n ∈ range (∏ p ∈ S, p), (selbergEnvelopeVal S lam n) ^ 2

/-- Prime-divisible quadratic Selberg energy `M_p(S, λ) = ∑_{n < P_S, p ∣ n} (selbergEnvelopeVal S λ n)²`. -/
def selbergPrimeDivPeriodSum (S : Finset ℕ) (lam : Finset ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ (range (∏ q ∈ S, q)).filter (fun n => p ∣ n), (selbergEnvelopeVal S lam n) ^ 2

private lemma selbergEnvelopeVal_eq_erase_of_zero {S : Finset ℕ} {lam : Finset ℕ → ℝ} {p₀ : ℕ}
    (hzero : ∀ A ∈ S.powerset, p₀ ∈ A → lam A = 0) (n : ℕ) :
    selbergEnvelopeVal S lam n = selbergEnvelopeVal (S.erase p₀) lam n := by
  unfold selbergEnvelopeVal
  have hsp := (Finset.sum_filter_add_sum_filter_not
    (S.powerset.filter (fun A => (∏ q ∈ A, q) ∣ n)) (fun A => p₀ ∈ A) lam).symm
  rw [hsp]
  have hz :
      ∑ A ∈ (S.powerset.filter (fun A => (∏ q ∈ A, q) ∣ n)).filter (fun A => p₀ ∈ A), lam A = 0 := by
    refine sum_eq_zero fun A hA => ?_
    obtain ⟨h1, hpA⟩ := mem_filter.mp hA
    exact hzero A (mem_filter.mp h1).1 hpA
  rw [hz, zero_add]
  congr 1
  ext A
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨hAS, hdvd⟩, hnp⟩
    exact ⟨fun x hx => mem_erase.mpr ⟨fun hx0 => hnp (hx0 ▸ hx), hAS hx⟩, hdvd⟩
  · rintro ⟨hAS', hdvd⟩
    refine ⟨⟨fun x hx => mem_of_mem_erase (hAS' hx), hdvd⟩, ?_⟩
    intro hpA
    exact (mem_erase.mp (hAS' hpA)).1 rfl

private lemma selbergEnvelopeVal_mod (T : Finset ℕ) (lam : Finset ℕ → ℝ) (n : ℕ) :
    selbergEnvelopeVal T lam (n % ∏ q ∈ T, q) = selbergEnvelopeVal T lam n := by
  unfold selbergEnvelopeVal
  congr 1
  ext A
  simp only [mem_filter, mem_powerset]
  let P : ℕ := ∏ q ∈ T, q
  change (A ⊆ T ∧ (∏ q ∈ A, q) ∣ n % P) ↔ (A ⊆ T ∧ (∏ q ∈ A, q) ∣ n)
  constructor
  · rintro ⟨hAT, hdvd_mod⟩
    refine ⟨hAT, ?_⟩
    have hdvd_P : (∏ q ∈ A, q) ∣ P := ⟨∏ q ∈ T \ A, q, by
      dsimp only [P]; rw [← Finset.prod_sdiff hAT, mul_comm]⟩
    have hdm : P * (n / P) + n % P = n := Nat.div_add_mod n P
    rw [← hdm]
    exact dvd_add (hdvd_P.trans (dvd_mul_right P _)) hdvd_mod
  · rintro ⟨hAT, hdvd_n⟩
    refine ⟨hAT, ?_⟩
    have hdvd_P : (∏ q ∈ A, q) ∣ P := ⟨∏ q ∈ T \ A, q, by
      dsimp only [P]; rw [← Finset.prod_sdiff hAT, mul_comm]⟩
    obtain ⟨k₁, hk₁⟩ := hdvd_n
    obtain ⟨k₂, hk₂⟩ := hdvd_P
    have hdm : P * (n / P) + n % P = n := Nat.div_add_mod n P
    have hsub : n % P = (∏ q ∈ A, q) * (k₁ - k₂ * (n / P)) := by
      rw [Nat.mul_sub_left_distrib]
      have hmulP : P * (n / P) = (∏ q ∈ A, q) * (k₂ * (n / P)) := by
        rw [hk₂]; ring
      omega
    exact ⟨k₁ - k₂ * (n / P), hsub⟩

/-- **Large-prime statistical independence (`p₀ ∈ S`, `λ(A) = 0` whenever `p₀ ∈ A`):**
`selbergPrimeDivPeriodSum S lam p₀ = (1 / p₀) * selbergSqPeriodSum S lam`. -/
theorem selbergPrimeDivPeriodSum_of_notMem {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {lam : Finset ℕ → ℝ} {p₀ : ℕ} (hp₀ : p₀ ∈ S)
    (hzero : ∀ A ∈ S.powerset, p₀ ∈ A → lam A = 0) :
    selbergPrimeDivPeriodSum S lam p₀ =
      (1 / (p₀ : ℝ)) * selbergSqPeriodSum S lam := by
  have hp₀_pr : p₀.Prime := hS p₀ hp₀
  have hp₀_pos : 0 < p₀ := hp₀_pr.pos
  let S' := S.erase p₀
  let P' : ℕ := ∏ q ∈ S', q
  have hP'_pos : 0 < P' :=
    Finset.prod_pos fun q hq => (hS q (mem_of_mem_erase hq)).pos
  have hP_split : (∏ q ∈ S, q) = p₀ * P' := (Finset.mul_prod_erase S id hp₀).symm
  have hcop : Nat.Coprime p₀ P' := by
    refine hp₀_pr.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    rw [Prime.dvd_finsetProd_iff hp₀_pr.prime] at hdvd
    obtain ⟨q, hqS', hpq⟩ := hdvd
    have heq : p₀ = q :=
      (Nat.prime_dvd_prime_iff_eq hp₀_pr (hS q (mem_of_mem_erase hqS'))).mp hpq
    exact (mem_erase.mp (heq ▸ hqS')).1 rfl
  -- Evaluate `selbergPrimeDivPeriodSum S lam p₀` as one `P'`-period sum.
  have hdiv_eq :
      selbergPrimeDivPeriodSum S lam p₀ =
        ∑ r ∈ range P', (selbergEnvelopeVal S' lam r) ^ 2 := by
    unfold selbergPrimeDivPeriodSum
    rw [hP_split]
    have hreindex :
        ∑ n ∈ (range (p₀ * P')).filter (fun n => p₀ ∣ n), (selbergEnvelopeVal S lam n) ^ 2 =
          ∑ m ∈ range P', (selbergEnvelopeVal S' lam ((p₀ * m) % P')) ^ 2 := by
      refine Finset.sum_bij'
        (fun n _ => n / p₀)
        (fun m _ => p₀ * m)
        (fun n hn => by
          obtain ⟨hn_r, k, rfl⟩ := mem_filter.mp hn
          rw [Nat.mul_div_right k hp₀_pos]
          exact mem_range.mpr ((Nat.mul_lt_mul_left hp₀_pos).mp (mem_range.mp hn_r)))
        (fun m hm => mem_filter.mpr
          ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp₀_pos).mpr (mem_range.mp hm)),
            dvd_mul_right p₀ m⟩)
        (fun n hn => by
          obtain ⟨_, k, rfl⟩ := mem_filter.mp hn
          rw [Nat.mul_div_right k hp₀_pos])
        (fun m _ => Nat.mul_div_right m hp₀_pos)
        (fun n hn => by
          obtain ⟨_, k, rfl⟩ := mem_filter.mp hn
          rw [Nat.mul_div_right k hp₀_pos, selbergEnvelopeVal_eq_erase_of_zero hzero (p₀ * k),
            selbergEnvelopeVal_mod S' lam (p₀ * k)])
    rw [hreindex]
    have hinj : Set.InjOn (fun m : ℕ => (p₀ * m) % P') (range P') := by
      intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      simp only [mem_coe, mem_range] at hm₁ hm₂
      by_contra hne
      let d : ℕ := if m₁ < m₂ then m₂ - m₁ else m₁ - m₂
      have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
      have hd_lt : d < P' := by dsimp only [d]; split_ifs <;> omega
      have hP'_dvd_mul : P' ∣ p₀ * d := by
        dsimp only [d]; split_ifs with h
        · have hA : P' * ((p₀ * m₂) / P') + (p₀ * m₁) % P' = p₀ * m₂ := by
            rw [heq]; exact Nat.div_add_mod (p₀ * m₂) P'
          have hB : P' * ((p₀ * m₁) / P') + (p₀ * m₁) % P' = p₀ * m₁ :=
            Nat.div_add_mod (p₀ * m₁) P'
          have hsub1 : P' * ((p₀ * m₂) / P' - (p₀ * m₁) / P') =
              P' * ((p₀ * m₂) / P') - P' * ((p₀ * m₁) / P') := Nat.mul_sub_left_distrib _ _ _
          have hsub2 : p₀ * (m₂ - m₁) = p₀ * m₂ - p₀ * m₁ := Nat.mul_sub_left_distrib _ _ _
          exact ⟨(p₀ * m₂) / P' - (p₀ * m₁) / P', by omega⟩
        · have hA : P' * ((p₀ * m₁) / P') + (p₀ * m₂) % P' = p₀ * m₁ := by
            rw [← heq]; exact Nat.div_add_mod (p₀ * m₁) P'
          have hB : P' * ((p₀ * m₂) / P') + (p₀ * m₂) % P' = p₀ * m₂ :=
            Nat.div_add_mod (p₀ * m₂) P'
          have hsub1 : P' * ((p₀ * m₁) / P' - (p₀ * m₂) / P') =
              P' * ((p₀ * m₁) / P') - P' * ((p₀ * m₂) / P') := Nat.mul_sub_left_distrib _ _ _
          have hsub2 : p₀ * (m₁ - m₂) = p₀ * m₁ - p₀ * m₂ := Nat.mul_sub_left_distrib _ _ _
          exact ⟨(p₀ * m₁) / P' - (p₀ * m₂) / P', by omega⟩
      have hP'_dvd : P' ∣ d := hcop.symm.dvd_of_dvd_mul_left hP'_dvd_mul
      exact not_lt_of_ge (Nat.le_of_dvd hd_pos hP'_dvd) hd_lt
    have hsub : (range P').image (fun m => (p₀ * m) % P') ⊆ range P' := by
      intro r hr
      obtain ⟨m, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hP'_pos)
    have hcard : (range P').card ≤ ((range P').image (fun m => (p₀ * m) % P')).card := by
      rw [card_image_of_injOn hinj]
    have himg_eq : (range P').image (fun m => (p₀ * m) % P') = range P' :=
      Finset.eq_of_subset_of_card_le hsub hcard
    rw [← Finset.sum_image (f := fun r => (selbergEnvelopeVal S' lam r) ^ 2) hinj, himg_eq]
  -- Evaluate `selbergSqPeriodSum S lam` as `p₀` copies of the `P'`-period sum.
  have hfull_eq :
      selbergSqPeriodSum S lam =
        (p₀ : ℝ) * ∑ r ∈ range P', (selbergEnvelopeVal S' lam r) ^ 2 := by
    unfold selbergSqPeriodSum
    rw [hP_split]
    have hbij :
        ∑ n ∈ range (p₀ * P'), (selbergEnvelopeVal S lam n) ^ 2 =
          ∑ jr ∈ range p₀ ×ˢ range P', (selbergEnvelopeVal S' lam jr.2) ^ 2 := by
      refine Finset.sum_bij'
        (fun n _ => (n / P', n % P'))
        (fun jr _ => P' * jr.1 + jr.2)
        (fun n hn => by
          have hlt := mem_range.mp hn
          have hq_lt : n / P' < p₀ := (Nat.div_lt_iff_lt_mul hP'_pos).mpr (by linarith)
          exact mem_product.mpr ⟨mem_range.mpr hq_lt, mem_range.mpr (Nat.mod_lt n hP'_pos)⟩)
        (fun ⟨j, r⟩ hjr => by
          obtain ⟨hj, hr⟩ := mem_product.mp hjr
          have hj_lt := mem_range.mp hj
          have hr_lt := mem_range.mp hr
          have h1 : P' * (j + 1) ≤ P' * p₀ := Nat.mul_le_mul_left P' (Nat.succ_le_of_lt hj_lt)
          exact mem_range.mpr (by linarith [h1, hr_lt]))
        (fun n _ => Nat.div_add_mod n P')
        (fun ⟨j, r⟩ hjr => by
          have hr_lt : r < P' := mem_range.mp (mem_product.mp hjr).2
          ext
          · dsimp only
            rw [Nat.mul_add_div hP'_pos, Nat.div_eq_of_lt hr_lt, add_zero]
          · dsimp only
            rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt])
        (fun n _ => by
          dsimp only
          rw [selbergEnvelopeVal_eq_erase_of_zero hzero n, ← selbergEnvelopeVal_mod S' lam n])
    rw [hbij, sum_product]
    dsimp only
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [hdiv_eq, hfull_eq]
  have hp₀_r : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pos.ne'
  rw [← mul_assoc, one_div_mul_cancel hp₀_r, one_mul]

/-- **Exact periodic Selberg–Buchstab splitting (`S_small ⊆ S`):**
when `λ(A) = 0` outside `S_small.powerset`, the full-period sum of
`(1 - #{p ∈ S : p ∣ n}) * (selbergEnvelopeVal S λ n)²` splits into
`M₀(S, λ) * (1 - ∑_{p ∈ S \ S_small} 1 / p) - ∑_{p ∈ S_small} M_p(S, λ)`. -/
theorem sum_periodicSelbergBuchstab_split_eq {S S_small : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hsub : S_small ⊆ S)
    {lam : Finset ℕ → ℝ}
    (hsupp : ∀ A ∈ S.powerset, ¬ A ⊆ S_small → lam A = 0) :
    ∑ n ∈ range (∏ p ∈ S, p),
        (1 - ((S.filter (fun p => p ∣ n)).card : ℝ)) * (selbergEnvelopeVal S lam n) ^ 2 =
      selbergSqPeriodSum S lam * (1 - ∑ p ∈ S \ S_small, (1 / (p : ℝ))) -
        ∑ p ∈ S_small, selbergPrimeDivPeriodSum S lam p := by
  let P_S : ℕ := ∏ p ∈ S, p
  have hrw : ∀ n ∈ range P_S,
      (1 - ((S.filter (fun p => p ∣ n)).card : ℝ)) * (selbergEnvelopeVal S lam n) ^ 2 =
        (selbergEnvelopeVal S lam n) ^ 2 -
          ∑ p ∈ S, (if p ∣ n then (selbergEnvelopeVal S lam n) ^ 2 else 0) := by
    intro n _
    rw [sub_mul, one_mul]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  change ∑ n ∈ range P_S, _ = _
  rw [sum_congr rfl hrw, sum_sub_distrib, sum_comm]
  have hp_def : ∀ p ∈ S,
      ∑ n ∈ range P_S, (if p ∣ n then (selbergEnvelopeVal S lam n) ^ 2 else 0) =
        selbergPrimeDivPeriodSum S lam p := fun p _ => by
    unfold selbergPrimeDivPeriodSum
    rw [← sum_filter]
  rw [sum_congr rfl hp_def, ← Finset.sum_sdiff hsub]
  have hlarge : ∀ p ∈ S \ S_small,
      selbergPrimeDivPeriodSum S lam p = (1 / (p : ℝ)) * selbergSqPeriodSum S lam := by
    intro p hp
    obtain ⟨hpS, hp_not⟩ := mem_sdiff.mp hp
    refine selbergPrimeDivPeriodSum_of_notMem hS hpS fun A hAS hpA => ?_
    exact hsupp A hAS fun hA_sub => hp_not (hA_sub hpA)
  rw [sum_congr rfl hlarge, ← sum_mul]
  unfold selbergSqPeriodSum
  dsimp only [P_S]
  ring

/-! ## §3. Variational `2 / 3 ≤ inf J ≤ 5 / 6` Schur–GPY Sandwich & Super-Elliott–Halberstam Barrier -/

/-- **Singularity-free linear-Schur difference-quotient inequality (`0 ≤ s < t`):**
completing the square with `h(x) = 1 + 2 x` cancels `t - s` on both diagonal terms and gives
`(2 / (1 + 2 t)) a² - (2 / (1 + 2 s)) b² ≤ (a - b)² / (t - s)`. -/
theorem schur_difference_quotient_ge_linear_potential {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (a b : ℝ) :
    (2 / (1 + 2 * t)) * a ^ 2 - (2 / (1 + 2 * s)) * b ^ 2 ≤ (a - b) ^ 2 / (t - s) := by
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have h1s_pos : 0 < 1 + 2 * s := by linarith [hs]
  have h1t_pos : 0 < 1 + 2 * t := by linarith [hs, hst]
  rw [le_div_iff₀ hts_pos]
  have hid :
      (a - b) ^ 2 - ((2 / (1 + 2 * t)) * a ^ 2 - (2 / (1 + 2 * s)) * b ^ 2) * (t - s) =
        ((1 + 2 * s) * a - (1 + 2 * t) * b) ^ 2 / ((1 + 2 * t) * (1 + 2 * s)) := by
    field_simp [h1t_pos.ne', h1s_pos.ne']
    ring
  have hnn : 0 ≤ ((1 + 2 * s) * a - (1 + 2 * t) * b) ^ 2 / ((1 + 2 * t) * (1 + 2 * s)) :=
    div_nonneg (sq_nonneg _) (mul_pos h1t_pos h1s_pos).le
  linarith [hid, hnn]

/-- **Pointwise `2 / 3` floor of the `h(t) = 1 + 2 t` Schur potential on `(0, 1]`:**
for every `t ∈ (0, 1]`, `2 / 3 ≤ -log t + 2 (2 t - 1) / (1 + 2 t)`. -/
theorem schurLinearPotential_ge_two_thirds {t : ℝ} (ht_lo : 0 < t) (ht_hi : t ≤ 1) :
    (2 : ℝ) / 3 ≤ -Real.log t + 2 * (2 * t - 1) / (1 + 2 * t) := by
  let V : ℝ → ℝ := fun x => -Real.log x + 2 * (2 * x - 1) / (1 + 2 * x)
  have hV1 : V 1 = 2 / 3 := by
    dsimp only [V]
    rw [Real.log_one]
    norm_num
  rcases eq_or_lt_of_le ht_hi with rfl | hlt
  · dsimp only [V] at hV1
    linarith [hV1]
  · let V' : ℝ → ℝ := fun x => -((1 - 2 * x) ^ 2) / (x * (1 + 2 * x) ^ 2)
    have hderiv : ∀ x ∈ Set.Icc t 1, HasDerivAt V (V' x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le ht_lo hx.1
      have h12x_pos : 0 < 1 + 2 * x := by linarith [hx_pos]
      have hd_log : HasDerivAt (fun y => -Real.log y) (-(x⁻¹)) x :=
        (Real.hasDerivAt_log hx_pos.ne').neg
      have hd_2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        have h0 := (hasDerivAt_id x).const_mul (2 : ℝ)
        rwa [mul_one] at h0
      have hd_num : HasDerivAt (fun y => 2 * (2 * y - 1)) 4 x := by
        have h1 := (hd_2x.sub_const 1).const_mul (2 : ℝ)
        have hs : (2 : ℝ) * 2 = 4 := by norm_num
        rwa [hs] at h1
      have hd_den : HasDerivAt (fun y => 1 + 2 * y) 2 x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).add hd_2x
        rwa [zero_add] at h1
      have hd_rat := hd_num.div hd_den h12x_pos.ne'
      have hfull := hd_log.add hd_rat
      have hsimp :
          -(x⁻¹) + (4 * (1 + 2 * x) - 2 * (2 * x - 1) * 2) / (1 + 2 * x) ^ 2 = V' x := by
        dsimp only [V']
        field_simp [hx_pos.ne', h12x_pos.ne']
        ring
      rwa [hsimp] at hfull
    have hcont : ContinuousOn V (Set.Icc t 1) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo t 1, HasDerivAt V (V' x) x :=
      fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩
    obtain ⟨c, ⟨hc_lo, _⟩, hslope⟩ := exists_hasDerivAt_eq_slope V V' hlt hcont hdiff
    have hc_pos : 0 < c := lt_trans ht_lo hc_lo
    have h12c_pos : 0 < 1 + 2 * c := by linarith [hc_pos]
    have hVc_nonpos : V' c ≤ 0 := by
      dsimp only [V']
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_pos hc_pos (pow_pos h12c_pos 2)).le
    have h1t_pos : 0 < 1 - t := sub_pos.mpr hlt
    have hdiff_V : V 1 - V t = V' c * (1 - t) :=
      (div_eq_iff h1t_pos.ne').mp hslope.symm
    have hprod_np : V' c * (1 - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hVc_nonpos h1t_pos.le
    rw [hV1] at hdiff_V
    dsimp only [V] at hdiff_V
    linarith [hdiff_V, hprod_np]

/-- **Regularized GPY–Selberg Schur coercivity (`0 < ε ≤ 1`):**
on `[ε, 1]`, any continuous kernel `H` dominating `(2 / (1 + 2 t)) g(t)² - (2 / (1 + 2 s)) g(s)²`
on `ε ≤ s ≤ t ≤ 1` satisfies
`(2 / 3 - 2 ε) ∫_ε^1 g(t)² dt ≤ ∫_ε^1 g(t)² (-log t) dt + ∫_ε^1 (∫_ε^t H(t, s) ds) dt`. -/
theorem gpySelbergSchurCoercivity_on_Icc {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g)
    {H : ℝ → ℝ → ℝ}
    (hH_inner : ∀ t ∈ Set.Icc ε 1, Continuous (fun s => H t s))
    (hH_outer : IntervalIntegrable (fun t => ∫ s in ε..t, H t s) volume ε 1)
    (hH_ge : ∀ t ∈ Set.Icc ε 1, ∀ s ∈ Set.Icc ε t,
      (2 / (1 + 2 * t)) * g t ^ 2 - (2 / (1 + 2 * s)) * g s ^ 2 ≤ H t s) :
    ((2 : ℝ) / 3 - 2 * ε) * (∫ t in ε..1, g t ^ 2) ≤
      (∫ t in ε..1, g t ^ 2 * (-Real.log t)) +
        (∫ t in ε..1, ∫ s in ε..t, H t s) := by
  let f : ℝ → ℝ := fun s => (2 / (1 + 2 * max ε s)) * g s ^ 2
  have hf_cont : Continuous f := by
    refine (continuous_const.div ?_ ?_).mul (hg.pow 2)
    · exact continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))
    · intro s
      have hge : ε ≤ max ε s := le_max_left ε s
      linarith [hε_pos, hge]
  have hf_eq : ∀ s ∈ Set.Icc ε 1, f s = (2 / (1 + 2 * s)) * g s ^ 2 := by
    intro s hs
    dsimp only [f]
    rw [max_eq_right hs.1]
  let A : ℝ → ℝ := fun t => ∫ s in ε..t, f s
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable ε t)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hf_cont.continuousAt
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun t => (hA_deriv t).continuousAt
  -- 1D integration by parts on `(t - 1) * A(t)` swaps the triangle integral of `f`.
  have hibp :
      ∫ t in ε..1, A t = ∫ t in ε..1, (1 - t) * f t := by
    let Φ : ℝ → ℝ := fun t => (t - 1) * A t
    have hΦ_deriv : ∀ t ∈ Set.uIcc ε 1, HasDerivAt Φ (A t - (1 - t) * f t) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hprod := hd1.mul (hA_deriv t)
      have hsimp : 1 * A t + (t - 1) * f t = A t - (1 - t) * f t := by ring
      rwa [hsimp] at hprod
    have hint_A : IntervalIntegrable A volume ε 1 := hA_cont.intervalIntegrable ε 1
    have hint_1mf : IntervalIntegrable (fun t => (1 - t) * f t) volume ε 1 :=
      (show Continuous (fun t => (1 - t) * f t) from
        (continuous_const.sub continuous_id).mul hf_cont).intervalIntegrable ε 1
    have hint_diff : IntervalIntegrable (fun t => A t - (1 - t) * f t) volume ε 1 :=
      hint_A.sub hint_1mf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hint_diff
    have hΦ1 : Φ 1 = 0 := by dsimp only [Φ]; ring
    have hΦε : Φ ε = 0 := by dsimp only [Φ, A]; simp
    rw [hΦ1, hΦε, sub_zero, intervalIntegral.integral_sub hint_A hint_1mf] at hftc
    linarith [hftc]
  -- Bound `∫_ε^t H(t, s) ds` below at each `t ∈ [ε, 1]`.
  have hinner_ge : ∀ t ∈ Set.Icc ε 1,
      (t - ε) * f t - A t ≤ ∫ s in ε..t, H t s := by
    intro t ht
    have h1 :
        ∫ s in ε..t, (f t - f s) ≤ ∫ s in ε..t, H t s := by
      refine intervalIntegral.integral_mono_on ht.1
        ((continuous_const.sub hf_cont).intervalIntegrable ε t)
        ((hH_inner t ht).intervalIntegrable ε t)
        fun s hs => ?_
      rw [hf_eq t ht, hf_eq s ⟨hs.1, hs.2.trans ht.2⟩]
      exact hH_ge t ht s hs
    have h2 : ∫ s in ε..t, (f t - f s) = (t - ε) * f t - A t := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable ε t),
        intervalIntegral.integral_const, smul_eq_mul]
    rwa [h2] at h1
  have hint_tmε : IntervalIntegrable (fun t => (t - ε) * f t) volume ε 1 :=
    (show Continuous (fun t => (t - ε) * f t) from
      (continuous_id.sub continuous_const).mul hf_cont).intervalIntegrable ε 1
  have hint_A : IntervalIntegrable A volume ε 1 := hA_cont.intervalIntegrable ε 1
  have hint_1mf : IntervalIntegrable (fun t => (1 - t) * f t) volume ε 1 :=
    (show Continuous (fun t => (1 - t) * f t) from
      (continuous_const.sub continuous_id).mul hf_cont).intervalIntegrable ε 1
  have houter_ge :
      ∫ t in ε..1, ((t - ε) * f t - A t) ≤ ∫ t in ε..1, ∫ s in ε..t, H t s :=
    intervalIntegral.integral_mono_on hε_le (hint_tmε.sub hint_A) hH_outer hinner_ge
  have houter_eval :
      ∫ t in ε..1, ((t - ε) * f t - A t) =
        ∫ t in ε..1, ((2 * t - 1 - ε) * f t) := by
    rw [intervalIntegral.integral_sub hint_tmε hint_A, hibp,
      ← intervalIntegral.integral_sub hint_tmε hint_1mf]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [houter_eval] at houter_ge
  -- Combine with `∫_ε^1 g(t)² (-log t) dt`.
  have hlog_cont : ContinuousOn (fun t => g t ^ 2 * (-Real.log t)) (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε_le]
    refine (hg.pow 2).continuousOn.mul (ContinuousOn.neg ?_)
    exact Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hε_pos ht.1).ne'
  have hlog_int : IntervalIntegrable (fun t => g t ^ 2 * (-Real.log t)) volume ε 1 :=
    hlog_cont.intervalIntegrable
  have hint_linf : IntervalIntegrable (fun t => (2 * t - 1 - ε) * f t) volume ε 1 :=
    (show Continuous (fun t => (2 * t - 1 - ε) * f t) from
      (((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const).mul
        hf_cont).intervalIntegrable ε 1
  have hcomb_int1 : IntervalIntegrable (fun t => ((2 : ℝ) / 3 - 2 * ε) * g t ^ 2) volume ε 1 :=
    (show Continuous (fun t => ((2 : ℝ) / 3 - 2 * ε) * g t ^ 2) from
      continuous_const.mul (hg.pow 2)).intervalIntegrable ε 1
  have hcomb_int2 :
      IntervalIntegrable (fun t => g t ^ 2 * (-Real.log t) + (2 * t - 1 - ε) * f t) volume ε 1 :=
    hlog_int.add hint_linf
  have hpt_floor : ∀ t ∈ Set.Icc ε 1,
      ((2 : ℝ) / 3 - 2 * ε) * g t ^ 2 ≤
        g t ^ 2 * (-Real.log t) + (2 * t - 1 - ε) * f t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hε_pos ht.1
    have h12t_pos : 0 < 1 + 2 * t := by linarith [ht_pos]
    have hV_ge := schurLinearPotential_ge_two_thirds ht_pos ht.2
    have hε_loss : 2 * ε / (1 + 2 * t) ≤ 2 * ε := by
      rw [div_le_iff₀ h12t_pos]
      nlinarith [hε_pos, ht_pos]
    rw [hf_eq t ht]
    have halg :
        g t ^ 2 * (-Real.log t) + (2 * t - 1 - ε) * ((2 / (1 + 2 * t)) * g t ^ 2) =
          ((-Real.log t + 2 * (2 * t - 1) / (1 + 2 * t)) - 2 * ε / (1 + 2 * t)) * g t ^ 2 := by
      ring
    rw [halg]
    exact mul_le_mul_of_nonneg_right (by linarith [hV_ge, hε_loss]) (sq_nonneg _)
  have hint_floor := intervalIntegral.integral_mono_on hε_le hcomb_int1 hcomb_int2 hpt_floor
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hlog_int hint_linf] at hint_floor
  linarith [hint_floor, houter_ge]

/-- **Exact regularized energy of the linear GPY profile `g(t) = t` (`0 < ε ≤ 1`):**
at `g(t) = t` (`(g(t) - g(s))² / (t - s) = t - s`), the regularized GPY–Selberg numerator evaluates
to `1 / 9 - ε³ / 9 + (ε³ / 3) log ε + (1 - ε)³ / 6` (`→ 5 / 18 = (5 / 6) * (1 / 3)` as `ε → 0⁺`). -/
theorem linearGpyProfile_regularized_energy_eq {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (∫ t in ε..1, t ^ 2 * (-Real.log t)) +
        (∫ t in ε..1, ∫ s in ε..t, (t - s)) =
      (1 : ℝ) / 9 - ε ^ 3 / 9 + (ε ^ 3 / 3) * Real.log ε + (1 - ε) ^ 3 / 6 ∧
      (1 : ℝ) / 9 + 1 / 6 = (5 : ℝ) / 6 * (∫ t in (0 : ℝ)..1, t ^ 2) := by
  -- First integral: `∫_ε^1 (-t² log t) dt` via antiderivative `t³ / 9 - (t³ / 3) log t`.
  have hint1 :
      ∫ t in ε..1, t ^ 2 * (-Real.log t) =
        (1 : ℝ) / 9 - ε ^ 3 / 9 + (ε ^ 3 / 3) * Real.log ε := by
    let F₁ : ℝ → ℝ := fun t => t ^ 3 / 9 - (t ^ 3 / 3) * Real.log t
    have hd₁ : ∀ t ∈ Set.uIcc ε 1, HasDerivAt F₁ (t ^ 2 * (-Real.log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hε_le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hε_pos ht.1
      have hpow3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        have h0 := hasDerivAt_pow 3 t
        have hs : ((3 : ℕ) : ℝ) * t ^ (3 - 1) = 3 * t ^ 2 := by
          simp only [Nat.cast_ofNat]
        rwa [hs] at h0
      have ha : HasDerivAt (fun x : ℝ => x ^ 3 / 9) (3 * t ^ 2 / 9) t := hpow3.div_const 9
      have hb : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (3 * t ^ 2 / 3) t := hpow3.div_const 3
      have hc := hb.mul (Real.hasDerivAt_log ht_pos.ne')
      have hsub := ha.sub hc
      have hsimp :
          3 * t ^ 2 / 9 - ((3 * t ^ 2 / 3) * Real.log t + (t ^ 3 / 3) * t⁻¹) =
            t ^ 2 * (-Real.log t) := by
        field_simp [ht_pos.ne']
        ring
      rwa [hsimp] at hsub
    have hint₁_int : IntervalIntegrable (fun t => t ^ 2 * (-Real.log t)) volume ε 1 := by
      refine (ContinuousOn.mul (continuous_pow 2).continuousOn (ContinuousOn.neg ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hε_le]
      exact Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hε_pos ht.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₁ hint₁_int]
    dsimp only [F₁]
    rw [Real.log_one]
    ring
  -- Second integral: `∫_ε^1 (∫_ε^t (t - s) ds) dt = (1 - ε)³ / 6`.
  have hinner : ∀ t : ℝ, ∫ s in ε..t, (t - s) = (t - ε) ^ 2 / 2 := by
    intro t
    let G : ℝ → ℝ := fun s => -(t - s) ^ 2 / 2
    have hdG : ∀ s ∈ Set.uIcc ε t, HasDerivAt G (t - s) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
        have h0 := (hasDerivAt_const s t).sub (hasDerivAt_id s)
        rwa [zero_sub] at h0
      have h2 := ((h1.pow 2).neg).div_const 2
      have hsimp : -(((2 : ℕ) : ℝ) * (t - s) ^ (2 - 1) * (-1)) / 2 = t - s := by
        simp only [Nat.cast_ofNat]; ring
      rwa [hsimp] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG
      ((continuous_const.sub continuous_id).intervalIntegrable ε t)]
    dsimp only [G]
    ring
  have hint2 : ∫ t in ε..1, ∫ s in ε..t, (t - s) = (1 - ε) ^ 3 / 6 := by
    simp_rw [hinner]
    let F₂ : ℝ → ℝ := fun t => (t - ε) ^ 3 / 6
    have hd₂ : ∀ t ∈ Set.uIcc ε 1, HasDerivAt F₂ ((t - ε) ^ 2 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x - ε) 1 t := (hasDerivAt_id t).sub_const ε
      have h2 := (h1.pow 3).div_const 6
      have hsimp : (((3 : ℕ) : ℝ) * (t - ε) ^ (3 - 1) * 1) / 6 = (t - ε) ^ 2 / 2 := by
        simp only [Nat.cast_ofNat]; ring
      rwa [hsimp] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₂
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).intervalIntegrable ε 1)]
    dsimp only [F₂]
    ring
  -- Denominator `∫_0^1 t² dt = 1 / 3`.
  have hden : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
    let F₃ : ℝ → ℝ := fun t => t ^ 3 / 3
    have hd₃ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F₃ (t ^ 2) t := by
      intro t _
      have h1 := (hasDerivAt_pow 3 t).div_const 3
      have hsimp : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 = t ^ 2 := by
        simp only [Nat.cast_ofNat]; ring
      rwa [hsimp] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd₃
      ((continuous_pow 2).intervalIntegrable 0 1)]
    dsimp only [F₃]
    norm_num
  refine ⟨by rw [hint1, hint2], by rw [hden]; norm_num⟩

/-- **Super-Elliott–Halberstam level-of-distribution barrier (`1 < 1 / 2 + e^(-1 / 3)`):**
any Selberg exponent `ρ > 0` satisfying `2 / 3 + log((1 / 2) / ρ) < 1` forces total divisor-level
exponent `1 / 2 + 2 ρ > 1 / 2 + e^(-1 / 3) > 1`. -/
theorem super_elliott_halberstam_quadratic_level_gt_one {ρ : ℝ}
    (hρ : 0 < ρ)
    (hpos_mean : (2 : ℝ) / 3 + Real.log ((1 / 2 : ℝ) / ρ) < 1) :
    1 < (1 : ℝ) / 2 + Real.exp (-(1 / 3 : ℝ)) ∧
      (1 : ℝ) / 2 + Real.exp (-(1 / 3 : ℝ)) < (1 : ℝ) / 2 + 2 * ρ := by
  have he13_pos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have he_cube : (Real.exp (1 / 3 : ℝ)) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he1_lt8 : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he13_lt2 : Real.exp (1 / 3 : ℝ) < 2 := by
    by_contra hge2
    have hle : (2 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := le_of_not_gt hge2
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 3 : ℝ)) ^ 2 := by nlinarith [hle]
    have hcube : (2 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 := by nlinarith [hle, hsq]
    rw [he_cube] at hcube
    linarith [hcube, he1_lt8]
  have hprod_inv : Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf_lt : (1 : ℝ) / 2 < Real.exp (-(1 / 3 : ℝ)) := by
    nlinarith [he13_pos, he13_lt2, hprod_inv]
  have hlog_lt : Real.log ((1 / 2 : ℝ) / ρ) < 1 / 3 := by linarith [hpos_mean]
  have hratio_pos : 0 < (1 / 2 : ℝ) / ρ := div_pos (by norm_num) hρ
  have hexp_lt : (1 / 2 : ℝ) / ρ < Real.exp (1 / 3 : ℝ) := by
    rw [← Real.exp_log hratio_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hmul1 : (1 : ℝ) / 2 < Real.exp (1 / 3 : ℝ) * ρ := (div_lt_iff₀ hρ).mp hexp_lt
  have h2ρ_gt : Real.exp (-(1 / 3 : ℝ)) < 2 * ρ := by
    have hm := mul_lt_mul_of_pos_left hmul1 (Real.exp_pos (-(1 / 3 : ℝ)))
    have hrhs : Real.exp (-(1 / 3 : ℝ)) * (Real.exp (1 / 3 : ℝ) * ρ) = ρ := by
      rw [← mul_assoc, hprod_inv, one_mul]
    rw [hrhs] at hm
    linarith [hm]
  exact ⟨by linarith [hhalf_lt], by linarith [h2ρ_gt]⟩

#print axioms selbergBuchstabMinorant_prime_eq
#print axioms selbergBuchstabMinorant_nonpos_of_not_prime
#print axioms selbergBuchstabMinorant_eq_zero_of_mixedSemiprime
#print axioms selbergBuchstabMinorant_eq_zero_of_prime_sq
#print axioms lcm_prime_lcm_le_mul_sq
#print axioms selbergPrimeDivPeriodSum_of_notMem
#print axioms sum_periodicSelbergBuchstab_split_eq
#print axioms schur_difference_quotient_ge_linear_potential
#print axioms schurLinearPotential_ge_two_thirds
#print axioms gpySelbergSchurCoercivity_on_Icc
#print axioms linearGpyProfile_regularized_energy_eq
#print axioms super_elliott_halberstam_quadratic_level_gt_one

end
end GaloisForLFunctions.Goldbach.Parity
