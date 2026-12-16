import GaloisForLFunctions.goldbach.Parity.ShortDivisorEnvelope
import Mathlib.Order.Interval.Finset.Nat

/-!
# Full-Range Rough Buchstab Minorant, Sub-`√M` Semiprime Bijection, and Mixed-Semiprime Möbius Balance

Eliminating dyadic octave localization and evaluating the rough linear-sieve Buchstab weight
`fullRangeBuchstabWeight M z n` across the entire interval `[0, M)` yields four unconditional
structural laws and two sharp obstructions:

1. **All-roughness full-range prime minorant (`fullRangeBuchstabWeight_le_prime_indicator`,
   `sum_fullRangeBuchstabWeight_le_prime_pairs`, `exists_prime_pair_of_pos_fullRangeBuchstabWeight`):**
   Without assuming `M ≤ z ^ 3`, every `n < M` and every `z : ℕ` satisfy
   `fullRangeBuchstabWeight M z n ≤ 1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n}`, because every `z`-rough
   composite `n ∈ [2, M)` has `z ≤ n.minFac ≤ ⌊√M⌋`.

2. **Sub-cubic triprime over-subtraction vs. exact cubic-rough full-range decomposition
   (`exists_subSqrt_triprime_buchstab_eq_neg_two`, `fullRangeBuchstabWeight_eq`,
   `fullRangeBuchstabWeight_eq_of_le_sqrt_succ`):**
   Below `M^(1/3)` (`1 ≤ z`, `64 * z ^ 3 < M`), three chained Bertrand primes produce a sub-`√M`
   triprime `q₁ * q₂ * q₃ < M` on which `fullRangeBuchstabWeight` drops to `-2`. In the cubic-rough
   regime `n < M ≤ z ^ 3` (with no upper bound on `z` and no dyadic restriction on `n`), prime
   squares and mixed semiprimes `z ≤ q₁ ≤ ⌊√M⌋ < q₂` cancel identically to `0`, leaving
   `fullRangeBuchstabWeight M z n = 1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n} - 1_{IsSubSqrtSemiprime M z n}`.

3. **Exact binomial sub-`√M` semiprime bijection (`two_mul_card_subSqrtSemiprime_eq`):**
   For every `M, z : ℕ`, strict ordering `q₁ < q₂ ≤ ⌊√M⌋` forces `q₁ * q₂ < (⌊√M⌋)² ≤ M`, so
   multiplication bijects ordered prime pairs in `[z, ⌊√M⌋]` onto
   `(range M).filter (IsSubSqrtSemiprime M z)` with explicit inverse `n ↦ (n.minFac, n / n.minFac)`,
   giving `2 * #{n < M : IsSubSqrtSemiprime M z n} = P_{M, z} * (P_{M, z} - 1)`.

4. **Small-prime self-sifting loss and exact Möbius–Buchstab–mixed-semiprime balance
   (`exists_prime_le_sqrt_buchstab_lt_neg_moebius`,
   `fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime`,
   `neg_moebius_le_fullRangeBuchstabWeight_of_sqrt_lt`,
   `neg_sum_onePrimeCubicRough_moebius_add_mixedSemiprime_eq`):**
   When `2 ≤ z` and `4 * z ^ 2 ≤ M`, primes `q ∈ [z, ⌊√M⌋]` sift themselves to `0 < 1 = -μ(q)`,
   obstructing naive unrestricted pointwise dominance over `-μ`; across all `n < M ≤ z ^ 3`,
   restoring the `[z, ⌊√M⌋]` prime indicator matches `-1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n)` plus the
   exact indicator of mixed semiprimes `z ≤ q₁ ≤ ⌊√M⌋ < q₂`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

set_option autoImplicit false

/-! ## §1. Definitions and All-Roughness Full-Range Prime Minorant -/

/-- Full-range rough Buchstab prime-minorant weight on `[0, M)`: `0` if `n < 2` or `n.minFac < z`,
and otherwise `1` minus the number of distinct prime divisors of `n` in `[z, ⌊√M⌋]`. -/
def fullRangeBuchstabWeight (M z n : ℕ) : ℝ :=
  if 2 ≤ n ∧ z ≤ n.minFac then
    1 - ((n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card : ℝ)
  else 0

/-- Sub-`√M` semiprime defect predicate: `n = q₁ * q₂` for distinct primes
`z ≤ q₁ < q₂ ≤ ⌊√M⌋`. -/
def IsSubSqrtSemiprime (M z n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ z ≤ q₁ ∧ q₁ < q₂ ∧ q₂ ≤ Nat.sqrt M ∧ n = q₁ * q₂

/-- Mixed semiprime predicate across the `⌊√M⌋` boundary: `n = q₁ * q₂` for primes
`z ≤ q₁ ≤ ⌊√M⌋ < q₂`. -/
def IsMixedSemiprime (M z n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ z ≤ q₁ ∧ q₁ ≤ Nat.sqrt M ∧ Nat.sqrt M < q₂ ∧ n = q₁ * q₂

/-- Prime shell `[z, ⌊√M⌋] ∩ Primes` generating all sub-`√M` semiprime defects. -/
def subSqrtPrimeShell (M z : ℕ) : Finset ℕ :=
  (Finset.Icc z (Nat.sqrt M)).filter Nat.Prime

/-- Cardinality `P_{M, z}` of the prime shell `[z, ⌊√M⌋] ∩ Primes`. -/
def subSqrtPrimeShellCard (M z : ℕ) : ℕ :=
  (subSqrtPrimeShell M z).card

private theorem minFac_sq_le_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    n.minFac * n.minFac ≤ n := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hk1 : 1 < k := by
    rcases lt_trichotomy k 1 with hk0 | rfl | hgt
    · have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk
      omega
    · rw [mul_one] at hk
      exact False.elim (hnp (hk.symm ▸ hp))
    · exact hgt
  have hkp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hkdvd : k.minFac ∣ n := (Nat.minFac_dvd k).trans ⟨n.minFac, by rw [hk, mul_comm]⟩
  have hmin_le : n.minFac ≤ k :=
    (Nat.minFac_le_of_dvd hkp.two_le hkdvd).trans (Nat.minFac_le (by omega))
  calc
    n.minFac * n.minFac ≤ n.minFac * k := Nat.mul_le_mul_left n.minFac hmin_le
    _ = n := hk.symm

/-- **All-roughness full-range prime minorant:** for every `M, z : ℕ` (without assuming `M ≤ z ^ 3`)
and every `n < M`, `fullRangeBuchstabWeight M z n ≤ 1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n}`. -/
theorem fullRangeBuchstabWeight_le_prime_indicator {M z n : ℕ} (hnM : n < M) :
    fullRangeBuchstabWeight M z n ≤
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) := by
  unfold fullRangeBuchstabWeight
  by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hcond]
    rcases hcond with ⟨hn2, hrough⟩
    by_cases hpr : n.Prime
    · have hmin : n.minFac = n := hpr.minFac_eq
      have hzn : z ≤ n := hmin ▸ hrough
      by_cases hgt : Nat.sqrt M < n
      · rw [if_pos ⟨hpr, hgt, hzn⟩]
        have hemp :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
          obtain ⟨hdiv, hpp, _, hpD⟩ := mem_filter.mp hp
          have hpeq : p = n :=
            (Nat.prime_dvd_prime_iff_eq hpp hpr).mp (Nat.dvd_of_mem_divisors hdiv)
          omega
        rw [hemp, card_empty]
        norm_num
      · rw [if_neg (fun h => hgt h.2.1)]
        have hn_le : n ≤ Nat.sqrt M := Nat.le_of_not_lt hgt
        have hmem : n ∈ n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) :=
          mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, hpr, hzn, hn_le⟩
        have hcard : 1 ≤ (n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card :=
          Finset.card_pos.mpr ⟨n, hmem⟩
        have hcard_r :
            (1 : ℝ) ≤ ((n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card : ℝ) := by
          exact_mod_cast hcard
        linarith
    · rw [if_neg (fun h => hpr h.1)]
      have hp0 : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hp0_le : n.minFac ≤ Nat.sqrt M :=
        Nat.le_sqrt.mpr ((minFac_sq_le_of_not_prime hn2 hpr).trans hnM.le)
      have hmem : n.minFac ∈ n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩, hp0, hrough, hp0_le⟩
      have hcard : 1 ≤ (n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card :=
        Finset.card_pos.mpr ⟨n.minFac, hmem⟩
      have hcard_r :
          (1 : ℝ) ≤ ((n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card : ℝ) := by
        exact_mod_cast hcard
      linarith
  · rw [if_neg hcond]
    by_cases hgoal : n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n <;> simp [hgoal]

/-- **All-roughness weighted Goldbach minorant:** for every `M, z : ℕ` (including `z ≪ M^(1/3)`)
and every nonnegative weight `w`, the full-range rough Buchstab sum over primes `p < M` is bounded
above by the weighted Goldbach prime-pair sum. -/
theorem sum_fullRangeBuchstabWeight_le_prime_pairs (M z : ℕ) {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p) :
    ∑ p ∈ (range M).filter Nat.Prime, w p * fullRangeBuchstabWeight M z (M - p) ≤
      ∑ p ∈ (range M).filter (fun p => p.Prime ∧ (M - p).Prime), w p := by
  have hstep1 :
      ∑ p ∈ (range M).filter Nat.Prime, w p * fullRangeBuchstabWeight M z (M - p) ≤
        ∑ p ∈ (range M).filter Nat.Prime,
          w p * (if (M - p).Prime then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
    have hp_lt : p < M := mem_range.mp hpM
    have hsub_lt : M - p < M := Nat.sub_lt (by omega) hpp.pos
    have hle := fullRangeBuchstabWeight_le_prime_indicator (M := M) (z := z) hsub_lt
    have hind_le :
        (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0) ≤
          (if (M - p).Prime then (1 : ℝ) else 0) := by
      by_cases h1 : (M - p).Prime
      · by_cases h2 : Nat.sqrt M < M - p ∧ z ≤ M - p <;> simp [h1, h2]
      · simp [h1]
    exact mul_le_mul_of_nonneg_left (hle.trans hind_le) (hw p)
  refine hstep1.trans_eq ?_
  have hfilter :
      ((range M).filter Nat.Prime).filter (fun p => (M - p).Prime) =
        (range M).filter (fun p => p.Prime ∧ (M - p).Prime) := by
    ext p
    simp only [mem_filter, and_assoc]
  rw [← hfilter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hq : (M - p).Prime <;> simp [hq]

/-- Strict positivity of the weighted full-range Buchstab sum at **any** roughness `z` certifies a
Goldbach prime pair `p + q = M`. -/
theorem exists_prime_pair_of_pos_fullRangeBuchstabWeight {M z : ℕ} {w : ℕ → ℝ}
    (hw : ∀ p, 0 ≤ w p)
    (hpos : 0 < ∑ p ∈ (range M).filter Nat.Prime, w p * fullRangeBuchstabWeight M z (M - p)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M := by
  have hpos' : 0 < ∑ p ∈ (range M).filter (fun p => p.Prime ∧ (M - p).Prime), w p :=
    hpos.trans_le (sum_fullRangeBuchstabWeight_le_prime_pairs M z hw)
  have hne : ((range M).filter (fun p => p.Prime ∧ (M - p).Prime)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hpos'
    exact lt_irrefl 0 hpos'
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpM, hpp, hqp⟩ := mem_filter.mp hp
  have hlt : p < M := mem_range.mp hpM
  exact ⟨p, M - p, hpp, hqp, by omega⟩

/-! ## §2. Sub-Cubic Triprime Obstruction and Exact Cubic-Rough Full-Range Decomposition -/

private theorem prime_divisors_two_primes_iff {q₁ q₂ p : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) :
    p ∈ (q₁ * q₂).divisors ∧ p.Prime ↔ p = q₁ ∨ p = q₂ := by
  simp only [Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hp⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2)
  · rintro (rfl | rfl)
    · exact ⟨⟨dvd_mul_right q₁ q₂, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩, hq₁⟩
    · exact ⟨⟨dvd_mul_left q₂ q₁, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩, hq₂⟩

/-- **Least prime factor of an ordered prime product:** if `q₁ < q₂` are primes,
`(q₁ * q₂).minFac = q₁`. -/
theorem minFac_mul_prime_of_lt {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hlt : q₁ < q₂) :
    (q₁ * q₂).minFac = q₁ := by
  have hgt1 : 1 < q₁ * q₂ := by nlinarith [hq₁.two_le, hq₂.two_le]
  have hp_min : (q₁ * q₂).minFac.Prime := Nat.minFac_prime (by omega)
  have hle : (q₁ * q₂).minFac ≤ q₁ :=
    Nat.minFac_le_of_dvd hq₁.two_le (dvd_mul_right q₁ q₂)
  rcases (prime_divisors_two_primes_iff hq₁ hq₂).mp
      ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, by omega⟩, hp_min⟩ with h1 | h2
  · exact h1
  · omega

/-- **Sub-cubic Bertrand triprime over-subtraction obstruction:** whenever `1 ≤ z` and
`64 * z ^ 3 < M`, there exist primes `z < q₁ < q₂ < q₃ ≤ ⌊√M⌋` such that `q₁ * q₂ * q₃ < M` and
`fullRangeBuchstabWeight M z (q₁ * q₂ * q₃) = -2`. -/
theorem exists_subSqrt_triprime_buchstab_eq_neg_two {M z : ℕ}
    (hz : 1 ≤ z) (hzM : 64 * z ^ 3 < M) :
    ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧
      z < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ ≤ Nat.sqrt M ∧ q₁ * q₂ * q₃ < M ∧
      fullRangeBuchstabWeight M z (q₁ * q₂ * q₃) = -2 := by
  obtain ⟨q₁, hq₁, hzq₁, hq₁_hi⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  obtain ⟨q₂, hq₂, hq₁q₂, hq₂_hi⟩ := Nat.exists_prime_lt_and_le_two_mul q₁ hq₁.ne_zero
  obtain ⟨q₃, hq₃, hq₂q₃, hq₃_hi⟩ := Nat.exists_prime_lt_and_le_two_mul q₂ hq₂.ne_zero
  have hq₂_bound : q₂ ≤ 4 * z := by omega
  have hq₃_bound : q₃ ≤ 8 * z := by omega
  have hq₃_sq_le : q₃ * q₃ ≤ M := by
    have h1 : q₃ * q₃ ≤ (8 * z) * (8 * z) := Nat.mul_le_mul hq₃_bound hq₃_bound
    have h2 : z ^ 2 ≤ z ^ 3 := Nat.pow_le_pow_right hz (by omega)
    nlinarith
  have hq₃_sqrt : q₃ ≤ Nat.sqrt M := Nat.le_sqrt.mpr hq₃_sq_le
  have hprod_lt : q₁ * q₂ * q₃ < M := by
    have h12 : q₁ * q₂ ≤ (2 * z) * (4 * z) := Nat.mul_le_mul hq₁_hi hq₂_bound
    have h123 : q₁ * q₂ * q₃ ≤ ((2 * z) * (4 * z)) * (8 * z) := Nat.mul_le_mul h12 hq₃_bound
    nlinarith
  have hprod_ge2 : 2 ≤ q₁ * q₂ * q₃ := by
    have h12 : 4 ≤ q₁ * q₂ := Nat.mul_le_mul hq₁.two_le hq₂.two_le
    nlinarith [hq₃.two_le]
  have hmin_ge : z ≤ (q₁ * q₂ * q₃).minFac := by
    have hp : (q₁ * q₂ * q₃).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (q₁ * q₂ * q₃).minFac ∣ (q₁ * q₂) * q₃ := Nat.minFac_dvd _
    rcases hp.dvd_mul.mp hdvd with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · have heq := (Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1; omega
      · have heq := (Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2; omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hq₃).mp h3; omega
  have hval : fullRangeBuchstabWeight M z (q₁ * q₂ * q₃) = -2 := by
    unfold fullRangeBuchstabWeight
    rw [if_pos ⟨hprod_ge2, hmin_ge⟩]
    have hset :
        (q₁ * q₂ * q₃).divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) =
          insert q₁ (insert q₂ {q₃}) := by
      ext p
      simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hp, _, _⟩
        rcases hp.dvd_mul.mp hdvd with h12 | h3
        · rcases hp.dvd_mul.mp h12 with h1 | h2
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq₁).mp h1)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq₂).mp h2))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq₃).mp h3))
      · rintro (rfl | rfl | rfl)
        · refine ⟨⟨(dvd_mul_right q₁ q₂).trans (dvd_mul_right _ q₃), by omega⟩, hq₁, by omega,
            by omega⟩
        · refine ⟨⟨(dvd_mul_left q₂ q₁).trans (dvd_mul_right _ q₃), by omega⟩, hq₂, by omega,
            by omega⟩
        · refine ⟨⟨dvd_mul_left q₃ (q₁ * q₂), by omega⟩, hq₃, by omega, hq₃_sqrt⟩
    have h1_not : q₁ ∉ insert q₂ ({q₃} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h2_not : q₂ ∉ ({q₃} : Finset ℕ) := by
      simp only [mem_singleton]; omega
    rw [hset, card_insert_of_notMem h1_not, card_insert_of_notMem h2_not, card_singleton]
    norm_num
  exact ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁q₂, hq₂q₃, hq₃_sqrt, hprod_lt, hval⟩

private theorem not_subSqrtSemiprime_of_prime_mul {M z q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq12 : q₁ ≤ q₂)
    (hfail : ¬ (q₁ < q₂ ∧ q₂ ≤ Nat.sqrt M)) :
    ¬ IsSubSqrtSemiprime M z (q₁ * q₂) := by
  rintro ⟨r₁, r₂, hr₁, hr₂, _, hr12, hr2D, hmul⟩
  have hr1_eq : r₁ = q₁ ∨ r₁ = q₂ :=
    (prime_divisors_two_primes_iff hq₁ hq₂).mp
      ⟨Nat.mem_divisors.mpr ⟨⟨r₂, hmul⟩, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩, hr₁⟩
  have hr2_eq : r₂ = q₁ ∨ r₂ = q₂ :=
    (prime_divisors_two_primes_iff hq₁ hq₂).mp
      ⟨Nat.mem_divisors.mpr ⟨⟨r₁, by rw [hmul, mul_comm]⟩, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩,
        hr₂⟩
  rcases hr1_eq with rfl | rfl <;> rcases hr2_eq with rfl | rfl
  · exact lt_irrefl r₁ hr12
  · exact hfail ⟨hr12, hr2D⟩
  · omega
  · exact lt_irrefl r₂ hr12

/-- **Exact full-range cubic-rough Buchstab decomposition (`n < M ≤ z ^ 3`):**
across the entire interval `[0, M)` (with no dyadic localization and no upper bound on `z`),
`fullRangeBuchstabWeight M z n` equals `1` on primes exceeding `max ⌊√M⌋ (z - 1)`, `-1` on
sub-`√M` semiprimes `z ≤ q₁ < q₂ ≤ ⌊√M⌋`, and `0` on all prime squares, mixed semiprimes, small
primes, and smooth integers. -/
theorem fullRangeBuchstabWeight_eq {M z n : ℕ} (hnM : n < M) (hMz : M ≤ z ^ 3) :
    fullRangeBuchstabWeight M z n =
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) -
        (if IsSubSqrtSemiprime M z n then (1 : ℝ) else 0) := by
  unfold fullRangeBuchstabWeight
  by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hcond]
    rcases hcond with ⟨hn2, hrough⟩
    by_cases hprime : n.Prime
    · have hnot_semi : ¬ IsSubSqrtSemiprime M z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hprime
      rw [if_neg hnot_semi]
      have hzn : z ≤ n := hprime.minFac_eq ▸ hrough
      by_cases hgt : Nat.sqrt M < n
      · rw [if_pos ⟨hprime, hgt, hzn⟩]
        have hemp :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
          obtain ⟨hdiv, hpp, _, hpD⟩ := mem_filter.mp hp
          have hpeq := (Nat.prime_dvd_prime_iff_eq hpp hprime).mp (Nat.dvd_of_mem_divisors hdiv)
          omega
        rw [hemp, card_empty]
        norm_num
      · rw [if_neg (fun h => hgt h.2.1)]
        have hn_le : n ≤ Nat.sqrt M := Nat.le_of_not_lt hgt
        have hset :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) = {n} := by
          ext p
          simp only [mem_filter, Nat.mem_divisors, mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hpp, _, _⟩
            exact (Nat.prime_dvd_prime_iff_eq hpp hprime).mp hdvd
          · rintro rfl
            exact ⟨⟨dvd_refl n, by omega⟩, hprime, hzn, hn_le⟩
        rw [hset, card_singleton]
        norm_num
    · rw [if_neg (fun h => hprime h.1)]
      have hlt_cube : n < n.minFac ^ 3 :=
        hnM.trans_le (hMz.trans (Nat.pow_le_pow_left hrough 3))
      have hb : n.minFac ^ cardFactors n ≤ n := by
        simpa only [max_eq_right (by omega : 1 ≤ n)] using
          GaloisForLFunctions.Goldbach.minFac_pow_cardFactors_le n
      have hcf_lt3 : cardFactors n < 3 := by
        by_contra hc
        have hp := Nat.pow_le_pow_right (Nat.minFac_pos n) (by omega : 3 ≤ cardFactors n)
        exact (not_le_of_gt hlt_cube) (hp.trans hb)
      have hq1_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨q₂, hmul⟩ := Nat.minFac_dvd n
      have hq2_ne0 : q₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      have hcf_mul : cardFactors n = 1 + cardFactors q₂ := by
        rw [hmul, cardFactors_mul hq1_prime.ne_zero hq2_ne0, cardFactors_apply_prime hq1_prime]
      have hcf_q2 : cardFactors q₂ = 1 := by
        rcases (by omega : cardFactors q₂ = 0 ∨ cardFactors q₂ = 1) with h0 | h1
        · exfalso; apply hprime; rw [← cardFactors_eq_one_iff_prime, hcf_mul, h0]
        · exact h1
      have hq2_prime : q₂.Prime := cardFactors_eq_one_iff_prime.mp hcf_q2
      have hq1_le_q2 : n.minFac ≤ q₂ :=
        Nat.minFac_le_of_dvd hq2_prime.two_le ⟨n.minFac, by rw [hmul, mul_comm]⟩
      have hq1_le_D : n.minFac ≤ Nat.sqrt M :=
        Nat.le_sqrt.mpr ((minFac_sq_le_of_not_prime hn2 hprime).trans hnM.le)
      by_cases hboth : n.minFac < q₂ ∧ q₂ ≤ Nat.sqrt M
      · have hsemi : IsSubSqrtSemiprime M z n :=
          ⟨n.minFac, q₂, hq1_prime, hq2_prime, hrough, hboth.1, hboth.2, hmul⟩
        rw [if_pos hsemi]
        have hset :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) =
              {n.minFac, q₂} := by
          ext p
          rw [hmul]
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hdiv, hpp, _, _⟩
            exact (prime_divisors_two_primes_iff hq1_prime hq2_prime).mp ⟨hdiv, hpp⟩
          · rintro (rfl | rfl)
            · exact ⟨(prime_divisors_two_primes_iff hq1_prime hq2_prime).mpr (Or.inl rfl) |>.1,
                hq1_prime, hrough, hq1_le_D⟩
            · exact ⟨(prime_divisors_two_primes_iff hq1_prime hq2_prime).mpr (Or.inr rfl) |>.1,
                hq2_prime, hrough.trans hq1_le_q2, hboth.2⟩
        rw [hset, card_pair hboth.1.ne]
        norm_num
      · have hnot_semi : ¬ IsSubSqrtSemiprime M z n :=
          hmul ▸ not_subSqrtSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2 hboth
        rw [if_neg hnot_semi]
        have hset :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) = {n.minFac} := by
          ext p
          rw [hmul]
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hdiv, hpp, _, hpD⟩
            rcases (prime_divisors_two_primes_iff hq1_prime hq2_prime).mp ⟨hdiv, hpp⟩ with
              rfl | rfl
            · rfl
            · by_cases heq : n.minFac = p
              · exact heq.symm
              · exfalso
                exact hboth ⟨lt_of_le_of_ne hq1_le_q2 heq, hpD⟩
          · rintro rfl
            exact ⟨(prime_divisors_two_primes_iff hq1_prime hq2_prime).mpr (Or.inl rfl) |>.1,
              hq1_prime, hrough, hq1_le_D⟩
        rw [hset, card_singleton]
        norm_num
  · rw [if_neg hcond]
    have hnot_pr : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := by
      rintro ⟨hpr, _, hzn⟩
      exact hcond ⟨hpr.two_le, hpr.minFac_eq.symm ▸ hzn⟩
    have hnot_semi : ¬ IsSubSqrtSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq1, h12, _, rfl⟩
      have hge2 : 2 ≤ q₁ * q₂ := by nlinarith [hq₁.two_le, hq₂.two_le]
      have hmin : (q₁ * q₂).minFac = q₁ := minFac_mul_prime_of_lt hq₁ hq₂ h12
      exact hcond ⟨hge2, hmin ▸ hzq1⟩
    rw [if_neg hnot_pr, if_neg hnot_semi]
    norm_num

/-- In the standard sieve regime `z ≤ ⌊√M⌋ + 1`, `⌊√M⌋ < n` automatically implies `z ≤ n`. -/
theorem fullRangeBuchstabWeight_eq_of_le_sqrt_succ {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) (hz_hi : z ≤ Nat.sqrt M + 1) :
    fullRangeBuchstabWeight M z n =
      (if n.Prime ∧ Nat.sqrt M < n then (1 : ℝ) else 0) -
        (if IsSubSqrtSemiprime M z n then (1 : ℝ) else 0) := by
  rw [fullRangeBuchstabWeight_eq hnM hMz]
  have hiff : (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) ↔ (n.Prime ∧ Nat.sqrt M < n) :=
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by omega⟩⟩
  by_cases h : n.Prime ∧ Nat.sqrt M < n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

/-! ## §3. Exact Binomial Sub-`√M` Semiprime Bijection -/

private def orderedSubSqrtPrimePairs (M z : ℕ) : Finset (ℕ × ℕ) :=
  (subSqrtPrimeShell M z ×ˢ subSqrtPrimeShell M z).filter (fun qq => qq.1 < qq.2)

private theorem two_mul_card_orderedSubSqrtPrimePairs (M z : ℕ) :
    2 * (orderedSubSqrtPrimePairs M z).card =
      subSqrtPrimeShellCard M z * (subSqrtPrimeShellCard M z - 1) := by
  set S := subSqrtPrimeShell M z
  set P := S ×ˢ S
  have hdiag_split :
      (P.filter (fun qq : ℕ × ℕ => qq.1 = qq.2)).card +
        (P.filter (fun qq : ℕ × ℕ => ¬ qq.1 = qq.2)).card = P.card :=
    Finset.card_filter_add_card_filter_not P (fun qq => qq.1 = qq.2)
  have hdiag_card : (P.filter (fun qq : ℕ × ℕ => qq.1 = qq.2)).card = S.card := by
    calc
      (P.filter (fun qq : ℕ × ℕ => qq.1 = qq.2)).card =
          ∑ _qq ∈ P.filter (fun qq : ℕ × ℕ => qq.1 = qq.2), 1 := by simp
      _ = ∑ _q ∈ S, 1 := by
        exact Finset.sum_nbij'
          (i := fun qq : ℕ × ℕ => qq.1)
          (j := fun q : ℕ => (q, q))
          (fun qq hqq => (mem_product.mp (mem_filter.mp hqq).1).1)
          (fun q hq => mem_filter.mpr ⟨mem_product.mpr ⟨hq, hq⟩, rfl⟩)
          (fun qq hqq => Prod.ext rfl (mem_filter.mp hqq).2)
          (fun _ _ => rfl)
          (fun _ _ => rfl)
      _ = S.card := by simp
  set P_ne := P.filter (fun qq : ℕ × ℕ => ¬ qq.1 = qq.2)
  have hoff_split :
      (P_ne.filter (fun qq : ℕ × ℕ => qq.1 < qq.2)).card +
        (P_ne.filter (fun qq : ℕ × ℕ => ¬ qq.1 < qq.2)).card = P_ne.card :=
    Finset.card_filter_add_card_filter_not P_ne (fun qq => qq.1 < qq.2)
  have hlt_eq : P_ne.filter (fun qq : ℕ × ℕ => qq.1 < qq.2) = orderedSubSqrtPrimePairs M z := by
    ext ⟨a, b⟩
    simp only [P_ne, P, orderedSubSqrtPrimePairs, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hab, _⟩, hlt⟩; exact ⟨hab, hlt⟩
    · rintro ⟨hab, hlt⟩; exact ⟨⟨hab, ne_of_lt hlt⟩, hlt⟩
  have hgt_eq :
      P_ne.filter (fun qq : ℕ × ℕ => ¬ qq.1 < qq.2) =
        P.filter (fun qq : ℕ × ℕ => qq.2 < qq.1) := by
    ext ⟨a, b⟩
    simp only [P_ne, P, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨hab, hne⟩, hnlt⟩; exact ⟨hab, by omega⟩
    · rintro ⟨hab, hgt⟩; exact ⟨⟨hab, by omega⟩, by omega⟩
  have hswap_card :
      (P.filter (fun qq : ℕ × ℕ => qq.2 < qq.1)).card =
        (orderedSubSqrtPrimePairs M z).card := by
    calc
      (P.filter (fun qq : ℕ × ℕ => qq.2 < qq.1)).card =
          ∑ _qq ∈ P.filter (fun qq : ℕ × ℕ => qq.2 < qq.1), 1 := by simp
      _ = ∑ _qq ∈ orderedSubSqrtPrimePairs M z, 1 := by
        exact Finset.sum_nbij'
          (i := fun qq : ℕ × ℕ => (qq.2, qq.1))
          (j := fun qq : ℕ × ℕ => (qq.2, qq.1))
          (fun qq hqq => by
            obtain ⟨hmem, hgt⟩ := mem_filter.mp hqq
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hgt⟩)
          (fun qq hqq => by
            obtain ⟨hmem, hlt⟩ := mem_filter.mp hqq
            obtain ⟨h1, h2⟩ := mem_product.mp hmem
            exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩)
          (fun ⟨_, _⟩ _ => rfl)
          (fun ⟨_, _⟩ _ => rfl)
          (fun _ _ => rfl)
      _ = (orderedSubSqrtPrimePairs M z).card := by simp
  have hprod_card : P.card = S.card * S.card := Finset.card_product S S
  rw [hlt_eq, hgt_eq, hswap_card] at hoff_split
  rw [hdiag_card, ← hoff_split, hprod_card] at hdiag_split
  change 2 * (orderedSubSqrtPrimePairs M z).card = S.card * (S.card - 1)
  rcases S.card with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
    omega

/-- **Exact binomial sub-`√M` semiprime count:** for every `M, z : ℕ` (with no hypotheses on `M`
or `z`), `2 * #{n < M : IsSubSqrtSemiprime M z n} = P_{M, z} * (P_{M, z} - 1)` where
`P_{M, z} = subSqrtPrimeShellCard M z`. -/
theorem two_mul_card_subSqrtSemiprime_eq (M z : ℕ) :
    2 * ((range M).filter (IsSubSqrtSemiprime M z)).card =
      subSqrtPrimeShellCard M z * (subSqrtPrimeShellCard M z - 1) := by
  have hbij :
      ((range M).filter (IsSubSqrtSemiprime M z)).card =
        (orderedSubSqrtPrimePairs M z).card := by
    calc
      ((range M).filter (IsSubSqrtSemiprime M z)).card =
          ∑ _n ∈ (range M).filter (IsSubSqrtSemiprime M z), 1 := by simp
      _ = ∑ _qq ∈ orderedSubSqrtPrimePairs M z, 1 := by
        exact Finset.sum_nbij'
          (i := fun n : ℕ => (n.minFac, n / n.minFac))
          (j := fun qq : ℕ × ℕ => qq.1 * qq.2)
          (fun n hn => by
            obtain ⟨_, q₁, q₂, hq₁, hq₂, hzq₁, hlt, hq₂D, rfl⟩ := mem_filter.mp hn
            have hmin : (q₁ * q₂).minFac = q₁ := minFac_mul_prime_of_lt hq₁ hq₂ hlt
            have hdiv : q₁ * q₂ / q₁ = q₂ := Nat.mul_div_right q₂ hq₁.pos
            rw [hmin, hdiv]
            refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hlt⟩
            · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hzq₁, hlt.le.trans hq₂D⟩, hq₁⟩
            · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hzq₁.trans hlt.le, hq₂D⟩, hq₂⟩)
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hprod, hlt⟩ := mem_filter.mp hqq
            obtain ⟨h1, h2⟩ := mem_product.mp hprod
            obtain ⟨hI1, hq₁⟩ := mem_filter.mp h1
            obtain ⟨hI2, hq₂⟩ := mem_filter.mp h2
            obtain ⟨hzq₁, _⟩ := mem_Icc.mp hI1
            obtain ⟨_, hq₂D⟩ := mem_Icc.mp hI2
            have hlt_M : q₁ * q₂ < M := by
              calc
                q₁ * q₂ < (q₁ + 1) * q₂ := by nlinarith [hq₂.pos]
                _ ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul (by omega) hq₂D
                _ ≤ M := Nat.sqrt_le M
            exact mem_filter.mpr
              ⟨mem_range.mpr hlt_M, ⟨q₁, q₂, hq₁, hq₂, hzq₁, hlt, hq₂D, rfl⟩⟩)
          (fun n hn => by
            obtain ⟨_, q₁, q₂, hq₁, hq₂, _, hlt, _, rfl⟩ := mem_filter.mp hn
            have hmin : (q₁ * q₂).minFac = q₁ := minFac_mul_prime_of_lt hq₁ hq₂ hlt
            rw [hmin, Nat.mul_div_right q₂ hq₁.pos])
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hprod, hlt⟩ := mem_filter.mp hqq
            obtain ⟨h1, h2⟩ := mem_product.mp hprod
            have hq₁ : q₁.Prime := (mem_filter.mp h1).2
            have hq₂ : q₂.Prime := (mem_filter.mp h2).2
            have hmin : (q₁ * q₂).minFac = q₁ := minFac_mul_prime_of_lt hq₁ hq₂ hlt
            ext
            · exact hmin
            · rw [hmin, Nat.mul_div_right q₂ hq₁.pos])
          (fun _ _ => rfl)
      _ = (orderedSubSqrtPrimePairs M z).card := by simp
  rw [hbij, two_mul_card_orderedSubSqrtPrimePairs]

/-! ## §4. Small-Prime Self-Sifting Obstruction and Exact Möbius–Buchstab–Mixed-Semiprime Balance -/

/-- **Small-prime `[z, ⌊√M⌋]` self-sifting loss against `-μ`:** whenever `2 ≤ z` and
`4 * z ^ 2 ≤ M`, there exists a prime `q ∈ [z, ⌊√M⌋]` with `q < M` and `z ≤ q.minFac` on which
`fullRangeBuchstabWeight M z q = 0 < 1 = -(moebius q : ℝ)`. -/
theorem exists_prime_le_sqrt_buchstab_lt_neg_moebius {M z : ℕ}
    (hz : 2 ≤ z) (hzM : 4 * z ^ 2 ≤ M) :
    ∃ q : ℕ, q.Prime ∧ z ≤ q ∧ q ≤ Nat.sqrt M ∧ q < M ∧ z ≤ q.minFac ∧
      fullRangeBuchstabWeight M z q = 0 ∧ -(moebius q : ℝ) = 1 := by
  obtain ⟨q, hq, hzq, hq_hi⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  have hq_sq : q * q ≤ M := by
    have h1 : q * q ≤ (2 * z) * (2 * z) := Nat.mul_le_mul hq_hi hq_hi
    nlinarith
  have hq_sqrt : q ≤ Nat.sqrt M := Nat.le_sqrt.mpr hq_sq
  have hq_lt_M : q < M := by nlinarith
  have hmin : z ≤ q.minFac := by rw [hq.minFac_eq]; omega
  have hbuch : fullRangeBuchstabWeight M z q = 0 := by
    unfold fullRangeBuchstabWeight
    rw [if_pos ⟨hq.two_le, hmin⟩]
    have hset : q.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) = {q} := by
      ext p
      simp only [mem_filter, Nat.mem_divisors, mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hpp, _, _⟩
        exact (Nat.prime_dvd_prime_iff_eq hpp hq).mp hdvd
      · rintro rfl
        exact ⟨⟨dvd_refl q, hq.ne_zero⟩, hq, by omega, hq_sqrt⟩
    rw [hset, card_singleton]
    norm_num
  have hmoeb : -(moebius q : ℝ) = 1 := by
    rw [moebius_apply_prime hq]
    norm_num
  exact ⟨q, hq, by omega, hq_sqrt, hq_lt_M, hmin, hbuch, hmoeb⟩

private theorem not_mixedSemiprime_of_prime_mul {M z q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq12 : q₁ ≤ q₂)
    (hfail : ¬ (q₁ ≤ Nat.sqrt M ∧ Nat.sqrt M < q₂)) :
    ¬ IsMixedSemiprime M z (q₁ * q₂) := by
  rintro ⟨r₁, r₂, hr₁, hr₂, _, hr1D, hr2D, hmul⟩
  have hr1_eq : r₁ = q₁ ∨ r₁ = q₂ :=
    (prime_divisors_two_primes_iff hq₁ hq₂).mp
      ⟨Nat.mem_divisors.mpr ⟨⟨r₂, hmul⟩, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩, hr₁⟩
  have hr2_eq : r₂ = q₁ ∨ r₂ = q₂ :=
    (prime_divisors_two_primes_iff hq₁ hq₂).mp
      ⟨Nat.mem_divisors.mpr ⟨⟨r₁, by rw [hmul, mul_comm]⟩, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩,
        hr₂⟩
  rcases hr1_eq with rfl | rfl <;> rcases hr2_eq with rfl | rfl
  · omega
  · exact hfail ⟨hr1D, hr2D⟩
  · omega
  · omega

/-- **Exact full-range Möbius–Buchstab–mixed-semiprime balance (`n < M ≤ z ^ 3`):**
adding the `[z, ⌊√M⌋]` small-prime indicator to `fullRangeBuchstabWeight M z n` equals the
cubic-rough negated Möbius detector plus the exact mixed-semiprime indicator. -/
theorem fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
    {M z n : ℕ} (hnM : n < M) (hMz : M ≤ z ^ 3) :
    fullRangeBuchstabWeight M z n +
        (if n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M then (1 : ℝ) else 0) =
      (if 2 ≤ n ∧ z ≤ n.minFac then -(moebius n : ℝ) else 0) +
        (if IsMixedSemiprime M z n then (1 : ℝ) else 0) := by
  rw [fullRangeBuchstabWeight_eq hnM hMz]
  by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hcond]
    rcases hcond with ⟨hn2, hrough⟩
    by_cases hpr : n.Prime
    · have hnot_sub : ¬ IsSubSqrtSemiprime M z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
      have hnot_mix : ¬ IsMixedSemiprime M z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
      rw [if_neg hnot_sub, if_neg hnot_mix, moebius_apply_prime hpr]
      have hzn : z ≤ n := hpr.minFac_eq ▸ hrough
      by_cases hgt : Nat.sqrt M < n
      · have hnot_le : ¬ (n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M) := fun h => by omega
        rw [if_pos ⟨hpr, hgt, hzn⟩, if_neg hnot_le]
        norm_num
      · have hle : n ≤ Nat.sqrt M := Nat.le_of_not_lt hgt
        rw [if_neg (fun h => hgt h.2.1), if_pos ⟨hpr, hzn, hle⟩]
        norm_num
    · rw [if_neg (fun h => hpr h.1), if_neg (fun h => hpr h.1)]
      have hlt_cube : n < n.minFac ^ 3 :=
        hnM.trans_le (hMz.trans (Nat.pow_le_pow_left hrough 3))
      have hb : n.minFac ^ cardFactors n ≤ n := by
        simpa only [max_eq_right (by omega : 1 ≤ n)] using
          GaloisForLFunctions.Goldbach.minFac_pow_cardFactors_le n
      have hcf_lt3 : cardFactors n < 3 := by
        by_contra hc
        have hp := Nat.pow_le_pow_right (Nat.minFac_pos n) (by omega : 3 ≤ cardFactors n)
        exact (not_le_of_gt hlt_cube) (hp.trans hb)
      have hq1_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨q₂, hmul⟩ := Nat.minFac_dvd n
      have hq2_ne0 : q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hcf_mul : cardFactors n = 1 + cardFactors q₂ := by
        rw [hmul, cardFactors_mul hq1_prime.ne_zero hq2_ne0, cardFactors_apply_prime hq1_prime]
      have hcf_q2 : cardFactors q₂ = 1 := by
        rcases (by omega : cardFactors q₂ = 0 ∨ cardFactors q₂ = 1) with h0 | h1
        · exfalso; apply hpr; rw [← cardFactors_eq_one_iff_prime, hcf_mul, h0]
        · exact h1
      have hq2_prime : q₂.Prime := cardFactors_eq_one_iff_prime.mp hcf_q2
      have hq1_le_q2 : n.minFac ≤ q₂ :=
        Nat.minFac_le_of_dvd hq2_prime.two_le ⟨n.minFac, by rw [hmul, mul_comm]⟩
      have hq1_le_D : n.minFac ≤ Nat.sqrt M :=
        Nat.le_sqrt.mpr ((minFac_sq_le_of_not_prime hn2 hpr).trans hnM.le)
      by_cases heq : n.minFac = q₂
      · -- Prime square `n = q₁²`: `μ(n) = 0`, neither sub-`√M` nor mixed semiprime.
        have hdvd_sq : n.minFac * n.minFac ∣ n :=
          ⟨1, by rw [mul_one]; exact hmul.trans (congrArg (n.minFac * ·) heq.symm)⟩
        have hnsf : ¬ Squarefree n := fun hsf =>
          hq1_prime.ne_one (Nat.isUnit_iff.mp (hsf n.minFac hdvd_sq))
        have hnot_sub : ¬ IsSubSqrtSemiprime M z n :=
          hmul ▸ not_subSqrtSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2
            (fun h => heq.not_lt h.1)
        have hnot_mix : ¬ IsMixedSemiprime M z n :=
          hmul ▸ not_mixedSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2
            (fun h => by omega)
        rw [if_neg hnot_sub, if_neg hnot_mix, moebius_eq_zero_of_not_squarefree hnsf]
        norm_num
      · -- Distinct prime factors `q₁ < q₂`: `μ(q₁ q₂) = 1`.
        have hlt12 : n.minFac < q₂ := lt_of_le_of_ne hq1_le_q2 heq
        have hcop : Nat.Coprime n.minFac q₂ :=
          (hq1_prime.coprime_iff_not_dvd).mpr fun hd =>
            heq ((Nat.prime_dvd_prime_iff_eq hq1_prime hq2_prime).mp hd)
        have hmoeb : moebius n = 1 := by
          rw [hmul, isMultiplicative_moebius.map_mul_of_coprime hcop,
            moebius_apply_prime hq1_prime, moebius_apply_prime hq2_prime]
          norm_num
        rw [hmoeb]
        by_cases hq2_le : q₂ ≤ Nat.sqrt M
        · have hsub : IsSubSqrtSemiprime M z n :=
            ⟨n.minFac, q₂, hq1_prime, hq2_prime, hrough, hlt12, hq2_le, hmul⟩
          have hnot_mix : ¬ IsMixedSemiprime M z n :=
            hmul ▸ not_mixedSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2
              (fun h => by omega)
          rw [if_pos hsub, if_neg hnot_mix]
          norm_num
        · have hq2_gt : Nat.sqrt M < q₂ := Nat.lt_of_not_ge hq2_le
          have hnot_sub : ¬ IsSubSqrtSemiprime M z n :=
            hmul ▸ not_subSqrtSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2
              (fun h => hq2_le h.2)
          have hmix : IsMixedSemiprime M z n :=
            ⟨n.minFac, q₂, hq1_prime, hq2_prime, hrough, hq1_le_D, hq2_gt, hmul⟩
          rw [if_neg hnot_sub, if_pos hmix]
          norm_num
  · rw [if_neg hcond]
    have hnot_pr1 : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := fun h =>
      hcond ⟨h.1.two_le, h.1.minFac_eq.symm ▸ h.2.2⟩
    have hnot_pr2 : ¬ (n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M) := fun h =>
      hcond ⟨h.1.two_le, h.1.minFac_eq.symm ▸ h.2.1⟩
    have hnot_sub : ¬ IsSubSqrtSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq1, h12, _, rfl⟩
      exact hcond ⟨by nlinarith [hq₁.two_le, hq₂.two_le],
        (minFac_mul_prime_of_lt hq₁ hq₂ h12) ▸ hzq1⟩
    have hnot_mix : ¬ IsMixedSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq1, hq1D, hq2D, rfl⟩
      have h12 : q₁ < q₂ := lt_of_le_of_lt hq1D hq2D
      exact hcond ⟨by nlinarith [hq₁.two_le, hq₂.two_le],
        (minFac_mul_prime_of_lt hq₁ hq₂ h12) ▸ hzq1⟩
    rw [if_neg hnot_pr1, if_neg hnot_sub, if_neg hnot_pr2, if_neg hnot_mix]
    norm_num

/-- **Pointwise mixed-semiprime dominance above `⌊√M⌋`:** for every `n ∈ (⌊√M⌋, M)` with
`M ≤ z ^ 3`, `fullRangeBuchstabWeight M z n` dominates the cubic-rough negated Möbius detector
with exact nonnegative gain `1_{IsMixedSemiprime M z n}`. -/
theorem neg_moebius_le_fullRangeBuchstabWeight_of_sqrt_lt {M z n : ℕ}
    (hlo : Nat.sqrt M < n) (hnM : n < M) (hMz : M ≤ z ^ 3) :
    (if 2 ≤ n ∧ z ≤ n.minFac then -(moebius n : ℝ) else 0) ≤ fullRangeBuchstabWeight M z n := by
  have hbal := fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime hnM hMz
  have hnot_small : ¬ (n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M) := fun h => by omega
  rw [if_neg hnot_small, add_zero] at hbal
  rw [hbal]
  by_cases hmix : IsMixedSemiprime M z n <;> simp [hmix]

/-- **Weighted Goldbach comparison with `onePrimeCubicRough` (`ShortDivisorEnvelope`):**
for `2 ≤ z` and `M ≤ z ^ 3`, summing `fullRangeBuchstabWeight M z (M - p)` plus the small-prime
boundary `[z, ⌊√M⌋]` over primes `p < M` equals `ShortDivisorEnvelope`'s negated cubic-rough Möbius
sum plus the nonnegative weighted count of mixed-semiprime complements. -/
theorem neg_sum_onePrimeCubicRough_moebius_add_mixedSemiprime_eq {M z : ℕ}
    (hz : 2 ≤ z) (hMz : M ≤ z ^ 3) (w : ℕ → ℝ) :
    (∑ p ∈ (range M).filter Nat.Prime, w p * fullRangeBuchstabWeight M z (M - p)) +
      (∑ p ∈ (range M).filter (fun p => p.Prime ∧ (M - p).Prime ∧
          z ≤ M - p ∧ M - p ≤ Nat.sqrt M), w p) =
      -(∑ p ∈ onePrimeCubicRough M z, w p * (moebius (M - p) : ℝ)) +
        (∑ p ∈ (range M).filter (fun p => p.Prime ∧ IsMixedSemiprime M z (M - p)), w p) := by
  have hfilter_small :
      (range M).filter (fun p => p.Prime ∧ (M - p).Prime ∧ z ≤ M - p ∧ M - p ≤ Nat.sqrt M) =
        ((range M).filter Nat.Prime).filter
          (fun p => (M - p).Prime ∧ z ≤ M - p ∧ M - p ≤ Nat.sqrt M) := by
    ext p; simp only [mem_filter, and_assoc]
  have hfilter_mix :
      (range M).filter (fun p => p.Prime ∧ IsMixedSemiprime M z (M - p)) =
        ((range M).filter Nat.Prime).filter (fun p => IsMixedSemiprime M z (M - p)) := by
    ext p; simp only [mem_filter, and_assoc]
  have hfilter_rough :
      onePrimeCubicRough M z =
        ((range M).filter Nat.Prime).filter (fun p => 2 ≤ M - p ∧ z ≤ (M - p).minFac) := by
    ext p
    simp only [onePrimeCubicRough, mem_filter]
    constructor
    · rintro ⟨hpM, hpp, hmin⟩
      have hge2 : 2 ≤ M - p := by
        by_contra hlt2
        have h01 : M - p = 0 ∨ M - p = 1 := by omega
        rcases h01 with h0 | h1
        · have hp_lt : p < M := mem_range.mp hpM
          omega
        · rw [h1] at hmin
          have h1min : (1 : ℕ).minFac = 1 := rfl
          omega
      exact ⟨⟨hpM, hpp⟩, hge2, hmin⟩
    · rintro ⟨⟨hpM, hpp⟩, _, hmin⟩
      exact ⟨hpM, hpp, hmin⟩
  rw [hfilter_small, hfilter_mix, hfilter_rough, ← sum_neg_distrib]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
  have hp_lt : p < M := mem_range.mp hpM
  have hsub_lt : M - p < M := Nat.sub_lt (by omega) hpp.pos
  have hbal :=
    fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
      (z := z) hsub_lt hMz
  have hmul_bal := congrArg (fun x : ℝ => w p * x) hbal
  dsimp only at hmul_bal
  have hlhs :
      w p * fullRangeBuchstabWeight M z (M - p) +
        (if (M - p).Prime ∧ z ≤ M - p ∧ M - p ≤ Nat.sqrt M then w p else 0) =
      w p * (fullRangeBuchstabWeight M z (M - p) +
        (if (M - p).Prime ∧ z ≤ M - p ∧ M - p ≤ Nat.sqrt M then (1 : ℝ) else 0)) := by
    by_cases hs : (M - p).Prime ∧ z ≤ M - p ∧ M - p ≤ Nat.sqrt M <;> simp [hs, mul_add]
  have hrhs :
      (if 2 ≤ M - p ∧ z ≤ (M - p).minFac then -(w p * (moebius (M - p) : ℝ)) else 0) +
        (if IsMixedSemiprime M z (M - p) then w p else 0) =
      w p * ((if 2 ≤ M - p ∧ z ≤ (M - p).minFac then -(moebius (M - p) : ℝ) else 0) +
        (if IsMixedSemiprime M z (M - p) then (1 : ℝ) else 0)) := by
    by_cases hr : 2 ≤ M - p ∧ z ≤ (M - p).minFac <;>
      by_cases hm : IsMixedSemiprime M z (M - p) <;>
      simp [hr, hm, mul_add]
  rw [hlhs, hrhs, hmul_bal]

#print axioms fullRangeBuchstabWeight_le_prime_indicator
#print axioms sum_fullRangeBuchstabWeight_le_prime_pairs
#print axioms exists_prime_pair_of_pos_fullRangeBuchstabWeight
#print axioms minFac_mul_prime_of_lt
#print axioms exists_subSqrt_triprime_buchstab_eq_neg_two
#print axioms fullRangeBuchstabWeight_eq
#print axioms fullRangeBuchstabWeight_eq_of_le_sqrt_succ
#print axioms two_mul_card_subSqrtSemiprime_eq
#print axioms exists_prime_le_sqrt_buchstab_lt_neg_moebius
#print axioms fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
#print axioms neg_moebius_le_fullRangeBuchstabWeight_of_sqrt_lt
#print axioms neg_sum_onePrimeCubicRough_moebius_add_mixedSemiprime_eq

end GaloisForLFunctions.Goldbach.Parity
