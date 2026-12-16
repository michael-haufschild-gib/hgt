import GaloisForLFunctions.goldbach.Parity.BuchstabMoebiusDilationDuality

/-!
# Exact Cubic-Rough `μ(n) (ω(n) - 2)` Prime-Indicator Identity and Sub-/Supra-`√M` Möbius-Dilation Channel Decomposition

In `BuchstabMoebiusDilationDuality`, `1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n) * (ω_{M, z}(n) - 1)` equals
`1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n} + 1_{IsSubSqrtSemiprime M z n}` for `n < M ≤ z ^ 3`. Replacing
`ω_{M, z}(n)` by the full `z`-rough prime-divisor count `ω_z(n)` eliminates even the sub-`√M`
semiprime defect:

1. **Exact zero-defect cubic-rough prime-indicator identity (`fullRoughOmega_eq_subSqrt_add_supraSqrt`,
   `moebius_fullOmega_sub_two_eq_prime_indicator`):**
   For every `n < M ≤ z ^ 3`,
   `(if 2 ≤ n ∧ z ≤ n.minFac then μ(n) * (fullRoughOmega z n - 2) else 0) = 1_{n.Prime ∧ z ≤ n}`
   with **zero** composite error across prime squares, sub-`√M` semiprimes, and mixed semiprimes.

2. **Sub-`√M` large-prime blindness and exact semiprime counterterm evaluation
   (`weighted_subSqrtDilation_eq_zero_of_large_prime`, `moebius_subSqrtOmega_eq`):**
   Every weighted sub-`√M` divisor sum `∑_{q ∈ subSqrtPrimeShell M z, q ∣ n} c(q)` vanishes
   identically on primes `n > ⌊√M⌋`, and `1_rough * μ(n) * subSqrtOmega M z n` evaluates to
   `-1_{small prime} + 2 * 1_{IsSubSqrtSemiprime} + 1_{IsMixedSemiprime}` — showing that the
   large-prime signal inside `moebiusDilationMajorantWeight` comes 100% from `-μ(n)`.

3. **Supra-`√M` cofactor dichotomy and tautological singleton collapse
   (`supraSqrt_divisor_quotient_eq_one_or_subSqrtPrime`, `moebius_supraSqrtOmega_eq`):**
   Every `z`-rough multiple `n = q * s < M ≤ z ^ 3` of a prime `q > ⌊√M⌋` has `s = 1` (`n = q` is
   a large prime) or `s ∈ subSqrtPrimeShell M z` (`n = s * q` is a mixed semiprime), so
   `1_rough * μ(n) * supraSqrtOmega M z n = -1_{large prime} + 1_{IsMixedSemiprime}`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

set_option autoImplicit false

/-! ## §1. Full and Supra-`√M` Prime-Divisor Counts and Shell Partition -/

/-- Number of distinct prime divisors `p ≥ z` of `n`. -/
def fullRoughOmega (z n : ℕ) : ℕ :=
  (n.divisors.filter (fun p => p.Prime ∧ z ≤ p)).card

/-- Number of distinct prime divisors `p ≥ z` of `n` strictly exceeding `⌊√M⌋`. -/
def supraSqrtOmega (M z n : ℕ) : ℕ :=
  (n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p)).card

/-- Orthogonal partition `fullRoughOmega z n = subSqrtOmega M z n + supraSqrtOmega M z n`. -/
theorem fullRoughOmega_eq_subSqrt_add_supraSqrt (M z n : ℕ) :
    fullRoughOmega z n = subSqrtOmega M z n + supraSqrtOmega M z n := by
  let S := n.divisors.filter (fun p => p.Prime ∧ z ≤ p)
  have h1 : S.filter (fun p => p ≤ Nat.sqrt M) =
      n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M) := by
    ext p; simp only [S, mem_filter, and_assoc]
  have h2 : S.filter (fun p => ¬ p ≤ Nat.sqrt M) =
      n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p) := by
    ext p; simp only [S, mem_filter, not_le, and_assoc]
  have hpart := Finset.card_filter_add_card_filter_not S (fun p => p ≤ Nat.sqrt M)
  rw [h1, h2] at hpart
  exact hpart.symm

/-! ## §2. Sub-`√M` Large-Prime Annihilation & Exact Channel Formula -/

/-- Every weighted sub-`√M` prime-dilation divisor sum vanishes identically on primes `n > ⌊√M⌋`. -/
theorem weighted_subSqrtDilation_eq_zero_of_large_prime {M z n : ℕ}
    (hn : n.Prime) (hgt : Nat.sqrt M < n) (c : ℕ → ℝ) :
    ∑ q ∈ (subSqrtPrimeShell M z).filter (fun q => q ∣ n), c q = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨hq_sh, hqdvd⟩ := mem_filter.mp hq
  obtain ⟨hq_Icc, hq_pr⟩ := mem_filter.mp hq_sh
  have hq_le : q ≤ Nat.sqrt M := (mem_Icc.mp hq_Icc).2
  have heq : q = n := (Nat.prime_dvd_prime_iff_eq hq_pr hn).mp hqdvd
  omega

/-- **Exact evaluation of the sub-`√M` Möbius-dilation channel (`n < M ≤ z ^ 3`):**
`1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n) * subSqrtOmega M z n` vanishes on all primes `n > ⌊√M⌋`, takes `-1`
on small primes in `[z, ⌊√M⌋]`, `+2` on sub-`√M` semiprimes, and `+1` on mixed semiprimes. -/
theorem moebius_subSqrtOmega_eq {M z n : ℕ} (hnM : n < M) (hMz : M ≤ z ^ 3) :
    (if 2 ≤ n ∧ z ≤ n.minFac then (moebius n : ℝ) * (subSqrtOmega M z n : ℝ) else 0) =
      -(if n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M then (1 : ℝ) else 0) +
        2 * (if IsSubSqrtSemiprime M z n then (1 : ℝ) else 0) +
        (if IsMixedSemiprime M z n then (1 : ℝ) else 0) := by
  have hdil := moebius_subSqrtOmega_sub_one_eq (z := z) hnM hMz
  have hbal := fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
    (z := z) hnM hMz
  have hbuch := fullRangeBuchstabWeight_eq (z := z) hnM hMz
  have hsplit :
      (if 2 ≤ n ∧ z ≤ n.minFac then (moebius n : ℝ) * (subSqrtOmega M z n : ℝ) else 0) =
        moebiusDilationMajorantWeight M z n -
          (if 2 ≤ n ∧ z ≤ n.minFac then -(moebius n : ℝ) else 0) := by
    unfold moebiusDilationMajorantWeight
    by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
    · rw [if_pos hcond, if_pos hcond, if_pos hcond]; ring
    · rw [if_neg hcond, if_neg hcond, if_neg hcond]; ring
  have hneg_mu :
      (if 2 ≤ n ∧ z ≤ n.minFac then -(moebius n : ℝ) else 0) =
        (if 2 ≤ n ∧ z ≤ n.minFac then (1 : ℝ) else 0) * (-(moebius n : ℝ)) := by
    split_ifs <;> ring
  rw [hneg_mu] at hsplit
  linarith only [hsplit, hdil, hbal, hbuch]

/-! ## §3. Supra-`√M` Cofactor Dichotomy, Tautological Channel Evaluation, and `μ(n) (ω_z(n) - 2)` -/

/-- **Supra-`√M` cofactor classification (`2 ≤ n < M ≤ z ^ 3`, `z ≤ n.minFac`):**
whenever a prime `q > ⌊√M⌋` divides `n`, its cofactor `s = n / q` is either `1` (`n = q` is a large
prime) or lies in `subSqrtPrimeShell M z` (`n = s * q` is a mixed semiprime). -/
theorem supraSqrt_divisor_quotient_eq_one_or_subSqrtPrime {M z n q : ℕ}
    (hn2 : 2 ≤ n) (hnM : n < M) (hMz : M ≤ z ^ 3) (hrough : z ≤ n.minFac)
    (hq : q.Prime) (hqD : Nat.sqrt M < q) (hqn : q ∣ n) :
    n / q = 1 ∨ n / q ∈ subSqrtPrimeShell M z := by
  set s : ℕ := n / q
  have hmul : q * s = n := Nat.mul_div_cancel' hqn
  have hs_pos : 0 < s := by
    by_contra hs0
    have h0 : s = 0 := by omega
    rw [h0, mul_zero] at hmul
    omega
  rcases eq_or_lt_of_le (by omega : 1 ≤ s) with hs1 | hs2
  · exact Or.inl hs1.symm
  · right
    have hzq : z ≤ q := hrough.trans (Nat.minFac_le_of_dvd hq.two_le hqn)
    have hzs : z ≤ s.minFac := by
      have hsp : s.minFac.Prime := Nat.minFac_prime (by omega)
      have hsdvd : s.minFac ∣ n := (Nat.minFac_dvd s).trans ⟨q, by rw [← hmul, mul_comm]⟩
      exact hrough.trans (Nat.minFac_le_of_dvd hsp.two_le hsdvd)
    have hs_pr : s.Prime :=
      (prime_of_rough_dilation_cofactor_lt_cube hzq (by omega) hzs (hmul.symm ▸ hnM) hMz).1
    have hzs_val : z ≤ s := hs_pr.minFac_eq ▸ hzs
    have hs_le_D : s ≤ Nat.sqrt M := by
      by_contra hgt
      have h1 : Nat.sqrt M + 1 ≤ q := by omega
      have h2 : Nat.sqrt M + 1 ≤ s := by omega
      have hprod : (Nat.sqrt M + 1) * (Nat.sqrt M + 1) ≤ q * s := Nat.mul_le_mul h1 h2
      have hM_lt : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hzs_val, hs_le_D⟩, hs_pr⟩

/-- **Exact evaluation of the supra-`√M` Möbius-dilation channel (`n < M ≤ z ^ 3`):**
`1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n) * supraSqrtOmega M z n` equals
`-1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n} + 1_{IsMixedSemiprime M z n}`. -/
theorem moebius_supraSqrtOmega_eq {M z n : ℕ} (hnM : n < M) (hMz : M ≤ z ^ 3) :
    (if 2 ≤ n ∧ z ≤ n.minFac then (moebius n : ℝ) * (supraSqrtOmega M z n : ℝ) else 0) =
      -(if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) +
        (if IsMixedSemiprime M z n then (1 : ℝ) else 0) := by
  by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hcond]
    rcases hcond with ⟨hn2, hrough⟩
    by_cases hpr : n.Prime
    · have hnot_mix : ¬ IsMixedSemiprime M z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
      rw [if_neg hnot_mix, add_zero, moebius_apply_prime hpr]
      have hzn : z ≤ n := hpr.minFac_eq ▸ hrough
      by_cases hgt : Nat.sqrt M < n
      · rw [if_pos ⟨hpr, hgt, hzn⟩]
        have hset : n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p) = {n} := by
          ext p
          simp only [mem_filter, Nat.mem_divisors, mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hpp, _, _⟩
            exact (Nat.prime_dvd_prime_iff_eq hpp hpr).mp hdvd
          · rintro rfl
            exact ⟨⟨dvd_refl n, by omega⟩, hpr, hzn, hgt⟩
        unfold supraSqrtOmega
        rw [hset, card_singleton]
        push_cast; ring
      · rw [if_neg (fun h => hgt h.2.1)]
        have hemp : n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
          obtain ⟨hdiv, hpp, _, hpD⟩ := mem_filter.mp hp
          have heq : p = n :=
            (Nat.prime_dvd_prime_iff_eq hpp hpr).mp (Nat.dvd_of_mem_divisors hdiv)
          omega
        unfold supraSqrtOmega
        rw [hemp, card_empty]
        push_cast; ring
    · rw [if_neg (fun h => hpr h.1), neg_zero, zero_add]
      -- Composite `z`-rough `n < M ≤ z ^ 3`: either `IsMixedSemiprime` (unique supra-`√M` prime
      -- divisor, `μ(n) = 1`) or no supra-`√M` prime divisor exists!
      by_cases hmix : IsMixedSemiprime M z n
      · rw [if_pos hmix]
        obtain ⟨q₁, q₂, hq₁, hq₂, hzq₁, hq₁D, hDq₂, hmul⟩ := hmix
        have hcop : Nat.Coprime q₁ q₂ :=
          hq₁.coprime_iff_not_dvd.mpr fun hd => by
            have heq := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hd
            omega
        have hmu : moebius n = 1 := by
          rw [hmul, isMultiplicative_moebius.map_mul_of_coprime hcop,
            moebius_apply_prime hq₁, moebius_apply_prime hq₂]
          norm_num
        have hset : n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p) = {q₂} := by
          ext p
          simp only [mem_filter, Nat.mem_divisors, mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hpp, _, hpD⟩
            rw [hmul] at hdvd
            rcases hpp.dvd_mul.mp hdvd with h1 | h2
            · have heq := (Nat.prime_dvd_prime_iff_eq hpp hq₁).mp h1
              omega
            · exact (Nat.prime_dvd_prime_iff_eq hpp hq₂).mp h2
          · rintro rfl
            exact ⟨⟨hmul ▸ dvd_mul_left q₂ q₁, by omega⟩, hq₂,
              hzq₁.trans (hq₁D.trans hDq₂.le), hDq₂⟩
        unfold supraSqrtOmega
        rw [hmu, hset, card_singleton]
        push_cast; ring
      · rw [if_neg hmix]
        have hemp : n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ Nat.sqrt M < p) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
          obtain ⟨hdiv, hqp, _, hqD⟩ := mem_filter.mp hq
          have hqn : q ∣ n := Nat.dvd_of_mem_divisors hdiv
          rcases supraSqrt_divisor_quotient_eq_one_or_subSqrtPrime
              hn2 hnM hMz hrough hqp hqD hqn with hs1 | hsh
          · have hmul := Nat.mul_div_cancel' hqn
            rw [hs1, mul_one] at hmul
            exact hpr (hmul ▸ hqp)
          · obtain ⟨hI, hs_pr⟩ := mem_filter.mp hsh
            obtain ⟨hzs, hsD⟩ := mem_Icc.mp hI
            have hmul := (Nat.mul_div_cancel' hqn).symm
            rw [mul_comm] at hmul
            exact hmix ⟨n / q, q, hs_pr, hqp, hzs, hsD, hqD, hmul⟩
        unfold supraSqrtOmega
        rw [hemp, card_empty]
        push_cast; ring
  · rw [if_neg hcond]
    have hnot_pr : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := fun h =>
      hcond ⟨h.1.two_le, h.1.minFac_eq.symm ▸ h.2.2⟩
    have hnot_mix : ¬ IsMixedSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq₁, hq₁D, hDq₂, rfl⟩
      exact hcond ⟨by nlinarith [hq₁.two_le, hq₂.two_le],
        (minFac_mul_prime_of_lt hq₁ hq₂ (lt_of_le_of_lt hq₁D hDq₂)) ▸ hzq₁⟩
    rw [if_neg hnot_pr, if_neg hnot_mix]
    norm_num

/-- **Exact zero-defect cubic-rough `μ(n) * (fullRoughOmega z n - 2)` prime-indicator identity:**
for every `n < M ≤ z ^ 3`, `1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n) * (fullRoughOmega z n - 2)` equals
`1_{n.Prime ∧ z ≤ n}` identically across all primes and composites below `M`. -/
theorem moebius_fullOmega_sub_two_eq_prime_indicator {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    (if 2 ≤ n ∧ z ≤ n.minFac then
      (moebius n : ℝ) * ((fullRoughOmega z n : ℝ) - 2)
    else 0) =
      (if n.Prime ∧ z ≤ n then (1 : ℝ) else 0) := by
  have hsub := moebius_subSqrtOmega_eq (z := z) hnM hMz
  have hsup := moebius_supraSqrtOmega_eq (z := z) hnM hMz
  have hbal := fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
    (z := z) hnM hMz
  have hbuch := fullRangeBuchstabWeight_eq (z := z) hnM hMz
  have hpart : (fullRoughOmega z n : ℝ) = (subSqrtOmega M z n : ℝ) + (supraSqrtOmega M z n : ℝ) := by
    exact_mod_cast fullRoughOmega_eq_subSqrt_add_supraSqrt M z n
  have hlin :
      (if 2 ≤ n ∧ z ≤ n.minFac then
        (moebius n : ℝ) * ((fullRoughOmega z n : ℝ) - 2)
      else 0) =
        (if 2 ≤ n ∧ z ≤ n.minFac then (moebius n : ℝ) * (subSqrtOmega M z n : ℝ) else 0) +
        (if 2 ≤ n ∧ z ≤ n.minFac then (moebius n : ℝ) * (supraSqrtOmega M z n : ℝ) else 0) +
        2 * ((if 2 ≤ n ∧ z ≤ n.minFac then (1 : ℝ) else 0) * (-(moebius n : ℝ))) := by
    rw [hpart]
    by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
    · rw [if_pos hcond, if_pos hcond, if_pos hcond, if_pos hcond]; ring
    · rw [if_neg hcond, if_neg hcond, if_neg hcond, if_neg hcond]; ring
  have hpr_split :
      (if n.Prime ∧ z ≤ n then (1 : ℝ) else 0) =
        (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) +
          (if n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M then (1 : ℝ) else 0) := by
    by_cases hpr : n.Prime ∧ z ≤ n
    · rcases hpr with ⟨hp, hzn⟩
      by_cases hgt : Nat.sqrt M < n
      · have hnot_le : ¬ n ≤ Nat.sqrt M := not_le_of_gt hgt
        rw [if_pos ⟨hp, hzn⟩, if_pos ⟨hp, hgt, hzn⟩, if_neg (fun h => hnot_le h.2.2), add_zero]
      · have hle : n ≤ Nat.sqrt M := Nat.le_of_not_lt hgt
        rw [if_pos ⟨hp, hzn⟩, if_neg (fun h => hgt h.2.1), if_pos ⟨hp, hzn, hle⟩, zero_add]
    · rw [if_neg hpr,
        if_neg (fun h => hpr ⟨h.1, h.2.2⟩),
        if_neg (fun h => hpr ⟨h.1, h.2.1⟩), add_zero]
  linarith only [hlin, hsub, hsup, hbal, hbuch, hpr_split]

#print axioms fullRoughOmega_eq_subSqrt_add_supraSqrt
#print axioms weighted_subSqrtDilation_eq_zero_of_large_prime
#print axioms moebius_subSqrtOmega_eq
#print axioms supraSqrt_divisor_quotient_eq_one_or_subSqrtPrime
#print axioms moebius_supraSqrtOmega_eq
#print axioms moebius_fullOmega_sub_two_eq_prime_indicator

end GaloisForLFunctions.Goldbach.Parity
