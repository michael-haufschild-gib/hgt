import GaloisForLFunctions.goldbach.Parity.FullRangeBuchstabAndMixedSemiprimeDominance

/-!
# Exact `PAR × DIL` Buchstab–Möbius-Dilation Defect Duality, `50–50` Prime-Indicator Reconstruction, and Sub-`√M` Semiprime Annihilation

Connecting `Route PAR` (`FullRangeBuchstabAndMixedSemiprimeDominance`) with `Route DIL`'s
prime-dilation observable `μ(n) * ω_{S_{M, z}}(n)` across the shell
`S_{M, z} = [z, ⌊√M⌋] ∩ Primes` reveals an exact duality in the cubic-rough regime `n < M ≤ z ^ 3`:

1. **Automatic primality of `z`-rough prime-dilation cofactors below `z ^ 3`
   (`prime_of_rough_dilation_cofactor_lt_cube`):**
   Whenever `q ≥ z`, `s ≥ 2`, `z ≤ s.minFac`, and `q * s < M ≤ z ^ 3`, `s` is automatically prime
   (`s.Prime`) with `μ(s) = -1`, ruling out internal Möbius sign cancellation among composite
   dilation cofactors.

2. **Exact `PAR × DIL` defect duality and `50–50` composite-free prime-indicator identity
   (`moebius_subSqrtOmega_sub_one_eq`,
   `prime_indicator_eq_half_buchstab_add_moebius_omega`,
   `exists_prime_pair_of_pos_buchstab_add_moebius_omega`):**
   For every `n < M ≤ z ^ 3`, `fullRangeBuchstabWeight M z n` has defect
   `-1_{IsSubSqrtSemiprime M z n}`, whereas `1_{2 ≤ n ∧ z ≤ n.minFac} * μ(n) * (ω_{M, z}(n) - 1)`
   has the exact opposite defect `+1_{IsSubSqrtSemiprime M z n}`. Their `50–50` average equals
   `1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n}` pointwise with **zero** composite error, so strict positivity of
   the sum of the `PAR` Buchstab functional and the `DIL` Möbius-dilation functional certifies a
   Goldbach prime pair `p + q = M`.

3. **Sub-`√M`-semiprime annihilation and halved mixed-semiprime minorant
   (`half_moebius_omega_sub_two_eq`, `halfDilationMinorant_le_prime_indicator`):**
   Weighting `-μ(n)` by `(2 - ω_{M, z}(n)) / 2` on `z`-rough integers `n ∈ [2, M)` (`M ≤ z ^ 3`)
   annihilates every sub-`√M` semiprime and every prime square identically while cutting the
   mixed-semiprime penalty of `-μ(n)` in half (from `-1` to `-1 / 2`).
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

set_option autoImplicit false

/-! ## §1. Shell Prime-Divisor Count and Automatic Prime-Cofactor Collapse -/

/-- Number of distinct prime divisors of `n` in the shell `[z, ⌊√M⌋]`. -/
def subSqrtOmega (M z n : ℕ) : ℕ :=
  (n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt M)).card

/-- Unfolded relation `fullRangeBuchstabWeight M z n = 1 - subSqrtOmega M z n` on `z`-rough `n ≥ 2`. -/
theorem fullRangeBuchstabWeight_eq_one_sub_subSqrtOmega {M z n : ℕ}
    (hn2 : 2 ≤ n) (hrough : z ≤ n.minFac) :
    fullRangeBuchstabWeight M z n = 1 - (subSqrtOmega M z n : ℝ) := by
  unfold fullRangeBuchstabWeight subSqrtOmega
  rw [if_pos ⟨hn2, hrough⟩]

private theorem minFac_sq_le_of_not_prime_aux {s : ℕ} (hs2 : 2 ≤ s) (hnp : ¬ s.Prime) :
    s.minFac * s.minFac ≤ s := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd s
  have hp : s.minFac.Prime := Nat.minFac_prime (by omega)
  have hk1 : 1 < k := by
    rcases lt_trichotomy k 1 with hk0 | rfl | hgt
    · have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk; omega
    · rw [mul_one] at hk
      exact False.elim (hnp (hk.symm ▸ hp))
    · exact hgt
  have hkp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hkdvd : k.minFac ∣ s := (Nat.minFac_dvd k).trans ⟨s.minFac, by rw [hk, mul_comm]⟩
  have hmin_le : s.minFac ≤ k :=
    (Nat.minFac_le_of_dvd hkp.two_le hkdvd).trans (Nat.minFac_le (by omega))
  calc
    s.minFac * s.minFac ≤ s.minFac * k := Nat.mul_le_mul_left s.minFac hmin_le
    _ = s := hk.symm

/-- **Automatic primality of `z`-rough prime-dilation cofactors below `z ^ 3`:**
whenever `z ≤ q`, `2 ≤ s`, `z ≤ s.minFac`, and `q * s < M ≤ z ^ 3`, `s` is prime and `μ(s) = -1`. -/
theorem prime_of_rough_dilation_cofactor_lt_cube {M z q s : ℕ}
    (hzq : z ≤ q) (hs2 : 2 ≤ s) (hrough : z ≤ s.minFac)
    (hqs : q * s < M) (hMz : M ≤ z ^ 3) :
    s.Prime ∧ moebius s = -1 := by
  have hs_pr : s.Prime := by
    by_contra hnp
    have hsq : z * z ≤ s :=
      (Nat.mul_le_mul hrough hrough).trans (minFac_sq_le_of_not_prime_aux hs2 hnp)
    have hcube : z ^ 3 ≤ q * s := by
      calc
        z ^ 3 = z * (z * z) := by ring
        _ ≤ q * s := Nat.mul_le_mul hzq hsq
    omega
  exact ⟨hs_pr, moebius_apply_prime hs_pr⟩

/-! ## §2. Exact `PAR × DIL` Defect Duality & `50–50` Prime-Indicator Reconstruction -/

/-- `Route DIL` Möbius-dilation majorant observable on `z`-rough integers:
`μ(n) * (subSqrtOmega M z n - 1)` when `2 ≤ n` and `z ≤ n.minFac`, and `0` otherwise. -/
def moebiusDilationMajorantWeight (M z n : ℕ) : ℝ :=
  if 2 ≤ n ∧ z ≤ n.minFac then
    (moebius n : ℝ) * ((subSqrtOmega M z n : ℝ) - 1)
  else 0

/-- **Exact `Route DIL` evaluation (`n < M ≤ z ^ 3`):**
`moebiusDilationMajorantWeight M z n` equals `1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n} + 1_{IsSubSqrtSemiprime M z n}`,
carrying the exact opposite `+1` sub-`√M` semiprime defect to `fullRangeBuchstabWeight M z n`. -/
theorem moebius_subSqrtOmega_sub_one_eq {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    moebiusDilationMajorantWeight M z n =
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) +
        (if IsSubSqrtSemiprime M z n then (1 : ℝ) else 0) := by
  have hbuch := fullRangeBuchstabWeight_eq (z := z) hnM hMz
  unfold moebiusDilationMajorantWeight
  by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hcond]
    rcases hcond with ⟨hn2, hrough⟩
    rw [fullRangeBuchstabWeight_eq_one_sub_subSqrtOmega hn2 hrough] at hbuch
    by_cases hpr : n.Prime
    · have hnot_semi : ¬ IsSubSqrtSemiprime M z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
      rw [if_neg hnot_semi] at hbuch ⊢
      rw [moebius_apply_prime hpr]
      push_cast
      linarith only [hbuch]
    · rw [if_neg (fun h => hpr h.1)] at hbuch ⊢
      -- For composite `n ∈ [2, M)` with `z ≤ n.minFac` and `M ≤ z ^ 3`, `n = q₁ * q₂`.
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
      by_cases heq : n.minFac = q₂
      · -- Prime square `n = q₁²`: `μ(n) = 0` and `¬ IsSubSqrtSemiprime M z n`.
        have hdvd_sq : n.minFac * n.minFac ∣ n :=
          ⟨1, by rw [mul_one]; exact hmul.trans (congrArg (n.minFac * ·) heq.symm)⟩
        have hnsf : ¬ Squarefree n := fun hsf =>
          hq1_prime.ne_one (Nat.isUnit_iff.mp (hsf n.minFac hdvd_sq))
        rw [moebius_eq_zero_of_not_squarefree hnsf]
        have hnot_semi : ¬ IsSubSqrtSemiprime M z n := by
          intro hs
          rw [if_pos hs] at hbuch
          -- If `n = q₁²`, `subSqrtOmega M z n ≤ 1` cannot equal `2`.
          obtain ⟨r₁, r₂, hr₁, hr₂, _, hrlt, _, hrmul⟩ := hs
          have hmin_r : n.minFac = r₁ := hrmul ▸ minFac_mul_prime_of_lt hr₁ hr₂ hrlt
          have hmul_eq : r₁ * q₂ = r₁ * r₂ := by
            calc
              r₁ * q₂ = n.minFac * q₂ := by rw [hmin_r]
              _ = n := hmul.symm
              _ = r₁ * r₂ := hrmul
          have hq2_eq : q₂ = r₂ := Nat.eq_of_mul_eq_mul_left hr₁.pos hmul_eq
          omega
        rw [if_neg hnot_semi]
        norm_num
      · -- Distinct primes `q₁ ≠ q₂`: `μ(n) = 1`.
        have hcop : Nat.Coprime n.minFac q₂ :=
          (hq1_prime.coprime_iff_not_dvd).mpr fun hd =>
            heq ((Nat.prime_dvd_prime_iff_eq hq1_prime hq2_prime).mp hd)
        have hmoeb : moebius n = 1 := by
          rw [hmul, isMultiplicative_moebius.map_mul_of_coprime hcop,
            moebius_apply_prime hq1_prime, moebius_apply_prime hq2_prime]
          norm_num
        rw [hmoeb]
        push_cast
        linarith only [hbuch]
  · rw [if_neg hcond]
    have hnot_pr : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := fun h =>
      hcond ⟨h.1.two_le, h.1.minFac_eq.symm ▸ h.2.2⟩
    have hnot_semi : ¬ IsSubSqrtSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq1, hlt, _, rfl⟩
      exact hcond ⟨by nlinarith [hq₁.two_le, hq₂.two_le],
        (minFac_mul_prime_of_lt hq₁ hq₂ hlt) ▸ hzq1⟩
    rw [if_neg hnot_pr, if_neg hnot_semi]
    norm_num

/-- **Exact `50–50` composite-free prime-indicator reconstruction (`n < M ≤ z ^ 3`):**
averaging `fullRangeBuchstabWeight M z n` (`Route PAR`) and `moebiusDilationMajorantWeight M z n`
(`Route DIL`) cancels all composite terms identically and recovers `1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n}`. -/
theorem prime_indicator_eq_half_buchstab_add_moebius_omega {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * fullRangeBuchstabWeight M z n +
        (1 / 2 : ℝ) * moebiusDilationMajorantWeight M z n := by
  rw [fullRangeBuchstabWeight_eq hnM hMz, moebius_subSqrtOmega_sub_one_eq hnM hMz]
  ring

/-- **Joint `PAR × DIL` Goldbach representation criterion (`M ≤ z ^ 3`):**
for any nonnegative weight `w : ℕ → ℝ`, strict positivity of the combined `PAR` Buchstab + `DIL`
Möbius-dilation sum certifies a Goldbach prime pair `p + q = M`. -/
theorem exists_prime_pair_of_pos_buchstab_add_moebius_omega {M z : ℕ}
    (hMz : M ≤ z ^ 3) {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hpos : 0 < ∑ p ∈ (range M).filter Nat.Prime,
      w p * (fullRangeBuchstabWeight M z (M - p) + moebiusDilationMajorantWeight M z (M - p))) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M := by
  have heq_sum :
      ∑ p ∈ (range M).filter Nat.Prime,
          w p * (fullRangeBuchstabWeight M z (M - p) + moebiusDilationMajorantWeight M z (M - p)) =
        2 * ∑ p ∈ (range M).filter Nat.Prime,
          w p * (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
    have hp_lt : p < M := mem_range.mp hpM
    have hnM : M - p < M := Nat.sub_lt (by omega) hpp.pos
    rw [prime_indicator_eq_half_buchstab_add_moebius_omega hnM hMz]
    ring
  rw [heq_sum] at hpos
  have hpos_ind :
      0 < ∑ p ∈ (range M).filter Nat.Prime,
        w p * (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0) := by
    linarith only [hpos]
  obtain ⟨p, hp, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_ind.ne'
  obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
  have hp_lt : p < M := mem_range.mp hpM
  have hq : (M - p).Prime := by
    by_contra hnq
    have hnot : ¬ ((M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p) := fun h => hnq h.1
    rw [if_neg hnot, mul_zero] at hterm_ne
    exact hterm_ne rfl
  exact ⟨p, M - p, hpp, hq, by omega⟩

/-! ## §3. Sub-`√M`-Semiprime Annihilation and Halved Mixed-Semiprime Minorant -/

/-- Half-dilation prime minorant `((-(μ n)) * (2 - ω_{M, z}(n))) / 2` on `z`-rough `n ≥ 2`. -/
def halfDilationMinorantWeight (M z n : ℕ) : ℝ :=
  if 2 ≤ n ∧ z ≤ n.minFac then
    (1 / 2 : ℝ) * (-(moebius n : ℝ)) * (2 - (subSqrtOmega M z n : ℝ))
  else 0

/-- **Exact evaluation of `halfDilationMinorantWeight` (`n < M ≤ z ^ 3`):**
sub-`√M` semiprimes and prime squares vanish identically, large primes take value `1`, small primes
in `[z, ⌊√M⌋]` take value `1 / 2`, and mixed semiprimes take value `-1 / 2`. -/
theorem half_moebius_omega_sub_two_eq {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    halfDilationMinorantWeight M z n =
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) +
        (1 / 2 : ℝ) * (if n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if IsMixedSemiprime M z n then (1 : ℝ) else 0) := by
  have hbal := fullRangeBuchstabWeight_add_smallPrime_eq_neg_moebius_add_mixedSemiprime
    (z := z) hnM hMz
  have hdil := moebius_subSqrtOmega_sub_one_eq (z := z) hnM hMz
  have hbuch := fullRangeBuchstabWeight_eq (z := z) hnM hMz
  have hlin :
      halfDilationMinorantWeight M z n =
        (1 / 2 : ℝ) * (if 2 ≤ n ∧ z ≤ n.minFac then -(moebius n : ℝ) else 0) +
          (1 / 2 : ℝ) * moebiusDilationMajorantWeight M z n := by
    unfold halfDilationMinorantWeight moebiusDilationMajorantWeight
    by_cases hcond : 2 ≤ n ∧ z ≤ n.minFac
    · rw [if_pos hcond, if_pos hcond, if_pos hcond]; ring
    · rw [if_neg hcond, if_neg hcond, if_neg hcond]; ring
  rw [hlin, hdil]
  linarith only [hbal, hbuch]

/-- **One-sided prime-minorant bound for `halfDilationMinorantWeight` (`n < M ≤ z ^ 3`):**
`halfDilationMinorantWeight M z n ≤ 1_{n.Prime}` for every `n < M`. -/
theorem halfDilationMinorant_le_prime_indicator {M z n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    halfDilationMinorantWeight M z n ≤ (if n.Prime then (1 : ℝ) else 0) := by
  rw [half_moebius_omega_sub_two_eq hnM hMz]
  by_cases hpr : n.Prime
  · rw [if_pos hpr]
    have hnot_mix : ¬ IsMixedSemiprime M z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
      exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
    rw [if_neg hnot_mix]
    by_cases hgt : Nat.sqrt M < n
    · have hnot_le : ¬ (n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M) := fun h => by omega
      rw [if_neg hnot_le]
      by_cases hzn : z ≤ n
      · rw [if_pos ⟨hpr, hgt, hzn⟩]; norm_num
      · rw [if_neg (fun h => hzn h.2.2)]; norm_num
    · rw [if_neg (fun h => hgt h.2.1)]
      by_cases hsmall : n.Prime ∧ z ≤ n ∧ n ≤ Nat.sqrt M
      · rw [if_pos hsmall]; norm_num
      · rw [if_neg hsmall]; norm_num
  · rw [if_neg hpr, if_neg (fun h => hpr h.1), if_neg (fun h => hpr h.1)]
    by_cases hmix : IsMixedSemiprime M z n <;> simp [hmix]

#print axioms prime_of_rough_dilation_cofactor_lt_cube
#print axioms moebius_subSqrtOmega_sub_one_eq
#print axioms prime_indicator_eq_half_buchstab_add_moebius_omega
#print axioms exists_prime_pair_of_pos_buchstab_add_moebius_omega
#print axioms half_moebius_omega_sub_two_eq
#print axioms halfDilationMinorant_le_prime_indicator

end GaloisForLFunctions.Goldbach.Parity
