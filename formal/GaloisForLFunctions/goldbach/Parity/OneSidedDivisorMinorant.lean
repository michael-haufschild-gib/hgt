import GaloisForLFunctions.goldbach.Parity.ShortDivisorEnvelope

/-!
# Square-root threshold for one-sided divisor minorants and exact cubic-rough Buchstab identity

Dropping Möbius sign alternation completely and asking only for a **one-sided composite-nonpositive**
truncated divisor sum `b(n) = ∑_{d ∣ n, d ≤ D} c_d ≤ 0` on composites in `(N, 2N]` exhibits a sharp
`Θ(√N)` truncation threshold:

1. **Sub-`√(N/2)` no-go (`shortDivisorWeight_prime_nonpos_of_composite_nonpos`):**
   Whenever `1 ≤ D` and `2 * D ^ 2 ≤ N`, two chained Bertrand primes yield a composite
   `q₁ * q₂ ∈ (N, 2N]` with `D < q₁` and `D < q₂`, forcing `c 1 ≤ 0` and hence `b(q) = c 1 ≤ 0` on
   every prime `q ∈ (N, 2N]`.
2. **Sharp `⌊√(2N)⌋` realizer (`shortDivisorWeight_linearPrimeCoeff_prime`,
   `shortDivisorWeight_linearPrimeCoeff_nonpos_of_not_prime`):**
   At `D = Nat.sqrt (2 * N)` (`N ≥ 1`), the level-`D` divisor sum with `c(1) = 1`, `c(p) = -1` on
   primes, and `c(d) = 0` otherwise equals `1` on every prime in `(N, 2N]` and is `≤ 0` on every
   nonprime in `(N, 2N]`.
3. **Exact cubic-rough Buchstab prime minorant (`cubicRoughBuchstabWeight_eq`,
   `sum_cubicRoughBuchstabWeight_le_prime_pairs`):**
   Pre-sifting below `z` in the cubic-rough range `2 * N < z ^ 3`, `z ≤ Nat.sqrt (2 * N) + 1` removes
   small-prime over-subtraction and satisfies the exact pointwise identity on `(N, 2N]`:
   `b_{z, D}(n) = (if n.Prime then 1 else 0) - (if IsNarrowShellSemiprime N z n then 1 else 0)`,
   where prime squares `q₁²` and mixed semiprimes `q₁ ≤ D < q₂` cancel identically to `0`, and every
   surviving `-1` defect semiprime `n = q₁ * q₂` lies in the single dyadic prime shell
   `N < 2 * q₁ ^ 2` and `q₁ < q₂ ≤ Nat.sqrt (2 * N)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

set_option autoImplicit false

/-! ## Sub-`√(N/2)` no-go for one-sided composite-nonpositive divisor minorants -/

/-- One-sided composite nonpositivity of a level-`D` divisor weight on the dyadic window `(N, 2N]`. -/
def DyadicCompositeNonpos (N D : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, N < n → n ≤ 2 * N → ¬ n.Prime → shortDivisorWeight D c n ≤ 0

/-- Chained Bertrand rough semiprime: whenever `1 ≤ D` and `2 * D ^ 2 ≤ N`, there exist primes
`q₁, q₂ > D` whose composite product `q₁ * q₂` lies in `(N, 2N]`. -/
theorem exists_rough_semiprime_mem_dyadic {N D : ℕ} (hD : 1 ≤ D) (hDN : 2 * D ^ 2 ≤ N) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ D < q₁ ∧ D < q₂ ∧
      N < q₁ * q₂ ∧ q₁ * q₂ ≤ 2 * N := by
  obtain ⟨q₁, hq₁, hDq1, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  have hDq1_le_N : D * q₁ ≤ N := by
    calc
      D * q₁ ≤ D * (2 * D) := Nat.mul_le_mul_left D hq1_le
      _ = 2 * D ^ 2 := by ring
      _ ≤ N := hDN
  have hk_ge_D : D ≤ N / q₁ :=
    (Nat.le_div_iff_mul_le hq₁.pos).mpr hDq1_le_N
  obtain ⟨q₂, hq₂, hkq2, hq2_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / q₁) (by omega)
  have hDq2 : D < q₂ := lt_of_le_of_lt hk_ge_D hkq2
  have hN_lt : N < q₁ * q₂ := by
    have hdiv_mod : q₁ * (N / q₁) + N % q₁ = N := Nat.div_add_mod N q₁
    have hmod_lt : N % q₁ < q₁ := Nat.mod_lt N hq₁.pos
    have hq2_ge : N / q₁ + 1 ≤ q₂ := hkq2
    calc
      N = q₁ * (N / q₁) + N % q₁ := hdiv_mod.symm
      _ < q₁ * (N / q₁) + q₁ := Nat.add_lt_add_left hmod_lt _
      _ = q₁ * (N / q₁ + 1) := by ring
      _ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hq2_ge
  have hle_2N : q₁ * q₂ ≤ 2 * N := by
    have hmul_div : q₁ * (N / q₁) ≤ N := Nat.mul_div_le N q₁
    calc
      q₁ * q₂ ≤ q₁ * (2 * (N / q₁)) := Nat.mul_le_mul_left q₁ hq2_le
      _ = 2 * (q₁ * (N / q₁)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hmul_div
  exact ⟨q₁, q₂, hq₁, hq₂, hDq1, hDq2, hN_lt, hle_2N⟩

/-- **Sub-`√(N/2)` no-go for one-sided divisor minorants.** If `1 ≤ D`, `2 * D ^ 2 ≤ N`, and
`shortDivisorWeight D c n ≤ 0` on all composites `n ∈ (N, 2N]`, then `c 1 ≤ 0`. -/
theorem shortDivisorWeight_unit_nonpos_of_composite_nonpos {N D : ℕ} {c : ℕ → ℝ}
    (hD : 1 ≤ D) (hDN : 2 * D ^ 2 ≤ N) (hcomp : DyadicCompositeNonpos N D c) :
    c 1 ≤ 0 := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hDq1, hDq2, hlo, hhi⟩ := exists_rough_semiprime_mem_dyadic hD hDN
  have hnp : ¬ (q₁ * q₂).Prime := Nat.not_prime_mul hq₁.ne_one hq₂.ne_one
  have hle := hcomp (q₁ * q₂) hlo hhi hnp
  rw [shortDivisorWeight_mul_prime_gt hq₁.pos hq₂ hDq2,
    shortDivisorWeight_prime_gt hD hq₁ hDq1] at hle
  exact hle

/-- **Sub-`√(N/2)` prime nonpositivity.** Under `1 ≤ D` and `2 * D ^ 2 ≤ N`, any level-`D` divisor
weight that is nonpositive on composites in `(N, 2N]` is nonpositive on every prime `q ∈ (N, 2N]`. -/
theorem shortDivisorWeight_prime_nonpos_of_composite_nonpos {N D q : ℕ} {c : ℕ → ℝ}
    (hD : 1 ≤ D) (hDN : 2 * D ^ 2 ≤ N) (hcomp : DyadicCompositeNonpos N D c)
    (hq : q.Prime) (hNq : N < q) :
    shortDivisorWeight D c q ≤ 0 := by
  have hDq : D < q := by
    have hD_le_N : D ≤ N := by nlinarith
    exact lt_of_le_of_lt hD_le_N hNq
  rw [shortDivisorWeight_prime_gt hD hq hDq]
  exact shortDivisorWeight_unit_nonpos_of_composite_nonpos hD hDN hcomp

/-! ## Sharp threshold realizer at `D = ⌊√(2N)⌋` -/

/-- Linear prime-sieve divisor coefficients: `1` at `d = 1`, `-1` at primes, and `0` elsewhere. -/
def linearPrimeDivisorCoeff (d : ℕ) : ℝ :=
  if d = 1 then 1 else if d.Prime then -1 else 0

/-- Evaluation of `shortDivisorWeight D linearPrimeDivisorCoeff n` as `1` minus the number of prime
divisors of `n` at most `D`. -/
theorem shortDivisorWeight_linearPrimeDivisorCoeff_eq {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    shortDivisorWeight D linearPrimeDivisorCoeff n =
      1 - ((n.divisors.filter (fun p => p.Prime ∧ p ≤ D)).card : ℝ) := by
  unfold shortDivisorWeight
  have h1_mem : 1 ∈ n.divisors.filter (· ≤ D) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, hD⟩
  rw [← sum_erase_add _ _ h1_mem]
  have hc1 : linearPrimeDivisorCoeff 1 = 1 := by simp [linearPrimeDivisorCoeff]
  have herase :
      ∑ d ∈ (n.divisors.filter (· ≤ D)).erase 1, linearPrimeDivisorCoeff d =
        -(((n.divisors.filter (fun p => p.Prime ∧ p ≤ D)).card : ℝ)) := by
    have hrewrite :
        ∑ d ∈ (n.divisors.filter (· ≤ D)).erase 1, linearPrimeDivisorCoeff d =
          ∑ d ∈ (n.divisors.filter (· ≤ D)).erase 1, (if d.Prime then (-1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro d hd
      have hd1 : d ≠ 1 := (mem_erase.mp hd).1
      simp [linearPrimeDivisorCoeff, hd1]
    rw [hrewrite, ← sum_filter]
    have hfilter_eq :
        ((n.divisors.filter (· ≤ D)).erase 1).filter Nat.Prime =
          n.divisors.filter (fun p => p.Prime ∧ p ≤ D) := by
      ext p
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hdiv, hpD⟩, hpp⟩
        exact ⟨hdiv, hpp, hpD⟩
      · rintro ⟨hdiv, hpp, hpD⟩
        exact ⟨⟨hpp.ne_one, hdiv, hpD⟩, hpp⟩
    rw [hfilter_eq, sum_const, nsmul_eq_mul]
    ring
  rw [hc1, herase]
  ring

private theorem sqrt_two_mul_le_self {N : ℕ} (hN : 1 ≤ N) : Nat.sqrt (2 * N) ≤ N := by
  have hlt : 2 * N < (N + 1) * (N + 1) := by nlinarith
  exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr hlt)

private theorem one_le_sqrt_two_mul {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Nat.sqrt (2 * N) :=
  Nat.le_sqrt.mpr (by omega)

private theorem minFac_mul_minFac_le {n : ℕ} (hn1 : 1 < n) (hnp : ¬ n.Prime) :
    n.minFac * n.minFac ≤ n := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hk1 : 1 < k := by
    rcases lt_trichotomy k 1 with hk0 | rfl | hgt
    · have : k = 0 := by omega
      rw [this, mul_zero] at hk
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

/-- **Sharp `⌊√(2N)⌋` prime value.** For `N ≥ 1` and `D = Nat.sqrt (2 * N)`, every prime `q > N`
takes value `1` under `shortDivisorWeight D linearPrimeDivisorCoeff`. -/
theorem shortDivisorWeight_linearPrimeCoeff_prime {N q : ℕ} (hN : 1 ≤ N)
    (hq : q.Prime) (hNq : N < q) :
    shortDivisorWeight (Nat.sqrt (2 * N)) linearPrimeDivisorCoeff q = 1 := by
  have hD : 1 ≤ Nat.sqrt (2 * N) := one_le_sqrt_two_mul hN
  have hDq : Nat.sqrt (2 * N) < q := lt_of_le_of_lt (sqrt_two_mul_le_self hN) hNq
  rw [shortDivisorWeight_prime_gt hD hq hDq]
  simp [linearPrimeDivisorCoeff]

/-- **Sharp `⌊√(2N)⌋` composite nonpositivity.** For `N ≥ 1` and `D = Nat.sqrt (2 * N)`, every
nonprime `n ∈ (N, 2N]` satisfies `shortDivisorWeight D linearPrimeDivisorCoeff n ≤ 0`. -/
theorem shortDivisorWeight_linearPrimeCoeff_nonpos_of_not_prime {N n : ℕ} (hN : 1 ≤ N)
    (hNn : N < n) (hn2N : n ≤ 2 * N) (hnp : ¬ n.Prime) :
    shortDivisorWeight (Nat.sqrt (2 * N)) linearPrimeDivisorCoeff n ≤ 0 := by
  have hD : 1 ≤ Nat.sqrt (2 * N) := one_le_sqrt_two_mul hN
  rw [shortDivisorWeight_linearPrimeDivisorCoeff_eq hD (by omega)]
  have hn1 : 1 < n := by omega
  have hp0 : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp0_le : n.minFac ≤ Nat.sqrt (2 * N) :=
    Nat.le_sqrt.mpr ((minFac_mul_minFac_le hn1 hnp).trans hn2N)
  have hp0_mem : n.minFac ∈ n.divisors.filter (fun p => p.Prime ∧ p ≤ Nat.sqrt (2 * N)) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, by omega⟩, hp0, hp0_le⟩
  have hcard : 1 ≤ (n.divisors.filter (fun p => p.Prime ∧ p ≤ Nat.sqrt (2 * N))).card :=
    Finset.card_pos.mpr ⟨n.minFac, hp0_mem⟩
  have hcard_real : (1 : ℝ) ≤ ((n.divisors.filter (fun p => p.Prime ∧ p ≤ Nat.sqrt (2 * N))).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- `linearPrimeDivisorCoeff` satisfies `DyadicCompositeNonpos N (Nat.sqrt (2 * N))` for all `N ≥ 1`. -/
theorem dyadicCompositeNonpos_linearPrimeDivisorCoeff {N : ℕ} (hN : 1 ≤ N) :
    DyadicCompositeNonpos N (Nat.sqrt (2 * N)) linearPrimeDivisorCoeff :=
  fun _n hlo hhi hnp => shortDivisorWeight_linearPrimeCoeff_nonpos_of_not_prime hN hlo hhi hnp

/-! ## Exact cubic-rough Buchstab prime minorant and narrow-shell semiprime isolation -/

/-- Cubic-rough Buchstab prime-minorant weight on `(N, 2N]`: `0` if `n.minFac < z`, and otherwise
`1` minus the number of distinct prime divisors of `n` in `[z, ⌊√(2N)⌋]`. -/
def cubicRoughBuchstabWeight (N z n : ℕ) : ℝ :=
  if z ≤ n.minFac then
    1 - ((n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt (2 * N))).card : ℝ)
  else 0

/-- Narrow dyadic semiprime defect predicate: `n = q₁ * q₂` for distinct primes
`z ≤ q₁ < q₂ ≤ ⌊√(2N)⌋`. -/
def IsNarrowShellSemiprime (N z n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ z ≤ q₁ ∧ q₁ < q₂ ∧
    q₂ ≤ Nat.sqrt (2 * N) ∧ n = q₁ * q₂

local instance instDecidableNarrowShellSemiprime (N z : ℕ) :
    DecidablePred (IsNarrowShellSemiprime N z) :=
  fun _ => Classical.propDecidable _

local instance instDecidableNarrowShellSemiprimeSub (M N z : ℕ) :
    DecidablePred (fun p => IsNarrowShellSemiprime N z (M - p)) :=
  fun _ => Classical.propDecidable _

/-- Every witness `(q₁, q₂)` of `IsNarrowShellSemiprime N z n` with `n > N` automatically lies in
the single dyadic prime shell `N < 2 * q₁ ^ 2` and `q₁ < q₂ ≤ ⌊√(2N)⌋` (`√(N/2) < q₁ < q₂ ≤ √(2N)`). -/
theorem narrowShellSemiprime_lower_bound {N q₁ q₂ : ℕ}
    (hhi : q₂ ≤ Nat.sqrt (2 * N)) (hNq : N < q₁ * q₂) :
    N < 2 * q₁ ^ 2 := by
  have hD_sq : Nat.sqrt (2 * N) * Nat.sqrt (2 * N) ≤ 2 * N := Nat.sqrt_le (2 * N)
  have hprod_sq : N * N < (q₁ * q₂) * (q₁ * q₂) := by nlinarith only [hNq]
  have hq2_sq : q₂ * q₂ ≤ 2 * N := (Nat.mul_le_mul hhi hhi).trans hD_sq
  nlinarith

/-- Whenever `2 * z ^ 2 ≤ N`, the roughness condition `z ≤ q₁` in `IsNarrowShellSemiprime N z n`
is automatic for every `n > N`, so the defect set is completely independent of `z`. -/
theorem isNarrowShellSemiprime_iff_of_two_mul_sq_le {N z n : ℕ}
    (hzN : 2 * z ^ 2 ≤ N) (hNn : N < n) :
    IsNarrowShellSemiprime N z n ↔
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ q₂ ≤ Nat.sqrt (2 * N) ∧ n = q₁ * q₂ := by
  constructor
  · rintro ⟨q₁, q₂, hq₁, hq₂, _, h12, hq2D, hmul⟩
    exact ⟨q₁, q₂, hq₁, hq₂, h12, hq2D, hmul⟩
  · rintro ⟨q₁, q₂, hq₁, hq₂, h12, hq2D, hmul⟩
    have hlo : N < 2 * q₁ ^ 2 := narrowShellSemiprime_lower_bound hq2D (hmul ▸ hNn)
    have hzq1 : z < q₁ := by nlinarith
    exact ⟨q₁, q₂, hq₁, hq₂, hzq1.le, h12, hq2D, hmul⟩

private theorem prime_divisors_mul_two_primes {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    {p : ℕ} :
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

private theorem not_narrowShellSemiprime_of_prime_mul {N z q₁ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq12 : q₁ ≤ q₂)
    (hfail : ¬ (q₁ < q₂ ∧ q₂ ≤ Nat.sqrt (2 * N))) :
    ¬ IsNarrowShellSemiprime N z (q₁ * q₂) := by
  rintro ⟨r₁, r₂, hr₁, hr₂, _, hr12, hr2D, hmul⟩
  have hr1_dvd : r₁ ∣ q₁ * q₂ := ⟨r₂, hmul⟩
  have hr2_dvd : r₂ ∣ q₁ * q₂ := ⟨r₁, by rw [hmul, mul_comm]⟩
  have hr1_eq : r₁ = q₁ ∨ r₁ = q₂ := by
    rcases hr₁.dvd_mul.mp hr1_dvd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₁ hq₁).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₁ hq₂).mp h)
  have hr2_eq : r₂ = q₁ ∨ r₂ = q₂ := by
    rcases hr₂.dvd_mul.mp hr2_dvd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr₂ hq₁).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr₂ hq₂).mp h)
  rcases hr1_eq with rfl | rfl <;> rcases hr2_eq with rfl | rfl
  · exact lt_irrefl r₁ hr12
  · exact hfail ⟨hr12, hr2D⟩
  · omega
  · exact lt_irrefl r₂ hr12

/-- **Exact cubic-rough Buchstab prime-minorant identity on `(N, 2N]`.**
Whenever `1 ≤ N`, `z ≤ Nat.sqrt (2 * N) + 1`, and `2 * N < z ^ 3`, every `n ∈ (N, 2N]` satisfies
`cubicRoughBuchstabWeight N z n = 1_{n prime} - 1_{IsNarrowShellSemiprime N z n}`. -/
theorem cubicRoughBuchstabWeight_eq {N z n : ℕ} (hN : 1 ≤ N)
    (_hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    (hNn : N < n) (hn2N : n ≤ 2 * N) :
    cubicRoughBuchstabWeight N z n =
      (if n.Prime then (1 : ℝ) else 0) -
        (if IsNarrowShellSemiprime N z n then (1 : ℝ) else 0) := by
  have hD_le_N : Nat.sqrt (2 * N) ≤ N := sqrt_two_mul_le_self hN
  unfold cubicRoughBuchstabWeight
  by_cases hrough : z ≤ n.minFac
  · rw [if_pos hrough]
    by_cases hprime : n.Prime
    · rw [if_pos hprime]
      have hnot_semi : ¬ IsNarrowShellSemiprime N z n := by
        rintro ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hprime
      rw [if_neg hnot_semi]
      have hempty :
          n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt (2 * N)) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
        obtain ⟨hdiv, hpp, _, hpD⟩ := mem_filter.mp hp
        have hpeq : p = n :=
          (Nat.prime_dvd_prime_iff_eq hpp hprime).mp (Nat.dvd_of_mem_divisors hdiv)
        omega
      rw [hempty, card_empty]
      norm_num
    · rw [if_neg hprime]
      have hn1 : 1 < n := by omega
      have hlt_cube : n < n.minFac ^ 3 :=
        hn2N.trans_lt (hz_cube.trans_le (Nat.pow_le_pow_left hrough 3))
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
        intro h0
        rw [h0, mul_zero] at hmul
        omega
      have hcf_mul : cardFactors n = 1 + cardFactors q₂ := by
        rw [hmul, cardFactors_mul hq1_prime.ne_zero hq2_ne0, cardFactors_apply_prime hq1_prime]
      have hcf_q2 : cardFactors q₂ = 1 := by
        rcases (by omega : cardFactors q₂ = 0 ∨ cardFactors q₂ = 1) with h0 | h1
        · exfalso
          apply hprime
          rw [← cardFactors_eq_one_iff_prime, hcf_mul, h0]
        · exact h1
      have hq2_prime : q₂.Prime := cardFactors_eq_one_iff_prime.mp hcf_q2
      have hq2_dvd : q₂ ∣ n := ⟨n.minFac, by rw [hmul, mul_comm]⟩
      have hq1_le_q2 : n.minFac ≤ q₂ := Nat.minFac_le_of_dvd hq2_prime.two_le hq2_dvd
      have hq1_le_D : n.minFac ≤ Nat.sqrt (2 * N) :=
        Nat.le_sqrt.mpr ((minFac_mul_minFac_le hn1 hprime).trans hn2N)
      by_cases hboth : n.minFac < q₂ ∧ q₂ ≤ Nat.sqrt (2 * N)
      · have hsemi : IsNarrowShellSemiprime N z n :=
          ⟨n.minFac, q₂, hq1_prime, hq2_prime, hrough, hboth.1, hboth.2, hmul⟩
        rw [if_pos hsemi]
        have hset :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt (2 * N)) =
              {n.minFac, q₂} := by
          ext p
          rw [hmul]
          simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hdiv, hpp, _, _⟩
            exact (prime_divisors_mul_two_primes hq1_prime hq2_prime).mp ⟨hdiv, hpp⟩
          · rintro (rfl | rfl)
            · exact ⟨(prime_divisors_mul_two_primes hq1_prime hq2_prime).mpr (Or.inl rfl) |>.1,
                hq1_prime, hrough, hq1_le_D⟩
            · exact ⟨(prime_divisors_mul_two_primes hq1_prime hq2_prime).mpr (Or.inr rfl) |>.1,
                hq2_prime, hrough.trans hq1_le_q2, hboth.2⟩
        rw [hset, card_pair hboth.1.ne]
        norm_num
      · have hnot_semi : ¬ IsNarrowShellSemiprime N z n :=
          hmul ▸ not_narrowShellSemiprime_of_prime_mul hq1_prime hq2_prime hq1_le_q2 hboth
        rw [if_neg hnot_semi]
        have hset :
            n.divisors.filter (fun p => p.Prime ∧ z ≤ p ∧ p ≤ Nat.sqrt (2 * N)) =
              {n.minFac} := by
          ext p
          rw [hmul]
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hdiv, hpp, _, hpD⟩
            rcases (prime_divisors_mul_two_primes hq1_prime hq2_prime).mp ⟨hdiv, hpp⟩ with rfl | rfl
            · rfl
            · by_cases heq : n.minFac = p
              · exact heq.symm
              · exfalso
                exact hboth ⟨lt_of_le_of_ne hq1_le_q2 heq, hpD⟩
          · rintro rfl
            exact ⟨(prime_divisors_mul_two_primes hq1_prime hq2_prime).mpr (Or.inl rfl) |>.1,
              hq1_prime, hrough, hq1_le_D⟩
        rw [hset, card_singleton]
        norm_num
  · rw [if_neg hrough]
    have hnot_prime : ¬ n.Prime := by
      intro hp
      have hmin : n.minFac = n := hp.minFac_eq
      omega
    have hnot_semi : ¬ IsNarrowShellSemiprime N z n := by
      rintro ⟨q₁, q₂, hq₁, hq₂, hzq1, h12, _, rfl⟩
      have hp_min : (q₁ * q₂).minFac.Prime :=
        Nat.minFac_prime (Nat.ne_of_gt (by nlinarith [hq₁.two_le, hq₂.two_le]))
      rcases (prime_divisors_mul_two_primes hq₁ hq₂).mp
          ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, (Nat.mul_pos hq₁.pos hq₂.pos).ne'⟩, hp_min⟩
        with h1 | h2
      · omega
      · omega
    rw [if_neg hnot_prime, if_neg hnot_semi]
    norm_num

/-- **Pointwise one-sided prime minorant on `(N, 2N]`.** -/
theorem cubicRoughBuchstabWeight_le_prime_indicator {N z n : ℕ} (hN : 1 ≤ N)
    (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    (hNn : N < n) (hn2N : n ≤ 2 * N) :
    cubicRoughBuchstabWeight N z n ≤ (if n.Prime then (1 : ℝ) else 0) := by
  rw [cubicRoughBuchstabWeight_eq hN hz_hi hz_cube hNn hn2N]
  by_cases hs : IsNarrowShellSemiprime N z n <;> simp [hs]

/-- Dyadic prime-complement window `{p < M : p prime, N < M - p ≤ 2N}`. -/
def dyadicPrimeComplementWindow (M N : ℕ) : Finset ℕ :=
  (range M).filter fun p => p.Prime ∧ N < M - p ∧ M - p ≤ 2 * N

/-- **Exact dyadic Goldbach decomposition via the cubic-rough Buchstab minorant.** -/
theorem sum_cubicRoughBuchstabWeight_add_narrowShell_eq {M N z : ℕ} (hN : 1 ≤ N)
    (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3) (w : ℕ → ℝ) :
    (∑ p ∈ dyadicPrimeComplementWindow M N, w p * cubicRoughBuchstabWeight N z (M - p)) +
      (∑ p ∈ (dyadicPrimeComplementWindow M N).filter
          (fun p => IsNarrowShellSemiprime N z (M - p)), w p) =
      ∑ p ∈ (dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime), w p := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_, _, hlo, hhi⟩ := mem_filter.mp hp
  rw [cubicRoughBuchstabWeight_eq hN hz_hi hz_cube hlo hhi]
  by_cases hpr : (M - p).Prime <;> by_cases hsm : IsNarrowShellSemiprime N z (M - p) <;>
    simp [hpr, hsm]

/-- **Weighted dyadic Goldbach minorant** from `cubicRoughBuchstabWeight`. -/
theorem sum_cubicRoughBuchstabWeight_le_prime_pairs {M N z : ℕ} (hN : 1 ≤ N)
    (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) :
    ∑ p ∈ dyadicPrimeComplementWindow M N, w p * cubicRoughBuchstabWeight N z (M - p) ≤
      ∑ p ∈ (dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime), w p := by
  rw [← sum_cubicRoughBuchstabWeight_add_narrowShell_eq hN hz_hi hz_cube w]
  have hnonneg :
      0 ≤ ∑ p ∈ (dyadicPrimeComplementWindow M N).filter
          (fun p => IsNarrowShellSemiprime N z (M - p)), w p :=
    sum_nonneg fun p _ => hw p
  linarith

/-- Strict positivity of the weighted cubic-rough Buchstab sum forces a Goldbach prime pair
`p + q = M`. -/
theorem exists_prime_pair_of_pos_cubicRoughBuchstabWeight {M N z : ℕ} (hN : 1 ≤ N)
    (hz_hi : z ≤ Nat.sqrt (2 * N) + 1) (hz_cube : 2 * N < z ^ 3)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hpos : 0 < ∑ p ∈ dyadicPrimeComplementWindow M N,
      w p * cubicRoughBuchstabWeight N z (M - p)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M := by
  have hpos' :
      0 < ∑ p ∈ (dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime), w p :=
    hpos.trans_le (sum_cubicRoughBuchstabWeight_le_prime_pairs hN hz_hi hz_cube hw)
  have hne : ((dyadicPrimeComplementWindow M N).filter (fun p => (M - p).Prime)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hpos'
    exact lt_irrefl 0 hpos'
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hmem, hqp⟩ := mem_filter.mp hp
  obtain ⟨hpM, hpp, _, _⟩ := mem_filter.mp hmem
  have hlt : p < M := mem_range.mp hpM
  exact ⟨p, M - p, hpp, hqp, by omega⟩

#print axioms shortDivisorWeight_prime_nonpos_of_composite_nonpos
#print axioms shortDivisorWeight_linearPrimeCoeff_prime
#print axioms shortDivisorWeight_linearPrimeCoeff_nonpos_of_not_prime
#print axioms narrowShellSemiprime_lower_bound
#print axioms isNarrowShellSemiprime_iff_of_two_mul_sq_le
#print axioms cubicRoughBuchstabWeight_eq
#print axioms sum_cubicRoughBuchstabWeight_add_narrowShell_eq
#print axioms exists_prime_pair_of_pos_cubicRoughBuchstabWeight

end GaloisForLFunctions.Goldbach.Parity
