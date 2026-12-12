import GaloisForLFunctions.goldbach.ParityBoundary
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Asymmetric cubic Möbius prime detection and the square-root divisor-envelope boundary

Below the cube of the least prime factor, `μ(n) = -1` detects primes exactly and every nonprime
has `0 ≤ μ(n)`, removing squareful semiprimes without an external squarefree filter. Consequently,
for any nonnegative weight `w`, a strictly negative one-prime rough Möbius sum forces a Goldbach
prime pair.

Truncating a divisor envelope `W(n) = ∑_{d ∣ n, d ≤ D} c_d` below the square root cannot reproduce
that sign separation: even above `N^(1/3)` where rough triprimes disappear, four Bertrand primes
in `(√D, D]` coupled with one rough prime `q > D` force `W(q) = c_1 = 0` whenever
`max (4096 * D^2) (64 * D^3) < N`. Above `√N` (`n ≤ D^2`), the complementary divisor involution
cancels the middle hyperbola band on odd-factor squarefree integers, yielding
`∑_{d ∣ n, d ≤ D} μ(d) = ∑_{d ∣ n, d * D < n} μ(d)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators

set_option autoImplicit false

/-! ## Asymmetric cubic Möbius detector and weighted prime-pair minorant -/

/-- Below the cube of its least prime factor, every nonprime integer has nonnegative Möbius value. -/
theorem moebius_nonneg_of_not_prime_of_lt_minFac_cube {n : ℕ}
    (hnp : ¬ n.Prime) (hlt : n < n.minFac ^ 3) :
    (0 : ℤ) ≤ moebius n := by
  rcases Decidable.eq_or_ne n 0 with rfl | hn0
  · simp
  rcases Decidable.eq_or_ne n 1 with rfl | hn1
  · simp
  have hb : n.minFac ^ cardFactors n ≤ n := by
    simpa only [max_eq_right (Nat.one_le_iff_ne_zero.mpr hn0)] using
      GaloisForLFunctions.Goldbach.minFac_pow_cardFactors_le n
  have hc3 : cardFactors n < 3 := by
    by_contra hc
    have hp := Nat.pow_le_pow_right (Nat.minFac_pos n) (by omega : 3 ≤ cardFactors n)
    exact (not_le_of_gt hlt) (hp.trans hb)
  have hp_prime : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hn0 hk
  have hcf_mul : cardFactors n = 1 + cardFactors k := by
    rw [hk, cardFactors_mul hp_prime.ne_zero hk0, cardFactors_apply_prime hp_prime]
  have hcfk : cardFactors k = 0 ∨ cardFactors k = 1 := by omega
  rcases hcfk with h0 | h1
  · exfalso
    apply hnp
    rw [cardFactors_eq_one_iff_prime.symm, hcf_mul, h0]
  · have hk_prime : k.Prime := cardFactors_eq_one_iff_prime.mp h1
    by_cases heq : n.minFac = k
    · have hdvd : n.minFac * n.minFac ∣ n :=
        ⟨1, by rw [mul_one]; exact hk.trans (congrArg (n.minFac * ·) heq.symm)⟩
      have hnsf : ¬ Squarefree n := fun hsf =>
        hp_prime.ne_one (Nat.isUnit_iff.mp (hsf n.minFac hdvd))
      rw [moebius_eq_zero_of_not_squarefree hnsf]
    · have hcop : Nat.Coprime n.minFac k :=
        (hp_prime.coprime_iff_not_dvd).mpr fun hdvd =>
          heq ((Nat.prime_dvd_prime_iff_eq hp_prime hk_prime).mp hdvd)
      rw [hk, isMultiplicative_moebius.map_mul_of_coprime hcop,
        moebius_apply_prime hp_prime, moebius_apply_prime hk_prime]
      norm_num

/-- Negative Möbius value below the least-prime-factor cube characterizes primes. -/
theorem prime_iff_moebius_eq_neg_one_and_lt_minFac_cube (n : ℕ) :
    n.Prime ↔ moebius n = -1 ∧ n < n.minFac ^ 3 := by
  constructor
  · intro hp
    exact ⟨moebius_apply_prime hp,
      ((GaloisForLFunctions.Goldbach.prime_iff_liouville_eq_neg_one_and_lt_minFac_cube n).mp hp).2⟩
  · rintro ⟨hμ, hlt⟩
    by_contra hnp
    have hnn := moebius_nonneg_of_not_prime_of_lt_minFac_cube hnp hlt
    omega

/-- Primes below `N` whose additive complement `N - p` has least prime factor at least `z`. -/
def onePrimeCubicRough (N z : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ z ≤ (N - p).minFac

/-- Weighted Goldbach minorant: for `N < z^3` and any nonnegative weight `w`, the negated
one-prime rough Möbius sum is bounded above by the weighted prime-pair sum. -/
theorem neg_sum_onePrimeCubicRough_moebius_le {N z : ℕ} (hNz : N < z ^ 3)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) :
    -(∑ p ∈ onePrimeCubicRough N z, w p * (moebius (N - p) : ℝ)) ≤
      ∑ p ∈ (range N).filter (fun p => p.Prime ∧ (N - p).Prime), w p := by
  rw [← sum_neg_distrib]
  have hsub : onePrimeCubicRough N z ⊆ range N := filter_subset _ _
  calc
    ∑ p ∈ onePrimeCubicRough N z, -(w p * (moebius (N - p) : ℝ))
      ≤ ∑ p ∈ (onePrimeCubicRough N z).filter (fun p => (N - p).Prime),
          -(w p * (moebius (N - p) : ℝ)) := by
        rw [← sum_filter_add_sum_filter_not (onePrimeCubicRough N z) (fun p => (N - p).Prime)]
        have hnonpos : ∑ p ∈ (onePrimeCubicRough N z).filter (fun p => ¬ (N - p).Prime),
            -(w p * (moebius (N - p) : ℝ)) ≤ 0 := by
          apply sum_nonpos
          intro p hp
          obtain ⟨hmem, hnp⟩ := mem_filter.mp hp
          obtain ⟨hpN, _, hz⟩ := mem_filter.mp hmem
          have hlt : N - p < (N - p).minFac ^ 3 :=
            (Nat.sub_le N p).trans_lt (hNz.trans_le (Nat.pow_le_pow_left hz 3))
          have hμ : (0 : ℝ) ≤ (moebius (N - p) : ℝ) := by
            exact_mod_cast moebius_nonneg_of_not_prime_of_lt_minFac_cube hnp hlt
          have hprod : 0 ≤ w p * (moebius (N - p) : ℝ) := mul_nonneg (hw p) hμ
          linarith
        linarith
    _ = ∑ p ∈ (onePrimeCubicRough N z).filter (fun p => (N - p).Prime), w p := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨_, hq⟩ := mem_filter.mp hp
        rw [moebius_apply_prime hq]
        push_cast
        ring
    _ ≤ ∑ p ∈ (range N).filter (fun p => p.Prime ∧ (N - p).Prime), w p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hmem, hq⟩ := mem_filter.mp hp
          obtain ⟨hpN, hpr, _⟩ := mem_filter.mp hmem
          exact mem_filter.mpr ⟨hpN, hpr, hq⟩
        · intro p _ _
          exact hw p

/-- A strictly negative one-prime cubic-rough Möbius sum with nonnegative weights forces a
Goldbach prime representation `p + q = N`. -/
theorem exists_prime_pair_of_neg_onePrimeCubicRough_moebius {N z : ℕ} (hNz : N < z ^ 3)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hneg : ∑ p ∈ onePrimeCubicRough N z, w p * (moebius (N - p) : ℝ) < 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  have hpos : 0 < ∑ p ∈ (range N).filter (fun p => p.Prime ∧ (N - p).Prime), w p :=
    (neg_pos.mpr hneg).trans_le (neg_sum_onePrimeCubicRough_moebius_le hNz hw)
  have hne : ((range N).filter (fun p => p.Prime ∧ (N - p).Prime)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpN, hpp, hqp⟩ := mem_filter.mp hp
  have hlt : p < N := mem_range.mp hpN
  exact ⟨p, N - p, hpp, hqp, by omega⟩

/-! ## Short-divisor Möbius envelopes and the square-root rigidity boundary -/

/-- A divisor sum truncated at level `D`. -/
def shortDivisorWeight (D : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ D), c d

@[simp]
theorem shortDivisorWeight_one {D : ℕ} (hD : 1 ≤ D) (c : ℕ → ℝ) :
    shortDivisorWeight D c 1 = c 1 := by
  have hset : (1 : ℕ).divisors.filter (· ≤ D) = {1} := by
    ext d
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hD⟩⟩
  rw [shortDivisorWeight, hset, sum_singleton]

/-- Multiplying by a prime `q > D` leaves the `≤ D` divisor set and truncated weight unchanged. -/
theorem shortDivisorWeight_mul_prime_gt {D m q : ℕ} (hm : 0 < m)
    (hq : q.Prime) (hDq : D < q) (c : ℕ → ℝ) :
    shortDivisorWeight D c (m * q) = shortDivisorWeight D c m := by
  unfold shortDivisorWeight
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, hmq0⟩, hdD⟩
    refine ⟨⟨?_, hm.ne'⟩, hdD⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hm hq.pos)
    have hnot : ¬ q ∣ d := fun hqd => (not_le_of_gt hDq) ((Nat.le_of_dvd hd0 hqd).trans hdD)
    have hcop : Nat.Coprime d q :=
      ((hq.coprime_iff_not_dvd).mpr hnot).symm
    exact hcop.dvd_of_dvd_mul_right hdvd
  · rintro ⟨⟨hdvd, _⟩, hdD⟩
    exact ⟨⟨dvd_mul_of_dvd_left hdvd q, (Nat.mul_pos hm hq.pos).ne'⟩, hdD⟩

/-- Every rough prime `q > D` takes the unit coefficient value `c 1`. -/
theorem shortDivisorWeight_prime_gt {D q : ℕ} (hD : 1 ≤ D) (hq : q.Prime) (hDq : D < q)
    (c : ℕ → ℝ) :
    shortDivisorWeight D c q = c 1 := by
  simpa only [one_mul, shortDivisorWeight_one hD] using
    shortDivisorWeight_mul_prime_gt Nat.one_pos hq hDq c

/-- For a set `S` of primes `≤ D` whose distinct pairwise products all exceed `D`, the divisors
of `∏ p ∈ S, p` at most `D` are precisely `{1} ∪ S`. -/
theorem shortDivisorWeight_prod_primes_pairwise_gt {D : ℕ} (hD : 1 ≤ D)
    {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (hle : ∀ p ∈ S, p ≤ D)
    (hpair : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → D < p * r) (c : ℕ → ℝ) :
    shortDivisorWeight D c (∏ p ∈ S, p) = c 1 + ∑ p ∈ S, c p := by
  have h1not : 1 ∉ S := fun h1 => Nat.not_prime_one (hprime 1 h1)
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hprime p hp).pos
  have hset : (∏ p ∈ S, p).divisors.filter (· ≤ D) = insert 1 S := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdD⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hprod_pos
      rcases Decidable.eq_or_ne d 1 with rfl | hd1
      · exact Or.inl rfl
      · right
        have hp_prime : d.minFac.Prime := Nat.minFac_prime hd1
        have hp_dvd : d.minFac ∣ ∏ p ∈ S, p := (Nat.minFac_dvd d).trans hdvd
        obtain ⟨p, hpS, hpeq⟩ : ∃ p ∈ S, d.minFac ∣ p :=
          (hp_prime.prime.dvd_finsetProd_iff id).mp hp_dvd
        have hp_eq : d.minFac = p :=
          (Nat.prime_dvd_prime_iff_eq hp_prime (hprime p hpS)).mp hpeq
        obtain ⟨k, hk⟩ := Nat.minFac_dvd d
        rw [hp_eq] at hk
        rcases Decidable.eq_or_ne k 1 with rfl | hk1
        · rw [hk, mul_one]
          exact hpS
        · exfalso
          have hr_prime : k.minFac.Prime := Nat.minFac_prime hk1
          have hpk_dvd : p * k ∣ p * ∏ u ∈ S.erase p, u := by
            have hpe := (mul_prod_erase S id hpS).symm
            dsimp only [id] at hpe
            rw [← hpe, ← hk]
            exact hdvd
          have hk_dvd : k ∣ ∏ u ∈ S.erase p, u :=
            (Nat.mul_dvd_mul_iff_left (hprime p hpS).pos).mp hpk_dvd
          obtain ⟨r, hrE, hreq⟩ : ∃ r ∈ S.erase p, k.minFac ∣ r :=
            (hr_prime.prime.dvd_finsetProd_iff id).mp ((Nat.minFac_dvd k).trans hk_dvd)
          have hr_eq : k.minFac = r :=
            (Nat.prime_dvd_prime_iff_eq hr_prime (hprime r (mem_of_mem_erase hrE))).mp hreq
          have hpr_dvd : p * r ∣ d := by
            rw [hk, ← hr_eq]
            exact Nat.mul_dvd_mul_left p (Nat.minFac_dvd k)
          have hpr_le : p * r ≤ D := (Nat.le_of_dvd hd0 hpr_dvd).trans hdD
          exact (not_le_of_gt (hpair p hpS r (mem_of_mem_erase hrE)
            (Ne.symm (ne_of_mem_erase hrE)))) hpr_le
    · rintro (rfl | hdS)
      · exact ⟨⟨one_dvd _, hprod_pos.ne'⟩, hD⟩
      · exact ⟨⟨dvd_prod_of_mem id hdS, hprod_pos.ne'⟩, hle d hdS⟩
  rw [shortDivisorWeight, hset, sum_insert h1not]

/-- Sign consistency of a truncated divisor sum with `μ` on all squarefree composites in `(1, N)`. -/
def CompositeMoebiusConsistent (N D : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → n < N → ¬ n.Prime → Squarefree n →
    0 ≤ (moebius n : ℝ) * shortDivisorWeight D c n

private theorem squarefree_and_moebius_two_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    1 < p * q ∧ ¬ (p * q).Prime ∧ Squarefree (p * q) ∧ moebius (p * q) = 1 := by
  have hcop : Nat.Coprime p q :=
    (hp.coprime_iff_not_dvd).mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  refine ⟨?_, Nat.not_prime_mul hp.ne_one hq.ne_one, ?_, ?_⟩
  · nlinarith [hp.two_le, hq.two_le]
  · exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩
  · rw [isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hp, moebius_apply_prime hq]
    norm_num

private theorem squarefree_and_moebius_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    1 < p * q * r ∧ ¬ (p * q * r).Prime ∧ Squarefree (p * q * r) ∧
      moebius (p * q * r) = -1 := by
  obtain ⟨h1, _, hsf2, hμ2⟩ := squarefree_and_moebius_two_primes hp hq hpq.ne
  have hcop : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul_left
      ((hp.coprime_iff_not_dvd).mpr fun hd => (hpq.trans hqr).ne
        ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd))
      ((hq.coprime_iff_not_dvd).mpr fun hd => hqr.ne
        ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd))
  refine ⟨by nlinarith [hr.two_le],
    Nat.not_prime_mul (by omega) hr.ne_one,
    (Nat.squarefree_mul hcop).mpr ⟨hsf2, hr.squarefree⟩, ?_⟩
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, hμ2, moebius_apply_prime hr]
  norm_num

private theorem squarefree_and_moebius_four_primes {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) :
    1 < p₁ * p₂ * p₃ * p₄ ∧ ¬ (p₁ * p₂ * p₃ * p₄).Prime ∧
      Squarefree (p₁ * p₂ * p₃ * p₄) ∧ moebius (p₁ * p₂ * p₃ * p₄) = 1 := by
  obtain ⟨h1, _, hsf3, hμ3⟩ := squarefree_and_moebius_three_primes hp₁ hp₂ hp₃ h12 h23
  have hcop : Nat.Coprime (p₁ * p₂ * p₃) p₄ :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        ((hp₁.coprime_iff_not_dvd).mpr fun hd => ((h12.trans h23).trans h34).ne
          ((Nat.prime_dvd_prime_iff_eq hp₁ hp₄).mp hd))
        ((hp₂.coprime_iff_not_dvd).mpr fun hd => (h23.trans h34).ne
          ((Nat.prime_dvd_prime_iff_eq hp₂ hp₄).mp hd)))
      ((hp₃.coprime_iff_not_dvd).mpr fun hd => h34.ne
        ((Nat.prime_dvd_prime_iff_eq hp₃ hp₄).mp hd))
  refine ⟨by nlinarith [hp₄.two_le],
    Nat.not_prime_mul (by omega) hp₄.ne_one,
    (Nat.squarefree_mul hcop).mpr ⟨hsf3, hp₄.squarefree⟩, ?_⟩
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, hμ3, moebius_apply_prime hp₄]
  norm_num

/-- **Four-prime envelope rigidity.** Four primes in `(√D, D]` paired with two rough primes `> D`
force `c 1 = 0` and `c pᵢ = 0` for any composite-sign-consistent divisor weight of level `D`. -/
theorem four_prime_envelope_rigidity {N D p₁ p₂ p₃ p₄ q₁ q₂ : ℕ} {c : ℕ → ℝ}
    (hD : 1 ≤ D) (hcons : CompositeMoebiusConsistent N D c)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) (hp4D : p₄ ≤ D)
    (hDq1 : D < q₁) (hq12 : q₁ < q₂)
    (hpair : D < p₁ * p₂)
    (htrip : p₃ * p₄ * q₁ < N)
    (hfour : p₁ * p₂ * p₃ * p₄ < N)
    (hrough : q₁ * q₂ < N) :
    c 1 = 0 ∧ c p₁ = 0 ∧ c p₂ = 0 ∧ c p₃ = 0 ∧ c p₄ = 0 := by
  -- Step 1: Rough semiprime q₁ * q₂ forces 0 ≤ c 1.
  have hc1_nonneg : 0 ≤ c 1 := by
    obtain ⟨hgt1, hnp, hsf, hμ⟩ := squarefree_and_moebius_two_primes hq₁ hq₂ hq12.ne
    have hc := hcons (q₁ * q₂) hgt1 hrough hnp hsf
    rw [hμ, Int.cast_one, one_mul,
      shortDivisorWeight_mul_prime_gt hq₁.pos hq₂ (hDq1.trans hq12),
      shortDivisorWeight_prime_gt hD hq₁ hDq1] at hc
    exact hc
  -- Step 2: Every pair (a, b) among {p₁, p₂, p₃, p₄} with a < b satisfies c 1 + c a + c b = 0.
  have pair_zero : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → p₁ ≤ a → b ≤ p₄ →
      p₁ * p₂ ≤ a * b → a * b ≤ p₃ * p₄ → c 1 + c a + c b = 0 := by
    intro a b ha hb hab ha1 hb4 hlo hhi
    have habD : D < a * b := hpair.trans_le hlo
    have habqN : a * b * q₁ < N := (Nat.mul_le_mul_right q₁ hhi).trans_lt htrip
    have habN : a * b < N :=
      calc
        a * b = a * b * 1 := (mul_one _).symm
        _ < a * b * q₁ := Nat.mul_lt_mul_of_pos_left hq₁.one_lt (Nat.mul_pos ha.pos hb.pos)
        _ < N := habqN
    have hw_ab : shortDivisorWeight D c (a * b) = c 1 + c a + c b := by
      have hS := shortDivisorWeight_prod_primes_pairwise_gt (S := {a, b}) hD
        (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact ha
          · exact (mem_singleton.mp hx') ▸ hb)
        (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact (hab.le.trans hb4).trans hp4D
          · exact ((mem_singleton.mp hx') ▸ hb4).trans hp4D)
        (fun x hx y hy hxy => by
          rcases mem_insert.mp hx with rfl | hx' <;>
          rcases mem_insert.mp hy with rfl | hy'
          · exact False.elim (hxy rfl)
          · rw [mem_singleton.mp hy']
            exact habD
          · rw [mem_singleton.mp hx', mul_comm]
            exact habD
          · exfalso
            exact hxy ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm))
        c
      rw [prod_pair hab.ne, sum_pair hab.ne] at hS
      rw [hS, add_assoc]
    obtain ⟨hgt2, hnp2, hsf2, hμ2⟩ := squarefree_and_moebius_two_primes ha hb hab.ne
    have hge := hcons (a * b) hgt2 habN hnp2 hsf2
    rw [hμ2, Int.cast_one, one_mul, hw_ab] at hge
    obtain ⟨hgt3, hnp3, hsf3, hμ3⟩ :=
      squarefree_and_moebius_three_primes ha hb hq₁ hab ((hb4.trans hp4D).trans_lt hDq1)
    have hle := hcons (a * b * q₁) hgt3 habqN hnp3 hsf3
    rw [hμ3, Int.cast_neg, Int.cast_one, neg_one_mul,
      shortDivisorWeight_mul_prime_gt (Nat.mul_pos ha.pos hb.pos) hq₁ hDq1, hw_ab] at hle
    linarith
  have hp12 : c 1 + c p₁ + c p₂ = 0 :=
    pair_zero hp₁ hp₂ h12 le_rfl ((h23.trans h34).le) le_rfl
      (Nat.mul_le_mul (h12.trans h23).le (h23.trans h34).le)
  have hp13 : c 1 + c p₁ + c p₃ = 0 :=
    pair_zero hp₁ hp₃ (h12.trans h23) le_rfl h34.le
      (Nat.mul_le_mul_left p₁ h23.le) (Nat.mul_le_mul ((h12.trans h23).le) h34.le)
  have hp23 : c 1 + c p₂ + c p₃ = 0 :=
    pair_zero hp₂ hp₃ h23 h12.le h34.le
      (Nat.mul_le_mul h12.le h23.le) (Nat.mul_le_mul h23.le h34.le)
  have hp34 : c 1 + c p₃ + c p₄ = 0 :=
    pair_zero hp₃ hp₄ h34 (h12.trans h23).le le_rfl
      (Nat.mul_le_mul (h12.trans h23).le (h23.trans h34).le) le_rfl
  -- Step 3: Four-prime product p₁ * p₂ * p₃ * p₄ forces c 1 ≤ 0.
  have hw_four : shortDivisorWeight D c (p₁ * p₂ * p₃ * p₄) =
      c 1 + c p₁ + c p₂ + c p₃ + c p₄ := by
    let S : Finset ℕ := {p₁, p₂, p₃, p₄}
    have h1not : p₁ ∉ ({p₂, p₃, p₄} : Finset ℕ) := by
      simp [h12.ne, (h12.trans h23).ne, ((h12.trans h23).trans h34).ne]
    have h2not : p₂ ∉ ({p₃, p₄} : Finset ℕ) := by simp [h23.ne, (h23.trans h34).ne]
    have h3not : p₃ ∉ ({p₄} : Finset ℕ) := by simp [h34.ne]
    have hmem : ∀ x ∈ S, x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ := by
      intro x hx
      simpa [S] using hx
    have hS := shortDivisorWeight_prod_primes_pairwise_gt (S := S) hD
      (fun x hx => by
        rcases hmem x hx with rfl | rfl | rfl | rfl
        exacts [hp₁, hp₂, hp₃, hp₄])
      (fun x hx => by
        rcases hmem x hx with rfl | rfl | rfl | rfl
        · exact ((h12.trans h23).trans h34).le.trans hp4D
        · exact (h23.trans h34).le.trans hp4D
        · exact h34.le.trans hp4D
        · exact hp4D)
      (fun x hx y hy hxy => by
        have hmin_ge : p₁ ≤ x ∧ p₁ ≤ y := by
          constructor
          · rcases hmem x hx with rfl | rfl | rfl | rfl <;> omega
          · rcases hmem y hy with rfl | rfl | rfl | rfl <;> omega
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · have hy2 : p₂ ≤ y := by
            rcases hmem y hy with rfl | rfl | rfl | rfl <;> omega
          exact hpair.trans_le (Nat.mul_le_mul hmin_ge.1 hy2)
        · have hx2 : p₂ ≤ x := by
            rcases hmem x hx with rfl | rfl | rfl | rfl <;> omega
          calc
            D < p₁ * p₂ := hpair
            _ = p₂ * p₁ := mul_comm p₁ p₂
            _ ≤ x * y := Nat.mul_le_mul hx2 hmin_ge.2)
      c
    have hprod : ∏ x ∈ S, x = p₁ * p₂ * p₃ * p₄ := by
      dsimp [S]
      rw [prod_insert h1not, prod_insert h2not, prod_insert h3not, prod_singleton]
      ring
    have hsum : ∑ x ∈ S, c x = c p₁ + c p₂ + c p₃ + c p₄ := by
      dsimp [S]
      rw [sum_insert h1not, sum_insert h2not, sum_insert h3not, sum_singleton]
      ring
    rw [hprod, hsum] at hS
    linarith [hS]
  obtain ⟨hgt4, hnp4, hsf4, hμ4⟩ :=
    squarefree_and_moebius_four_primes hp₁ hp₂ hp₃ hp₄ h12 h23 h34
  have hc4 := hcons (p₁ * p₂ * p₃ * p₄) hgt4 hfour hnp4 hsf4
  rw [hμ4, Int.cast_one, one_mul, hw_four] at hc4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Cubic-regime collapse: for `1 ≤ D` and `64 * D ^ 3 < N`, comparing a rough semiprime and
rough triprime in `(D, 8D]` forces `c 1 = 0`. -/
theorem shortDivisorWeight_unit_eq_zero_below_cube {N D : ℕ} {c : ℕ → ℝ}
    (hD : 1 ≤ D) (hDN : 64 * D ^ 3 < N) (hcons : CompositeMoebiusConsistent N D c) :
    c 1 = 0 := by
  obtain ⟨q₁, hq₁, hDq1, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  obtain ⟨q₂, hq₂, h2Dq2, hq2_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * D) (by omega)
  obtain ⟨q₃, hq₃, h4Dq3, hq3_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * D) (by omega)
  have h12 : q₁ < q₂ := by omega
  have h23 : q₂ < q₃ := by omega
  have hq2_le' : q₂ ≤ 4 * D := by omega
  have hq3_le' : q₃ ≤ 8 * D := by omega
  have hprod3 : q₁ * q₂ * q₃ < N := by
    have hle : q₁ * q₂ * q₃ ≤ (2 * D) * (4 * D) * (8 * D) :=
      Nat.mul_le_mul (Nat.mul_le_mul hq1_le hq2_le') hq3_le'
    calc
      q₁ * q₂ * q₃ ≤ (2 * D) * (4 * D) * (8 * D) := hle
      _ = 64 * D ^ 3 := by ring
      _ < N := hDN
  have hprod2 : q₁ * q₂ < N :=
    calc
      q₁ * q₂ = q₁ * q₂ * 1 := (mul_one _).symm
      _ < q₁ * q₂ * q₃ := Nat.mul_lt_mul_of_pos_left hq₃.one_lt (Nat.mul_pos hq₁.pos hq₂.pos)
      _ < N := hprod3
  obtain ⟨hgt2, hnp2, hsf2, hμ2⟩ := squarefree_and_moebius_two_primes hq₁ hq₂ h12.ne
  have hc2 := hcons (q₁ * q₂) hgt2 hprod2 hnp2 hsf2
  rw [hμ2, Int.cast_one, one_mul,
    shortDivisorWeight_mul_prime_gt hq₁.pos hq₂ (hDq1.trans h12),
    shortDivisorWeight_prime_gt hD hq₁ hDq1] at hc2
  obtain ⟨hgt3, hnp3, hsf3, hμ3⟩ := squarefree_and_moebius_three_primes hq₁ hq₂ hq₃ h12 h23
  have hc3 := hcons (q₁ * q₂ * q₃) hgt3 hprod3 hnp3 hsf3
  rw [hμ3, Int.cast_neg, Int.cast_one, neg_one_mul,
    shortDivisorWeight_mul_prime_gt (Nat.mul_pos hq₁.pos hq₂.pos) hq₃ ((hDq1.trans h12).trans h23),
    shortDivisorWeight_mul_prime_gt hq₁.pos hq₂ (hDq1.trans h12),
    shortDivisorWeight_prime_gt hD hq₁ hDq1] at hc3
  linarith

/-- **Sub-square-root short-divisor envelope collapse.** For any `1 ≤ D` with
`max (4096 * D^2) (64 * D^3) < N` (and already `4096 * D^2 < N` once `D ≥ 289`), any divisor sum
of level `D` sign-consistent with `μ` on squarefree composites `< N` vanishes on every rough
prime `q > D`. -/
theorem shortDivisorWeight_rough_prime_eq_zero_below_sqrt {N D q : ℕ} {c : ℕ → ℝ}
    (hD : 1 ≤ D) (hN : 4096 * D ^ 2 < N) (hD_or_cube : 289 ≤ D ∨ 64 * D ^ 3 < N)
    (hcons : CompositeMoebiusConsistent N D c) (hq : q.Prime) (hDq : D < q) :
    shortDivisorWeight D c q = 0 := by
  rw [shortDivisorWeight_prime_gt hD hq hDq]
  rcases hD_or_cube with hD289 | hcube
  · let s := Nat.sqrt D
    have hs17 : 17 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_sq : s * s ≤ D := Nat.sqrt_le D
    have hD_lt : D < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D
    have h16s_le : 16 * (s + 1) ≤ D := by nlinarith
    have hs1_sq_le : (s + 1) ^ 2 ≤ 2 * D := by nlinarith
    obtain ⟨p₁, hp₁, hp1_lo, hp1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (s + 1) (by omega)
    obtain ⟨p₂, hp₂, hp2_lo, hp2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (s + 1)) (by omega)
    obtain ⟨p₃, hp₃, hp3_lo, hp3_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * (s + 1)) (by omega)
    obtain ⟨p₄, hp₄, hp4_lo, hp4_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * (s + 1)) (by omega)
    obtain ⟨q₁, hq₁, hDq1, hq1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
    obtain ⟨q₂, hq₂, hq2_lo, hq2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * D) (by omega)
    have hp2_hi' : p₂ ≤ 4 * (s + 1) := by omega
    have hp3_hi' : p₃ ≤ 8 * (s + 1) := by omega
    have hp4_hi' : p₄ ≤ 16 * (s + 1) := by omega
    have hq2_hi' : q₂ ≤ 4 * D := by omega
    have h12 : p₁ < p₂ := by omega
    have h23 : p₂ < p₃ := by omega
    have h34 : p₃ < p₄ := by omega
    have hp4D : p₄ ≤ D := hp4_hi'.trans h16s_le
    have hq12 : q₁ < q₂ := by omega
    have hpair : D < p₁ * p₂ :=
      hD_lt.trans_le (Nat.mul_le_mul hp1_lo.le (hp1_lo.trans h12).le)
    have htrip : p₃ * p₄ * q₁ < N := by
      have h1 : p₃ * p₄ * q₁ ≤ (8 * (s + 1)) * (16 * (s + 1)) * (2 * D) :=
        Nat.mul_le_mul (Nat.mul_le_mul hp3_hi' hp4_hi') hq1_hi
      have h2 : (8 * (s + 1)) * (16 * (s + 1)) * (2 * D) ≤ 512 * D ^ 2 := by
        nlinarith [hs1_sq_le]
      exact (h1.trans h2).trans_lt (by omega)
    have hfour : p₁ * p₂ * p₃ * p₄ < N := by
      have h1 : p₁ * p₂ * p₃ * p₄ ≤
          (2 * (s + 1)) * (4 * (s + 1)) * (8 * (s + 1)) * (16 * (s + 1)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hp1_hi hp2_hi') hp3_hi')
          hp4_hi'
      have h2 : (2 * (s + 1)) * (4 * (s + 1)) * (8 * (s + 1)) * (16 * (s + 1)) =
          1024 * ((s + 1) ^ 2) ^ 2 := by ring
      have h3 : ((s + 1) ^ 2) ^ 2 ≤ (2 * D) ^ 2 := Nat.pow_le_pow_left hs1_sq_le 2
      have h4 : 1024 * ((s + 1) ^ 2) ^ 2 ≤ 4096 * D ^ 2 := by nlinarith
      exact (h1.trans (h2.le.trans h4)).trans_lt hN
    have hrough : q₁ * q₂ < N := by
      calc
        q₁ * q₂ ≤ (2 * D) * (4 * D) := Nat.mul_le_mul hq1_hi hq2_hi'
        _ = 8 * D ^ 2 := by ring
        _ < N := by omega
    exact (four_prime_envelope_rigidity hD hcons hp₁ hp₂ hp₃ hp₄ hq₁ hq₂
      h12 h23 h34 hp4D hDq1 hq12 hpair htrip hfour hrough).1
  · exact shortDivisorWeight_unit_eq_zero_below_cube hD hcube hcons

/-! ## Dual hyperbola involution above `√N` (`n ≤ D^2`) -/

/-- On a squarefree integer `1 < n`, complementary divisors satisfy `μ(n / d) = μ(n) * μ(d)`. -/
theorem moebius_div_eq_mul_of_squarefree {n d : ℕ} (hsf : Squarefree n) (hd : d ∣ n) :
    moebius (n / d) = moebius n * moebius d := by
  rcases Decidable.eq_or_ne n 0 with rfl | hn0
  · exfalso; exact not_squarefree_zero hsf
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hcop : Nat.Coprime d (n / d) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hg1 : 1 < Nat.gcd d (n / d) := by
      have hg0 : Nat.gcd d (n / d) ≠ 0 := by
        intro h0
        have hd0 : d = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
        rw [hd0, zero_mul] at hmul
        exact hn0 hmul.symm
      omega
    let p := (Nat.gcd d (n / d)).minFac
    have hp : p.Prime := Nat.minFac_prime (ne_of_gt hg1)
    have hpd : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d (n / d))
    have hpq : p ∣ n / d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d (n / d))
    have hpsq : p * p ∣ n := by
      rw [← hmul]
      exact Nat.mul_dvd_mul hpd hpq
    exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpsq))
  have hμn : moebius n = moebius d * moebius (n / d) := by
    conv_lhs => rw [← hmul]
    exact isMultiplicative_moebius.map_mul_of_coprime hcop
  have hdsf : Squarefree d := hsf.squarefree_of_dvd hd
  have hμd_sq : moebius d * moebius d = 1 := by
    rw [← sq, moebius_sq]
    simp [hdsf]
  calc
    moebius (n / d) = 1 * moebius (n / d) := (one_mul _).symm
    _ = (moebius d * moebius d) * moebius (n / d) := by rw [hμd_sq]
    _ = (moebius d * moebius (n / d)) * moebius d := by ring
    _ = moebius n * moebius d := by rw [← hμn]

/-- **Dual hyperbola identity.** For any squarefree `1 < n` with `μ(n) = -1`, the truncated
Möbius divisor sum `∑_{d ∣ n, d ≤ D} μ(d)` equals the complementary sum `∑_{e ∣ n, e * D < n} μ(e)`.
When `n ≤ D^2`, the dual cutoff `n / D` is at most `D`. -/
theorem sum_moebius_le_eq_sum_moebius_mul_lt_of_neg_one {n D : ℕ}
    (hn1 : 1 < n) (hsf : Squarefree n) (hμ : moebius n = -1) :
    (∑ d ∈ n.divisors.filter (· ≤ D), moebius d) =
      ∑ e ∈ n.divisors.filter (fun e => e * D < n), moebius e := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn1
  have hfull : ∑ d ∈ n.divisors, moebius d = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [coe_mul_zeta_apply] at h
    simpa [one_apply, hn1.ne'] using h
  rw [← sum_filter_add_sum_filter_not n.divisors (· ≤ D)] at hfull
  have hbij : (∑ d ∈ n.divisors.filter (fun d => ¬ d ≤ D), moebius d) =
      -(∑ e ∈ n.divisors.filter (fun e => e * D < n), moebius e) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_div, hd_gt⟩ := mem_filter.mp hd
      rw [not_le] at hd_gt
      have hdd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdd hn0
      have hmul : (n / d) * d = n := Nat.div_mul_cancel hdd
      have hq0 : 0 < n / d := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hmul
        exact hn0.ne hmul
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdd, hn0.ne'⟩, ?_⟩
      calc
        (n / d) * D < (n / d) * d := Nat.mul_lt_mul_of_pos_left hd_gt hq0
        _ = n := hmul
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
      have h2 : d₂ ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
      calc
        d₁ = n / (n / d₁) := (Nat.div_div_self h1 hn0.ne').symm
        _ = n / (n / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self h2 hn0.ne'
    · intro e he
      obtain ⟨he_div, he_lt⟩ := mem_filter.mp he
      have hed : e ∣ n := (Nat.mem_divisors.mp he_div).1
      refine ⟨n / e, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, hn0.ne'⟩, ?_⟩,
        Nat.div_div_self hed hn0.ne'⟩
      rw [not_le]
      by_contra hle
      rw [not_lt] at hle
      have hmul : e * (n / e) ≤ e * D := Nat.mul_le_mul_left e hle
      rw [Nat.mul_div_cancel' hed] at hmul
      exact (not_le_of_gt he_lt) hmul
    · intro d hd
      have hdd : d ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hinv : moebius (n / (n / d)) = moebius n * moebius (n / d) :=
        moebius_div_eq_mul_of_squarefree hsf (Nat.div_dvd_of_dvd hdd)
      rw [Nat.div_div_self hdd hn0.ne', hμ] at hinv
      omega
  omega

end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.moebius_nonneg_of_not_prime_of_lt_minFac_cube
#print axioms GaloisForLFunctions.Goldbach.Parity.prime_iff_moebius_eq_neg_one_and_lt_minFac_cube
#print axioms GaloisForLFunctions.Goldbach.Parity.neg_sum_onePrimeCubicRough_moebius_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_prime_pair_of_neg_onePrimeCubicRough_moebius
#print axioms GaloisForLFunctions.Goldbach.Parity.shortDivisorWeight_mul_prime_gt
#print axioms GaloisForLFunctions.Goldbach.Parity.shortDivisorWeight_prod_primes_pairwise_gt
#print axioms GaloisForLFunctions.Goldbach.Parity.four_prime_envelope_rigidity
#print axioms GaloisForLFunctions.Goldbach.Parity.shortDivisorWeight_rough_prime_eq_zero_below_sqrt
#print axioms GaloisForLFunctions.Goldbach.Parity.sum_moebius_le_eq_sum_moebius_mul_lt_of_neg_one
