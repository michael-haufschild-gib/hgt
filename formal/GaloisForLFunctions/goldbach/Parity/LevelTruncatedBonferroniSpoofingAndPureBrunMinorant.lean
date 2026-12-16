import GaloisForLFunctions.RHTower.Sieve.MertensSecond

/-!
# Exact `(-1)^m C(k - 1, m)` Pure-Brun Defect Identity, Level-`U` Odd-Prime-Product `+1` Spoofing Law, and Periodic Elementary-Symmetric Brun Density

Can extending first-order Type-I prime-divisor subtraction (`m = 1`) to a higher odd inclusion–exclusion
order `m = 2 r + 1 ≥ 3` while keeping a Type-I divisor-product cutoff `(∏_{q ∈ A} q) ≤ U` (`U ≤ N`)
produce a composite-nonpositive prime minorant on `(N, 2 N]` with positive periodic mean below
`N^(1 / (2 e))`?

This module proves that hard divisor-level truncation at any `U ≤ N` destroys composite nonpositivity
across all odd orders `2 r + 1 ≥ 3` by spoofing `+1` on `(2 r + 1)`-prime products, and establishes
the exact combinatorial defect and periodic elementary-symmetric density of untruncated pure-Brun
minorants:

1. **Universal `+1` prime-spoofing of level-`U` odd-order Bonferroni sums & chained-Bertrand dyadic
   witness at `U = N`
   (`levelTruncatedBonferroniWeight_eq_one_of_odd_primeProduct`,
   `exists_dyadic_oddPrimeProduct_spoofing_level_N`):**
   - Whenever `T ⊆ S` (`∀ p ∈ S, p.Prime`) has odd cardinality `2 r + 1` and `n = ∏_{q ∈ T} q`
     satisfies `U < n` and `∀ q ∈ T, n / q ≤ U`, every proper subset `A ⊂ T` survives the cutoff `U`
     while `T` itself is dropped, evaluating `levelTruncatedBonferroniWeight S (2 r + 1) U n = +1`.
   - For every `r ≥ 1`, `1 ≤ z₀ ≤ y`, and `N` in the polynomial window `2 N ≤ y^(4 r)` and
     `2^(r (2 r + 3)) y^(2 r + 1) ≤ N`, `2 r + 1` chained Bertrand primes form a `z₀`-rough composite
     `n ∈ (N, 2 N]` on which `levelTruncatedBonferroniWeight` at full level `U = N` equals `+1 > 0`.

2. **Exact `(-1)^m C(|T| - 1, m)` pure-Brun pairing identity, odd/even bounds, & sub-cutoff coincidence
   (`pureBrunWeight_eq_signed_erase_card`,
   `pureBrunWeight_le_indicator_of_odd`,
   `indicator_le_pureBrunWeight_of_even`,
   `levelTruncatedBonferroniWeight_eq_pureBrun_of_pow_le`):**
   - Pairing subsets of `T = S.filter (· ∣ n)` around any `q₀ ∈ T` cancels all subsets of `T.erase q₀`
     of size `< m` and evaluates `pureBrunWeight S m n` identically to
     `(-1)^m · #{B ⊆ T.erase q₀ : B.card = m}`, giving `≤ 1_{∀ p ∈ S, ¬ p ∣ n}` for `m = 2 r + 1`
     and `≥ 1_{∀ p ∈ S, ¬ p ∣ n}` for `m = 2 r`.
   - When `∀ p ∈ S, p ≤ y` and `y^m ≤ U`, `levelTruncatedBonferroniWeight S m U = pureBrunWeight S m`.

3. **Exact single-period elementary-symmetric density of primorial pure-Brun weights
   (`sum_primorialPureBrunWeight_period_eq`):**
   - Across `range (Q₀ * ∏_{p ∈ S} p)` (`Q₀ ≥ 1`, `∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`),
     `∑_{n < Q₀ P_S} primorialPureBrunWeight Q₀ S m n = φ(Q₀) P_S ∑_{A ⊆ S, |A| ≤ m} (-1)^|A| ∏_{p ∈ A} (1 / p)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Subset-Divisibility Equivalence and Level-`U` Odd-Prime-Product `+1` Spoofing -/

/-- Level-`U` truncated order-`m` inclusion–exclusion divisor weight over a prime set `S`. -/
def levelTruncatedBonferroniWeight (S : Finset ℕ) (m U n : ℕ) : ℝ :=
  ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m ∧ (∏ q ∈ A, q) ≤ U ∧ (∏ q ∈ A, q) ∣ n),
    (-1 : ℝ) ^ A.card

/-- Untruncated order-`m` pure-Brun inclusion–exclusion weight over a prime set `S`. -/
def pureBrunWeight (S : Finset ℕ) (m n : ℕ) : ℝ :=
  ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m ∧ (∏ q ∈ A, q) ∣ n),
    (-1 : ℝ) ^ A.card

/-- Primorial-filtered order-`m` pure-Brun weight (`0` if `¬ n.Coprime Q₀`). -/
def primorialPureBrunWeight (Q₀ : ℕ) (S : Finset ℕ) (m n : ℕ) : ℝ :=
  if n.Coprime Q₀ then pureBrunWeight S m n else 0

private lemma prod_dvd_iff_subset_filter_dvd {S A : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hAS : A ⊆ S) (n : ℕ) :
    (∏ q ∈ A, q) ∣ n ↔ A ⊆ S.filter (fun p => p ∣ n) := by
  constructor
  · intro hdvd q hqA
    have hqdvd : q ∣ ∏ r ∈ A, r := Finset.dvd_prod_of_mem id hqA
    exact mem_filter.mpr ⟨hAS hqA, hqdvd.trans hdvd⟩
  · revert hAS
    induction A using Finset.induction_on with
    | empty =>
      intro _ _
      rw [prod_empty]
      exact one_dvd n
    | @insert p B hp_not ih =>
      intro hBS hB_dvd
      have hpT : p ∈ S.filter (fun r => r ∣ n) := hB_dvd (mem_insert_self p B)
      obtain ⟨hpS, hp_dvd_n⟩ := mem_filter.mp hpT
      have hp_pr : p.Prime := hS p hpS
      have hB_subS : B ⊆ S := fun q hq => hBS (mem_insert_of_mem hq)
      have hB_subT : B ⊆ S.filter (fun r => r ∣ n) :=
        fun q hq => hB_dvd (mem_insert_of_mem hq)
      have hprodB_dvd : (∏ q ∈ B, q) ∣ n := ih hB_subS hB_subT
      have hcop : Nat.Coprime p (∏ q ∈ B, q) := by
        refine hp_pr.coprime_iff_not_dvd.mpr ?_
        intro hdvd
        rw [Prime.dvd_finsetProd_iff hp_pr.prime] at hdvd
        obtain ⟨q, hqB, hpq⟩ := hdvd
        have hq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr (hS q (hB_subS hqB))).mp hpq
        exact hp_not (hq_eq ▸ hqB)
      rw [prod_insert hp_not]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd_n hprodB_dvd

private lemma filter_dvd_prod_eq_self {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hTS : T ⊆ S) :
    S.filter (fun p => p ∣ ∏ q ∈ T, q) = T := by
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hpS, hdvd⟩
    have hp_pr : p.Prime := hS p hpS
    rw [Prime.dvd_finsetProd_iff hp_pr.prime] at hdvd
    obtain ⟨q, hqT, hpq⟩ := hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr (hS q (hTS hqT))).mp hpq
    exact heq ▸ hqT
  · intro hpT
    exact ⟨hTS hpT, Finset.dvd_prod_of_mem id hpT⟩

private lemma sum_powerset_neg_one_pow_eq_zero {T : Finset ℕ} (hT : T.Nonempty) :
    ∑ A ∈ T.powerset, (-1 : ℝ) ^ A.card = 0 := by
  obtain ⟨q₀, hq₀⟩ := hT
  let T' := T.erase q₀
  have hsplit := (Finset.sum_filter_add_sum_filter_not T.powerset (fun A => q₀ ∈ A)
    (fun A => (-1 : ℝ) ^ A.card)).symm
  rw [hsplit]
  have hnot_eq : T.powerset.filter (fun A => ¬ q₀ ∈ A) = T'.powerset := by
    ext A
    simp only [mem_filter, mem_powerset, T']
    constructor
    · rintro ⟨hAT, hnq⟩
      intro x hx
      exact mem_erase.mpr ⟨fun hx0 => hnq (hx0 ▸ hx), hAT hx⟩
    · intro hAT'
      refine ⟨fun x hx => mem_of_mem_erase (hAT' hx), ?_⟩
      intro hqA
      exact (mem_erase.mp (hAT' hqA)).1 rfl
  have hin_eq :
      ∑ A ∈ T.powerset.filter (fun A => q₀ ∈ A), (-1 : ℝ) ^ A.card =
        -(∑ B ∈ T'.powerset, (-1 : ℝ) ^ B.card) := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij'
      (fun A _ => A.erase q₀)
      (fun B _ => insert q₀ B)
      (fun A hA => by
        obtain ⟨hAT, _⟩ := mem_filter.mp hA
        have hsub : A ⊆ T := mem_powerset.mp hAT
        exact mem_powerset.mpr fun x hx =>
          mem_erase.mpr ⟨(mem_erase.mp hx).1, hsub (mem_of_mem_erase hx)⟩)
      (fun B hB => by
        have hsub : B ⊆ T' := mem_powerset.mp hB
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_, mem_insert_self q₀ B⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hxB
        · exact hq₀
        · exact mem_of_mem_erase (hsub hxB))
      (fun A hA => insert_erase (mem_filter.mp hA).2)
      (fun B hB => by
        have hnq : q₀ ∉ B := fun h => (mem_erase.mp ((mem_powerset.mp hB) h)).1 rfl
        exact erase_insert hnq)
      (fun A hA => by
        have hqA : q₀ ∈ A := (mem_filter.mp hA).2
        have hcard : A.card = (A.erase q₀).card + 1 := by
          have _hp : 0 < A.card := card_pos.mpr ⟨q₀, hqA⟩
          rw [card_erase_of_mem hqA]; omega
        rw [hcard, pow_succ]
        ring)
  rw [hin_eq, hnot_eq, neg_add_cancel]

/-- **Universal `+1` prime-spoofing of level-`U` odd-order Bonferroni sums:**
on any odd-cardinality prime product `n = ∏_{q ∈ T} q` (`T ⊆ S`, `T.card = 2 r + 1`) with `U < n`
and `∀ q ∈ T, n / q ≤ U`, `levelTruncatedBonferroniWeight S (2 r + 1) U n = 1`. -/
theorem levelTruncatedBonferroniWeight_eq_one_of_odd_primeProduct
    {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hTS : T ⊆ S)
    {r U : ℕ} (hcard : T.card = 2 * r + 1)
    (hgt : U < ∏ q ∈ T, q)
    (hproper : ∀ q ∈ T, (∏ p ∈ T, p) / q ≤ U) :
    levelTruncatedBonferroniWeight S (2 * r + 1) U (∏ q ∈ T, q) = 1 := by
  unfold levelTruncatedBonferroniWeight
  have hfilter_eq :
      S.powerset.filter (fun A =>
        A.card ≤ 2 * r + 1 ∧ (∏ q ∈ A, q) ≤ U ∧ (∏ q ∈ A, q) ∣ ∏ q ∈ T, q) =
        T.powerset.erase T := by
    ext A
    simp only [mem_filter, mem_powerset, mem_erase]
    constructor
    · rintro ⟨hAS, _, hleU, hdvd⟩
      have hAT : A ⊆ T := by
        have h1 := (prod_dvd_iff_subset_filter_dvd hS hAS (∏ q ∈ T, q)).mp hdvd
        rwa [filter_dvd_prod_eq_self hS hTS] at h1
      have hneT : A ≠ T := by
        intro hEq
        rw [hEq] at hleU
        omega
      exact ⟨hneT, hAT⟩
    · rintro ⟨hneT, hAT⟩
      have hAS : A ⊆ S := hAT.trans hTS
      have hcard_le : A.card ≤ 2 * r + 1 := hcard ▸ Finset.card_le_card hAT
      have hdvd : (∏ q ∈ A, q) ∣ ∏ q ∈ T, q := by
        rw [prod_dvd_iff_subset_filter_dvd hS hAS (∏ q ∈ T, q),
          filter_dvd_prod_eq_self hS hTS]
        exact hAT
      have hex_miss : ∃ q₀ ∈ T, q₀ ∉ A := by
        by_contra hall
        push_neg at hall
        exact hneT (Finset.Subset.antisymm hAT hall)
      obtain ⟨q₀, hq₀T, hq₀_notA⟩ := hex_miss
      have hA_sub_erase : A ⊆ T.erase q₀ :=
        fun x hx => mem_erase.mpr ⟨fun hx0 => hq₀_notA (hx0 ▸ hx), hAT hx⟩
      have hq₀_pos : 0 < q₀ := (hS q₀ (hTS hq₀T)).pos
      have herase_prod : ∏ q ∈ T.erase q₀, q = (∏ p ∈ T, p) / q₀ := by
        have hsp : (∏ p ∈ T, p) = q₀ * ∏ q ∈ T.erase q₀, q :=
          (Finset.mul_prod_erase T id hq₀T).symm
        rw [hsp, Nat.mul_div_right _ hq₀_pos]
      have hprod_le : (∏ q ∈ A, q) ≤ U := by
        have hdiv_erase : (∏ q ∈ A, q) ∣ ∏ q ∈ T.erase q₀, q := by
          have hT' : ∀ p ∈ T.erase q₀, p.Prime :=
            fun p hp => hS p (hTS (mem_of_mem_erase hp))
          rw [prod_dvd_iff_subset_filter_dvd hT' hA_sub_erase,
            filter_dvd_prod_eq_self hT' (Subset.refl _)]
          exact hA_sub_erase
        have herase_pos : 0 < ∏ q ∈ T.erase q₀, q :=
          Finset.prod_pos fun q hq => (hS q (hTS (mem_of_mem_erase hq))).pos
        exact (Nat.le_of_dvd herase_pos hdiv_erase).trans (herase_prod ▸ hproper q₀ hq₀T)
      exact ⟨hAS, hcard_le, hprod_le, hdvd⟩
  rw [hfilter_eq]
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hT_mem : T ∈ T.powerset := mem_powerset.mpr (Subset.refl T)
  have htot := sum_powerset_neg_one_pow_eq_zero hT_ne
  rw [← Finset.sum_erase_add T.powerset _ hT_mem] at htot
  have hT_val : (-1 : ℝ) ^ T.card = -1 := by
    rw [hcard, pow_add, pow_mul]
    norm_num
  rw [hT_val] at htot
  linarith

private def bertrandExp : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) + bertrandExp k

private lemma bertrandExp_two_mul (r : ℕ) : bertrandExp (2 * r) = r * (2 * r + 1) := by
  induction r with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, bertrandExp, bertrandExp, ih]
    ring

private lemma exists_bertrand_prime_chain {y : ℕ} (hy : 1 ≤ y) :
    ∀ k : ℕ, ∃ (T : Finset ℕ) (last : ℕ),
      T.card = k ∧
      (∀ p ∈ T, p.Prime ∧ y < p ∧ p ≤ last) ∧
      y ≤ last ∧
      last ≤ 2 ^ k * y ∧
      y ^ k ≤ ∏ p ∈ T, p ∧
      (∏ p ∈ T, p) ≤ 2 ^ bertrandExp k * y ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨∅, y, card_empty, ?_, le_rfl, by simp, by simp, by simp [bertrandExp]⟩
    intro p hp
    exact False.elim (notMem_empty p hp)
  | succ m ih =>
    obtain ⟨T, last, hcard, hT, hy_last, hlast_hi, hprod_lo, hprod_hi⟩ := ih
    obtain ⟨q, hq, hlast_lt_q, hq_le_two⟩ :=
      Nat.exists_prime_lt_and_le_two_mul last (by omega)
    have hq_not : q ∉ T := fun hqT => not_le_of_gt hlast_lt_q (hT q hqT).2.2
    refine ⟨insert q T, q, ?_, ?_, hy_last.trans hlast_lt_q.le, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hq_not, hcard]
    · intro p hp
      rcases mem_insert.mp hp with rfl | hpT
      · exact ⟨hq, lt_of_le_of_lt hy_last hlast_lt_q, le_rfl⟩
      · obtain ⟨hpp, hyp, hplast⟩ := hT p hpT
        exact ⟨hpp, hyp, hplast.trans hlast_lt_q.le⟩
    · calc
        q ≤ 2 * last := hq_le_two
        _ ≤ 2 * (2 ^ m * y) := Nat.mul_le_mul_left 2 hlast_hi
        _ = 2 ^ (m + 1) * y := by rw [pow_succ']; ring
    · rw [prod_insert hq_not, pow_succ']
      exact Nat.mul_le_mul (hy_last.trans hlast_lt_q.le) hprod_lo
    · rw [prod_insert hq_not, bertrandExp, pow_add, pow_succ']
      calc
        q * ∏ p ∈ T, p
          ≤ (2 ^ (m + 1) * y) * (2 ^ bertrandExp m * y ^ m) :=
            Nat.mul_le_mul
              ((hq_le_two.trans (Nat.mul_le_mul_left 2 hlast_hi)).trans_eq (by rw [pow_succ']; ring))
              hprod_hi
        _ = (2 ^ (m + 1) * 2 ^ bertrandExp m) * (y * y ^ m) := by ring

/-- **Chained-Bertrand `(2 r + 1)`-prime composite spoofer in `(N, 2 N]` at full level `U = N`:**
for every `r ≥ 1`, `1 ≤ z₀ ≤ y`, and `N` with `2 N ≤ y^(4 r)` and `2^(r (2 r + 3)) y^(2 r + 1) ≤ N`,
there exists a `z₀`-rough composite `n ∈ (N, 2 N]` on which `levelTruncatedBonferroniWeight` at
level `U = N` evaluates to `+1`. -/
theorem exists_dyadic_oddPrimeProduct_spoofing_level_N
    {r z₀ y N : ℕ} (hr : 1 ≤ r) (hz₀ : 1 ≤ z₀) (hzy : z₀ ≤ y)
    (hlo_y : 2 * N ≤ y ^ (4 * r))
    (hhi_y : 2 ^ (r * (2 * r + 3)) * y ^ (2 * r + 1) ≤ N) :
    ∃ n ∈ Ioc N (2 * N),
      z₀ < n.minFac ∧
      ¬ n.Prime ∧
      levelTruncatedBonferroniWeight
        ((Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime) (2 * r + 1) N n = 1 := by
  have hy1 : 1 ≤ y := hz₀.trans hzy
  obtain ⟨T₀, last, hcard₀, hT₀, hy_last, hlast_hi, hprod_lo, hprod_hi⟩ :=
    exists_bertrand_prime_chain hy1 (2 * r)
  rw [bertrandExp_two_mul] at hprod_hi
  let P : ℕ := ∏ p ∈ T₀, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hT₀ p hp).1.pos
  have hlast_P_le_N : last * P ≤ N := by
    calc
      last * P ≤ (2 ^ (2 * r) * y) * (2 ^ (r * (2 * r + 1)) * y ^ (2 * r)) :=
        Nat.mul_le_mul hlast_hi hprod_hi
      _ = 2 ^ (2 * r + r * (2 * r + 1)) * y ^ (2 * r + 1) := by
        rw [pow_add 2 (2 * r) (r * (2 * r + 1)), pow_succ y (2 * r)]; ring
      _ = 2 ^ (r * (2 * r + 3)) * y ^ (2 * r + 1) := by
        congr 2; ring
      _ ≤ N := hhi_y
  have hlast_le_div : last ≤ N / P := (Nat.le_div_iff_mul_le hP_pos).mpr hlast_P_le_N
  obtain ⟨q, hq, hdiv_lt_q, hq_le_two⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (N / P) (by omega)
  have hlast_lt_q : last < q := lt_of_le_of_lt hlast_le_div hdiv_lt_q
  have hq_not : q ∉ T₀ := fun hqT => not_le_of_gt hlast_lt_q (hT₀ q hqT).2.2
  let T : Finset ℕ := insert q T₀
  let n : ℕ := ∏ p ∈ T, p
  have hn_eq : n = P * q := by
    dsimp only [n, T, P]
    rw [prod_insert hq_not, mul_comm]
  have hN_lt_n : N < n := by
    rw [hn_eq]
    have hdm : P * (N / P) + N % P = N := Nat.div_add_mod N P
    have hmod_lt : N % P < P := Nat.mod_lt N hP_pos
    calc
      N = P * (N / P) + N % P := hdm.symm
      _ < P * (N / P) + P := Nat.add_lt_add_left hmod_lt _
      _ = P * (N / P + 1) := by ring
      _ ≤ P * q := Nat.mul_le_mul_left P hdiv_lt_q
  have hn_le_2N : n ≤ 2 * N := by
    rw [hn_eq]
    have hmd : P * (N / P) ≤ N := Nat.mul_div_le N P
    calc
      P * q ≤ P * (2 * (N / P)) := Nat.mul_le_mul_left P hq_le_two
      _ = 2 * (P * (N / P)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hmd
  have h2N_le_Psq : 2 * N ≤ P * P := by
    calc
      2 * N ≤ y ^ (4 * r) := hlo_y
      _ = y ^ (2 * r) * y ^ (2 * r) := by rw [← pow_add]; congr 1; omega
      _ ≤ P * P := Nat.mul_le_mul hprod_lo hprod_lo
  have hq_le_D : q ≤ Nat.sqrt (2 * N) := by
    refine Nat.le_sqrt.mpr ?_
    have hmul : (q * q) * (P * P) ≤ (2 * N) * (P * P) := by
      calc
        (q * q) * (P * P) = (P * q) * (P * q) := by ring
        _ ≤ (2 * N) * (2 * N) := by rw [← hn_eq]; exact Nat.mul_le_mul hn_le_2N hn_le_2N
        _ ≤ (2 * N) * (P * P) := Nat.mul_le_mul_left (2 * N) h2N_le_Psq
    exact le_of_mul_le_mul_right hmul (Nat.mul_pos hP_pos hP_pos)
  let S := (Ioc z₀ (Nat.sqrt (2 * N))).filter Nat.Prime
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hTS : T ⊆ S := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp₀
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt (hzy.trans hy_last) hlast_lt_q, hq_le_D⟩, hq⟩
    · obtain ⟨hpp, hyp, hplast⟩ := hT₀ p hp₀
      exact mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hzy hyp, (hplast.trans hlast_lt_q.le).trans hq_le_D⟩, hpp⟩
  have hT_card : T.card = 2 * r + 1 := by
    dsimp only [T]
    rw [card_insert_of_notMem hq_not, hcard₀]
  have _hP_gt1 : 1 < P := by
    have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₁, hp₁⟩ := hT₀_ne
    have hp₁_pr : p₁.Prime := (hT₀ p₁ hp₁).1
    have _hrest_pos : 0 < ∏ p ∈ T₀.erase p₁, p :=
      Finset.prod_pos fun p hp => (hT₀ p (mem_of_mem_erase hp)).1.pos
    have hsp : P = p₁ * ∏ p ∈ T₀.erase p₁, p := (Finset.mul_prod_erase T₀ id hp₁).symm
    rw [hsp]
    nlinarith [hp₁_pr.two_le]
  have hn_not_prime : ¬ n.Prime := by
    rw [hn_eq]
    exact Nat.not_prime_mul (by omega) hq.ne_one
  have _hn_gt1 : 1 < n := by
    rw [hn_eq]
    nlinarith [hq.two_le]
  have hn_minFac : z₀ < n.minFac := by
    have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ ∏ p ∈ T, p := Nat.minFac_dvd n
    rw [Prime.dvd_finsetProd_iff hm_pr.prime] at hm_dvd
    obtain ⟨p, hpT, hmp⟩ := hm_dvd
    have hpS := hTS hpT
    have heq : n.minFac = p := (Nat.prime_dvd_prime_iff_eq hm_pr (hS_pr p hpS)).mp hmp
    rw [heq]
    exact (mem_Ioc.mp (mem_filter.mp hpS).1).1
  have hproper : ∀ p ∈ T, (∏ x ∈ T, x) / p ≤ N := by
    intro p hpT
    have hp_pr : p.Prime := hS_pr p (hTS hpT)
    have hsp : (∏ x ∈ T, x) = p * ∏ x ∈ T.erase p, x :=
      (Finset.mul_prod_erase T id hpT).symm
    have hle2N : p * ((∏ x ∈ T, x) / p) ≤ 2 * N := by
      have h1 : (∏ x ∈ T, x) / p = ∏ x ∈ T.erase p, x := by
        rw [hsp, Nat.mul_div_right _ hp_pr.pos]
      rw [h1, ← hsp]
      exact hn_le_2N
    have h2le : 2 * ((∏ x ∈ T, x) / p) ≤ p * ((∏ x ∈ T, x) / p) :=
      Nat.mul_le_mul_right _ hp_pr.two_le
    omega
  refine ⟨n, mem_Ioc.mpr ⟨hN_lt_n, hn_le_2N⟩, hn_minFac, hn_not_prime, ?_⟩
  exact levelTruncatedBonferroniWeight_eq_one_of_odd_primeProduct
    hS_pr hTS hT_card hN_lt_n hproper

/-! ## §2. Exact `(-1)^m C(|T| - 1, m)` Pure-Brun Defect Identity, Odd/Even Bounds, & Sub-Cutoff Coincidence -/

/-- **Exact `(-1)^m C(|T| - 1, m)` pure-Brun pairing identity:**
for `∀ p ∈ S, p.Prime` and any `q₀ ∈ T := S.filter (· ∣ n)`, `pureBrunWeight S m n` equals
`(-1)^m` times the number of size-`m` subsets of `T.erase q₀`. -/
theorem pureBrunWeight_eq_signed_erase_card {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (m n : ℕ) {q₀ : ℕ} (hq₀ : q₀ ∈ S.filter (fun p => p ∣ n)) :
    pureBrunWeight S m n =
      ((-1 : ℝ) ^ m) *
        ((((((S.filter (fun p => p ∣ n)).erase q₀).powerset.filter
          (fun B => B.card = m)).card) : ℕ) : ℝ) := by
  let T := S.filter (fun p => p ∣ n)
  let T' := T.erase q₀
  unfold pureBrunWeight
  have hdom :
      S.powerset.filter (fun A => A.card ≤ m ∧ (∏ q ∈ A, q) ∣ n) =
        T.powerset.filter (fun A => A.card ≤ m) := by
    ext A
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hAS, hle, hdvd⟩
      exact ⟨(prod_dvd_iff_subset_filter_dvd hS hAS n).mp hdvd, hle⟩
    · rintro ⟨hAT, hle⟩
      have hAS : A ⊆ S := hAT.trans (filter_subset _ S)
      exact ⟨hAS, hle, (prod_dvd_iff_subset_filter_dvd hS hAS n).mpr hAT⟩
  rw [hdom]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (T.powerset.filter (fun A => A.card ≤ m)) (fun A => q₀ ∈ A)
    (fun A => (-1 : ℝ) ^ A.card)).symm
  rw [hsplit]
  have hnot_eq :
      (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => ¬ q₀ ∈ A) =
        T'.powerset.filter (fun B => B.card ≤ m) := by
    ext B
    simp only [mem_filter, mem_powerset, T']
    constructor
    · rintro ⟨⟨hBT, hle⟩, hnq⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun hx0 => hnq (hx0 ▸ hx), hBT hx⟩, hle⟩
    · rintro ⟨hBT', hle⟩
      refine ⟨⟨fun x hx => mem_of_mem_erase (hBT' hx), hle⟩, ?_⟩
      intro hqB
      exact (mem_erase.mp (hBT' hqB)).1 rfl
  have hin_eq :
      ∑ A ∈ (T.powerset.filter (fun A => A.card ≤ m)).filter (fun A => q₀ ∈ A),
          (-1 : ℝ) ^ A.card =
        -(∑ B ∈ T'.powerset.filter (fun B => B.card < m), (-1 : ℝ) ^ B.card) := by
    rw [← sum_neg_distrib]
    refine Finset.sum_bij'
      (fun A _ => A.erase q₀)
      (fun B _ => insert q₀ B)
      (fun A hA => by
        obtain ⟨⟨hAT_p, hle⟩, hqA⟩ := mem_filter.mp hA
        have hAT : A ⊆ T := mem_powerset.mp hAT_p
        have hpos : 0 < A.card := card_pos.mpr ⟨q₀, hqA⟩
        have hlt : (A.erase q₀).card < m := by
          rw [card_erase_of_mem hqA]; omega
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hlt⟩
        intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hAT (mem_of_mem_erase hx)⟩)
      (fun B hB => by
        obtain ⟨hBT'_p, hlt⟩ := mem_filter.mp hB
        have hBT' : B ⊆ T' := mem_powerset.mp hBT'_p
        have hnq : q₀ ∉ B := fun h => (mem_erase.mp (hBT' h)).1 rfl
        have hle : (insert q₀ B).card ≤ m := by
          rw [card_insert_of_notMem hnq]; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, hle⟩, mem_insert_self q₀ B⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hxB
        · exact hq₀
        · exact mem_of_mem_erase (hBT' hxB))
      (fun A hA => insert_erase (mem_filter.mp hA).2)
      (fun B hB => by
        have hBT' : B ⊆ T' := mem_powerset.mp (mem_filter.mp hB).1
        have hnq : q₀ ∉ B := fun h => (mem_erase.mp (hBT' h)).1 rfl
        exact erase_insert hnq)
      (fun A hA => by
        have hqA : q₀ ∈ A := (mem_filter.mp hA).2
        have hcard : A.card = (A.erase q₀).card + 1 := by
          have hp : 0 < A.card := card_pos.mpr ⟨q₀, hqA⟩
          rw [card_erase_of_mem hqA]; omega
        rw [hcard, pow_succ]
        ring)
  rw [hin_eq, hnot_eq]
  have hle_split := (Finset.sum_filter_add_sum_filter_not
    (T'.powerset.filter (fun B => B.card ≤ m)) (fun B => B.card = m)
    (fun B => (-1 : ℝ) ^ B.card)).symm
  have heq_m :
      (T'.powerset.filter (fun B => B.card ≤ m)).filter (fun B => B.card = m) =
        T'.powerset.filter (fun B => B.card = m) := by
    ext B; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2⟩
  have hlt_m :
      (T'.powerset.filter (fun B => B.card ≤ m)).filter (fun B => ¬ B.card = m) =
        T'.powerset.filter (fun B => B.card < m) := by
    ext B; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, hle⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne hle hne⟩
    · rintro ⟨h1, hlt⟩; exact ⟨⟨h1, hlt.le⟩, hlt.ne⟩
  rw [heq_m, hlt_m] at hle_split
  have hconst_m :
      ∑ B ∈ T'.powerset.filter (fun B => B.card = m), (-1 : ℝ) ^ B.card =
        ((-1 : ℝ) ^ m) * (((T'.powerset.filter (fun B => B.card = m)).card : ℕ) : ℝ) := by
    have hpt : ∀ B ∈ T'.powerset.filter (fun B => B.card = m),
        (-1 : ℝ) ^ B.card = (-1 : ℝ) ^ m :=
      fun B hB => by rw [(mem_filter.mp hB).2]
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst_m] at hle_split
  dsimp only [T', T] at hle_split ⊢
  linarith

private lemma pureBrunWeight_of_no_prime_dvd {S : Finset ℕ} (m n : ℕ)
    (hnone : ∀ p ∈ S, ¬ p ∣ n) :
    pureBrunWeight S m n = 1 := by
  unfold pureBrunWeight
  have hsing : S.powerset.filter (fun A => A.card ≤ m ∧ (∏ q ∈ A, q) ∣ n) = {∅} := by
    ext A
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hAS, _, hdvd⟩
      by_contra hne
      obtain ⟨p, hpA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hnone p (hAS hpA) ((Finset.dvd_prod_of_mem id hpA).trans hdvd)
    · rintro rfl
      exact ⟨empty_subset S, Nat.zero_le m, by rw [prod_empty]; exact one_dvd n⟩
  rw [hsing, sum_singleton, card_empty, pow_zero]

/-- **Odd-order pure-Brun minorant inequality (`m = 2 r + 1`):**
for every prime set `S` and `r, n : ℕ`, `pureBrunWeight S (2 r + 1) n ≤ 1_{∀ p ∈ S, ¬ p ∣ n}`. -/
theorem pureBrunWeight_le_indicator_of_odd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (r n : ℕ) :
    pureBrunWeight S (2 * r + 1) n ≤ (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) := by
  by_cases hnone : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hnone, pureBrunWeight_of_no_prime_dvd (2 * r + 1) n hnone]
  · rw [if_neg hnone]
    push_neg at hnone
    obtain ⟨q₀, hq₀S, hq₀_dvd⟩ := hnone
    rw [pureBrunWeight_eq_signed_erase_card hS (2 * r + 1) n (mem_filter.mpr ⟨hq₀S, hq₀_dvd⟩)]
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hpow]
    have hnn : (0 : ℝ) ≤
        (((((S.filter (fun p => p ∣ n)).erase q₀).powerset.filter
          (fun B => B.card = 2 * r + 1)).card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith [hnn]

/-- **Even-order pure-Brun majorant inequality (`m = 2 r`):**
for every prime set `S` and `r, n : ℕ`, `1_{∀ p ∈ S, ¬ p ∣ n} ≤ pureBrunWeight S (2 r) n`. -/
theorem indicator_le_pureBrunWeight_of_even {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (r n : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ≤ pureBrunWeight S (2 * r) n := by
  by_cases hnone : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hnone, pureBrunWeight_of_no_prime_dvd (2 * r) n hnone]
  · rw [if_neg hnone]
    push_neg at hnone
    obtain ⟨q₀, hq₀S, hq₀_dvd⟩ := hnone
    rw [pureBrunWeight_eq_signed_erase_card hS (2 * r) n (mem_filter.mpr ⟨hq₀S, hq₀_dvd⟩)]
    have hpow : (-1 : ℝ) ^ (2 * r) = 1 := by
      rw [pow_mul]; norm_num
    rw [hpow, one_mul]
    exact Nat.cast_nonneg _

/-- **Sub-cutoff coincidence (`1 ≤ y`, `y^m ≤ U`):**
when `1 ≤ y`, every `p ∈ S` satisfies `p ≤ y`, and `y ^ m ≤ U`, `levelTruncatedBonferroniWeight S m U n`
coincides identically with `pureBrunWeight S m n`. -/
theorem levelTruncatedBonferroniWeight_eq_pureBrun_of_pow_le
    {S : Finset ℕ} {y m U : ℕ} (hy1 : 1 ≤ y) (hy : ∀ p ∈ S, p ≤ y) (hpow : y ^ m ≤ U) (n : ℕ) :
    levelTruncatedBonferroniWeight S m U n = pureBrunWeight S m n := by
  unfold levelTruncatedBonferroniWeight pureBrunWeight
  congr 1
  ext A
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hAS, hle, _, hdvd⟩
    exact ⟨hAS, hle, hdvd⟩
  · rintro ⟨hAS, hle, hdvd⟩
    refine ⟨hAS, hle, ?_, hdvd⟩
    calc
      ∏ q ∈ A, q ≤ ∏ _q ∈ A, y :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => hy q (hAS hq))
      _ = y ^ A.card := by rw [prod_const]
      _ ≤ y ^ m := Nat.pow_le_pow_right hy1 hle
      _ ≤ U := hpow

/-! ## §3. Exact Single-Period Elementary-Symmetric Density of Primorial Pure-Brun Weights -/

private lemma card_range_mul_coprime_eq_brun {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (K : ℕ) :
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

private lemma coprime_prod_of_subset {Q₀ : ℕ} {S A : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) (hAS : A ⊆ S) :
    Nat.Coprime (∏ q ∈ A, q) Q₀ := by
  revert hAS
  induction A using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty]
    exact Nat.coprime_one_left Q₀
  | @insert p B hp_not ih =>
    intro hBS
    obtain ⟨hp_pr, hp_ndvd⟩ := hS p (hBS (mem_insert_self p B))
    have hpQ : Nat.Coprime p Q₀ := hp_pr.coprime_iff_not_dvd.mpr hp_ndvd
    have hBQ : Nat.Coprime (∏ q ∈ B, q) Q₀ := ih (fun q hq => hBS (mem_insert_of_mem hq))
    rw [prod_insert hp_not]
    exact hpQ.mul_left hBQ

private lemma card_range_mul_coprime_dvd_subset_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀)
    {S A : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) (hAS : A ⊆ S) :
    ((range (Q₀ * ∏ p ∈ S, p)).filter (fun n => n.Coprime Q₀ ∧ (∏ q ∈ A, q) ∣ n)).card =
      Q₀.totient * ∏ q ∈ S \ A, q := by
  let d : ℕ := ∏ q ∈ A, q
  let K : ℕ := ∏ q ∈ S \ A, q
  have hd_pos : 0 < d := Finset.prod_pos fun q hq => (hS q (hAS hq)).1.pos
  have hd_cop : Nat.Coprime d Q₀ := coprime_prod_of_subset hS hAS
  have hP_split : (∏ p ∈ S, p) = d * K := by
    dsimp only [d, K]
    rw [← Finset.prod_sdiff hAS, mul_comm]
  have hbij :
      ((range (Q₀ * ∏ p ∈ S, p)).filter (fun n => n.Coprime Q₀ ∧ d ∣ n)).card =
        ((range (Q₀ * K)).filter (fun m => m.Coprime Q₀)).card := by
    refine Finset.card_bij
      (fun n _ => n / d)
      (fun n hn => by
        obtain ⟨hn_r, hcop, hdvd⟩ := mem_filter.mp hn
        have hn_lt := mem_range.mp hn_r
        rw [hP_split, show Q₀ * (d * K) = d * (Q₀ * K) by ring] at hn_lt
        obtain ⟨m, rfl⟩ := hdvd
        rw [Nat.mul_div_right m hd_pos]
        have hm_lt : m < Q₀ * K := (Nat.mul_lt_mul_left hd_pos).mp hn_lt
        have hm_cop : m.Coprime Q₀ := (Nat.coprime_mul_iff_left.mp hcop).2
        exact mem_filter.mpr ⟨mem_range.mpr hm_lt, hm_cop⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        obtain ⟨_, _, k₁, rfl⟩ := mem_filter.mp hn₁
        obtain ⟨_, _, k₂, rfl⟩ := mem_filter.mp hn₂
        rw [Nat.mul_div_right k₁ hd_pos, Nat.mul_div_right k₂ hd_pos] at heq
        rw [heq])
      (fun m hm => by
        obtain ⟨hm_r, hm_cop⟩ := mem_filter.mp hm
        have hm_lt := mem_range.mp hm_r
        have hdm_lt : d * m < Q₀ * ∏ p ∈ S, p := by
          rw [hP_split, show Q₀ * (d * K) = d * (Q₀ * K) by ring]
          exact (Nat.mul_lt_mul_left hd_pos).mpr hm_lt
        have hdm_cop : (d * m).Coprime Q₀ := Nat.coprime_mul_iff_left.mpr ⟨hd_cop, hm_cop⟩
        exact ⟨d * m, mem_filter.mpr ⟨mem_range.mpr hdm_lt, hdm_cop, dvd_mul_right d m⟩,
          Nat.mul_div_right m hd_pos⟩)
  rw [hbij, card_range_mul_coprime_eq_brun hQ₀ K]

/-- **Exact single-period elementary-symmetric density of `primorialPureBrunWeight` (`Q₀ ≥ 1`):**
across one full period `range (Q₀ * ∏_{p ∈ S} p)` (`∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀`),
`∑_{n < Q₀ P_S} primorialPureBrunWeight Q₀ S m n = φ(Q₀) P_S ∑_{A ⊆ S, |A| ≤ m} (-1)^|A| ∏_{p ∈ A} (1 / p)`. -/
theorem sum_primorialPureBrunWeight_period_eq {Q₀ : ℕ} (hQ₀ : 1 ≤ Q₀) (m : ℕ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ Q₀) :
    ∑ n ∈ range (Q₀ * ∏ p ∈ S, p), primorialPureBrunWeight Q₀ S m n =
      (Q₀.totient : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) *
        ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m),
          ((-1 : ℝ) ^ A.card) * ∏ p ∈ A, (1 / (p : ℝ)) := by
  let P_S : ℕ := ∏ p ∈ S, p
  change ∑ n ∈ range (Q₀ * P_S), primorialPureBrunWeight Q₀ S m n =
    (Q₀.totient : ℝ) * (P_S : ℝ) *
      ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m),
        ((-1 : ℝ) ^ A.card) * ∏ p ∈ A, (1 / (p : ℝ))
  unfold primorialPureBrunWeight pureBrunWeight
  rw [← sum_filter]
  let C := (range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀)
  have hrw : ∀ n ∈ C,
      ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m ∧ (∏ q ∈ A, q) ∣ n), (-1 : ℝ) ^ A.card =
        ∑ A ∈ S.powerset.filter (fun A => A.card ≤ m),
          if (∏ q ∈ A, q) ∣ n then (-1 : ℝ) ^ A.card else 0 := by
    intro n _
    rw [← sum_filter, filter_filter]
  rw [sum_congr rfl hrw, sum_comm, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hAS_p, _⟩ := mem_filter.mp hA
  have hAS : A ⊆ S := mem_powerset.mp hAS_p
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
  have hcnt := card_range_mul_coprime_dvd_subset_eq hQ₀ hS hAS
  change (((range (Q₀ * P_S)).filter (fun n => n.Coprime Q₀ ∧ (∏ q ∈ A, q) ∣ n)).card : ℝ) *
    ((-1 : ℝ) ^ A.card) = _
  rw [hcnt]
  have hd_ne : (((∏ q ∈ A, q : ℕ) : ℝ)) ≠ 0 := by
    have hpos : 0 < ∏ q ∈ A, q := Finset.prod_pos fun q hq => (hS q (hAS hq)).1.pos
    exact_mod_cast hpos.ne'
  have hsplit : (P_S : ℝ) = (((∏ q ∈ A, q : ℕ) : ℝ)) * (((∏ q ∈ S \ A, q : ℕ) : ℝ)) := by
    have hn : P_S = (∏ q ∈ A, q) * (∏ q ∈ S \ A, q) := by
      dsimp only [P_S]
      rw [← Finset.prod_sdiff hAS, mul_comm]
    exact_mod_cast hn
  have hinv_prod : ∏ p ∈ A, (1 / (p : ℝ)) = 1 / (((∏ q ∈ A, q : ℕ) : ℝ)) := by
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine prod_congr rfl fun p _ => one_div _
  rw [Nat.cast_mul, hsplit, hinv_prod]
  calc
    (Q₀.totient : ℝ) * (((∏ q ∈ S \ A, q : ℕ) : ℝ)) * ((-1 : ℝ) ^ A.card)
      = (Q₀.totient : ℝ) * (((∏ q ∈ S \ A, q : ℕ) : ℝ)) *
          ((((∏ q ∈ A, q : ℕ) : ℝ)) * (1 / (((∏ q ∈ A, q : ℕ) : ℝ)))) * ((-1 : ℝ) ^ A.card) := by
          rw [mul_one_div_cancel hd_ne, mul_one]
    _ = (Q₀.totient : ℝ) * ((((∏ q ∈ A, q : ℕ) : ℝ)) * (((∏ q ∈ S \ A, q : ℕ) : ℝ))) *
          (((-1 : ℝ) ^ A.card) * (1 / (((∏ q ∈ A, q : ℕ) : ℝ)))) := by ring

#print axioms levelTruncatedBonferroniWeight_eq_one_of_odd_primeProduct
#print axioms exists_dyadic_oddPrimeProduct_spoofing_level_N
#print axioms pureBrunWeight_eq_signed_erase_card
#print axioms pureBrunWeight_le_indicator_of_odd
#print axioms indicator_le_pureBrunWeight_of_even
#print axioms levelTruncatedBonferroniWeight_eq_pureBrun_of_pow_le
#print axioms sum_primorialPureBrunWeight_period_eq

end
end GaloisForLFunctions.Goldbach.Parity
