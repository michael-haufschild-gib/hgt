import GaloisForLFunctions.goldbach.Parity.FullRangeBuchstabAndMixedSemiprimeDominance

/-!
# Cubic-Rough Pair-Divisor Singleton Collapse, Level-`U` Bonferroni Buchstab Identity, and Exact Chen Fibre-Switching Decomposition

Can adding a second-order Bonferroni / Selberg pair-divisor correction at a sub-`M` level of
distribution `U` (e.g. `U = M^(1/2)` or `U = M^(1 - ε)`) to `fullRangeBuchstabWeight M z` eliminate
the `-1` sub-`√M` semiprime defect on Goldbach complements `M - p`?

This module proves that pair divisibility collapses to a singleton equation in the cubic-rough
regime, trapping every level-`U` divisor correction inside `[M - U, M)`, and establishes the exact
Chen fibre-switching identity that replaces `M - p` divisibility by two-form prime-pair fibres:

1. **Cubic-rough pair-divisor singleton collapse (`subSqrt_pair_dvd_rough_iff_eq`):**
   For every `1 ≤ n < M ≤ z ^ 3` with `z ≤ n.minFac` and every `z ≤ q₁ < q₂`,
   `q₁ * q₂ ∣ n ↔ n = q₁ * q₂` (any cofactor `k ≥ 2` would satisfy `k ≥ k.minFac ≥ n.minFac ≥ z`,
   forcing `n = q₁ * q₂ * k > z ^ 3 ≥ M`).

2. **Level-`U` Bonferroni Buchstab minorant, unit evaluation, and `[M - U, M)` tail localization
   (`bonferroniBuchstabWeight_le_prime_indicator`, `bonferroniBuchstabWeight_unit_eq`,
   `bonferroniBuchstabWeight_eq_fullRange_of_gt`, `sum_bonferroni_sub_fullRange_le_tail`):**
   For `n < M ≤ z ^ 3` and `c ≤ 1`, `bonferroniBuchstabWeight M z U c n` remains a valid prime
   minorant, equals `1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n} - 1_{IsSubSqrtSemiprime M z n ∧ U < n}` at
   `c ≡ 1`, agrees identically with `fullRangeBuchstabWeight M z n` for every `n > U` (`p < M - U`),
   and gains at most `#{p < M prime : M - U ≤ p} ≤ U` summed over all primes `p < M`.

3. **Exact Chen fibre-switching decomposition (`card_subSqrtSemiprime_complements_eq_fibre_sum`,
   `large_prime_pairs_eq_fullRangeBuchstab_add_switched_fibres`):**
   For **every** `M, z : ℕ` (without assuming `M ≤ z ^ 3`),
   `#{p < M prime : IsSubSqrtSemiprime M z (M - p)} =
    ∑_{q₁ ∈ subSqrtPrimeShell M z} #{q₂ ∈ (q₁, ⌊√M⌋] prime : (M - q₁ * q₂).Prime}`,
   via the explicit bijection `p ↦ ⟨(M - p).minFac, (M - p) / (M - p).minFac⟩` with inverse
   `⟨q₁, q₂⟩ ↦ M - q₁ * q₂`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

set_option autoImplicit false

/-! ## §1. Cubic-Rough Pair-Divisor Singleton Collapse -/

/-- **Cubic-rough pair-divisor singleton collapse:**
whenever `1 ≤ n < M ≤ z ^ 3`, `z ≤ n.minFac`, and `z ≤ q₁ < q₂`, divisibility `q₁ * q₂ ∣ n` holds
if and only if `n = q₁ * q₂` (no proper multiple `k ≥ 2` can be `z`-rough below `z ^ 3`). -/
theorem subSqrt_pair_dvd_rough_iff_eq {M z n q₁ q₂ : ℕ}
    (hn1 : 1 ≤ n) (hnM : n < M) (hMz : M ≤ z ^ 3) (hrough : z ≤ n.minFac)
    (hzq₁ : z ≤ q₁) (hlt : q₁ < q₂) :
    q₁ * q₂ ∣ n ↔ n = q₁ * q₂ := by
  constructor
  · rintro ⟨k, hk⟩
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk
      omega
    · rw [hk, mul_one]
    · exfalso
      have hz1 : 1 ≤ z := by
        by_contra hz0
        have hz_eq : z = 0 := by omega
        rw [hz_eq] at hMz
        omega
      have hr_pr : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hr_dvd_n : k.minFac ∣ n :=
        (Nat.minFac_dvd k).trans ⟨q₁ * q₂, by rw [hk, mul_comm]⟩
      have hzk : z ≤ k :=
        hrough.trans ((Nat.minFac_le_of_dvd hr_pr.two_le hr_dvd_n).trans (Nat.minFac_le (by omega)))
      have hprod12 : z * (z + 1) ≤ q₁ * q₂ := Nat.mul_le_mul hzq₁ (by omega)
      have hprod123 : (z * (z + 1)) * z ≤ (q₁ * q₂) * k := Nat.mul_le_mul hprod12 hzk
      have hgt_cube : z ^ 3 < (z * (z + 1)) * z := by nlinarith
      have hlt_cube : (q₁ * q₂) * k < z ^ 3 := by omega
      omega
  · rintro rfl
    exact dvd_refl _

/-! ## §2. Level-`U` Second-Order Bonferroni Buchstab Minorant & Tail Localization -/

/-- Ordered prime-pair divisors of `n` in `subSqrtPrimeShell M z` up to level `U`. -/
def bonferroniPairSet (M z U n : ℕ) : Finset (ℕ × ℕ) :=
  (subSqrtPrimeShell M z ×ˢ subSqrtPrimeShell M z).filter
    (fun qq => qq.1 < qq.2 ∧ qq.1 * qq.2 ≤ U ∧ qq.1 * qq.2 ∣ n)

/-- Second-order Bonferroni / Selberg pair-divisor rough Buchstab weight at level `U`. -/
def bonferroniBuchstabWeight (M z U : ℕ) (c : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n ∧ z ≤ n.minFac then
    fullRangeBuchstabWeight M z n + ∑ qq ∈ bonferroniPairSet M z U n, c qq
  else 0

private theorem bonferroniPairSet_eq_of_cubicRough {M z U n : ℕ}
    (hn2 : 2 ≤ n) (hnM : n < M) (hMz : M ≤ z ^ 3) (hrough : z ≤ n.minFac) :
    bonferroniPairSet M z U n =
      if IsSubSqrtSemiprime M z n ∧ n ≤ U then {(n.minFac, n / n.minFac)} else ∅ := by
  by_cases hcond : IsSubSqrtSemiprime M z n ∧ n ≤ U
  · rw [if_pos hcond]
    rcases hcond with ⟨⟨q₁, q₂, hq₁, hq₂, hzq₁, hlt, hq₂D, hmul⟩, hnU⟩
    have hmin : n.minFac = q₁ := hmul ▸ minFac_mul_prime_of_lt hq₁ hq₂ hlt
    have hdiv : n / n.minFac = q₂ := by
      rw [hmin, hmul, Nat.mul_div_right q₂ hq₁.pos]
    rw [hmin, hdiv]
    ext ⟨r₁, r₂⟩
    simp only [bonferroniPairSet, mem_filter, mem_product, subSqrtPrimeShell, mem_Icc,
      mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hzr₁, _⟩, hr₁⟩, ⟨_, hr₂⟩⟩, hrlt, _, hdvd⟩
      have heq_n : n = r₁ * r₂ :=
        (subSqrt_pair_dvd_rough_iff_eq (by omega) hnM hMz hrough hzr₁ hrlt).mp hdvd
      have hmin_r : n.minFac = r₁ := heq_n ▸ minFac_mul_prime_of_lt hr₁ hr₂ hrlt
      have hr₁_eq : r₁ = q₁ := hmin_r.symm.trans hmin
      have hr₂_eq : r₂ = q₂ := by
        have hmul_eq : r₁ * r₂ = q₁ * q₂ := heq_n.symm.trans hmul
        rw [hr₁_eq] at hmul_eq
        exact Nat.eq_of_mul_eq_mul_left hq₁.pos hmul_eq
      exact ⟨hr₁_eq, hr₂_eq⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨hzq₁, hlt.le.trans hq₂D⟩, hq₁⟩, ⟨⟨hzq₁.trans hlt.le, hq₂D⟩, hq₂⟩⟩,
        hlt, hmul ▸ hnU, hmul ▸ dvd_refl _⟩
  · rw [if_neg hcond]
    refine eq_empty_iff_forall_notMem.mpr fun ⟨r₁, r₂⟩ hmem => ?_
    simp only [bonferroniPairSet, mem_filter, mem_product, subSqrtPrimeShell, mem_Icc] at hmem
    rcases hmem with ⟨⟨⟨⟨hzr₁, _⟩, hr₁⟩, ⟨⟨_, hr₂D⟩, hr₂⟩⟩, hrlt, hleU, hdvd⟩
    have heq_n : n = r₁ * r₂ :=
      (subSqrt_pair_dvd_rough_iff_eq (by omega) hnM hMz hrough hzr₁ hrlt).mp hdvd
    exact hcond ⟨⟨r₁, r₂, hr₁, hr₂, hzr₁, hrlt, hr₂D, heq_n⟩, heq_n ▸ hleU⟩

/-- **Valid prime minorant (`n < M ≤ z ^ 3`):** whenever `c qq ≤ 1` for all `qq`,
`bonferroniBuchstabWeight M z U c n ≤ 1_{n.Prime ∧ ⌊√M⌋ < n ∧ z ≤ n}` across all `n < M`. -/
theorem bonferroniBuchstabWeight_le_prime_indicator {M z U n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) {c : ℕ × ℕ → ℝ} (hc : ∀ qq, c qq ≤ 1) :
    bonferroniBuchstabWeight M z U c n ≤
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) := by
  unfold bonferroniBuchstabWeight
  by_cases hrough : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hrough, bonferroniPairSet_eq_of_cubicRough hrough.1 hnM hMz hrough.2]
    by_cases hsemi : IsSubSqrtSemiprime M z n ∧ n ≤ U
    · rw [if_pos hsemi, sum_singleton, fullRangeBuchstabWeight_eq hnM hMz, if_pos hsemi.1]
      have hnot_pr : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := by
        rintro ⟨hpr, _, _⟩
        obtain ⟨q₁, q₂, hq₁, hq₂, _, _, _, rfl⟩ := hsemi.1
        exact Nat.not_prime_mul hq₁.ne_one hq₂.ne_one hpr
      rw [if_neg hnot_pr]
      linarith [hc (n.minFac, n / n.minFac)]
    · rw [if_neg hsemi, sum_empty, add_zero]
      exact fullRangeBuchstabWeight_le_prime_indicator hnM
  · rw [if_neg hrough]
    by_cases hgoal : n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n <;> simp [hgoal]

/-- **Exact unit-weight evaluation (`c ≡ 1`, `n < M ≤ z ^ 3`):**
`bonferroniBuchstabWeight M z U (fun _ => 1) n` cancels sub-`√M` semiprimes `n ≤ U` to `0` and
leaves `-1` on every sub-`√M` semiprime `n ∈ (U, M)`. -/
theorem bonferroniBuchstabWeight_unit_eq {M z U n : ℕ}
    (hnM : n < M) (hMz : M ≤ z ^ 3) :
    bonferroniBuchstabWeight M z U (fun _ => (1 : ℝ)) n =
      (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0) -
        (if IsSubSqrtSemiprime M z n ∧ U < n then (1 : ℝ) else 0) := by
  unfold bonferroniBuchstabWeight
  by_cases hrough : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hrough, bonferroniPairSet_eq_of_cubicRough hrough.1 hnM hMz hrough.2,
      fullRangeBuchstabWeight_eq hnM hMz]
    by_cases hsemi : IsSubSqrtSemiprime M z n
    · by_cases hle : n ≤ U
      · have hnot_gt : ¬ U < n := not_lt_of_ge hle
        rw [if_pos ⟨hsemi, hle⟩, sum_singleton, if_pos hsemi, if_neg (fun h => hnot_gt h.2)]
        ring
      · have hgt : U < n := Nat.lt_of_not_ge hle
        rw [if_neg (fun h => hle h.2), sum_empty, if_pos hsemi, if_pos ⟨hsemi, hgt⟩]
        ring
    · rw [if_neg (fun h => hsemi h.1), sum_empty, if_neg hsemi, if_neg (fun h => hsemi h.1)]
      ring
  · rw [if_neg hrough]
    have hnot_pr : ¬ (n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n) := fun h =>
      hrough ⟨h.1.two_le, h.1.minFac_eq.symm ▸ h.2.2⟩
    have hnot_semi : ¬ (IsSubSqrtSemiprime M z n ∧ U < n) := by
      rintro ⟨⟨q₁, q₂, hq₁, hq₂, hzq₁, hlt, _, rfl⟩, _⟩
      exact hrough ⟨by nlinarith [hq₁.two_le, hq₂.two_le],
        (minFac_mul_prime_of_lt hq₁ hq₂ hlt) ▸ hzq₁⟩
    rw [if_neg hnot_pr, if_neg hnot_semi]
    norm_num

/-- **Identical invisibility above level `U` (`U < n < M ≤ z ^ 3`):**
on every complement `n = M - p > U` (`p < M - U`), the level-`U` second-order Bonferroni weight
collapses identically to the first-order `fullRangeBuchstabWeight`. -/
theorem bonferroniBuchstabWeight_eq_fullRange_of_gt {M z U n : ℕ}
    (hUn : U < n) (hnM : n < M) (hMz : M ≤ z ^ 3) (c : ℕ × ℕ → ℝ) :
    bonferroniBuchstabWeight M z U c n = fullRangeBuchstabWeight M z n := by
  unfold bonferroniBuchstabWeight
  by_cases hrough : 2 ≤ n ∧ z ≤ n.minFac
  · rw [if_pos hrough, bonferroniPairSet_eq_of_cubicRough hrough.1 hnM hMz hrough.2,
      if_neg (fun h => (not_le_of_gt hUn) h.2), sum_empty, add_zero]
  · rw [if_neg hrough]
    unfold fullRangeBuchstabWeight
    rw [if_neg hrough]

/-- **Tail localization bound across all primes `p < M` (`M ≤ z ^ 3`, `c ≤ 1`):**
the total gain of `bonferroniBuchstabWeight` over `fullRangeBuchstabWeight` is bounded above by the
number of primes in the short boundary interval `[M - U, M)`, which is at most `U`. -/
theorem sum_bonferroni_sub_fullRange_le_tail {M z U : ℕ}
    (hMz : M ≤ z ^ 3) {c : ℕ × ℕ → ℝ} (hc : ∀ qq, c qq ≤ 1) :
    ∑ p ∈ (range M).filter Nat.Prime,
        (bonferroniBuchstabWeight M z U c (M - p) - fullRangeBuchstabWeight M z (M - p)) ≤
      (((range M).filter (fun p => p.Prime ∧ M - U ≤ p)).card : ℝ) ∧
    ((((range M).filter (fun p => p.Prime ∧ M - U ≤ p)).card : ℕ) : ℝ) ≤ (U : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hsplit :
        ((range M).filter Nat.Prime).filter (fun p => M - U ≤ p) =
          (range M).filter (fun p => p.Prime ∧ M - U ≤ p) := by
      ext p; simp only [mem_filter, and_assoc]
    rw [← Finset.sum_filter_add_sum_filter_not ((range M).filter Nat.Prime) (fun p => M - U ≤ p)]
    have hzero :
        ∑ p ∈ ((range M).filter Nat.Prime).filter (fun p => ¬ M - U ≤ p),
          (bonferroniBuchstabWeight M z U c (M - p) - fullRangeBuchstabWeight M z (M - p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hmem, hlt_sub⟩ := mem_filter.mp hp
      obtain ⟨hpM, hpp⟩ := mem_filter.mp hmem
      have hp_lt : p < M := mem_range.mp hpM
      have hUn : U < M - p := by omega
      have hnM : M - p < M := Nat.sub_lt (by omega) hpp.pos
      rw [bonferroniBuchstabWeight_eq_fullRange_of_gt hUn hnM hMz c, sub_self]
    rw [hzero, add_zero, hsplit]
    calc
      ∑ p ∈ (range M).filter (fun p => p.Prime ∧ M - U ≤ p),
          (bonferroniBuchstabWeight M z U c (M - p) - fullRangeBuchstabWeight M z (M - p))
        ≤ ∑ _p ∈ (range M).filter (fun p => p.Prime ∧ M - U ≤ p), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpM, hpp, _⟩ := mem_filter.mp hp
          have hp_lt : p < M := mem_range.mp hpM
          have hnM : M - p < M := Nat.sub_lt (by omega) hpp.pos
          unfold bonferroniBuchstabWeight
          by_cases hrough : 2 ≤ M - p ∧ z ≤ (M - p).minFac
          · rw [if_pos hrough, add_sub_cancel_left,
              bonferroniPairSet_eq_of_cubicRough hrough.1 hnM hMz hrough.2]
            split_ifs
            · rw [sum_singleton]
              exact hc _
            · rw [sum_empty]
              norm_num
          · rw [if_neg hrough]
            unfold fullRangeBuchstabWeight
            rw [if_neg hrough]
            norm_num
      _ = (((range M).filter (fun p => p.Prime ∧ M - U ≤ p)).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
  · have hsub_Ico :
        (range M).filter (fun p => p.Prime ∧ M - U ≤ p) ⊆ Finset.Ico (M - U) M := by
      intro p hp
      obtain ⟨hpM, _, hlo⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨hlo, mem_range.mp hpM⟩
    have hcard_le : ((range M).filter (fun p => p.Prime ∧ M - U ≤ p)).card ≤ U := by
      have h1 := Finset.card_le_card hsub_Ico
      rw [Nat.card_Ico] at h1
      omega
    exact_mod_cast hcard_le

/-! ## §3. Exact Chen Fibre-Switching Decomposition of the Sub-`√M` Semiprime Defect -/

/-- **Unconditional Chen fibre-switching bijection:**
for **every** `M, z : ℕ` (without assuming `M ≤ z ^ 3`), the number of primes `p < M` whose
complement `M - p` is a sub-`√M` semiprime equals the sum over `q₁ ∈ subSqrtPrimeShell M z` of the
two-form prime-pair fibre counts `#{q₂ ∈ (q₁, ⌊√M⌋] prime : (M - q₁ * q₂).Prime}`. -/
theorem card_subSqrtSemiprime_complements_eq_fibre_sum (M z : ℕ) :
    ((range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p))).card =
      ∑ q₁ ∈ subSqrtPrimeShell M z,
        ((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card := by
  let A := (range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p))
  let F (q₁ : ℕ) : Finset ℕ :=
    (Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)
  let B := (subSqrtPrimeShell M z).sigma F
  have hbij : A.card = B.card := by
    calc
      A.card = ∑ _p ∈ A, 1 := by simp
      _ = ∑ _qq ∈ B, 1 := by
        exact Finset.sum_nbij'
          (i := fun p : ℕ => (⟨(M - p).minFac, (M - p) / (M - p).minFac⟩ : Σ _ : ℕ, ℕ))
          (j := fun qq : (Σ _ : ℕ, ℕ) => M - qq.1 * qq.2)
          (fun p hp => by
            obtain ⟨hpM, hpp, q₁, q₂, hq₁, hq₂, hzq₁, hlt, hq₂D, hmul⟩ := mem_filter.mp hp
            have hp_lt : p < M := mem_range.mp hpM
            have hmin : (M - p).minFac = q₁ := hmul ▸ minFac_mul_prime_of_lt hq₁ hq₂ hlt
            have hdiv : (M - p) / (M - p).minFac = q₂ := by
              rw [hmin, hmul, Nat.mul_div_right q₂ hq₁.pos]
            rw [hmin, hdiv]
            refine mem_sigma.mpr ⟨?_, ?_⟩
            · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hzq₁, hlt.le.trans hq₂D⟩, hq₁⟩
            · have hsub_eq : M - q₁ * q₂ = p := by omega
              exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, hq₂D⟩, hq₂, hsub_eq ▸ hpp⟩)
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hq₁_mem, hq₂_mem⟩ := mem_sigma.mp hqq
            obtain ⟨hI1, hq₁⟩ := mem_filter.mp hq₁_mem
            obtain ⟨hzq₁, _⟩ := mem_Icc.mp hI1
            obtain ⟨hI2, hq₂, hp_comp⟩ := mem_filter.mp hq₂_mem
            obtain ⟨hlt, hq₂D⟩ := mem_Ioc.mp hI2
            have hprod_lt : q₁ * q₂ < M := by
              calc
                q₁ * q₂ < (q₁ + 1) * q₂ := by nlinarith [hq₂.pos]
                _ ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul (by omega) hq₂D
                _ ≤ M := Nat.sqrt_le M
            have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁.pos hq₂.pos
            have hcomp_lt : M - q₁ * q₂ < M := Nat.sub_lt (by omega) hprod_pos
            have hdouble_sub : M - (M - q₁ * q₂) = q₁ * q₂ := by omega
            refine mem_filter.mpr ⟨mem_range.mpr hcomp_lt, hp_comp, ?_⟩
            rw [hdouble_sub]
            exact ⟨q₁, q₂, hq₁, hq₂, hzq₁, hlt, hq₂D, rfl⟩)
          (fun p hp => by
            obtain ⟨hpM, _, q₁, q₂, hq₁, hq₂, _, hlt, _, hmul⟩ := mem_filter.mp hp
            have hp_lt : p < M := mem_range.mp hpM
            have hmin : (M - p).minFac = q₁ := hmul ▸ minFac_mul_prime_of_lt hq₁ hq₂ hlt
            have hdiv : (M - p) / q₁ = q₂ := by rw [hmul, Nat.mul_div_right q₂ hq₁.pos]
            dsimp only
            rw [hmin, hdiv, ← hmul]
            omega)
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hq₁_mem, hq₂_mem⟩ := mem_sigma.mp hqq
            have hq₁ : q₁.Prime := (mem_filter.mp hq₁_mem).2
            obtain ⟨hI2, hq₂, _⟩ := mem_filter.mp hq₂_mem
            obtain ⟨hlt, hq₂D⟩ := mem_Ioc.mp hI2
            have hprod_lt : q₁ * q₂ < M := by
              calc
                q₁ * q₂ < (q₁ + 1) * q₂ := by nlinarith [hq₂.pos]
                _ ≤ Nat.sqrt M * Nat.sqrt M := Nat.mul_le_mul (by omega) hq₂D
                _ ≤ M := Nat.sqrt_le M
            have hdouble_sub : M - (M - q₁ * q₂) = q₁ * q₂ := by omega
            have hmin : (q₁ * q₂).minFac = q₁ := minFac_mul_prime_of_lt hq₁ hq₂ hlt
            dsimp only
            rw [hdouble_sub, hmin, Nat.mul_div_right q₂ hq₁.pos])
          (fun _ _ => rfl)
      _ = B.card := by simp
  rw [hbij, Finset.card_sigma]

/-- **Switched Goldbach prime-pair identity (`M ≤ z ^ 3`):**
adding the Chen fibre-switched sub-`√M` semiprime sum to the full-range rough Buchstab sum recovers
the exact count of prime pairs `p + q = M` with `q > ⌊√M⌋` and `q ≥ z`. -/
theorem large_prime_pairs_eq_fullRangeBuchstab_add_switched_fibres {M z : ℕ}
    (hMz : M ≤ z ^ 3) :
    (∑ p ∈ (range M).filter Nat.Prime, fullRangeBuchstabWeight M z (M - p)) +
      (∑ q₁ ∈ subSqrtPrimeShell M z,
        (((Finset.Ioc q₁ (Nat.sqrt M)).filter
          (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ)) =
      (((range M).filter (fun p => p.Prime ∧ (M - p).Prime ∧
        Nat.sqrt M < M - p ∧ z ≤ M - p)).card : ℝ) := by
  have hcast_sw :
      (∑ q₁ ∈ subSqrtPrimeShell M z,
        (((Finset.Ioc q₁ (Nat.sqrt M)).filter
          (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ)) =
      (((range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p))).card : ℝ) := by
    rw [← Nat.cast_sum, ← card_subSqrtSemiprime_complements_eq_fibre_sum M z]
  rw [hcast_sw]
  have hf_semi :
      (range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p)) =
        ((range M).filter Nat.Prime).filter (fun p => IsSubSqrtSemiprime M z (M - p)) := by
    ext p; simp only [mem_filter, and_assoc]
  have hf_pr :
      (range M).filter (fun p => p.Prime ∧ (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p) =
        ((range M).filter Nat.Prime).filter
          (fun p => (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p) := by
    ext p; simp only [mem_filter, and_assoc]
  rw [hf_semi, hf_pr, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpM, hpp⟩ := mem_filter.mp hp
  have hp_lt : p < M := mem_range.mp hpM
  have hnM : M - p < M := Nat.sub_lt (by omega) hpp.pos
  rw [fullRangeBuchstabWeight_eq hnM hMz]
  ring

#print axioms subSqrt_pair_dvd_rough_iff_eq
#print axioms bonferroniBuchstabWeight_le_prime_indicator
#print axioms bonferroniBuchstabWeight_unit_eq
#print axioms bonferroniBuchstabWeight_eq_fullRange_of_gt
#print axioms sum_bonferroni_sub_fullRange_le_tail
#print axioms card_subSqrtSemiprime_complements_eq_fibre_sum
#print axioms large_prime_pairs_eq_fullRangeBuchstab_add_switched_fibres

end GaloisForLFunctions.Goldbach.Parity
