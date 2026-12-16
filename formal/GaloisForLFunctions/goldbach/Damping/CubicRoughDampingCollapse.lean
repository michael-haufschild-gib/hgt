import GaloisForLFunctions.goldbach.Damping.UniformExtractionBounds

/-!
# Cubic-Rough Single-Damping Goldbach Equivalence and `(1 - z^(-ε))² k^(ε / 2)` Hyperbolic-to-Power Sandwich

In `Route DAMP`, unfiltered two-scale and multi-scale extraction functionals collapse in sign once
`|ε| ≥ C / log N` (`TwoScaleThresholdAndAlmostAllPositivity`, `MultiScaleRichardsonAlternation`),
while `threeScaleExtractionMajorant` admits composite 4-prime false positives such as
`N = 107 = 2 + 3 · 5 · 7`.

Pre-sifting the generating Euler products by deleting primes `< z` (`roughSymmetricDampedSource`,
`roughOddDampedSource`) in the cubic-rough regime `N ≤ z ^ 3` yields both a complete elimination of
the `O(1 / log N)` multi-scale barrier and a sharp obstruction to macroscopic hyperbolic scale
separation between primes and semiprimes:

1. **Composite annihilation & all-scale single-damping Goldbach equivalence
   (`roughOddDampedSource_eq_zero_of_not_prime`, `roughOddDampedOverlap_pos_iff`,
   `roughOddDampedOverlap_107_five_eq_zero`):**
   Every nonprime `k < z ^ 3` satisfies `roughOddDampedSource z ε k = 0` for all `ε : ℝ`.
   Consequently, for every `N ≤ z ^ 3` and **every** `ε ≠ 0` (arbitrarily large macroscopic `|ε|`
   deep inside the absolutely convergent Euler-product half-plane, with no second scale `-O(2ε)`),
   `0 < roughOddDampedOverlap N z ε ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ z ≤ q ∧ p + q = N`.
   In particular, `roughOddDampedOverlap 107 5 ε = 0` identically for all `ε : ℝ`.

2. **Uniform `(1 - z^(-ε))² k^(ε / 2)` hyperbolic-to-power sandwich & four-channel bilinear Möbius
   decomposition (`rough_symmetricDampedSource_rpow_sandwich`,
   `roughOddDampedOverlap_eq_bilinear_moebius_channels`):**
   For every `ε > 0`, `z ≥ 2`, and squarefree `z`-rough `k ∈ [2, z ^ 3)` (both primes `p ≥ z` and
   semiprimes `q₁ q₂` with `z ≤ q₁ < q₂`),
   `k^(ε / 2) * (1 - z^(-ε))² ≤ roughSymmetricDampedSource z ε k < k^(ε / 2)`.
   Because `z ≥ N^(1/3)` grows with `N`, `(1 - z^(-ε))² → 1` at fixed macroscopic `ε > 0`, proving
   that hyperbolic damping creates no asymptotic amplitude separation between primes and semiprimes
   and reduces `4 * roughOddDampedOverlap N z ε` directly to the four-channel `(1 - μ(a))(1 - μ(b))`
   bilinear Möbius correlation.
-/

namespace GaloisForLFunctions.Goldbach.Damping

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Euler-Deleted Cubic-Rough Damped Sources and Composite Annihilation -/

/-- `z`-rough Euler-deleted symmetric damped source (`0` if `k < 2` or `k.minFac < z`). -/
def roughSymmetricDampedSource (z : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ z ≤ k.minFac then symmetricDampedSource ε k else 0

/-- `z`-rough Euler-deleted odd-sector damped source (`0` if `k < 2` or `k.minFac < z`). -/
def roughOddDampedSource (z : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if 2 ≤ k ∧ z ≤ k.minFac then oddDampedSource ε k else 0

/-- Single-scale `z`-rough odd-damped additive reflection overlap at target `N`. -/
def roughOddDampedOverlap (N z : ℕ) (ε : ℝ) : ℝ :=
  additivePairWeight (roughOddDampedSource z ε) N

private lemma card_primeFactors_lt_three_of_cubicRough {z k : ℕ}
    (hk2 : 2 ≤ k) (hkz : k < z ^ 3) (hrough : z ≤ k.minFac) (hsf : Squarefree k) :
    k.primeFactors.card < 3 := by
  have hz2 : 2 ≤ z := by
    by_contra hlt2
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> omega
  have hpow_le : z ^ k.primeFactors.card ≤ k := by
    calc
      z ^ k.primeFactors.card = ∏ _p ∈ k.primeFactors, z := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ k.primeFactors, p := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le z) fun p hp => ?_
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
          exact hrough.trans (Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd)
      _ = k := Nat.prod_primeFactors_of_squarefree hsf
  by_contra hge3
  have hcube_le : z ^ 3 ≤ z ^ k.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Exact composite annihilation below `z ^ 3`:**
for every nonprime `k < z ^ 3` and every `ε : ℝ`, `roughOddDampedSource z ε k = 0`. -/
theorem roughOddDampedSource_eq_zero_of_not_prime {z k : ℕ}
    (hkz : k < z ^ 3) (hnp : ¬ k.Prime) (ε : ℝ) :
    roughOddDampedSource z ε k = 0 := by
  unfold roughOddDampedSource
  by_cases hcond : 2 ≤ k ∧ z ≤ k.minFac
  · rw [if_pos hcond, oddDampedSource_eq_negativeMoebius]
    rcases hcond with ⟨hk2, hrough⟩
    have hnot_neg1 : moebius k ≠ -1 := by
      intro hm
      have hsf : Squarefree k := by
        by_contra hnsf
        have hz0 := moebius_eq_zero_of_not_squarefree hnsf
        rw [hm] at hz0; norm_num at hz0
      have hlt3 := card_primeFactors_lt_three_of_cubicRough hk2 hkz hrough hsf
      have hpow : (-1 : ℤ) ^ k.primeFactors.card = -1 := by
        rw [← RHTower.Sieve.moebius_eq_neg_one_pow_card_primeFactors hsf, hm]
      have hcard1 : k.primeFactors.card = 1 := by
        have hcases :
            k.primeFactors.card = 0 ∨ k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by
          omega
        rcases hcases with h0 | h1 | h2
        · rw [h0] at hpow; norm_num at hpow
        · exact h1
        · rw [h2] at hpow; norm_num at hpow
      exact hnp (Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsf, isPrimePow_iff_card_primeFactors_eq_one.mpr hcard1⟩)
    rw [if_neg hnot_neg1]
  · rw [if_neg hcond]

private lemma roughOddDampedSource_neg (z : ℕ) (ε : ℝ) (k : ℕ) :
    roughOddDampedSource z (-ε) k = -roughOddDampedSource z ε k := by
  unfold roughOddDampedSource
  by_cases hcond : 2 ≤ k ∧ z ≤ k.minFac
  · rw [if_pos hcond, if_pos hcond, oddDampedSource_neg]
  · rw [if_neg hcond, if_neg hcond, neg_zero]

private lemma roughOddDampedOverlap_abs (N z : ℕ) (ε : ℝ) :
    roughOddDampedOverlap N z |ε| = roughOddDampedOverlap N z ε := by
  unfold roughOddDampedOverlap additivePairWeight
  rcases abs_choice ε with h | h <;> rw [h]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [roughOddDampedSource_neg, roughOddDampedSource_neg, neg_mul_neg]

/-- **All-scale macroscopic single-damping Goldbach equivalence (`N ≤ z ^ 3`, `ε ≠ 0`):**
`0 < roughOddDampedOverlap N z ε` holds if and only if `N = p + q` for two `z`-rough primes
`p, q ≥ z`, uniformly across every nonzero real damping `ε ≠ 0`. -/
theorem roughOddDampedOverlap_pos_iff {N z : ℕ} (hNz : N ≤ z ^ 3) {ε : ℝ} (hε : ε ≠ 0) :
    0 < roughOddDampedOverlap N z ε ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ z ≤ q ∧ p + q = N := by
  rw [← roughOddDampedOverlap_abs N z ε]
  have ht : 0 < |ε| := abs_pos.mpr hε
  have hsrc_nn : ∀ k : ℕ, 0 ≤ roughOddDampedSource z |ε| k := fun k => by
    unfold roughOddDampedSource
    split_ifs
    · exact oddDampedSource_nonneg ⟨|ε|, ht.le⟩ k
    · exact le_rfl
  have hsrc_prime_pos : ∀ {p : ℕ}, p.Prime → z ≤ p → 0 < roughOddDampedSource z |ε| p := by
    intro p hp hzp
    unfold roughOddDampedSource
    rw [if_pos ⟨hp.two_le, hp.minFac_eq.symm ▸ hzp⟩,
      oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hp),
      symmetricDampedSource_eq_prod_sinh, if_pos ⟨hp.squarefree, hp.ne_one⟩,
      hp.primeFactors, prod_singleton]
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    exact mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (by positivity))
  constructor
  · intro hpos
    unfold roughOddDampedOverlap additivePairWeight at hpos
    obtain ⟨⟨a, b⟩, hab_mem, hprod_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hab : a + b = N := mem_antidiagonal.mp hab_mem
    have ha_ne : roughOddDampedSource z |ε| a ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hb_ne : roughOddDampedSource z |ε| b ≠ 0 := right_ne_zero_of_mul hprod_ne
    have ha2 : 2 ≤ a ∧ z ≤ a.minFac := by
      by_contra hc
      unfold roughOddDampedSource at ha_ne
      rw [if_neg hc] at ha_ne; exact ha_ne rfl
    have hb2 : 2 ≤ b ∧ z ≤ b.minFac := by
      by_contra hc
      unfold roughOddDampedSource at hb_ne
      rw [if_neg hc] at hb_ne; exact hb_ne rfl
    have ha_lt : a < z ^ 3 := by omega
    have hb_lt : b < z ^ 3 := by omega
    have ha_pr : a.Prime := by
      by_contra hnp
      exact ha_ne (roughOddDampedSource_eq_zero_of_not_prime ha_lt hnp |ε|)
    have hb_pr : b.Prime := by
      by_contra hnp
      exact hb_ne (roughOddDampedSource_eq_zero_of_not_prime hb_lt hnp |ε|)
    exact ⟨a, b, ha_pr, hb_pr, ha_pr.minFac_eq ▸ ha2.2, hb_pr.minFac_eq ▸ hb2.2, hab⟩
  · rintro ⟨p, q, hp, hq, hzp, hzq, hpq⟩
    unfold roughOddDampedOverlap additivePairWeight
    have hmem_pq : (p, q) ∈ antidiagonal N := mem_antidiagonal.mpr hpq
    refine lt_of_lt_of_le (mul_pos (hsrc_prime_pos hp hzp) (hsrc_prime_pos hq hzq))
      (Finset.single_le_sum (f := fun ab : ℕ × ℕ =>
        roughOddDampedSource z |ε| ab.1 * roughOddDampedSource z |ε| ab.2)
        (fun ab _ => mul_nonneg (hsrc_nn ab.1) (hsrc_nn ab.2))
        hmem_pq)

/-- **Elimination of the `N = 107 = 2 + 3 · 5 · 7` false positive at `z = 5` (`107 ≤ 5³`):**
`roughOddDampedOverlap 107 5 ε = 0` identically across all `ε : ℝ`. -/
theorem roughOddDampedOverlap_107_five_eq_zero (ε : ℝ) :
    roughOddDampedOverlap 107 5 ε = 0 := by
  by_cases hε : ε = 0
  · subst hε
    unfold roughOddDampedOverlap additivePairWeight roughOddDampedSource
    refine Finset.sum_eq_zero fun ab _ => ?_
    simp [oddDampedSource_zero]
  · by_contra hne
    rw [← roughOddDampedOverlap_abs 107 5 ε] at hne
    have hnn : 0 ≤ roughOddDampedOverlap 107 5 |ε| := by
      unfold roughOddDampedOverlap additivePairWeight
      refine Finset.sum_nonneg fun ab _ => mul_nonneg ?_ ?_
      · unfold roughOddDampedSource; split_ifs
        · exact oddDampedSource_nonneg ⟨|ε|, abs_nonneg ε⟩ ab.1
        · exact le_rfl
      · unfold roughOddDampedSource; split_ifs
        · exact oddDampedSource_nonneg ⟨|ε|, abs_nonneg ε⟩ ab.2
        · exact le_rfl
    have hpos : 0 < roughOddDampedOverlap 107 5 ε := by
      rw [← roughOddDampedOverlap_abs 107 5 ε]
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    obtain ⟨p, q, _, _, h5p, h5q, hpq⟩ :=
      (roughOddDampedOverlap_pos_iff (by norm_num : 107 ≤ 5 ^ 3) hε).mp hpos
    -- Any prime `≥ 5` is odd, so `p + q` is even and cannot equal `107`.
    obtain ⟨_, _, hp, hq, h5p', h5q', hpq'⟩ :
        ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 5 ≤ a ∧ 5 ≤ b ∧ a + b = 107 :=
      ⟨p, q, ‹_›, ‹_›, h5p, h5q, hpq⟩
    have hp_odd : p % 2 = 1 := by
      by_contra hm
      have h2 : 2 ∣ p := ⟨p / 2, by omega⟩
      rcases (Nat.dvd_prime ‹p.Prime›).mp h2 with h1 | rfl <;> omega
    have hq_odd : q % 2 = 1 := by
      by_contra hm
      have h2 : 2 ∣ q := ⟨q / 2, by omega⟩
      rcases (Nat.dvd_prime ‹q.Prime›).mp h2 with h1 | rfl <;> omega
    omega

/-! ## §2. Uniform `(1 - z^(-ε))² k^(ε / 2)` Hyperbolic-to-Power Sandwich & Four-Channel Decomposition -/

/-- **Two-sided hyperbolic-to-power sandwich on cubic-rough squarefree integers:**
for every `ε > 0`, `2 ≤ z`, and squarefree `k ∈ [2, z ^ 3)` with `z ≤ k.minFac`,
`k^(ε / 2) * (1 - z^(-ε))² ≤ roughSymmetricDampedSource z ε k < k^(ε / 2)`. -/
theorem rough_symmetricDampedSource_rpow_sandwich {z k : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hz : 2 ≤ z) (hk2 : 2 ≤ k) (hkz : k < z ^ 3)
    (hrough : z ≤ k.minFac) (hsf : Squarefree k) :
    (k : ℝ) ^ (ε / 2) * (1 - (z : ℝ) ^ (-ε)) ^ 2 ≤ roughSymmetricDampedSource z ε k ∧
      roughSymmetricDampedSource z ε k < (k : ℝ) ^ (ε / 2) := by
  unfold roughSymmetricDampedSource
  rw [if_pos ⟨hk2, hrough⟩, symmetricDampedSource_eq_prod_sinh, if_pos ⟨hsf, by omega⟩]
  have hzr_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hzr_pos : (0 : ℝ) < (z : ℝ) := zero_lt_one.trans hzr_gt1
  have hz_neg_lt1 : (z : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg hzr_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hzr_gt1 hε)
  have h1z_pos : 0 < 1 - (z : ℝ) ^ (-ε) := sub_pos.mpr hz_neg_lt1
  -- Rewrite each prime factor `2 sinh(ε log p / 2) = p^(ε / 2) * (1 - p^(-ε))`.
  have hfac_eq : ∀ p ∈ k.primeFactors,
      2 * Real.sinh (ε * Real.log (p : ℝ) / 2) =
        (p : ℝ) ^ (ε / 2) * (1 - (p : ℝ) ^ (-ε)) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpr_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    rw [Real.sinh_eq]
    have he1 : Real.exp (ε * Real.log (p : ℝ) / 2) = (p : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hpr_pos]; congr 1; ring
    have he2 : Real.exp (-(ε * Real.log (p : ℝ) / 2)) = (p : ℝ) ^ (-(ε / 2)) := by
      rw [Real.rpow_def_of_pos hpr_pos]; congr 1; ring
    rw [he1, he2, mul_sub, mul_one, ← Real.rpow_add hpr_pos]
    have hexp : ε / 2 + -ε = -(ε / 2) := by ring
    rw [hexp]
    ring
  have hprod_split :
      ∏ p ∈ k.primeFactors, (2 * Real.sinh (ε * Real.log (p : ℝ) / 2)) =
        ((k : ℝ) ^ (ε / 2)) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ) ^ (-ε)) := by
    rw [Finset.prod_congr rfl hfac_eq, Finset.prod_mul_distrib]
    congr 1
    have hsf_prod : ((∏ p ∈ k.primeFactors, p : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsf
    rw [← hsf_prod, Nat.cast_prod]
    -- `∏ p ∈ s, (p : ℝ)^(ε / 2) = (∏ p ∈ s, (p : ℝ))^(ε / 2)` by induction on `Finset`.
    have hrpow_prod : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ (p : ℝ)) →
        (∏ p ∈ s, (p : ℝ) ^ (ε / 2)) = (∏ p ∈ s, (p : ℝ)) ^ (ε / 2) := by
      intro s hs_nn
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | @insert a s ha ih =>
        have ha_nn : (0 : ℝ) ≤ (a : ℝ) := hs_nn a (mem_insert_self a s)
        have hs_sub : ∀ p ∈ s, (0 : ℝ) ≤ (p : ℝ) :=
          fun p hp => hs_nn p (mem_insert_of_mem hp)
        rw [prod_insert ha, prod_insert ha, ih hs_sub,
          Real.mul_rpow ha_nn (Finset.prod_nonneg hs_sub)]
    exact hrpow_prod k.primeFactors (fun p _ => Nat.cast_nonneg p)
  rw [hprod_split]
  have hk_rpow_pos : 0 < (k : ℝ) ^ (ε / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _
  have hlt3 := card_primeFactors_lt_three_of_cubicRough hk2 hkz hrough hsf
  have hne_empty : k.primeFactors.Nonempty := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩⟩
  have hcard12 : k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by
    have hpos_c : 0 < k.primeFactors.card := Finset.card_pos.mpr hne_empty
    omega
  refine ⟨?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hk_rpow_pos.le
    have hlo_each : ∀ p ∈ k.primeFactors, 1 - (z : ℝ) ^ (-ε) ≤ 1 - (p : ℝ) ^ (-ε) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hzp : (z : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hrough.trans (Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd)
      have hpr_pos : (0 : ℝ) < (p : ℝ) := hzr_pos.trans_le hzp
      have hinv : (p : ℝ) ^ (-ε) ≤ (z : ℝ) ^ (-ε) := by
        rw [Real.rpow_neg hpr_pos.le, Real.rpow_neg hzr_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hzr_pos ε) (Real.rpow_le_rpow hzr_pos.le hzp hε.le)
      linarith only [hinv]
    have hprod_ge :
        (1 - (z : ℝ) ^ (-ε)) ^ k.primeFactors.card ≤
          ∏ p ∈ k.primeFactors, (1 - (p : ℝ) ^ (-ε)) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => h1z_pos.le) hlo_each
    refine le_trans ?_ hprod_ge
    rcases hcard12 with h1 | h2
    · rw [h1, pow_one]
      have hle1 : 1 - (z : ℝ) ^ (-ε) ≤ 1 := by
        have hpos_z : 0 < (z : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hzr_pos _
        linarith only [hpos_z]
      nlinarith only [h1z_pos, hle1]
    · rw [h2]
  · refine (mul_lt_mul_of_pos_left ?_ hk_rpow_pos).trans_eq (mul_one _)
    -- Nonempty product of factors in `(0, 1)` is strictly `< 1`.
    obtain ⟨p₀, hp₀⟩ := hne_empty
    rw [← Finset.mul_prod_erase k.primeFactors _ hp₀]
    have hp₀_lt1 : 1 - (p₀ : ℝ) ^ (-ε) < 1 := by
      have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
      have hp₀_pos : 0 < (p₀ : ℝ) ^ (-ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hp₀_pr.pos) _
      linarith only [hp₀_pos]
    have hp₀_pos_f : 0 < 1 - (p₀ : ℝ) ^ (-ε) := by
      have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
      have hzp₀ : (z : ℝ) ≤ (p₀ : ℝ) := by
        exact_mod_cast hrough.trans
          (Nat.minFac_le_of_dvd hp₀_pr.two_le (Nat.dvd_of_mem_primeFactors hp₀))
      have hp₀_gt1 : (1 : ℝ) < (p₀ : ℝ) := hzr_gt1.trans_le hzp₀
      have hlt : (p₀ : ℝ) ^ (-ε) < 1 := by
        rw [Real.rpow_neg (zero_lt_one.trans hp₀_gt1).le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp₀_gt1 hε)
      linarith only [hlt]
    have herase_le1 : ∏ p ∈ k.primeFactors.erase p₀, (1 - (p : ℝ) ^ (-ε)) ≤ 1 := by
      calc
        ∏ p ∈ k.primeFactors.erase p₀, (1 - (p : ℝ) ^ (-ε))
          ≤ ∏ _p ∈ k.primeFactors.erase p₀, (1 : ℝ) := by
            refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
            · have hp_mem := mem_of_mem_erase hp
              have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
              have hzp : (z : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast hrough.trans
                  (Nat.minFac_le_of_dvd hp_pr.two_le (Nat.dvd_of_mem_primeFactors hp_mem))
              have hp_gt1 : (1 : ℝ) < (p : ℝ) := hzr_gt1.trans_le hzp
              have hlt : (p : ℝ) ^ (-ε) < 1 := by
                rw [Real.rpow_neg (zero_lt_one.trans hp_gt1).le]
                exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hε)
              linarith only [hlt]
            · have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
              have hpos_r : 0 < (p : ℝ) ^ (-ε) :=
                Real.rpow_pos_of_pos (by exact_mod_cast hp_pr.pos) _
              linarith only [hpos_r]
        _ = 1 := Finset.prod_const_one
    have hm := mul_le_mul_of_nonneg_left herase_le1 hp₀_pos_f.le
    linarith only [hm, hp₀_lt1]

/-- **Four-channel bilinear Möbius decomposition of `roughOddDampedOverlap`:**
for every `N, z : ℕ` and `ε : ℝ`, `4 * roughOddDampedOverlap N z ε` equals the `(1 - μ(a))(1 - μ(b))`
bilinear correlation of `roughSymmetricDampedSource z ε`. -/
theorem roughOddDampedOverlap_eq_bilinear_moebius_channels (N z : ℕ) (ε : ℝ) :
    4 * roughOddDampedOverlap N z ε =
      ∑ ab ∈ antidiagonal N,
        (1 - (moebius ab.1 : ℝ)) * (1 - (moebius ab.2 : ℝ)) *
          roughSymmetricDampedSource z ε ab.1 * roughSymmetricDampedSource z ε ab.2 := by
  unfold roughOddDampedOverlap additivePairWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  unfold roughOddDampedSource roughSymmetricDampedSource
  rw [oddDampedSource_eq_moebiusProjection, oddDampedSource_eq_moebiusProjection]
  by_cases h1 : 2 ≤ ab.1 ∧ z ≤ ab.1.minFac
  · by_cases h2 : 2 ≤ ab.2 ∧ z ≤ ab.2.minFac
    · simp [h1, h2]; ring
    · simp [h1, h2]
  · simp [h1]

end

end GaloisForLFunctions.Goldbach.Damping

#print axioms GaloisForLFunctions.Goldbach.Damping.roughOddDampedSource_eq_zero_of_not_prime
#print axioms GaloisForLFunctions.Goldbach.Damping.roughOddDampedOverlap_pos_iff
#print axioms GaloisForLFunctions.Goldbach.Damping.roughOddDampedOverlap_107_five_eq_zero
#print axioms GaloisForLFunctions.Goldbach.Damping.rough_symmetricDampedSource_rpow_sandwich
#print axioms GaloisForLFunctions.Goldbach.Damping.roughOddDampedOverlap_eq_bilinear_moebius_channels
