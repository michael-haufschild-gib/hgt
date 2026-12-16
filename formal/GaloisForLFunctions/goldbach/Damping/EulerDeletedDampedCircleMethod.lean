import GaloisForLFunctions.goldbach.Damping.CubicRoughDampingCollapse
import GaloisForLFunctions.goldbach.CircleMethod.MinorArcL2Obstruction
import Mathlib.NumberTheory.Bertrand

/-!
# Exact Cubic-Rough Half-Grid Damped Circle-Method Identity, AM–GM `K^ε` Overlap Ceiling, and Bertrand Exponential Parseval Dominance

In `CubicRoughDampingCollapse`, pre-sifting `oddDampedSource ε` to `z`-rough integers (`2 K ≤ z³`)
annihilates all composite integers and makes single-scale `0 < roughOddDampedOverlap (2 * K) z ε`
equivalent to a `z`-rough Goldbach prime pair across all `ε ≠ 0`. Embedding `roughOddDampedSource`
into a circle-method exponential sum `dampedRoughGridSum R M z ε r`, can macroscopic hyperbolic
damping `|ε| ≫ 1` tilt prime weights toward `2 K` so that the single-target overlap dominates the
unphased half-grid Parseval `L²` energy?

This module establishes the exact half-grid damped circle-method bridge and proves that macroscopic
damping worsens the Parseval barrier from logarithmic to exponential:

1. **Antipodal half-grid inversion, exact half-grid Fourier identity, and damped Parseval
   (`dampedRoughGridSum_add_half`, `roughOddDampedOverlap_eq_halfGrid_fourier`,
   `sum_norm_sq_dampedRoughGridSum_halfGrid`):**
   Whenever `3 ≤ z` and `M ≤ z³`, every active summand is an odd prime `p ≥ 3`, forcing
   `S(r + R') = -S(r)`, folding `roughOddDampedOverlap (2 * K) z ε` losslessly onto `range R'` for
   `K < R'`, and preserving `(1 / R') ∑_{r < R'} ‖S(r)‖² = ∑_{k < M} (roughOddDampedSource z ε k)²`
   for `M ≤ R'`.

2. **AM–GM `K^ε` prime-pair ceiling vs. Bertrand exponential Parseval divergence
   (`roughOddDampedOverlap_le_card_mul_half_rpow`,
   `exists_bertrand_prime_parseval_floor`,
   `exists_damping_threshold_parseval_gt_overlap`):**
   Every additive pair `p + q = 2 K` satisfies `p * q ≤ K²`, capping `roughOddDampedOverlap (2 * K)`
   at `#{prime pairs} * K^ε ≤ (2 K) * K^ε`. Conversely, Parseval pairs each prime in `[z, 2 K)` with
   itself; Bertrand's postulate supplies a prime `p₀ ∈ [K + 1, 2 K)` (`K ≥ 2`), whose single
   self-paired term `((p₀)^(ε/2) - (p₀)^(-ε/2))²` grows as `≥ ((K + 1)^ε) / 4` and strictly
   dominates `roughOddDampedOverlap (2 * K) z ε` for all `|ε| ≥ ε₀(K)`.
-/

namespace GaloisForLFunctions.Goldbach.Damping

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Euler-Deleted Damped Exponential Sum, Antipodal Inversion, and Half-Grid Bridge -/

/-- Circle-method exponential sum of `roughOddDampedSource z ε` over `range M` on `ℤ / R ℤ`. -/
def dampedRoughGridSum (R M z : ℕ) (ε : ℝ) (r : ℕ) : ℂ :=
  ∑ k ∈ Finset.range M,
    (roughOddDampedSource z ε k : ℂ) * ex ((k : ℝ) * (r : ℝ) / (R : ℝ))

private lemma ex_half_neg_one_aux : ex (1 / 2 : ℝ) = -1 := by
  have hsum := sum_ex_mul_div (R := 2) (by norm_num) (d := 1) (by norm_num)
  rw [if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : ex (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 1 := by
    have : (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 0 := by norm_num
    rw [this, ex_zero]
  have h1 : ex (((1 : ℤ) : ℝ) * (1 : ℕ) / (2 : ℕ)) = ex (1 / 2 : ℝ) := by
    congr 1; norm_num
  rw [h0, h1] at hsum
  linear_combination hsum

private lemma active_odd_prime_of_roughOddDampedSource_ne_zero {M z k : ℕ}
    (hz3 : 3 ≤ z) (hMz : M ≤ z ^ 3) (hkM : k < M) {ε : ℝ}
    (hne : roughOddDampedSource z ε k ≠ 0) :
    k.Prime ∧ z ≤ k ∧ k % 2 = 1 := by
  have hk_pr : k.Prime := by
    by_contra hnp
    exact hne (roughOddDampedSource_eq_zero_of_not_prime (lt_of_lt_of_le hkM hMz) hnp ε)
  have hrough : 2 ≤ k ∧ z ≤ k.minFac := by
    by_contra hc
    unfold roughOddDampedSource at hne
    rw [if_neg hc] at hne
    exact hne rfl
  have hzk : z ≤ k := hk_pr.minFac_eq ▸ hrough.2
  have hodd : k % 2 = 1 := by
    by_contra hmod
    have h2 : 2 ∣ k := ⟨k / 2, by omega⟩
    rcases (Nat.dvd_prime hk_pr).mp h2 with h1 | hEq <;> omega
  exact ⟨hk_pr, hzk, hodd⟩

/-- **Antipodal half-period parity inversion (`3 ≤ z`, `M ≤ z³`):**
every active integer below `M` is an odd prime `≥ 3`, so shifting `r` by `R'` on `R = 2 R'` flips
the sign of `dampedRoughGridSum (2 * R') M z ε`. -/
theorem dampedRoughGridSum_add_half {R' M z : ℕ} (hR' : 0 < R') (hz3 : 3 ≤ z) (hMz : M ≤ z ^ 3)
    (ε : ℝ) (r : ℕ) :
    dampedRoughGridSum (2 * R') M z ε (r + R') = -dampedRoughGridSum (2 * R') M z ε r := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  unfold dampedRoughGridSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h0 : roughOddDampedSource z ε k = 0
  · simp [h0]
  · obtain ⟨_, _, hodd⟩ :=
      active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz (mem_range.mp hk) h0
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    have hex_neg :
        ex ((k : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
          -ex ((k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
      have harg :
          (k : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
            ((k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) + (1 / 2 : ℝ)) +
              (((k / 2 : ℕ) : ℤ) : ℝ) := by
        have hk_cast : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
          conv_lhs => rw [hk_eq]
          push_cast; ring
        have hz_cast : (((k / 2 : ℕ) : ℤ) : ℝ) = ((k / 2 : ℕ) : ℝ) := by norm_cast
        have h1 : (k : ℝ) * ((r + R' : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
            (k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) +
              (k : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) := by push_cast; ring
        rw [h1]
        have h2 : (k : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) = (k : ℝ) / 2 := by
          push_cast; field_simp [hR'r]
        rw [h2, hk_cast, hz_cast]
        ring
      rw [harg, ex_add_int, ex_add, ex_half_neg_one_aux, mul_neg_one]
    rw [hex_neg, mul_neg]

/-- **Exact cubic-rough half-grid Fourier representation of `roughOddDampedOverlap (2 * K) z ε`:**
for every `3 ≤ z`, `2 * K ≤ z ^ 3`, and `K < R'`, composite terms vanish identically and odd primes
fold losslessly onto `range R'`. -/
theorem roughOddDampedOverlap_eq_halfGrid_fourier {R' K z : ℕ}
    (hz3 : 3 ≤ z) (hKz : 2 * K ≤ z ^ 3) (hKR' : K < R') (ε : ℝ) :
    (roughOddDampedOverlap (2 * K) z ε : ℂ) =
      (1 / (R' : ℂ)) *
        ∑ r ∈ Finset.range R',
          dampedRoughGridSum (2 * R') (2 * K) z ε r ^ 2 *
            ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
  have hR'0 : 0 < R' := by omega
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  let w : ℕ → ℝ := roughOddDampedSource z ε
  -- Expand `S(r)² * e(-K r / R')` and swap the `r` sum inside `(k₁, k₂) ∈ range (2 K) × range (2 K)`.
  have hexpand : ∀ r ∈ Finset.range R',
      dampedRoughGridSum (2 * R') (2 * K) z ε r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
        ∑ k₁ ∈ Finset.range (2 * K),
          ∑ k₂ ∈ Finset.range (2 * K),
            ((w k₁ * w k₂ : ℝ) : ℂ) *
              ex ((((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
    intro r _
    unfold dampedRoughGridSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [w]
    rw [Complex.ofReal_mul]
    calc
      ((w k₁ : ℂ) * ex ((k₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
          ((w k₂ : ℂ) * ex ((k₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)))) *
          ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))
        = ((w k₁ : ℂ) * (w k₂ : ℂ)) *
            ((ex ((k₁ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
                ex ((k₂ : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) *
              ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))) := by ring
      _ = ((w k₁ : ℂ) * (w k₂ : ℂ)) *
            ex ((((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
          rw [← ex_add, ← ex_add]
          congr 2
          push_cast
          field_simp [hR'r]
          ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hcomm_inner :
      (∑ k₁ ∈ Finset.range (2 * K),
          ∑ r ∈ Finset.range R',
            ∑ k₂ ∈ Finset.range (2 * K),
              ((w k₁ * w k₂ : ℝ) : ℂ) *
                ex ((((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
        ∑ k₁ ∈ Finset.range (2 * K),
          ∑ k₂ ∈ Finset.range (2 * K),
            ∑ r ∈ Finset.range R',
              ((w k₁ * w k₂ : ℝ) : ℂ) *
                ex ((((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm_inner]
  have horth : ∀ k₁ ∈ Finset.range (2 * K), ∀ k₂ ∈ Finset.range (2 * K),
      (∑ r ∈ Finset.range R',
          ((w k₁ * w k₂ : ℝ) : ℂ) *
            ex ((((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
        if k₁ + k₂ = 2 * K then (R' : ℂ) * ((w k₁ * w k₂ : ℝ) : ℂ) else 0 := by
    intro k₁ hk₁ k₂ hk₂
    by_cases hw0 : w k₁ * w k₂ = 0
    · rw [hw0, Complex.ofReal_zero]
      split_ifs <;> simp
    · have hw1 : w k₁ ≠ 0 := left_ne_zero_of_mul hw0
      have hw2 : w k₂ ≠ 0 := right_ne_zero_of_mul hw0
      obtain ⟨_, _, ho1⟩ :=
        active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hKz (mem_range.mp hk₁) hw1
      obtain ⟨_, _, ho2⟩ :=
        active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hKz (mem_range.mp hk₂) hw2
      have hk1_lt : k₁ < 2 * K := mem_range.mp hk₁
      have hk2_lt : k₂ < 2 * K := mem_range.mp hk₂
      let J : ℕ := (k₁ + k₂) / 2
      have h2J : k₁ + k₂ = 2 * J := by dsimp only [J]; omega
      have hJ_lt : J < 2 * K := by dsimp only [J]; omega
      have harg_J : ∀ r : ℕ,
          (((k₁ + k₂ : ℕ) : ℝ) - 2 * (K : ℝ)) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) =
            (((J : ℤ) - (K : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ) := fun r => by
        have hc : ((k₁ + k₂ : ℕ) : ℝ) = 2 * (J : ℝ) := by exact_mod_cast h2J
        rw [hc]
        push_cast
        field_simp [hR'r]
      simp_rw [harg_J, ← Finset.mul_sum]
      have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (J : ℤ) - (K : ℤ))
        (abs_lt.mpr ⟨by omega, by omega⟩)
      have hiff : ((J : ℤ) - (K : ℤ) = 0) ↔ k₁ + k₂ = 2 * K := by omega
      by_cases heq : k₁ + k₂ = 2 * K
      · rw [if_pos (hiff.mpr heq)] at hsum_ex
        rw [hsum_ex, if_pos heq, mul_comm]
      · rw [if_neg (fun h => heq (hiff.mp h))] at hsum_ex
        rw [hsum_ex, if_neg heq, mul_zero]
  rw [Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => horth k₁ hk₁ k₂ hk₂]
  -- Pull `(R' : ℂ)` out and match `roughOddDampedOverlap (2 * K) z ε` on `antidiagonal (2 * K)`.
  have hpull :
      (∑ k₁ ∈ Finset.range (2 * K),
          ∑ k₂ ∈ Finset.range (2 * K),
            if k₁ + k₂ = 2 * K then (R' : ℂ) * ((w k₁ * w k₂ : ℝ) : ℂ) else 0) =
        (R' : ℂ) *
          (((∑ k₁ ∈ Finset.range (2 * K),
              ∑ k₂ ∈ Finset.range (2 * K),
                if k₁ + k₂ = 2 * K then w k₁ * w k₂ else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    split_ifs <;> simp
  rw [hpull, one_div, inv_mul_cancel_left₀ hR'c]
  congr 1
  -- Biject nonzero summands on `antidiagonal (2 * K)` with `{k₁ < 2 K, k₂ < 2 K : k₁ + k₂ = 2 K}`.
  unfold roughOddDampedOverlap additivePairWeight
  have hw0_zero : w 0 = 0 := by
    dsimp only [w, roughOddDampedSource]
    simp
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => w a * w b) (2 * K)]
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp [hw0_zero]
  · rw [Finset.sum_range_succ]
    have htop0 : w (2 * K) * w (2 * K - 2 * K) = 0 := by
      rw [Nat.sub_self, hw0_zero, mul_zero]
    rw [htop0, add_zero]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have hk₁_lt : k₁ < 2 * K := mem_range.mp hk₁
    have h2K_sub_lt : 2 * K - k₁ < 2 * K ↔ 0 < k₁ := by omega
    by_cases hk₁0 : k₁ = 0
    · subst hk₁0
      rw [hw0_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      have hlt := mem_range.mp hk₂
      rw [if_neg (by omega)]
    · have hmem : 2 * K - k₁ ∈ Finset.range (2 * K) :=
        mem_range.mpr (h2K_sub_lt.mpr (by omega))
      have hcongr :
          (∑ k₂ ∈ Finset.range (2 * K), if k₁ + k₂ = 2 * K then w k₁ * w k₂ else 0) =
            ∑ k₂ ∈ Finset.range (2 * K), if k₂ = 2 * K - k₁ then w k₁ * w k₂ else 0 :=
        Finset.sum_congr rfl fun k₂ _ => by
          have hiff : (k₁ + k₂ = 2 * K) ↔ (k₂ = 2 * K - k₁) := by omega
          by_cases h : k₂ = 2 * K - k₁
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]
      rw [hcongr, Finset.sum_ite_eq' (Finset.range (2 * K)) (2 * K - k₁), if_pos hmem]

/-- **Exact half-grid damped Parseval identity (`3 ≤ z`, `M ≤ z³`, `M ≤ R'`):**
`(1 / R') ∑_{r < R'} ‖dampedRoughGridSum (2 * R') M z ε r‖² = ∑_{k < M} (roughOddDampedSource z ε k)²`. -/
theorem sum_norm_sq_dampedRoughGridSum_halfGrid {R' M z : ℕ}
    (hR' : 0 < R') (hz3 : 3 ≤ z) (hMz : M ≤ z ^ 3) (hMR' : M ≤ R') (ε : ℝ) :
    (1 / (R' : ℝ)) *
        ∑ r ∈ Finset.range R', ‖dampedRoughGridSum (2 * R') M z ε r‖ ^ 2 =
      ∑ k ∈ Finset.range M, (roughOddDampedSource z ε k) ^ 2 := by
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  let w : ℕ → ℝ := roughOddDampedSource z ε
  -- Factor `ex (r / (2 R'))` out of all odd active primes `k = 2 (k / 2) + 1 < M ≤ R'`.
  let c : ℕ → ℂ := fun m =>
    if 2 * m + 1 < M then (w (2 * m + 1) : ℂ) else 0
  have hfactor : ∀ r : ℕ,
      ‖dampedRoughGridSum (2 * R') M z ε r‖ ^ 2 =
        Complex.normSq (∑ m ∈ Finset.range R', c m * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ))) := by
    intro r
    have hsum_eq :
        dampedRoughGridSum (2 * R') M z ε r =
          ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
            ∑ m ∈ Finset.range R', c m * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ)) := by
      unfold dampedRoughGridSum
      rw [Finset.mul_sum]
      -- Filter out zero terms on both sides and biject `k ↦ k / 2` with `m ↦ 2 * m + 1`.
      have hlhs :
          (∑ k ∈ Finset.range M, (w k : ℂ) * ex ((k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) =
            ∑ k ∈ (Finset.range M).filter (fun k => w k ≠ 0),
              (w k : ℂ) * ex ((k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : w k ≠ 0
        · rw [if_pos hk]
        · push Not at hk; simp [hk]
      have hrhs :
          (∑ m ∈ Finset.range R',
              ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
                (c m * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ)))) =
            ∑ m ∈ (Finset.range R').filter (fun m => 2 * m + 1 < M ∧ w (2 * m + 1) ≠ 0),
              ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
                ((w (2 * m + 1) : ℂ) * ex ((m : ℝ) * (r : ℝ) / (R' : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [c]
        by_cases hm1 : 2 * m + 1 < M
        · rw [if_pos hm1]
          by_cases hm2 : w (2 * m + 1) ≠ 0
          · rw [if_pos ⟨hm1, hm2⟩]
          · rw [if_neg (fun h => hm2 h.2)]
            push Not at hm2; simp [hm2]
        · rw [if_neg hm1, if_neg (fun h => hm1 h.1)]; simp
      rw [hlhs, hrhs]
      refine Finset.sum_nbij' (fun k => k / 2) (fun m => 2 * m + 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkM, hwk⟩ := mem_filter.mp hk
        have hlt : k < M := mem_range.mp hkM
        obtain ⟨_, _, hodd⟩ :=
          active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz hlt hwk
        have heq : 2 * (k / 2) + 1 = k := by omega
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, heq.symm ▸ hwk⟩
      · intro m hm
        obtain ⟨_, hmM, hwm⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_range.mpr hmM, hwm⟩
      · intro k hk
        obtain ⟨hkM, hwk⟩ := mem_filter.mp hk
        obtain ⟨_, _, hodd⟩ :=
          active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz (mem_range.mp hkM) hwk
        omega
      · intro m _; omega
      · intro k hk
        obtain ⟨hkM, hwk⟩ := mem_filter.mp hk
        obtain ⟨_, _, hodd⟩ :=
          active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz (mem_range.mp hkM) hwk
        have heq : 2 * (k / 2) + 1 = k := by omega
        rw [heq]
        calc
          (w k : ℂ) * ex ((k : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))
            = (w k : ℂ) *
                (ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
                  ex (((k / 2 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) := by
              rw [← ex_add]
              congr 2
              have hkc : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
                conv_lhs => rw [← heq]
                push_cast; ring
              rw [hkc]
              push_cast
              field_simp [hR'r.ne']
              ring
          _ = ex ((r : ℝ) / ((2 * R' : ℕ) : ℝ)) *
                ((w k : ℂ) * ex (((k / 2 : ℕ) : ℝ) * (r : ℝ) / (R' : ℝ))) := by ring
    rw [hsum_eq, norm_mul, norm_ex, one_mul, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun r _ => hfactor r, sum_normSq_eq hR' le_rfl c,
    one_div, inv_mul_cancel_left₀ hR'r.ne']
  -- Match `∑_{m < R'} normSq (c m) = ∑_{k < M} (w k)²`.
  have hlhs :
      (∑ m ∈ Finset.range R', Complex.normSq (c m)) =
        ∑ m ∈ (Finset.range R').filter (fun m => 2 * m + 1 < M ∧ w (2 * m + 1) ≠ 0),
          (w (2 * m + 1)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c]
    by_cases hm1 : 2 * m + 1 < M
    · rw [if_pos hm1, Complex.normSq_ofReal, ← sq]
      by_cases hm2 : w (2 * m + 1) ≠ 0
      · rw [if_pos ⟨hm1, hm2⟩]
      · rw [if_neg (fun h => hm2 h.2)]
        push Not at hm2; simp [hm2]
    · rw [if_neg hm1, if_neg (fun h => hm1 h.1)]; simp
  have hrhs :
      (∑ k ∈ Finset.range M, (w k) ^ 2) =
        ∑ k ∈ (Finset.range M).filter (fun k => w k ≠ 0), (w k) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : w k ≠ 0
    · rw [if_pos hk]
    · push Not at hk; simp [hk]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun m => 2 * m + 1) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨_, hmM, hwm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr hmM, hwm⟩
  · intro k hk
    obtain ⟨hkM, hwk⟩ := mem_filter.mp hk
    have hlt := mem_range.mp hkM
    obtain ⟨_, _, hodd⟩ :=
      active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz hlt hwk
    have heq : 2 * (k / 2) + 1 = k := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, heq.symm ▸ hwk⟩
  · intro m _; omega
  · intro k hk
    obtain ⟨hkM, hwk⟩ := mem_filter.mp hk
    obtain ⟨_, _, hodd⟩ :=
      active_odd_prime_of_roughOddDampedSource_ne_zero hz3 hMz (mem_range.mp hkM) hwk
    omega
  · intro m _; rfl

/-! ## §2. AM–GM `K^ε` Overlap Ceiling vs. Bertrand Exponential Parseval Dominance -/

private lemma roughOddDampedSource_prime_eq_rpow_sub {z p : ℕ} (hp : p.Prime) (hzp : z ≤ p)
    (ε : ℝ) :
    roughOddDampedSource z ε p = (p : ℝ) ^ (ε / 2) - (p : ℝ) ^ (-(ε / 2)) := by
  unfold roughOddDampedSource
  rw [if_pos ⟨hp.two_le, hp.minFac_eq.symm ▸ hzp⟩,
    oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hp),
    symmetricDampedSource_eq_prod_sinh, if_pos ⟨hp.squarefree, hp.ne_one⟩,
    hp.primeFactors, prod_singleton, Real.sinh_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have he1 : Real.exp (ε * Real.log (p : ℝ) / 2) = (p : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
  have he2 : Real.exp (-(ε * Real.log (p : ℝ) / 2)) = (p : ℝ) ^ (-(ε / 2)) := by
    rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
  rw [he1, he2]
  ring

/-- **AM–GM `K^ε` prime-pair ceiling on `roughOddDampedOverlap (2 * K) z ε` (`2 K ≤ z³`, `ε > 0`):**
every additive prime pair `p + q = 2 K` satisfies `p * q ≤ K²`, bounding the single-target overlap
by `#{p < 2 K prime : (2 K - p).Prime} * K^ε ≤ (2 K) * K^ε`. -/
theorem roughOddDampedOverlap_le_card_mul_half_rpow {K z : ℕ}
    (hK : 1 ≤ K) (hKz : 2 * K ≤ z ^ 3) {ε : ℝ} (hε : 0 < ε) :
    roughOddDampedOverlap (2 * K) z ε ≤
        (((Finset.range (2 * K)).filter (fun p => p.Prime ∧ (2 * K - p).Prime)).card : ℝ) *
          (K : ℝ) ^ ε ∧
      (((Finset.range (2 * K)).filter (fun p => p.Prime ∧ (2 * K - p).Prime)).card : ℝ) *
        (K : ℝ) ^ ε ≤ ((2 * K : ℕ) : ℝ) * (K : ℝ) ^ ε := by
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨?_, ?_⟩
  · unfold roughOddDampedOverlap additivePairWeight
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => roughOddDampedSource z ε a * roughOddDampedSource z ε b) (2 * K),
      Finset.sum_range_succ]
    have htop0 : roughOddDampedSource z ε (2 * K) * roughOddDampedSource z ε (2 * K - 2 * K) = 0 := by
      rw [Nat.sub_self]
      have h0 : roughOddDampedSource z ε 0 = 0 := by unfold roughOddDampedSource; simp
      rw [h0, mul_zero]
    rw [htop0, add_zero]
    calc
      (∑ p ∈ Finset.range (2 * K),
          roughOddDampedSource z ε p * roughOddDampedSource z ε (2 * K - p))
        ≤ ∑ p ∈ Finset.range (2 * K),
            (if p.Prime ∧ (2 * K - p).Prime then (K : ℝ) ^ ε else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_lt : p < 2 * K := mem_range.mp hp
          by_cases hpr : p.Prime ∧ (2 * K - p).Prime
          · rw [if_pos hpr]
            rcases hpr with ⟨hp_pr, hq_pr⟩
            by_cases hrough : z ≤ p ∧ z ≤ 2 * K - p
            · rw [roughOddDampedSource_prime_eq_rpow_sub hp_pr hrough.1 ε,
                roughOddDampedSource_prime_eq_rpow_sub hq_pr hrough.2 ε]
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
              have hq_pos : (0 : ℝ) < ((2 * K - p : ℕ) : ℝ) := by exact_mod_cast hq_pr.pos
              have h1_nn : 0 ≤ (p : ℝ) ^ (ε / 2) - (p : ℝ) ^ (-(ε / 2)) := by
                have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
                have ha : (1 : ℝ) ≤ (p : ℝ) ^ (ε / 2) := Real.one_le_rpow hp1 (by positivity)
                have hb : (p : ℝ) ^ (-(ε / 2)) ≤ 1 := by
                  rw [Real.rpow_neg hp_pos.le]
                  exact inv_le_one_of_one_le₀ ha
                linarith only [ha, hb]
              have h1_le : (p : ℝ) ^ (ε / 2) - (p : ℝ) ^ (-(ε / 2)) ≤ (p : ℝ) ^ (ε / 2) := by
                have hpos_inv : 0 < (p : ℝ) ^ (-(ε / 2)) := Real.rpow_pos_of_pos hp_pos _
                linarith only [hpos_inv]
              have h2_le : ((2 * K - p : ℕ) : ℝ) ^ (ε / 2) - ((2 * K - p : ℕ) : ℝ) ^ (-(ε / 2)) ≤
                  ((2 * K - p : ℕ) : ℝ) ^ (ε / 2) := by
                have hpos_inv : 0 < ((2 * K - p : ℕ) : ℝ) ^ (-(ε / 2)) :=
                  Real.rpow_pos_of_pos hq_pos _
                linarith only [hpos_inv]
              have hprod_le :
                  ((p : ℝ) ^ (ε / 2) - (p : ℝ) ^ (-(ε / 2))) *
                    (((2 * K - p : ℕ) : ℝ) ^ (ε / 2) - ((2 * K - p : ℕ) : ℝ) ^ (-(ε / 2))) ≤
                  ((p : ℝ) * ((2 * K - p : ℕ) : ℝ)) ^ (ε / 2) := by
                rw [Real.mul_rpow hp_pos.le hq_pos.le]
                exact mul_le_mul h1_le h2_le
                  (by
                    have hq1 : (1 : ℝ) ≤ ((2 * K - p : ℕ) : ℝ) := by exact_mod_cast hq_pr.one_lt.le
                    have ha : (1 : ℝ) ≤ ((2 * K - p : ℕ) : ℝ) ^ (ε / 2) :=
                      Real.one_le_rpow hq1 (by positivity)
                    have hb : ((2 * K - p : ℕ) : ℝ) ^ (-(ε / 2)) ≤ 1 := by
                      rw [Real.rpow_neg hq_pos.le]; exact inv_le_one_of_one_le₀ ha
                    linarith only [ha, hb])
                  (Real.rpow_nonneg hp_pos.le _)
              refine hprod_le.trans ?_
              have hamgm : (p : ℝ) * ((2 * K - p : ℕ) : ℝ) ≤ (K : ℝ) ^ (2 : ℝ) := by
                rw [Nat.cast_sub hp_lt.le, Nat.cast_mul, Nat.cast_ofNat,
                  Real.rpow_two]
                nlinarith [sq_nonneg ((p : ℝ) - (K : ℝ))]
              calc
                ((p : ℝ) * ((2 * K - p : ℕ) : ℝ)) ^ (ε / 2)
                  ≤ ((K : ℝ) ^ (2 : ℝ)) ^ (ε / 2) :=
                    Real.rpow_le_rpow (mul_nonneg hp_pos.le hq_pos.le) hamgm (by positivity)
                _ = (K : ℝ) ^ ε := by
                    rw [← Real.rpow_mul hKr_pos.le]
                    congr 1; ring
            · have hzero :
                  roughOddDampedSource z ε p * roughOddDampedSource z ε (2 * K - p) = 0 := by
                by_cases hzp : z ≤ p
                · have hnot_q : ¬ z ≤ 2 * K - p := fun hq => hrough ⟨hzp, hq⟩
                  have hq0 : roughOddDampedSource z ε (2 * K - p) = 0 := by
                    unfold roughOddDampedSource
                    rw [if_neg (fun h => hnot_q (hq_pr.minFac_eq ▸ h.2))]
                  rw [hq0, mul_zero]
                · have hp0 : roughOddDampedSource z ε p = 0 := by
                    unfold roughOddDampedSource
                    rw [if_neg (fun h => hzp (hp_pr.minFac_eq ▸ h.2))]
                  rw [hp0, zero_mul]
              rw [hzero]
              exact Real.rpow_nonneg hKr_pos.le ε
          · rw [if_neg hpr]
            have hzero :
                roughOddDampedSource z ε p * roughOddDampedSource z ε (2 * K - p) = 0 := by
              by_cases hp_pr : p.Prime
              · have hnot_q : ¬ (2 * K - p).Prime := fun hq => hpr ⟨hp_pr, hq⟩
                have hp_pos : 0 < p := hp_pr.pos
                have hq_lt : 2 * K - p < z ^ 3 := by omega
                rw [roughOddDampedSource_eq_zero_of_not_prime hq_lt hnot_q ε, mul_zero]
              · have hp_lt : p < z ^ 3 := lt_of_lt_of_le hp_lt hKz
                rw [roughOddDampedSource_eq_zero_of_not_prime hp_lt hp_pr ε, zero_mul]
            rw [hzero]
      _ = (((Finset.range (2 * K)).filter (fun p => p.Prime ∧ (2 * K - p).Prime)).card : ℝ) *
            (K : ℝ) ^ ε := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  · have hcard :
        (((Finset.range (2 * K)).filter (fun p => p.Prime ∧ (2 * K - p).Prime)).card : ℝ) ≤
          ((2 * K : ℕ) : ℝ) := by
      have hc :
          ((Finset.range (2 * K)).filter (fun p => p.Prime ∧ (2 * K - p).Prime)).card ≤ 2 * K :=
        (Finset.card_le_card (filter_subset _ _)).trans (by rw [card_range])
      exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hKr_pos.le ε)

/-- **Bertrand top-prime Parseval self-pairing floor:**
for every `2 ≤ K`, `3 ≤ z ≤ K + 1`, `2 K ≤ z³`, `2 K ≤ R'`, and `ε : ℝ`, there exists a prime
`p₀ ∈ [K + 1, 2 K)` whose single self-paired Parseval contribution bounds the half-grid `L²`
average from below. -/
theorem exists_bertrand_prime_parseval_floor {R' K z : ℕ}
    (hK : 2 ≤ K) (hz3 : 3 ≤ z) (hzK : z ≤ K + 1) (hKz : 2 * K ≤ z ^ 3) (hKR' : 2 * K ≤ R')
    (ε : ℝ) :
    ∃ p₀ : ℕ, p₀.Prime ∧ K + 1 ≤ p₀ ∧ p₀ < 2 * K ∧
      ((p₀ : ℝ) ^ (ε / 2) - (p₀ : ℝ) ^ (-(ε / 2))) ^ 2 ≤
        (1 / (R' : ℝ)) *
          ∑ r ∈ Finset.range R', ‖dampedRoughGridSum (2 * R') (2 * K) z ε r‖ ^ 2 := by
  have hR'0 : 0 < R' := by omega
  obtain ⟨p₀, hp₀_pr, hKp₀, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul K (by omega)
  have hne_2K : p₀ ≠ 2 * K := by
    intro heq
    exact Nat.not_prime_mul (by omega : 2 ≠ 1) (by omega : K ≠ 1) (heq ▸ hp₀_pr)
  have hp₀_lt : p₀ < 2 * K := lt_of_le_of_ne hp₀_le hne_2K
  have hp₀_ge : K + 1 ≤ p₀ := by omega
  refine ⟨p₀, hp₀_pr, hp₀_ge, hp₀_lt, ?_⟩
  rw [sum_norm_sq_dampedRoughGridSum_halfGrid hR'0 hz3 hKz hKR' ε]
  have hsingle :
      (roughOddDampedSource z ε p₀) ^ 2 ≤
        ∑ k ∈ Finset.range (2 * K), (roughOddDampedSource z ε k) ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_range.mpr hp₀_lt)
  rwa [roughOddDampedSource_prime_eq_rpow_sub hp₀_pr (hzK.trans hp₀_ge) ε] at hsingle

/-- **Exponential macroscopic-damping Parseval dominance over `roughOddDampedOverlap`:**
for every `2 ≤ K`, `3 ≤ z ≤ K + 1`, `2 K ≤ z³`, and `2 K ≤ R'`, there exists `ε₀ > 0` such that for
all `ε : ℝ` with `ε₀ ≤ |ε|`, the half-grid Parseval `L²` average strictly exceeds the single-target
overlap `roughOddDampedOverlap (2 * K) z ε`. -/
theorem exists_damping_threshold_parseval_gt_overlap {R' K z : ℕ}
    (hK : 2 ≤ K) (hz3 : 3 ≤ z) (hzK : z ≤ K + 1) (hKz : 2 * K ≤ z ^ 3) (hKR' : 2 * K ≤ R') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, ε₀ ≤ |ε| →
        roughOddDampedOverlap (2 * K) z ε <
          (1 / (R' : ℝ)) *
            ∑ r ∈ Finset.range R', ‖dampedRoughGridSum (2 * R') (2 * K) z ε r‖ ^ 2 := by
  have hR'0 : 0 < R' := by omega
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1_gt : (1 : ℝ) < ((K + 1 : ℕ) : ℝ) := by
    have : 1 < K + 1 := by omega
    exact_mod_cast this
  have hrat_gt1 : (1 : ℝ) < ((K + 1 : ℕ) : ℝ) / (K : ℝ) := by
    rw [one_lt_div hKr_pos]
    push_cast; linarith
  have hlog_rat_pos : 0 < Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) := Real.log_pos hrat_gt1
  have hlog_K1_pos : 0 < Real.log ((K + 1 : ℕ) : ℝ) := Real.log_pos hK1_gt
  let ε₀ : ℝ :=
    max 1 (max ((Real.log 4) / Real.log ((K + 1 : ℕ) : ℝ))
      ((Real.log (8 * (K : ℝ) + 1)) / Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ))))
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ε₀, hε₀_pos, fun ε hε => ?_⟩
  -- Reduce from `ε` to `t := |ε| ≥ ε₀ > 0` by evenness of both sides.
  let t : ℝ := |ε|
  have ht_ge : ε₀ ≤ t := hε
  have ht_pos : 0 < t := lt_of_lt_of_le hε₀_pos ht_ge
  have hoverlap_even : roughOddDampedOverlap (2 * K) z ε = roughOddDampedOverlap (2 * K) z t := by
    rcases le_or_gt 0 ε with hnn | hneg
    · dsimp only [t]; rw [abs_of_nonneg hnn]
    · dsimp only [t]; rw [abs_of_neg hneg]
      unfold roughOddDampedOverlap additivePairWeight
      refine Finset.sum_congr rfl fun ab _ => ?_
      have hn : ∀ m : ℕ, roughOddDampedSource z (-ε) m = -roughOddDampedSource z ε m := fun m => by
        unfold roughOddDampedSource
        split_ifs
        · exact oddDampedSource_neg ε m
        · exact neg_zero.symm
      rw [hn ab.1, hn ab.2, neg_mul_neg]
  have hparseval_even :
      (1 / (R' : ℝ)) * ∑ r ∈ Finset.range R', ‖dampedRoughGridSum (2 * R') (2 * K) z ε r‖ ^ 2 =
        (1 / (R' : ℝ)) *
          ∑ r ∈ Finset.range R', ‖dampedRoughGridSum (2 * R') (2 * K) z t r‖ ^ 2 := by
    rw [sum_norm_sq_dampedRoughGridSum_halfGrid hR'0 hz3 hKz hKR' ε,
      sum_norm_sq_dampedRoughGridSum_halfGrid hR'0 hz3 hKz hKR' t]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt 0 ε with hnn | hneg
    · dsimp only [t]; rw [abs_of_nonneg hnn]
    · dsimp only [t]; rw [abs_of_neg hneg]
      have hn : roughOddDampedSource z (-ε) k = -roughOddDampedSource z ε k := by
        unfold roughOddDampedSource
        split_ifs
        · exact oddDampedSource_neg ε k
        · exact neg_zero.symm
      rw [hn, neg_sq]
  rw [hoverlap_even, hparseval_even]
  have hcap := (roughOddDampedOverlap_le_card_mul_half_rpow (by omega) hKz ht_pos)
  have hoverlap_le : roughOddDampedOverlap (2 * K) z t ≤ ((2 * K : ℕ) : ℝ) * (K : ℝ) ^ t :=
    hcap.1.trans hcap.2
  obtain ⟨p₀, hp₀_pr, hp₀_ge, _, hfloor⟩ :=
    exists_bertrand_prime_parseval_floor hK hz3 hzK hKz hKR' t
  have hp₀_r : ((K + 1 : ℕ) : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_ge
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pr.pos
  -- Step 1: `(K + 1)^(t / 2) ≥ 2` from `t ≥ log 4 / log(K + 1)`, so `p₀^(-t / 2) ≤ 1 / 2`.
  have hge_log4 : (Real.log 4) / Real.log ((K + 1 : ℕ) : ℝ) ≤ t :=
    ((le_max_left _ _).trans (le_max_right 1 _)).trans ht_ge
  have ht_mul_K1 : Real.log 4 ≤ t * Real.log ((K + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hlog_K1_pos).mp hge_log4
  have hK1_pow_ge4 : (4 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hK1_gt), mul_comm]
    calc
      (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (t * Real.log ((K + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr ht_mul_K1
  have hp₀_half_ge2 : (2 : ℝ) ≤ (p₀ : ℝ) ^ (t / 2) := by
    have hK1_half : (2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ (t / 2) := by
      by_contra hlt2
      have hpos_h : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (t / 2) :=
        Real.rpow_nonneg (zero_lt_one.trans hK1_gt).le _
      have hsq : (((K + 1 : ℕ) : ℝ) ^ (t / 2)) ^ 2 < 4 := by nlinarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hK1_gt).le,
        show (t / 2) * ((2 : ℕ) : ℝ) = t by push_cast; ring] at hsq
      linarith only [hK1_pow_ge4, hsq]
    exact hK1_half.trans
      (Real.rpow_le_rpow (zero_lt_one.trans hK1_gt).le hp₀_r (by positivity))
  have hp₀_inv_le : (p₀ : ℝ) ^ (-(t / 2)) ≤ (1 / 2 : ℝ) * (p₀ : ℝ) ^ (t / 2) := by
    rw [Real.rpow_neg hp₀_pos.le]
    have h1 : (p₀ : ℝ) ^ (t / 2) ≥ 2 := hp₀_half_ge2
    have hpos_p : 0 < (p₀ : ℝ) ^ (t / 2) := lt_of_lt_of_le zero_lt_two h1
    have hinv : ((p₀ : ℝ) ^ (t / 2))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hpos_p (by norm_num)]
      linarith only [h1]
    have hge1 : (1 : ℝ) ≤ (p₀ : ℝ) ^ (t / 2) := by linarith only [h1]
    calc
      ((p₀ : ℝ) ^ (t / 2))⁻¹ ≤ 1 / 2 := hinv
      _ ≤ (1 / 2 : ℝ) * (p₀ : ℝ) ^ (t / 2) := le_mul_of_one_le_right (by norm_num) hge1
  have hsq_ge : (1 / 4 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ t ≤
      ((p₀ : ℝ) ^ (t / 2) - (p₀ : ℝ) ^ (-(t / 2))) ^ 2 := by
    have hdiff : (1 / 2 : ℝ) * (p₀ : ℝ) ^ (t / 2) ≤
        (p₀ : ℝ) ^ (t / 2) - (p₀ : ℝ) ^ (-(t / 2)) := by linarith only [hp₀_inv_le]
    have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
    have hp_sq : ((p₀ : ℝ) ^ (t / 2)) ^ 2 = (p₀ : ℝ) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀_pos.le]
      congr 1; push_cast; ring
    have hK_le_p : ((K + 1 : ℕ) : ℝ) ^ t ≤ (p₀ : ℝ) ^ t :=
      Real.rpow_le_rpow (zero_lt_one.trans hK1_gt).le hp₀_r ht_pos.le
    calc
      (1 / 4 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ t
        ≤ (1 / 4 : ℝ) * (p₀ : ℝ) ^ t := mul_le_mul_of_nonneg_left hK_le_p (by norm_num)
      _ = ((1 / 2 : ℝ) * (p₀ : ℝ) ^ (t / 2)) ^ 2 := by rw [ ← hp_sq ]; ring
      _ ≤ ((p₀ : ℝ) ^ (t / 2) - (p₀ : ℝ) ^ (-(t / 2))) ^ 2 := h1
  -- Step 2: `((K + 1) / K)^t ≥ 8 K + 1 > 8 K`, so `(1 / 4) (K + 1)^t > (2 K) * K^t`.
  have hge_rat :
      (Real.log (8 * (K : ℝ) + 1)) / Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ t :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans ht_ge
  have ht_mul_rat :
      Real.log (8 * (K : ℝ) + 1) ≤ t * Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) :=
    (div_le_iff₀ hlog_rat_pos).mp hge_rat
  have hrat_pow :
      8 * (K : ℝ) + 1 ≤ (((K + 1 : ℕ) : ℝ) / (K : ℝ)) ^ t := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hrat_gt1),
      mul_comm (Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ))) t]
    calc
      8 * (K : ℝ) + 1 = Real.exp (Real.log (8 * (K : ℝ) + 1)) :=
        (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (t * Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ))) :=
        Real.exp_le_exp.mpr ht_mul_rat
  have hKt_pos : 0 < (K : ℝ) ^ t := Real.rpow_pos_of_pos hKr_pos t
  have hdiv_pow :
      (((K + 1 : ℕ) : ℝ) / (K : ℝ)) ^ t = ((K + 1 : ℕ) : ℝ) ^ t / (K : ℝ) ^ t :=
    Real.div_rpow (zero_lt_one.trans hK1_gt).le hKr_pos.le t
  rw [hdiv_pow, le_div_iff₀ hKt_pos] at hrat_pow
  have hstrict :
      ((2 * K : ℕ) : ℝ) * (K : ℝ) ^ t < (1 / 4 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ t := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hrat_pow, hKt_pos]
  exact lt_of_le_of_lt hoverlap_le (lt_of_lt_of_le hstrict (hsq_ge.trans hfloor))

#print axioms dampedRoughGridSum_add_half
#print axioms roughOddDampedOverlap_eq_halfGrid_fourier
#print axioms sum_norm_sq_dampedRoughGridSum_halfGrid
#print axioms roughOddDampedOverlap_le_card_mul_half_rpow
#print axioms exists_bertrand_prime_parseval_floor
#print axioms exists_damping_threshold_parseval_gt_overlap

end
end GaloisForLFunctions.Goldbach.Damping
