import GaloisForLFunctions.goldbach.Parity.PredecessorMarkTypeIICrtAndLattice
import GaloisForLFunctions.goldbach.Parity.FullRangeBuchstabAndMixedSemiprimeDominance

/-!
# Uncentered Type II Covariance Floors, Exact Row-Centered Type II Reduction, and Closed-Form Global Buchstab Expectation

In `PredecessorMarkTypeIICrtAndLattice`, `norm_sq_typeII_bilinear_le_covariance` bounds any Type II
bilinear sum `‖∑_{m ∈ M, n ∈ N} α(m) β(n) F(m, n)‖²` (`‖α‖_∞, ‖β‖_∞ ≤ 1`) by
`(#M) ∑_{n₁, n₂ ∈ N} |∑_{m ∈ M} F(m, n₁) F(m, n₂)|`. Can this uncentered Type II inequality yield
cancellation below the Goldbach main term when applied directly to positive-expectation prime
minorants such as `F(m, n) = fullRangeBuchstabWeight T z (T - m * n)`?

This module proves two simultaneous lower barriers on uncentered Type II Cauchy–covariance, derives
the exact row-centered reduction under balanced column weights, and evaluates the global expectation
of `fullRangeBuchstabWeight`:

1. **Diagonal `L²` and uncentered total-sum square floors (`typeII_covariance_diagonal_floor`,
   `typeII_covariance_ge_sq_total_sum`):**
   Every real kernel `F` satisfies both `(#M) ∑_{m, n} F(m, n)² ≤ R_cov(F)` and
   `(∑_{m, n} F(m, n))² ≤ (#M) ∑_m (∑_n F(m, n))² ≤ R_cov(F)`, so uncentered Type II
   Cauchy–covariance never improves over the untwisted total sum `|∑_{m, n} F(m, n)|`.

2. **Row-centered Type II decomposition & balanced-column centered covariance bound
   (`sum_typeIIRowCentered_eq_zero`, `typeII_bilinear_row_centered_decomp`,
   `norm_sq_typeII_of_sum_zero_le_centered_covariance`):**
   Subtracting the empirical row mean `typeIIRowMean Nset F m` annihilates every row sum
   identically and separates the `∑_n β(n)` main-term projection from the centered fluctuation;
   whenever `∑_{n ∈ Nset} β(n) = 0`, Type II Cauchy–covariance applies purely to the zero-row-sum
   kernel `typeIIRowCentered Nset F`.

3. **Exact global sum of `fullRangeBuchstabWeight` (`sum_range_fullRangeBuchstabWeight_eq`):**
   For `M ≤ z³`, `∑_{n < M} fullRangeBuchstabWeight M z n` equals
   `#{p < M prime : ⌊√M⌋ < p ∧ z ≤ p} - P_{M, z} (P_{M, z} - 1) / 2`, quantifying its positive
   `~ M / log M` global mass.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Diagonal `L²` and Uncentered Total-Sum Square Floors on Type II Covariance -/

private lemma sq_sum_le_card_mul_sum_sq_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _i ∈ s, ∑ j ∈ s, f j ^ 2) = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  linarith only [hnn, hexp]

/-- **Diagonal `L²` floor on the Type II Cauchy–covariance majorant:**
retaining only `n₂ = n₁` bounds `(#M) ∑_{n₁, n₂} |∑_m F(m, n₁) F(m, n₂)|` below by
`(#M) ∑_{m ∈ M, n ∈ N} F(m, n)²`. -/
theorem typeII_covariance_diagonal_floor (Mset Nset : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    (Mset.card : ℝ) * (∑ m ∈ Mset, ∑ n ∈ Nset, F m n ^ 2) ≤
      (Mset.card : ℝ) *
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, |∑ m ∈ Mset, F m n₁ * F m n₂| := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n₁ hn₁ => ?_
  have hdiag :
      (∑ m ∈ Mset, F m n₁ ^ 2) = |∑ m ∈ Mset, F m n₁ * F m n₁| := by
    have hnn : 0 ≤ ∑ m ∈ Mset, F m n₁ * F m n₁ :=
      Finset.sum_nonneg fun m _ => mul_self_nonneg (F m n₁)
    rw [abs_of_nonneg hnn]
    exact Finset.sum_congr rfl fun m _ => sq (F m n₁)
  rw [hdiag]
  exact Finset.single_le_sum (f := fun n₂ => |∑ m ∈ Mset, F m n₁ * F m n₂|)
    (fun _ _ => abs_nonneg _) hn₁

/-- **Uncentered row-square and total-sum square floor on the Type II Cauchy–covariance majorant:**
`(∑_{m, n} F(m, n))² ≤ (#M) ∑_m (∑_n F(m, n))² ≤ (#M) ∑_{n₁, n₂} |∑_m F(m, n₁) F(m, n₂)|`. -/
theorem typeII_covariance_ge_sq_total_sum (Mset Nset : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ m ∈ Mset, ∑ n ∈ Nset, F m n) ^ 2 ≤
        (Mset.card : ℝ) * (∑ m ∈ Mset, (∑ n ∈ Nset, F m n) ^ 2) ∧
      (Mset.card : ℝ) * (∑ m ∈ Mset, (∑ n ∈ Nset, F m n) ^ 2) ≤
        (Mset.card : ℝ) *
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, |∑ m ∈ Mset, F m n₁ * F m n₂| := by
  refine ⟨sq_sum_le_card_mul_sum_sq_local Mset (fun m => ∑ n ∈ Nset, F m n), ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hrows :
      (∑ m ∈ Mset, (∑ n ∈ Nset, F m n) ^ 2) =
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ∑ m ∈ Mset, F m n₁ * F m n₂ := by
    calc
      (∑ m ∈ Mset, (∑ n ∈ Nset, F m n) ^ 2)
        = ∑ m ∈ Mset, ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, F m n₁ * F m n₂ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun n₁ _ => Finset.mul_sum Nset (F m) (F m n₁)
      _ = ∑ n₁ ∈ Nset, ∑ m ∈ Mset, ∑ n₂ ∈ Nset, F m n₁ * F m n₂ := Finset.sum_comm
      _ = ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ∑ m ∈ Mset, F m n₁ * F m n₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hrows]
  exact Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => le_abs_self _

/-! ## §2. Row-Centered Type II Decomposition & Balanced-Column Covariance Bound -/

/-- Empirical row mean `(1 / #N) ∑_{n ∈ N} F(m, n)` of a Type II kernel `F`. -/
def typeIIRowMean (Nset : Finset ℕ) (F : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 / (Nset.card : ℝ)) * ∑ n ∈ Nset, F m n

/-- Row-centered Type II fluctuation `F(m, n) - typeIIRowMean Nset F m`. -/
def typeIIRowCentered (Nset : Finset ℕ) (F : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  F m n - typeIIRowMean Nset F m

/-- Every row of `typeIIRowCentered Nset F` sums identically to `0` on nonempty `Nset`. -/
theorem sum_typeIIRowCentered_eq_zero {Nset : Finset ℕ} (hN : Nset.Nonempty)
    (F : ℕ → ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Nset, typeIIRowCentered Nset F m n = 0 := by
  have hcard_pos : (0 : ℝ) < (Nset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hN)
  unfold typeIIRowCentered typeIIRowMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul, sub_self]

/-- **Exact row-centered Type II bilinear decomposition:**
separates the column-mean projection `(∑_n β(n)) (∑_m α(m) F̄(m))` from the row-centered bilinear
fluctuation. -/
theorem typeII_bilinear_row_centered_decomp (Mset Nset : Finset ℕ)
    (α β : ℕ → ℂ) (F : ℕ → ℕ → ℝ) :
    (∑ m ∈ Mset, ∑ n ∈ Nset, α m * β n * (F m n : ℂ)) =
      (∑ n ∈ Nset, β n) * (∑ m ∈ Mset, α m * (typeIIRowMean Nset F m : ℂ)) +
        ∑ m ∈ Mset, ∑ n ∈ Nset, α m * β n * (typeIIRowCentered Nset F m n : ℂ) := by
  have hpt : ∀ m n : ℕ,
      α m * β n * (F m n : ℂ) =
        β n * (α m * (typeIIRowMean Nset F m : ℂ)) +
          α m * β n * (typeIIRowCentered Nset F m n : ℂ) := fun m n => by
    unfold typeIIRowCentered
    push_cast
    ring
  simp_rw [hpt, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum Mset _ (β n)).symm

/-- **Balanced-column centered Type II Cauchy–covariance bound:**
whenever `∑_{n ∈ Nset} β(n) = 0` and `‖α‖_∞, ‖β‖_∞ ≤ 1`, the Type II bilinear sum is bounded purely
by the Cauchy–covariance of the zero-row-sum kernel `typeIIRowCentered Nset F`. -/
theorem norm_sq_typeII_of_sum_zero_le_centered_covariance
    (Mset Nset : Finset ℕ) {α β : ℕ → ℂ} (F : ℕ → ℕ → ℝ)
    (hα : ∀ m ∈ Mset, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ Nset, ‖β n‖ ≤ 1)
    (hβ0 : ∑ n ∈ Nset, β n = 0) :
    ‖∑ m ∈ Mset, ∑ n ∈ Nset, α m * β n * (F m n : ℂ)‖ ^ 2 ≤
      (Mset.card : ℝ) *
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
          |∑ m ∈ Mset, typeIIRowCentered Nset F m n₁ * typeIIRowCentered Nset F m n₂| := by
  rw [typeII_bilinear_row_centered_decomp Mset Nset α β F, hβ0, zero_mul, zero_add]
  exact norm_sq_typeII_bilinear_le_covariance Mset Nset (typeIIRowCentered Nset F) hα hβ

/-! ## §3. Exact Closed-Form Global Mass of `fullRangeBuchstabWeight` -/

/-- **Exact closed-form global sum of `fullRangeBuchstabWeight` (`M ≤ z³`):**
`∑_{n < M} fullRangeBuchstabWeight M z n` equals the count of primes in `(⌊√M⌋, M) ∩ [z, M)` minus
`P_{M, z} (P_{M, z} - 1) / 2`. -/
theorem sum_range_fullRangeBuchstabWeight_eq {M z : ℕ} (hMz : M ≤ z ^ 3) :
    (∑ n ∈ Finset.range M, fullRangeBuchstabWeight M z n) =
      (((Finset.range M).filter (fun p => p.Prime ∧ Nat.sqrt M < p ∧ z ≤ p)).card : ℝ) -
        ((subSqrtPrimeShellCard M z : ℝ) * ((subSqrtPrimeShellCard M z : ℝ) - 1)) / 2 := by
  have hpoint :
      (∑ n ∈ Finset.range M, fullRangeBuchstabWeight M z n) =
        (∑ n ∈ Finset.range M, (if n.Prime ∧ Nat.sqrt M < n ∧ z ≤ n then (1 : ℝ) else 0)) -
          ∑ n ∈ Finset.range M, (if IsSubSqrtSemiprime M z n then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => fullRangeBuchstabWeight_eq (mem_range.mp hn) hMz
  rw [hpoint, Finset.sum_boole, Finset.sum_boole]
  congr 1
  have hbin_nat := two_mul_card_subSqrtSemiprime_eq M z
  set P : ℕ := subSqrtPrimeShellCard M z
  rcases Nat.eq_zero_or_pos P with hP0 | hP_pos
  · rw [hP0, zero_mul] at hbin_nat
    have hc0 : ((Finset.range M).filter (IsSubSqrtSemiprime M z)).card = 0 := by omega
    rw [hc0, hP0]
    norm_num
  · have hcast :
        (2 : ℝ) * (((Finset.range M).filter (IsSubSqrtSemiprime M z)).card : ℝ) =
          (P : ℝ) * ((P : ℝ) - 1) := by
      have h1 : ((2 * ((Finset.range M).filter (IsSubSqrtSemiprime M z)).card : ℕ) : ℝ) =
          ((P * (P - 1) : ℕ) : ℝ) := by exact_mod_cast hbin_nat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P),
        Nat.cast_one] at h1
      exact h1
    linarith only [hcast]

#print axioms typeII_covariance_diagonal_floor
#print axioms typeII_covariance_ge_sq_total_sum
#print axioms sum_typeIIRowCentered_eq_zero
#print axioms typeII_bilinear_row_centered_decomp
#print axioms norm_sq_typeII_of_sum_zero_le_centered_covariance
#print axioms sum_range_fullRangeBuchstabWeight_eq

end
end GaloisForLFunctions.Goldbach.Parity
