import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes
import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine

/-!
# Unconditional power-saving bound on the Binary Goldbach exceptional set

Combining the unconditional phase-preserving polynomial-modulus major-arc theorem
(`GaloisForLFunctions.Goldbach.MajorArcs.exists_norm_sum_primeLog_majorArc_sub_le`), derived from
the unconditional `139987 / 160000` zero-free half-plane (`Stage2HighTransportAndZeroFree`), with
the discrete circle-method assembly (`GoldbachExceptionalSetEngine`) establishes an unconditional,
effective power-saving bound on the number of even integers `4 ≤ M ≤ X` that are not sums of two
primes:

`∃ C > 0, ∀ X ≥ 1, #{M ∈ [4, X] : Even M ∧ ¬ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = M} ≤ C X^{9999/10000}`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.Goldbach.MajorArcs
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-- **Unconditional power-saving Binary Goldbach exceptional-set theorem.** -/
theorem exists_goldbach_exceptional_set_power_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M)).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
  exists_goldbach_exceptional_set_power_saving_of_majorArc
    exists_norm_sum_primeLog_majorArc_sub_le

/-- Unconditional dyadic minor-arc `L^∞` power saving for log-weighted primes. -/
theorem exists_norm_dyadicPrimeGridSum_minor_le_unconditional :
    ∃ N_sup : ℕ, ∀ N : ℕ, N_sup ≤ N →
      ∀ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
        ‖dyadicPrimeGridSum (5 * N) N r‖ ≤ 2 * (N : ℝ) ^ (5999 / 6000 : ℝ) :=
  exists_norm_dyadicPrimeGridSum_minor_le exists_norm_sum_primeLog_majorArc_sub_le

/-- Unconditional linear lower bound `≥ N / 12` for the real major-arc integral across
`[5N/2, 7N/2]`. -/
theorem exists_majorArc_re_ge_div_twelve_unconditional :
    ∃ N_maj : ℕ, ∀ N : ℕ, N_maj ≤ N → ∀ M : ℕ, Even M →
      5 * N ≤ 2 * M → 2 * M ≤ 7 * N →
        (N : ℝ) / 12 ≤
          ((1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ majorArcGrid N,
              dyadicPrimeGridSum (5 * N) N r ^ 2 *
                ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))).re :=
  exists_majorArc_re_ge_div_twelve exists_norm_sum_primeLog_majorArc_sub_le

end

end GaloisForLFunctions.Goldbach.CircleMethod

#print axioms GaloisForLFunctions.Goldbach.CircleMethod.exists_norm_sum_primeLog_minor_le
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.exists_norm_dyadicPrimeGridSum_minor_le_unconditional
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.exists_majorArc_re_ge_div_twelve_unconditional
#print axioms GaloisForLFunctions.Goldbach.CircleMethod.exists_goldbach_exceptional_set_power_saving
