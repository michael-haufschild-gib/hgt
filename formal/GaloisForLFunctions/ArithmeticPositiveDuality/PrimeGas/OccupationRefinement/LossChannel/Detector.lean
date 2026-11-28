import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Erasure

/-! # Reading the sign of the time-composition defect from one integer -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open ModeCapacities CoassociativeSplitting
open scoped ComplexConjugate

abbrev FiniteMatrix := (ℕ+ × ℕ+) →₀ ℂ

def entries (R : FiniteMatrix) : MatrixData := fun i j => R (i,j)

def occupied (n : ℕ+) : FiniteMatrix := Finsupp.single (n,n) 1

private theorem at_vacuum (s : ℂ) (t : ℝ) (n k : ℕ+) :
    contribution s t (entries (occupied n)) 1 1 k = if k=n then ((‖pulse s t n 1‖^2:ℝ):ℂ) else 0 := by
  by_cases eqn : k=n
  · subst k
    simp only [contribution,coefficient,entries,occupied,mul_one,Finsupp.single_eq_same,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,if_pos rfl]
  · simp [contribution,entries,occupied,Finsupp.single_apply,eqn,Ne.symm eqn]

private theorem direct (s : ℂ) (t : ℝ) (n : ℕ+) :
    evolve s t (entries (occupied n)) 1 1 = ((‖pulse s t n 1‖^2:ℝ):ℂ) := by
  rw [evolve,tsum_eq_single n (fun k hk => by rw [at_vacuum,if_neg hk]),at_vacuum,if_pos rfl]

private theorem cut (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (n : ℕ+) :
    evolve s r (evolve s t (entries (occupied n))) 1 1 =
      (mass (pool s t r) n:ℂ) * ((‖pulse s (t+r) n 1‖^2:ℝ):ℂ) := by
  have sum : Summable (fun k => mass (pool s t r) k * ‖contribution s (t+r) (entries (occupied n)) 1 1 k‖) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro k hk
    rw [at_vacuum,if_neg (by simpa only [Finset.mem_singleton] using hk),norm_zero,mul_zero]
  rw [erase s ht hr _ 1 1 sum,tsum_eq_single n (fun k hk => by rw [at_vacuum,if_neg hk,mul_zero]),
    at_vacuum,if_pos rfl]

/-- Compare two measured vacuum probabilities for the same occupied input.
The pooled probability is strictly positive at every complex exponent. -/
def vacuumRatio (s : ℂ) (t r : ℝ) (n : ℕ+) :=
  (evolve s r (evolve s t (entries (occupied n))) 1 1).re /
    (evolve s (t+r) (entries (occupied n)) 1 1).re

theorem vacuum_ratio (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (n : ℕ+) :
    vacuumRatio s t r n = mass (pool s t r) n := by
  have nz : pulse s (t+r) n 1 ≠ 0 := Complex.exp_ne_zero _
  rw [vacuumRatio,cut s ht hr,direct,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))]

theorem vacuum_side (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) {n : ℕ+} (hn : 1<n.val) :
    (vacuumRatio s t r n < 1 ↔ 1/2 < s.re) ∧
    (vacuumRatio s t r n = 1 ↔ s.re=1/2) ∧
    (1 < vacuumRatio s t r n ↔ s.re < 1/2) := by
  rw [vacuum_ratio s ht hr]
  exact mass_side s (emit_pos ht) (fun p => mul_pos (survive_pos t p) (emit_pos hr p)) hn

theorem line_of_cut (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) {n : ℕ+} (hn : 1<n.val)
    (same : evolve s r (evolve s t (entries (occupied n))) 1 1 =
      evolve s (t+r) (entries (occupied n)) 1 1) : s.re=1/2 := by
  apply (vacuum_side s ht hr hn).2.1.mp
  rw [vacuumRatio,same,direct,Complex.ofReal_re,div_self]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))

#print axioms vacuum_ratio
#print axioms vacuum_side
#print axioms line_of_cut

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
