import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Perfect
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A perfect set of times with independent ternary digits at square positions -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open Set Filter
open scoped Topology

abbrev Bits := ℕ → Bool

private def digits (x : Bits) (j : ℕ) : Fin 3 :=
  if j.sqrt ^ 2 = j then cond (x j.sqrt) 2 0 else 0

/-- The time lies in [3,4]. Only the digits at square positions can vary. -/
def sample (x : Bits) : ℝ := 3 + Real.ofDigits (digits x)
def times : Set ℝ := range sample

theorem sample_mem (x : Bits) : sample x ∈ Icc 3 4 :=
  ⟨le_add_of_nonneg_right (Real.ofDigits_nonneg _), by
    simpa only [sample, show (4 : ℝ) = 3 + 1 by norm_num, add_le_add_iff_left] using Real.ofDigits_le_one (digits x)⟩

theorem sample_continuous : Continuous sample := by
  apply continuous_const.add
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro j
  by_cases hj : j.sqrt ^ 2 = j
  · simpa only [digits, if_pos hj, Function.comp_def] using
      (continuous_of_discreteTopology : Continuous (fun b : Bool => cond b (2 : Fin 3) 0)).comp
        (continuous_apply (A := fun _ : ℕ => Bool) j.sqrt)
  · simpa only [digits, if_neg hj] using (continuous_const : Continuous (fun _ : Bits => (0 : Fin 3)))

private theorem digit_ne_one (x : Bits) (j : ℕ) : digits x j ≠ 1 := by
  unfold digits
  split <;> cases x j.sqrt <;> norm_num [Fin.ext_iff, Fin.val_ofNat]

theorem sample_injective : Function.Injective sample := by
  intro x y h
  have eqn := ofDigits_zero_two_sequence_unique (digit_ne_one x) (digit_ne_one y) (add_left_cancel h)
  funext n
  have bit := congrFun eqn (n ^ 2)
  simp only [digits, Nat.sqrt_eq', if_true] at bit
  cases hx : x n <;> cases hy : y n <;> simp only [hx,hy] at bit <;> first | rfl | norm_num [Fin.ext_iff, Fin.val_ofNat] at bit

/-- Matching N input bits fixes the first N² ternary positions. -/
theorem prefix_bound {x y : Bits} {N : ℕ} (same : ∀ j < N, x j = y j) :
    |sample x - sample y| ≤ ((3 : ℝ) ^ (N ^ 2))⁻¹ := by
  rw [sample, sample, add_sub_add_left_eq_sub]
  apply Real.abs_ofDigits_sub_ofDigits_le
  intro i hi
  simp only [digits, same i.sqrt (Nat.sqrt_lt'.mpr hi)]

theorem compact_times : IsCompact times := isCompact_range sample_continuous

theorem perfect_times : Perfect times := by
  refine ⟨compact_times.isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨x, rfl⟩ U hu
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨N, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (3 : ℝ)⁻¹ < 1)
  let y : Bits := Function.update x N (!(x N))
  have same (j : ℕ) (hj : j < N) : y j = x j := Function.update_of_ne hj.ne _ _
  have close := prefix_bound same
  have size : ((3 : ℝ) ^ (N ^ 2))⁻¹ ≤ ((3 : ℝ)⁻¹) ^ N := by
    rw [inv_pow]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by simpa only [sq] using Nat.le_mul_self N)
  have near : sample y ∈ Metric.ball (sample x) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (close.trans size) small
  refine ⟨sample y, ⟨ball near, ⟨y, rfl⟩⟩, ?_⟩
  intro equal
  have opposite := congrFun (sample_injective equal) N
  simp only [y, Function.update_self, Bool.not_eq_self] at opposite

#print axioms sample_injective
#print axioms prefix_bound
#print axioms perfect_times

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
