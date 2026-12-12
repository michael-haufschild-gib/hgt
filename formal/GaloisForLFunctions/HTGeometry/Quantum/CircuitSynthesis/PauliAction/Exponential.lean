import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Algebra
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Small exponential steps in the weighted Pauli algebra

Bounding each factorial reciprocal by one leaves a geometric tail.
The estimate is uniform in both support penalty and register size. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open NormedSpace Filter
variable {K : ℕ} {r : ℝ}

theorem second_order (hr : 1 ≤ r) (X : Reg K) (hX : mass r X ≤ 1/2) :
    mass r (exp X - 1 - X) ≤ 2 * mass r X ^ 2 := by
  let f (n : ℕ) := ((n.factorial:ℂ)⁻¹) • X^n
  have hs : Summable f := expSeries_summable' (𝕂 := ℂ) X
  have he : exp X - 1 - X = ∑' i : ℕ, f (i+2) := by
    have h₀ : ∑ i ∈ range 2, f i = 1 + X := by simp [sum_range_succ,f]
    have h : exp X = ∑' i, f i := by rw [exp_eq_tsum ℂ]
    rw [h,←hs.sum_add_tsum_nat_add 2,h₀]
    abel
  have hh (i : ℕ) : mass r (f i) ≤ mass r X ^ i := by
    unfold f
    rw [mass_smul,norm_inv,Complex.norm_natCast]
    apply le_trans _ (mass_pow hr X i)
    exact mul_le_of_le_one_left (mass_nonneg hr _)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.factorial_pos i : 1 ≤ i.factorial)))
  have h := mass_nonneg hr X
  rw [he]
  have ht := ((summable_nat_add_iff 2).mpr hs).hasSum.tendsto_sum_nat
  apply le_of_tendsto' (((continuous_mass r K).tendsto _).comp ht)
  intro n
  apply (mass_sum hr (range n) (fun i => f (i+2))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (sum_geometric_two_le n) (sq_nonneg (mass r X)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => (hh (i+2)).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hX _) (sq_nonneg _)

theorem exp_step (hr : 1 ≤ r) (X : Reg K) (hX : mass r X ≤ 1/2) :
    mass r (exp X - 1) ≤ 2 * mass r X := by
  have h := mass_add hr (exp X-1-X) X
  rw [sub_add_cancel] at h
  exact h.trans (by nlinarith only [second_order hr X hX,
    mul_le_mul_of_nonneg_right hX (mass_nonneg hr X)])

#print axioms second_order
#print axioms exp_step

end
end GaloisForLFunctions.HTGeometry.PauliAction
