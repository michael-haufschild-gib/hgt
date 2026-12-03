import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Positive Taylor weights for Gaussian energy moments -/

open Real Finset
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
noncomputable section

/-- Taylor polynomial of the exponential with orders strictly below `r`. -/
def weight (r : ℕ) (y : ℝ) : ℝ := ∑ j ∈ range r, y^j/(j.factorial:ℝ)

theorem weight_nonneg (r : ℕ) {y : ℝ} (hy : 0≤y) : 0≤weight r y :=
  sum_nonneg fun _ _ => div_nonneg (pow_nonneg hy _) (Nat.cast_nonneg _)

private theorem exp_series (y : ℝ) : HasSum (fun n : ℕ => y^n/(n.factorial:ℝ)) (exp y) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y

private theorem split (r : ℕ) (y : ℝ) :
    weight r y + ∑' n : ℕ, y^(n+r)/((n+r).factorial:ℝ) = exp y := by
  exact ((exp_series y).summable.sum_add_tsum_nat_add r).trans (exp_series y).tsum_eq

/-- A positive exponential tilt of the Taylor index controls all omitted terms. -/
theorem remainder {y b : ℝ} (hy : 0≤y) (hb : 1≤b) (r : ℕ) :
    0≤exp y-weight r y ∧ b^r*(exp y-weight r y)≤exp (b*y) := by
  have htail (z : ℝ) : exp z-weight r z = ∑' n : ℕ, z^(n+r)/((n+r).factorial:ℝ) := by
    linarith only [split r z]
  have hs (z : ℝ) : Summable (fun n : ℕ => z^(n+r)/((n+r).factorial:ℝ)) :=
    (summable_nat_add_iff r).mpr (exp_series z).summable
  rw [htail,←tsum_mul_left]
  refine ⟨tsum_nonneg (fun _ => div_nonneg (pow_nonneg hy _) (Nat.cast_nonneg _)),?_⟩
  refine le_trans (b:=∑' n : ℕ, (b*y)^(n+r)/((n+r).factorial:ℝ)) ?_ ?_
  · apply ((hs y).mul_left (b^r)).tsum_le_tsum _ (hs (b*y))
    intro n
    rw [mul_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb (Nat.le_add_left r n)) (pow_nonneg hy _)) (Nat.cast_nonneg _)
  · linarith only [split r (b*y),weight_nonneg r (mul_nonneg (zero_le_one.trans hb) hy)]

/-- A negative tilt of the Taylor index controls all retained terms. -/
theorem head {y b : ℝ} (hy : 0≤y) (hb : b∈Set.Icc (0:ℝ) 1) (r : ℕ) :
    b^r*weight r y≤exp (b*y) := by
  have h : b^r*weight r y≤weight r (b*y) := by
    rw [weight,Finset.mul_sum,weight]
    apply sum_le_sum
    intro j hj
    rw [mul_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hb.1 hb.2 (mem_range.mp hj).le) (pow_nonneg hy _)) (Nat.cast_nonneg _)
  exact h.trans (sub_nonneg.mp (remainder (mul_nonneg hb.1 hy) (b:=1) le_rfl r).1)

end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
