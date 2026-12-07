import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # Changes in the original return time across intervals of gate budgets -/

open Finset Set MeasureTheory
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
open PrescribedTimes
noncomputable section

/-- Elapsed first visit, clipped at one unit so ratios also cover zero waits.
Only the return budget changes with the index. -/
def waitAt (n j s b : ℕ) (x : PrefixIndex n → ℝ) (i : ℕ) : ℝ :=
  max 1 (crossingWait n j (s+i*b) x)

/-- Indices where spending the next block of gates improves the wait by
at least a factor of r. -/
def advances (w : ℕ → ℝ) (r : ℝ) (q : ℕ) : Finset ℕ :=
  (range q).filter fun i => r*w (i+1) ≤ w i

private theorem telescope (w : ℕ → ℝ) (hw : Antitone w) {r : ℝ} (hr : 0 ≤ r) (q : ℕ) :
    r^(advances w r q).card*w q ≤ w 0 := by
  induction q with
  | zero => simp [advances]
  | succ q ih =>
    have hf : q ∉ advances w r q := fun h => (Nat.lt_irrefl q) (mem_range.mp (mem_filter.mp h).1)
    by_cases h : r*w (q+1) ≤ w q
    · have he : advances w r (q+1)=insert q (advances w r q) := by
        simp only [advances,range_add_one,filter_insert,if_pos h]
      rw [he,card_insert_of_notMem hf,pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr _)).trans ih
    · have he : advances w r (q+1)=advances w r q := by
        simp only [advances,range_add_one,filter_insert,if_neg h]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hw (Nat.le_succ q)) (pow_nonneg hr _)).trans ih

/-- Spending an arbitrary number of consecutive equal gate blocks
telescopes the full product of the observed improvements. -/
theorem first_wait_advances (n j s b q : ℕ) (x : PrefixIndex n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let w := waitAt n j s b x
    r^(advances w r q).card*w q ≤ max 1 (crossingWait n j s x) := by
  intro w
  have hw : Antitone w := fun i l h => max_le_max_left 1
    (crossingWait_antitone (Nat.add_le_add_left (Nat.mul_le_mul_right b h) s) x)
  simpa only [w,waitAt,zero_mul,add_zero] using telescope w hw hr q

private theorem doubling (m : ℕ) (hm : 0 < m) :
    2 ≤ (1+1/(m:ℝ))^m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ha : -(2:ℝ) ≤ 1/(m:ℝ) := (by norm_num : -(2:ℝ) ≤ 0).trans (one_div_nonneg.mpr hp.le)
  have h := one_add_mul_le_pow ha m
  rw [one_div,mul_inv_cancel₀ hp.ne'] at h
  simpa only [one_div,one_add_one_eq_two] using h

/-- At most M² out of M³ successive increases of M gates can improve
the clipped first wait by a factor of 1+1/M if it returns by 2^M.
Taking M=2^⌊K/5⌋ gives a doubly exponential deadline. -/
theorem early_first_wait_few_advances (n j s m : ℕ) (hm : 0 < m) (x : PrefixIndex n → ℝ) :
    crossingWait n j s x ≤ (2:ℝ)^m →
      (advances (waitAt n j s m x) (1+1/(m:ℝ)) (m^3)).card ≤ m^2 := by
  intro hearly
  let w := waitAt n j s m x
  let r := 1+1/(m:ℝ)
  let C := (advances w r (m^3)).card
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hr : 1 < r := lt_add_of_pos_right _ (one_div_pos.mpr hp)
  have h := first_wait_advances n j s m (m^3) x (r:=r) (zero_le_one.trans hr.le)
  have hw : 1 ≤ w (m^3) := le_max_left _ _
  have hupper : r^C ≤ (2:ℝ)^m :=
    (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hr.le) _) hw).trans
      (h.trans (max_le (one_le_pow₀ (by norm_num)) hearly))
  have hlow : (2:ℝ)^m ≤ r^(m^2) := by
    rw [sq,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (doubling m hm) m
  exact (pow_le_pow_iff_right₀ hr).mp (hupper.trans hlow)

#print axioms first_wait_advances
#print axioms early_first_wait_few_advances
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
