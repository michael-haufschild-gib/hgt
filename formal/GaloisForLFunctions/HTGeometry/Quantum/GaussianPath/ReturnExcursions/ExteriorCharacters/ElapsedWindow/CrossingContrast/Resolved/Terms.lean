import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Forward

/-! # Removing aligned and unresolved pairs from the forward contrast -/

open Finset Complex
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open private term_eq from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Forward
noncomputable section

/-- Even a resolved energy difference cannot contribute more than the
angular defect of the pair at the crossing. -/
theorem term_le_defect (z : ℂ) (x : ℝ) : forwardTerm z x ≤ ‖z‖-z.re := by
  rw [←term_eq]
  apply sub_le_sub_right
  calc
    _ ≤ |(z*wave (x/2)).re*Real.sinc (x/2)| := le_abs_self _
    _ ≤ ‖z*wave (x/2)‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_real_sinc_le_one _)).trans (Complex.abs_re_le_norm _)
    _ = ‖z‖ := by rw [norm_mul,wave,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem term_le_diameter (z : ℂ) (x : ℝ) : forwardTerm z x ≤ 2*‖z‖ := by
  have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
  linarith only [term_le_defect z x,h]

/-- The even part is quadratic and the odd part is linear at zero. -/
theorem term_le_detuning (z : ℂ) {x : ℝ} (hx : |x|≤1) : forwardTerm z x ≤ ‖z‖*|x| := by
  by_cases h0 : x=0
  · simp [h0,forwardTerm,oddWeight]
  let a := 1-Real.sinc x
  have ha := (multiplier_bounds x).1
  have ha' : a≤|x|/2 := by
    change 1-Real.sinc x≤|x|/2
    have hsq := mul_le_mul_of_nonneg_left hx (abs_nonneg x)
    nlinarith only [(le_min_iff.mp (multiplier_bounds x).2).2,hsq,sq_abs x,abs_nonneg x]
  have hre : -z.re*a≤‖z‖*(|x|/2) := mul_le_mul
    (by linarith only [(abs_le.mp (Complex.abs_re_le_norm z)).1]) ha' ha (norm_nonneg _)
  have him : -(z.im*oddWeight x)≤‖z‖*(|x|/2) := calc
    _ ≤ |z.im*oddWeight x| := neg_le_abs _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul (Complex.abs_im_le_norm z)
                  (le_min_iff.mp (odd_weight_bounds h0)).1 (abs_nonneg _) (norm_nonneg _)
  change -z.re*a-z.im*oddWeight x≤_
  linarith only [hre,him]

/-- A surviving pair has both resolved detuning and a definite angular
defect at the crossing. The signed value is retained. -/
def resolvedTerm (η : ℝ) (z : ℂ) (x : ℝ) :=
  if η < |x| ∧ η*‖z‖ < ‖z‖-z.re then forwardTerm z x else 0

theorem term_le_resolved (z : ℂ) (x : ℝ) {η : ℝ} (hη : 0≤η) (hη' : η≤1) :
    forwardTerm z x ≤ resolvedTerm η z x + η*‖z‖ := by
  unfold resolvedTerm
  split_ifs with h
  · exact le_add_of_nonneg_right (mul_nonneg hη (norm_nonneg _))
  rw [zero_add]
  by_cases hx : |x|≤η
  · exact (term_le_detuning z (hx.trans hη')).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact (term_le_defect z x).trans (le_of_not_gt fun hdef => h ⟨lt_of_not_ge hx,hdef⟩)

#print axioms term_le_resolved
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
