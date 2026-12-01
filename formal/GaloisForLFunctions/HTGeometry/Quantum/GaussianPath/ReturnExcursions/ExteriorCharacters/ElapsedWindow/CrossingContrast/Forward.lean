import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Kernel

/-! # The imaginary contribution distinguishing forward from backward visits -/

open Finset Complex MeasureTheory
open scoped ComplexConjugate Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open private norm_sum pair_wave from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Kernel
open private term_mean from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
noncomputable section
variable {J : Type*} [Fintype J]

def oddWeight (x : ℝ) := Real.sin (x/2)*Real.sinc (x/2)

private theorem cos_sinc (x : ℝ) : Real.cos (x/2)*Real.sinc (x/2)=Real.sinc x := by
  by_cases hx : x=0
  · simp [hx]
  have hh : x/2≠0 := div_ne_zero hx (by norm_num)
  have hs := Real.sin_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at hs
  rw [Real.sinc_of_ne_zero hh,Real.sinc_of_ne_zero hx,hs]
  field_simp

theorem odd_weight_bounds {x : ℝ} (hx : x≠0) : |oddWeight x| ≤ min (|x|/2) (2/|x|) := by
  rw [oddWeight,abs_mul]
  apply le_min
  · have h := mul_le_of_le_one_right (abs_nonneg (Real.sin (x/2))) (abs_real_sinc_le_one (x/2))
    apply h.trans
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] using (Real.abs_sin_le_abs (x:=x/2))
  · have hs := abs_real_sinc_le_inv_abs (x:=x/2) (div_ne_zero hx (by norm_num))
    apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    simpa only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),inv_div] using hs

/-- Positive real coherence at the original crossing can only oppose
a forward return. Imaginary coherence has the explicitly oriented weight. -/
def forwardTerm (z : ℂ) (x : ℝ) :=
  -z.re*(1-Real.sinc x)-z.im*oddWeight x

def forwardContrast (c : J → ℂ) (E : J → ℝ) (w : ℝ) :=
  ∑ i, ∑ j, forwardTerm (c i*conj (c j)) (w*(E j-E i))

private theorem term_eq (z : ℂ) (x : ℝ) :
    (z*wave (x/2)).re*Real.sinc (x/2)-z.re=forwardTerm z x := by
  rw [wave,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,forwardTerm,oddWeight]
  linear_combination z.re*(cos_sinc x)

theorem forward_mean (c : J → ℂ) (E : J → ℝ) (w : ℝ) :
    (∫ x in (0:ℝ)..1, ‖packet c E (w*x)‖^2)-‖∑ i, c i‖^2=forwardContrast c E w := by
  let b i j := c i*conj (c j)
  let d i j := E j-E i
  let f i j (x : ℝ) := (b i j*wave ((w*x)*d i j)).re
  have hi i j : Continuous (f i j) := by dsimp only [f,wave]; fun_prop
  have he (x : ℝ) : ‖packet c E (w*x)‖^2=∑ i, ∑ j, f i j x := by
    rw [packet,norm_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg Complex.re (pair_wave c E _ i j)
  have hav i j : (∫ x in (0:ℝ)..1, f i j x)-(b i j).re=forwardTerm (b i j) (w*d i j) := by
    have h := term_mean (b i j) 0 w (d i j)
    simp only [zero_add,show w/2*d i j=w*d i j/2 by ring] at h
    change (∫ x in (0:ℝ)..1, (b i j*wave ((w*x)*d i j)).re)-_=_
    rw [h,term_eq]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _ fun j _ => hi i j).intervalIntegrable _ _),
    norm_sum,forwardContrast,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hi i j).intervalIntegrable _ _),←sum_sub_distrib]
  exact sum_congr rfl fun j _ => hav i j

#print axioms forward_mean
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
