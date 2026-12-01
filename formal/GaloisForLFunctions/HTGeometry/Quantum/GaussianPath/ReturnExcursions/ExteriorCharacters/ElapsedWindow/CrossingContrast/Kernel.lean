import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
import GaloisForLFunctions.HTGeometry.QuantitativeMonomialWallCrossingLaw

/-! # Symmetric window contrast for a finite energy packet -/

open Finset Complex MeasureTheory
open scoped ComplexConjugate Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open private wave_add wave_neg term_mean from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
noncomputable section
variable {J : Type*} [Fintype J]

def packet (c : J → ℂ) (E : J → ℝ) (h : ℝ) := ∑ j, c j*wave (-h*E j)

/-- Subtracting the center gives a nonnegative multiplier which
vanishes quadratically at an unresolved energy difference. -/
theorem multiplier_bounds (x : ℝ) :
    0 ≤ 1 - Real.sinc x ∧ 1 - Real.sinc x ≤ min 2 (x^2/6) := by
  have h := sub_nonneg.mpr (Real.sinc_le_one x)
  refine ⟨h,le_min ?_ ?_⟩
  · have hb := neg_abs_le (Real.sinc x)
    linarith only [hb,abs_real_sinc_le_one x]
  · simpa only [abs_sub_comm (Real.sinc x),abs_of_nonneg h] using abs_real_sinc_sub_one_le_sq_div_six x

/-- Contributions use the original phases at the center. A pair whose
coefficient has positive real part can only lower the contrast. -/
def contrast (c : J → ℂ) (E : J → ℝ) (w : ℝ) :=
  ∑ i, ∑ j, -(c i*conj (c j)).re*(1-Real.sinc (w*(E j-E i)))

private theorem norm_sum (a : J → ℂ) :
    ‖∑ i, a i‖^2=∑ i, ∑ j, (a i*conj (a j)).re := by
  simp_rw [←Complex.re_sum,←mul_sum,←map_sum,←sum_mul,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [Fintype J] in
private theorem pair_wave (c : J → ℂ) (E : J → ℝ) (t : ℝ) (i j : J) :
    (c i*wave (-t*E i))*conj (c j*wave (-t*E j))=
      (c i*conj (c j))*wave (t*(E j-E i)) := by
  rw [map_mul,wave_neg,show t*(E j-E i)=(-t*E i)+ -(-t*E j) by ring,wave_add]
  ring

theorem symmetric_contrast (c : J → ℂ) (E : J → ℝ) (w : ℝ) :
    (∫ x in (0:ℝ)..1, ‖packet c E (-w+2*w*x)‖^2)-‖∑ i, c i‖^2=contrast c E w := by
  let b i j := c i*conj (c j)
  let d i j := E j-E i
  let f i j (x : ℝ) := (b i j*wave ((-w+2*w*x)*d i j)).re
  have hi i j : Continuous (f i j) := by dsimp only [f,wave]; fun_prop
  have he (x : ℝ) : ‖packet c E (-w+2*w*x)‖^2=∑ i, ∑ j, f i j x := by
    rw [packet,norm_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg Complex.re (pair_wave c E _ i j)
  have hav i j : (∫ x in (0:ℝ)..1, f i j x)=(b i j).re*Real.sinc (w*d i j) := by
    have h := term_mean (b i j) (-w) (2*w) (d i j)
    rw [show -w+2*w/2=0 by ring,zero_mul,show 2*w*d i j/2=w*d i j by ring] at h
    simpa only [f,wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using h
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_finsetSum _ fun j _ => hi i j).intervalIntegrable _ _),
    norm_sum,contrast,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hi i j).intervalIntegrable _ _),←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [hav]
  dsimp only [b,d]
  ring

#print axioms symmetric_contrast
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
