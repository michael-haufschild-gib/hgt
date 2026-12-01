import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Forward

/-! # The two frequency shifts in the squared chord of an energy gap -/

open Finset Complex MeasureTheory
open scoped ComplexConjugate Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
open private wave_add from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Kernel
noncomputable section
variable {J : Type*} [Fintype J]

/-- The second frequency difference of the one-sided averaging kernel.
The subtraction of the initial real part in each term cancels identically. -/
def shiftedModes (c : J → ℂ) (E : J → ℝ) (w g : ℝ) :=
  ∑ i, ∑ j, let z := c i*conj (c j)
    let d := E j-E i
    2*forwardTerm z (w*d)-forwardTerm z (w*(d+g))-forwardTerm z (w*(d-g))

private theorem term_neg (z : ℂ) (x : ℝ) : forwardTerm (-z) x = -forwardTerm z x := by
  simp only [forwardTerm,Complex.neg_re,Complex.neg_im]
  ring

/-- The entire signed sum uses one physical gap for every subset pair.
The two translated frequencies occur with the opposite sign. -/
theorem shifted_mean (c : J → ℂ) (E : J → ℝ) (w a b : ℝ) :
    (∫ t in (0:ℝ)..1, ‖packet c E (w*t)‖^2*‖wave (-(w*t)*a)-wave (-(w*t)*b)‖^2)=
      shiftedModes c E w (b-a) := by
  let k : J ⊕ J → ℂ := Sum.elim c (fun j => -c j)
  let F : J ⊕ J → ℝ := Sum.elim (fun i => E i+a) (fun i => E i+b)
  have hz : (∑ j, k j)=0 := by simp [k,Fintype.sum_sum_type]
  have he (h : ℝ) : packet k F h=packet c E h*(wave (-h*a)-wave (-h*b)) := by
    have shift (u v : ℝ) : wave (-h*(u+v))=wave (-h*u)*wave (-h*v) := by
      rw [mul_add,wave_add]
    simp only [packet,Fintype.sum_sum_type,k,F,Sum.elim_inl,Sum.elim_inr,shift]
    simp only [neg_mul,←mul_assoc,sum_neg_distrib,←sum_mul]
    ring
  have h := forward_mean k F w
  rw [hz,norm_zero,zero_pow (by norm_num : 2≠0),sub_zero] at h
  simp_rw [he,norm_mul,mul_pow] at h
  rw [h,forwardContrast,shiftedModes]
  simp only [Fintype.sum_sum_type,k,F,Sum.elim_inl,Sum.elim_inr,map_neg,neg_mul,mul_neg,neg_neg,
    term_neg,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show E j+a-(E i+a)=E j-E i by ring,
    show E j+b-(E i+b)=E j-E i by ring,
    show E j+b-(E i+a)=E j-E i+(b-a) by ring,
    show E j+a-(E i+b)=E j-E i-(b-a) by ring]
  ring

#print axioms shifted_mean
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
