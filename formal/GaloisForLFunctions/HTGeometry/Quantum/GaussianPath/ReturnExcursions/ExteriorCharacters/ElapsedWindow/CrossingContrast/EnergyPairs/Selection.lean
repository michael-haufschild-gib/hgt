import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A fixed energy line detects a weighted record of a zero-sum reading -/

open Finset MeasureTheory
open scoped Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
noncomputable section
variable {I : Type*} [Fintype I]

private theorem shifted_square (b y : I → ℂ) (a : ℂ) (hz : ∑ i, b i=0)
    (hm : (∑ i, ‖b i‖)≤1) : ‖∑ i, b i*y i‖^2≤∑ i, ‖b i‖*‖y i-a‖^2 := by
  have he : (∑ i, b i*(y i-a))=∑ i, b i*y i := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
  have ht := norm_sum_le univ (fun i => b i*(y i-a))
  simp only [he,norm_mul] at ht
  have hg (i : I) : 0≤‖b i‖*‖y i-a‖^2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r:=fun i => ‖b i‖*‖y i-a‖) (f:=fun i => ‖b i‖) (g:=fun i => ‖b i‖*‖y i-a‖^2)
    (fun _ _ => norm_nonneg _) (fun i _ => hg i) (fun i _ => le_of_eq (by ring))
  exact ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hcs).trans
    (mul_le_of_le_one_left (sum_nonneg fun i _ => hg i) hm)

/-- One line works over the entire recording interval, simultaneously
at all integration points in the mean-square estimate. The reference
waveform may be chosen after the weight and energy lines. -/
theorem select_energy [Nonempty I] (b : I → ℂ) (y : I → ℝ → ℂ) (a : ℝ → ℂ) (u : ℝ → ℝ)
    (hz : ∑ i, b i=0) (hm : (∑ i, ‖b i‖)≤1) (hy : ∀ i, Continuous (y i))
    (ha : Continuous a) (hu : Continuous u) (hn : ∀ t, 0≤u t) :
    ∃ i, (∫ t in (0:ℝ)..1, u t*‖∑ j, b j*y j t‖^2) ≤
      ∫ t in (0:ℝ)..1, u t*‖y i t-a t‖^2 := by
  classical
  let v (i : I) (t : ℝ) := u t*‖y i t-a t‖^2
  let m (i : I) := ∫ t in (0:ℝ)..1, v i t
  have hv (i : I) : Continuous (v i) := hu.mul (((hy i).sub ha).norm.pow 2)
  have hterm (i : I) : Continuous (fun t => ‖b i‖*v i t) := continuous_const.mul (hv i)
  have hread : Continuous (fun t => u t*‖∑ j, b j*y j t‖^2) :=
    hu.mul ((continuous_finsetSum _ (fun j _ => continuous_const.mul (hy j))).norm.pow 2)
  have hp (t : ℝ) : u t*‖∑ j, b j*y j t‖^2≤∑ i, ‖b i‖*v i t := by
    have h := mul_le_mul_of_nonneg_left (shifted_square b (fun i => y i t) (a t) hz hm) (hn t)
    rw [mul_sum] at h
    exact h.trans_eq (sum_congr rfl fun i _ => by dsimp only [v]; ring)
  have h := intervalIntegral.integral_mono (μ:=volume) zero_le_one (hread.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun i _ => hterm i).intervalIntegrable _ _) hp
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hterm i).intervalIntegrable _ _)] at h
  simp_rw [intervalIntegral.integral_const_mul] at h
  obtain ⟨i,_,hmax⟩ := exists_max_image univ m univ_nonempty
  have hpos : 0≤m i := intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (hn t) (sq_nonneg _)
  refine ⟨i,h.trans ?_⟩
  calc
    (∑ j, ‖b j‖*m j) ≤ ∑ j, ‖b j‖*m i :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j (mem_univ _)) (norm_nonneg _)
    _ ≤ m i := by rw [←sum_mul]; exact mul_le_of_le_one_left hpos hm

#print axioms select_energy
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.EnergyPairs
