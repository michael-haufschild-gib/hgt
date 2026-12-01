import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Point masses of a joint spin measurement -/

open Finset
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section
variable {I : Type*} [Fintype I]

/-- For q signs, every atom costs at most the reciprocal sample size
plus the maximum absolute two-spin correlation. No independence is needed. -/
theorem common_atom {q : ℕ} (p : I → ℝ) (hp : ∀ y, 0≤p y) (ht : ∑ y, p y=1)
    (f : Fin q → I → ℝ) (hf : ∀ j y, |f j y|=1) {η : ℝ} (hη : 0≤η)
    (h : ∀ j k : Fin q, j≠k → |∑ y, p y*(f j y*f k y)|≤η) (x : I) :
    (q:ℝ)^2*p x≤q+(q:ℝ)^2*η := by
  classical
  let a (j : Fin q) (y : I) := f j x*f j y
  have fsq (j : Fin q) (y : I) : f j y*f j y=1 := by
    rw [←sq,←sq_abs,hf,one_pow]
  have asq (j : Fin q) (y : I) : a j y*a j y=1 := by
    change (_*_)*(_*_)=1
    rw [mul_mul_mul_comm,fsq,fsq,one_mul]
  have hx : (∑ j, a j x)=(q:ℝ) := by simp [a,fsq]
  have entry (j k : Fin q) : (∑ y, p y*(a j y*a k y))≤(if k=j then 1 else 0)+η := by
    by_cases he : k=j
    · subst k
      simp only [asq,mul_one,ht,if_true]
      linarith only [hη]
    · have hab : (∑ y, p y*(a j y*a k y))=
          (f j x*f k x)*∑ y, p y*(f j y*f k y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by dsimp only [a]; ring
      rw [hab,if_neg he,zero_add]
      exact (le_abs_self _).trans (by rw [abs_mul,abs_mul,hf,hf,one_mul,one_mul]; exact h j k (Ne.symm he))
  calc
    _ = p x*(∑ j, a j x)^2 := by rw [hx,mul_comm]
    _ ≤ ∑ y, p y*(∑ j, a j y)^2 :=
      single_le_sum (f:=fun y => p y*(∑ j, a j y)^2) (fun y _ => mul_nonneg (hp y) (sq_nonneg _)) (mem_univ x)
    _ = ∑ j, ∑ k, ∑ y, p y*(a j y*a k y) := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun y _ => by rw [mul_comm (a k y) (a j y)]
    _ ≤ ∑ j : Fin q, ∑ k : Fin q, ((if k=j then (1:ℝ) else 0)+η) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => entry j k
    _ = _ := by simp [sum_add_distrib]; ring

#print axioms common_atom
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
