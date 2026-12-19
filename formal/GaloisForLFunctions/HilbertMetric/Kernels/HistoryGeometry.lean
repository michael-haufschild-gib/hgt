import GaloisForLFunctions.HilbertMetric.Kernels.LayerExchange
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Scalar product of stored histories

Sum the Euclidean products of all layer memories. The resulting
positive semidefinite form has radical exactly the given family.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def overlap : ℕ → Family ι → VectorPolys ι → VectorPolys ι → ℝ
  | 0,_,_,_ => 0
  | n+1,L,v,w => storeAt (value L) v ⬝ᵥ storeAt (value L) w +
      overlap n (peel L) (reduce (value L) v) (reduce (value L) w)

theorem exchange (n : ℕ) (L : Family ι) (v w : VectorPolys ι) :
    overlap n L v w = overlap n L w v := by
  induction n generalizing L v w with
  | zero => rfl
  | succ n ih => rw [overlap,overlap,dotProduct_comm,ih]

theorem overlap_add (n : ℕ) (L : Family ι) (v w y : VectorPolys ι) :
    overlap n L (v+w) y = overlap n L v y + overlap n L w y := by
  induction n generalizing L v w y with
  | zero => rw [overlap,overlap,overlap,add_zero]
  | succ n ih =>
    rw [overlap,overlap,overlap,map_add,map_add,add_dotProduct,ih,add_add_add_comm]

theorem overlap_smul (n : ℕ) (L : Family ι) (r : ℝ) (v w : VectorPolys ι) :
    overlap n L (r • v) w = r * overlap n L v w := by
  induction n generalizing L v w with
  | zero => rw [overlap,overlap,mul_zero]
  | succ n ih =>
    rw [overlap,overlap,map_smul,map_smul,smul_dotProduct,smul_eq_mul,ih,mul_add]

omit [DecidableEq ι] in
theorem real_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem overlap_nonneg (n : ℕ) (L : Family ι) (v : VectorPolys ι) :
    0 ≤ overlap n L v v := by
  induction n generalizing L v with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (real_nonneg _) (ih _ _)

theorem overlap_zero (h : Depth N L) (v : VectorPolys ι) : overlap N L v v = 0 ↔ v ∈ L := by
  induction N generalizing L v with
  | zero => rw [overlap,h.zero];exact iff_of_true rfl Submodule.mem_top
  | succ n ih =>
    rw [overlap,add_eq_zero_iff_of_nonneg (real_nonneg _) (overlap_nonneg _ _ _),
      dotProduct_self_eq_zero,ih h.peel_depth,← store_reduce]

theorem overlap_vanish (h : Depth N L) {v : VectorPolys ι} (hv : v ∈ L)
    (w : VectorPolys ι) : overlap N L v w = 0 := by
  induction N generalizing L v w with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hs,hr⟩ := (store_reduce L v).mp hv
    rw [overlap,hs,zero_dotProduct,ih h.peel_depth hr,zero_add]

def pairing (n : ℕ) (L : Family ι) (v : VectorPolys ι) : VectorPolys ι →ₗ[ℝ] ℝ where
  toFun w := overlap n L w v
  map_add' _ _ := overlap_add _ _ _ _ _
  map_smul' _ _ := overlap_smul _ _ _ _ _

end Memory

end
end HilbertMetric.PolynomialFrame
