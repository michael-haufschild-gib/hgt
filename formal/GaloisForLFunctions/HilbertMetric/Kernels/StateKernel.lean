import GaloisForLFunctions.HilbertMetric.Kernels.FramePulse

/-!
# The Gram kernel of the internal state

Conservation on the two geometric input histories identifies their
state scalar product with the finite model-space kernel. On the
diagonal the internal energy is measured by the loss of row length.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def cross (N : ℕ) (L : Family ι) (s t : ℝ) :=
  atScale s (frame N L) * (atScale t (frame N L))ᵀ

theorem cross_value (N : ℕ) (L : Family ι) (s t : ℝ) (a b : ι → ℝ) :
    a ⬝ᵥ (cross N L s t *ᵥ b) =
      ((atScale s (frame N L))ᵀ *ᵥ a) ⬝ᵥ ((atScale t (frame N L))ᵀ *ᵥ b) := by
  rw [cross,← mulVec_mulVec,dotProduct_mulVec,mulVec_transpose,mulVec_transpose]

theorem state_kernel (h : Depth N L) (s t : ℝ) (a b : ι → ℝ) :
    (1-s*t) * scalar h (response h s a) (response h t b) =
      a ⬝ᵥ b - a ⬝ᵥ (cross N L s t *ᵥ b) := by
  have e := conserves h (s • response h s a,a) (t • response h t b,b)
  rw [transfer,transfer] at e
  simp only [combined,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
  rw [cross_value]
  linarith only [e]

theorem diagonal (h : Depth N L) (t : ℝ) (a : ι → ℝ) :
    (1-t^2) * scalar h (response h t a) (response h t a) =
      a ⬝ᵥ a - form (metric N L) t a := by
  rw [form,metric,gram_scale,sq]
  exact state_kernel h _ _ _ _

theorem measured_pair (h : Depth N L) {s t : ℝ} (ht : s*t ≠ 1) (a b : ι → ℝ) :
    scalar h (response h s a) (response h t b) =
      (a ⬝ᵥ b - a ⬝ᵥ (cross N L s t *ᵥ b))/(1-s*t) := by
  rw [eq_div_iff (sub_ne_zero.mpr ht.symm),mul_comm]
  exact state_kernel h _ _ _ _

end Memory

end
end HilbertMetric.PolynomialFrame
