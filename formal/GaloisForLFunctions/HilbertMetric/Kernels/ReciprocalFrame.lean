import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalMetric

/-!
# The orthogonal frame gives a reciprocal metric

Each elementary factor at the inverse scale is its inverse. Transposing
the product reverses the order. Swapping the two orthogonal summands at
each stage gives a polynomial representing the reversed frame.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

theorem scaled_back (W : Direction ι) {t : ℝ} (ht : t ≠ 0) :
    atScale t (back W) = t • atScale t⁻¹ (step W) := by
  rw [back_scale,step_scale,smul_add,← mul_smul,mul_inv_cancel₀ ht,one_smul,add_comm]

theorem scaled_step (W : Direction ι) {t : ℝ} (ht : t ≠ 0) :
    atScale t (step W) = t • atScale t⁻¹ (back W) := by
  rw [step_scale,back_scale,smul_add,← mul_smul,mul_inv_cancel₀ ht,one_smul,add_comm]

theorem reciprocal_step (W : Direction ι) {t : ℝ} (ht : t ≠ 0) :
    atScale t (step W) * atScale t⁻¹ (step W) = 1 := by
  have he := congrArg (atScale t) (inverse_right W)
  rw [scale_mul,scaled_back W ht,Matrix.mul_smul,scale_smul,eval_X,scale_one] at he
  exact Matrix.ext fun i j => mul_left_cancel₀ ht (congrArg (fun A : Matrix ι ι ℝ => A i j) he)

theorem reciprocal_frame (n : ℕ) (L : Family ι) {t : ℝ} (ht : t ≠ 0) :
    atScale t (frame n L) * (atScale t⁻¹ (frame n L))ᵀ = 1 := by
  induction n generalizing L with
  | zero => rw [frame,scale_one,scale_one,transpose_one,mul_one]
  | succ n ih =>
    rw [frame,scale_mul,scale_mul,transpose_mul,← scale_transpose (step _),step_symm,
      Matrix.mul_assoc,← Matrix.mul_assoc (atScale t (frame n _)),ih,one_mul,reciprocal_step _ ht]

def reversedFrame : ℕ → Family ι → PolyMatrix ι ι
  | 0,_ => 1
  | n+1,L => back (value L) * reversedFrame n (peel L)

theorem reversed_frame (n : ℕ) (L : Family ι) :
    Reverses n (frame n L) (reversedFrame n L) := by
  intro t ht
  induction n generalizing L with
  | zero => rw [frame,reversedFrame,scale_one,scale_one,pow_zero,one_smul]
  | succ n ih =>
    rw [frame,reversedFrame,scale_mul,scale_mul,scaled_back _ ht,ih,smul_mul_smul_comm,pow_succ']

omit [DecidableEq ι] in
theorem reversed_gram {M B : PolyMatrix ι ι} (h : Reverses N M B) :
    Reverses (2*N) (gram M) (gram B) := by
  intro t ht
  rw [gram_scale,gram_scale,h t ht,transpose_smul,smul_mul_smul_comm,two_mul,pow_add]

theorem metric_reciprocal (n : ℕ) (L : Family ι) : Reciprocal n (metric n L) := by
  refine ⟨sym_gram _,?_,?_,(degree_iff _ _).mpr ⟨_,reversed_gram (reversed_frame n L)⟩⟩
  · intro t _ x
    rw [metric,gram_form]
    exact sq_nonneg _
  · intro t ht
    have hg := reciprocal_frame n L (inv_ne_zero ht)
    rw [inv_inv,mul_eq_one_comm] at hg
    rw [metric,gram_scale,gram_scale,Matrix.mul_assoc,← Matrix.mul_assoc (atScale t _)ᵀ,hg,
      one_mul,reciprocal_frame n L ht]

end
end HilbertMetric.PolynomialFrame
