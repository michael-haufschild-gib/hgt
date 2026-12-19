import GaloisForLFunctions.HilbertMetric.Kernels.MetricIntertwining

/-!
# A common delay and an orthogonal set of residual coordinates

A common delay of m steps multiplies the canonical frame by X^m.
When the residual coordinates are orthonormal, their canonical frame
occurs exactly as a block of the frame of the algebra. The same
compression recovers its metric with the square of this factor.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
variable [Fintype ι] [DecidableEq ι]

theorem step_bottom : step (⊥ : Direction ι) = (X:ℝ[X]) • (1 : PolyMatrix ι ι) := by
  have hz : projector (⊥ : Direction ι) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [zero_mulVec]
    exact proj_in ⊥ x
  have hf : fixed (⊥ : Direction ι) = 0 := by
    rw [fixed,hz]
    exact Matrix.ext fun _ _ => map_zero C
  rw [step,hf,zero_add,sub_zero]

def shifted (L : Family ι) : ℕ → Family ι
  | 0 => L
  | m+1 => prepend ⊥ (shifted L m)

theorem shifted_read (L : Family ι) (m : ℕ) (x : VectorPolys ι) :
    x ∈ shifted L m ↔ ∃ y ∈ L, (X:ℝ[X])^m • y = x := by
  induction m generalizing x with
  | zero => simp only [shifted,pow_zero,one_smul,exists_eq_right]
  | succ m ih =>
    rw [shifted,in_prepend,step_bottom,pow_succ']
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨y,hy,rfl⟩ := (ih _).mp hv
      exact ⟨_,hy,by rw [mul_smul,smul_mulVec,one_mulVec]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,(ih _).mpr ⟨_,hy,rfl⟩,by rw [mul_smul,smul_mulVec,one_mulVec]⟩

theorem shifted_frame (L : Family ι) (m n : ℕ) :
    frame (n+m) (shifted L m) = (X:ℝ[X])^m • frame n L := by
  induction m with
  | zero => rw [shifted,pow_zero,one_smul,Nat.add_zero]
  | succ m ih =>
    have hv : value (prepend ⊥ (shifted L m)) = ⊥ := bot_unique (prepend_value _ _)
    rw [shifted,Nat.add_succ,frame,hv,peel_prepend hv,step_bottom,smul_mul_assoc,one_mul,
      ih,← mul_smul,← pow_succ']

namespace Contact

variable [Fintype κ] [DecidableEq κ] {R : Matrix κ ι ℝ} {L : Family κ}

def test (R : Matrix κ ι ℝ) : Test ι κ := (constant R).mulVecLin

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
theorem test_apply (R : Matrix κ ι ℝ) (x : VectorPolys ι) :
    test R x = constant R *ᵥ x := rfl

omit [DecidableEq ι] [Fintype κ] in
theorem test_right (hr : R * Rᵀ = 1) : constant R * constant Rᵀ = 1 := by
  unfold constant
  rw [← Matrix.map_mul,hr,Matrix.map_one _ (map_zero _) (map_one _)]

omit [DecidableEq ι] in
theorem test_onto (hr : R * Rᵀ = 1) : Function.Surjective (test R) := by
  intro y
  exact ⟨constant Rᵀ *ᵥ y,by rw [test_apply,mulVec_mulVec,test_right hr,one_mulVec]⟩

theorem compression (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (N : ℕ) (L : Family κ) :
    constant R * frame (2*N) (cover (test R) N L) =
      (X:ℝ[X])^N • frame N L * constant R := by
  have h : Preserves R (cover (test R) N L) (shifted L N) := by
    rintro _ ⟨p,x,hx,rfl⟩
    apply (shifted_read _ _ _).mpr
    refine ⟨_,hx,?_⟩
    rw [← test_apply,map_add,kills_common hz,zero_add,map_smul]
  have k : Preserves Rᵀ (shifted L N) (cover (test R) N L) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := (shifted_read _ _ _).mp hv
    rw [mulVec_smul]
    apply includes_change
    rwa [test_apply,mulVec_mulVec,test_right hr,one_mulVec]
  rw [two_mul,frame_between h k,shifted_frame]

theorem compressed_frame (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (N : ℕ) (L : Family κ) :
    push R (frame (2*N) (cover (test R) N L)) = (X:ℝ[X])^N • frame N L := by
  rw [push,compression hr hz,Matrix.mul_assoc,← show constant Rᵀ = (constant R)ᵀ from transpose_map,
    test_right hr,mul_one]

theorem compressed_metric (hr : R * Rᵀ = 1) (hz : test R 1 = 0) (N : ℕ) (L : Family κ) :
    push R (metric (2*N) (cover (test R) N L)) = (X:ℝ[X])^(2*N) • metric N L := by
  rw [push,metric,← image_gram,compression hr hz,gram,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (constant R),← show constant Rᵀ = (constant R)ᵀ from transpose_map,
    test_right hr,one_mul,transpose_smul,smul_mul_assoc,mul_smul_comm,← mul_smul,← pow_add,← two_mul,metric,gram]

end Contact

end
end HilbertMetric.PolynomialFrame
