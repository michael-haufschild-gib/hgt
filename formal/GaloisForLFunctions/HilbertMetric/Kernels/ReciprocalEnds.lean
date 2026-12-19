import GaloisForLFunctions.HilbertMetric.Kernels.PositiveDivision

/-!
# The two ends of a reciprocal matrix

Let W be the image at zero. The image of the leading coefficient
is orthogonal to W. One factor removes the zero at the origin and
the complementary factor removes the zero at infinity. Both quotients
remain positive.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {G B : PolyMatrix ι ι}

def initial (G : PolyMatrix ι ι) : Direction ι :=
  LinearMap.range (atScale 0 G).mulVecLin

theorem back_symm (W : Direction ι) : (back W)ᵀ = back W := by
  rw [back,transpose_add,transpose_smul,transpose_sub,transpose_one,fixed_symm]

theorem at_initial (G : PolyMatrix ι ι) :
    atScale 0 (back (initial G)) * atScale 0 G = 0 := by
  rw [back_scale,zero_smul,add_zero]
  apply Matrix.mulVec_injective
  funext x
  have hx : atScale 0 G *ᵥ x ∈ initial G := ⟨x,rfl⟩
  rw [← mulVec_mulVec,sub_mulVec,one_mulVec,proj_eq _ hx,sub_self,zero_mulVec]

theorem at_final (hb : Bᵀ = B) (hz : atScale 0 B * atScale 0 G = 0) :
    atScale 0 (step (initial G)) * atScale 0 B = 0 := by
  rw [step_scale,zero_smul,add_zero]
  have he : atScale 0 B * projector (initial G) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y,hy⟩ := proj_in (initial G) x
    rw [mulVecLin_apply] at hy
    rw [← mulVec_mulVec,← hy,mulVec_mulVec,hz,zero_mulVec,zero_mulVec]
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,symmetric,← scale_transpose,hb,transpose_zero] at ht
  exact ht

omit [Fintype ι] [DecidableEq ι] in
theorem reversed_symm (h : Gᵀ = G) (hr : Reverses N G B) : Bᵀ = B := by
  apply scale_ext
  intro t ht
  rw [scale_transpose,hr _ ht,transpose_smul,← scale_transpose,h]

omit [DecidableEq ι] in
theorem reversed_positive (h : Positive G) (hr : Reverses (2*N) G B) : Positive B := by
  intro t ht x
  rw [form,hr _ ht,smul_mulVec,dotProduct_smul,smul_eq_mul,two_mul,pow_add]
  exact mul_nonneg (mul_self_nonneg _) (h t⁻¹ (inv_ne_zero ht) x)

theorem reversed_orthogonal (h : Reciprocal (N+1) G) (hr : Reverses (2*(N+1)) G B) :
    atScale 0 B * atScale 0 G = 0 := by
  have he : B*G = ((X:ℝ[X])^(2*(N+1))) • (1:PolyMatrix ι ι) := by
    apply scale_ext
    intro t ht
    rw [scale_mul,hr _ ht,Matrix.smul_mul,mul_eq_one_comm.mp (h.2.2.1 t ht),scale_smul,
      eval_pow,eval_X,scale_one]
  rw [← scale_mul,he,scale_smul,eval_pow,eval_X,zero_pow (by omega : 2*(N+1) ≠ 0),zero_smul]

theorem reduce_ends (h : Reciprocal (N+1) G) (hr : Reverses (2*(N+1)) G B) :
    let W := initial G
    (∃ H, back W * G * back W = (X:ℝ[X])^2 • H ∧ Hᵀ = H ∧ Positive H) ∧
    (∃ K, step W * B * step W = (X:ℝ[X])^2 • K ∧ Kᵀ = K ∧ Positive K) := by
  have hb := reversed_symm h.1 hr
  exact ⟨reduce_positive h.1 h.2.1 (back_symm _) (at_initial _),
    reduce_positive hb (reversed_positive h.2.1 hr) (step_symm _)
      (at_final hb (reversed_orthogonal h hr))⟩

end
end HilbertMetric.PolynomialFrame
