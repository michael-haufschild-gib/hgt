import GaloisForLFunctions.HilbertMetric.Kernels.ScaleTransport

/-!
# The multiplicative law of scale

If all degrees can be separated, the frame is symmetric at every
parameter and applying two scales in succession multiplies them.
This gives the same semigroup law for the Gram matrices.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def ScaleLaw (M : PolyMatrix ι ι) :=
  ∀ s t : ℝ, atScale (s*t) M = atScale s M * atScale t M

theorem step_law (W : Direction ι) : ScaleLaw (step W) := by
  intro s t
  rw [step_scale,step_scale,step_scale,add_mul,mul_add,mul_add,Matrix.mul_smul,
    Matrix.smul_mul,smul_mul_smul_comm,mul_sub,mul_one,sub_mul,one_mul,sub_mul,one_mul,
    mul_sub,mul_one,proj_idem,sub_self,sub_zero,smul_zero,smul_zero,zero_add,add_zero]

theorem frame_projector {W : Direction ι} (h : ∀ v ∈ W, C ∘ v ∈ L) (n : ℕ) (t : ℝ) :
    atScale t (frame n L) * projector W = projector W := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  have he := (frame_fixes n (h _ (proj_in W v))).1
  have hv : readAt t (C ∘ (projector W *ᵥ v)) = projector W *ᵥ v := funext fun _ => eval_C
  have hh := congrArg (readAt t) he
  rwa [read_mulVec,hv] at hh

theorem commute_step {W : Direction ι} {A : Matrix ι ι ℝ}
    (ha : Aᵀ = A) (he : A * projector W = projector W) (s : ℝ) :
    A * atScale s (step W) = atScale s (step W) * A := by
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,ha,symmetric] at ht
  rw [step_scale,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_one,
    sub_mul,one_mul,he,ht]

theorem split_frame (h : Depth N L) (hs : Split L) :
    (∀ t : ℝ, (atScale t (frame N L))ᵀ = atScale t (frame N L)) ∧ ScaleLaw (frame N L) := by
  induction N generalizing L with
  | zero =>
    constructor
    · intro t
      rw [frame,scale_one,transpose_one]
    · intro s t
      rw [frame,scale_one,scale_one,scale_one,mul_one]
  | succ n ih =>
    obtain ⟨hw,hp⟩ := (split_next h).mp hs
    obtain ⟨ht,hl⟩ := ih h.peel_depth hp
    have he (s t : ℝ) := commute_step (ht s)
      (frame_projector (W := value L) (L := peel L)
        (fun v hv => hp.constants v (hw hv)) n s) t
    constructor
    · intro t
      rw [frame,scale_mul,transpose_mul,ht,← scale_transpose (step _),step_symm,he]
    · intro s t
      rw [frame,scale_mul,scale_mul,scale_mul,step_law _ s t,hl s t,Matrix.mul_assoc,
        Matrix.mul_assoc (atScale s _),← Matrix.mul_assoc (atScale s (frame n _)),he,
        Matrix.mul_assoc]

theorem split_metric (h : Depth N L) (hs : Split L) : ScaleLaw (metric N L) := by
  obtain ⟨ht,hl⟩ := split_frame h hs
  have he (t : ℝ) : atScale t (metric N L) = atScale (t*t) (frame N L) := by
    rw [metric,gram_scale,ht,hl]
  intro s t
  rw [he,he,he,← hl,mul_mul_mul_comm s t]

end
end HilbertMetric.PolynomialFrame
