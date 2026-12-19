import GaloisForLFunctions.HilbertMetric.Kernels.FrameIntertwining
import GaloisForLFunctions.HilbertMetric.Kernels.ProfileResponse

/-!
# The metric detects both directions of a linear operation

Intertwining the squared lengths is equivalent to intertwining the
canonical frames. The constant operators detected in this way are
precisely those respecting the families together with their adjoints.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {U : Family ι} {L : Family κ} {R : Matrix ι κ ℝ}

theorem metric_from_frame (h : constant R * frame N L = frame N U * constant R) :
    constant R * metric N L = metric N U * constant R := by
  have ht := congrArg Matrix.transpose (frame_transpose h)
  have he : constant Rᵀ = (constant R)ᵀ := transpose_map
  rw [he,transpose_mul,transpose_mul,transpose_transpose] at ht
  rw [metric,metric,gram,gram,← Matrix.mul_assoc,h,Matrix.mul_assoc,← ht,Matrix.mul_assoc]

theorem metric_transpose (h : constant R * metric N L = metric N U * constant R) :
    constant Rᵀ * metric N U = metric N L * constant Rᵀ := by
  have he := congrArg Matrix.transpose h.symm
  rw [transpose_mul,transpose_mul,show (metric N U)ᵀ = metric N U from sym_gram _,
    show (metric N L)ᵀ = metric N L from sym_gram _] at he
  exact he

theorem initial_into (h : Depth N L) (k : Depth N U)
    (he : constant R * metric N L = metric N U * constant R)
    (x : κ → ℝ) (hx : x ∈ value L) : R *ᵥ x ∈ value U := by
  rw [← metric_initial h] at hx
  obtain ⟨y,hy⟩ := hx
  rw [mulVecLin_apply] at hy
  have hv := congrArg (atScale 0) he
  rw [scale_mul,scale_mul,constant_scale] at hv
  rw [← hy,mulVec_mulVec,hv,← mulVec_mulVec,← metric_initial k]
  exact ⟨_,rfl⟩

theorem remove_sides {W : Direction ι} {V : Direction κ} {B D : PolyMatrix ι κ}
    (he : step W * B * step V = step W * D * step V) : B = D := by
  have hc := congrArg (fun M : PolyMatrix ι κ => back W * M * back V) he
  simp only [← Matrix.mul_assoc,inverse_left,Matrix.smul_mul,Matrix.one_mul] at hc
  simp only [Matrix.mul_assoc,inverse_right,Matrix.mul_smul,Matrix.mul_one] at hc
  exact Matrix.ext fun i j => mul_left_cancel₀ X_ne_zero (mul_left_cancel₀ X_ne_zero
    (congrArg (fun M : PolyMatrix ι κ => M i j) hc))

theorem frame_from_metric (h : Depth N L) (k : Depth N U)
    (he : constant R * metric N L = metric N U * constant R) :
    constant R * frame N L = frame N U * constant R := by
  induction N generalizing L U with
  | zero => rw [frame,frame,Matrix.mul_one,Matrix.one_mul]
  | succ n ih =>
    have hs := step_between (initial_into h k he) (initial_into k h (metric_transpose he))
    have hp : constant R * metric n (peel L) = metric n (peel U) * constant R := by
      apply remove_sides (W := value U) (V := value L)
      rw [metric_rec,metric_rec,← Matrix.mul_assoc,← Matrix.mul_assoc,hs] at he
      conv_rhs at he => rw [Matrix.mul_assoc _ (step (value U)) (constant R),← hs]
      simpa only [Matrix.mul_assoc] using he
    rw [frame,frame,← Matrix.mul_assoc,hs,Matrix.mul_assoc,ih h.peel_depth k.peel_depth hp,
      Matrix.mul_assoc]

theorem metric_intertwines (h : Depth N L) (k : Depth N U) (R : Matrix ι κ ℝ) :
    constant R * metric N L = metric N U * constant R ↔ Preserves R L U ∧ Preserves Rᵀ U L :=
  (Iff.intro (frame_from_metric h k) metric_from_frame).trans (frame_intertwines h k R)

end
end HilbertMetric.PolynomialFrame
