import GaloisForLFunctions.HilbertMetric.Kernels.RemovingALayer

/-!
# Polynomial realization by a square matrix of sensor rows

Removing one layer divides the determinant by X to the codimension of
the visible subspace. The ordered product of all steps has determinant
X to the total codimension and realizes precisely the prescribed readings.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

/-- Decompose a vector into a visible part and its class modulo that part. -/
def splitMap (W : Direction ι) : (ι → ℝ) →ₗ[ℝ] W × ((ι → ℝ) ⧸ W) :=
  ((projector W).mulVecLin.codRestrict W (proj_in W)).prod W.mkQ

theorem split_injective (W : Direction ι) : Function.Injective (splitMap W) := by
  intro x y h
  have he : projector W *ᵥ x = projector W *ᵥ y := congrArg Subtype.val (congrArg Prod.fst h)
  have hv : x-y ∈ W := (Submodule.Quotient.eq W).mp (congrArg Prod.snd h)
  have hz := proj_eq W hv
  rw [mulVec_sub,he,sub_self] at hz
  exact sub_eq_zero.mp hz.symm

def splitEquiv (W : Direction ι) : (ι → ℝ) ≃ₗ[ℝ] W × ((ι → ℝ) ⧸ W) := by
  have hs : finrank ℝ (ι → ℝ) = finrank ℝ (W × ((ι → ℝ) ⧸ W)) := by
    rw [finrank_prod,add_comm,Submodule.finrank_quotient_add_finrank]
  exact LinearEquiv.ofBijective (splitMap W) ⟨split_injective W,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hs).mp (split_injective W)⟩

theorem split_scale (W : Direction ι) (t : ℝ) (x : ι → ℝ) :
    splitEquiv W (atScale t (step W) *ᵥ x) =
      ((splitEquiv W x).1,t • (splitEquiv W x).2) := by
  rw [step_scale,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec]
  apply Prod.ext
  · apply Subtype.ext
    change projector W *ᵥ (projector W *ᵥ x + t • (x - projector W *ᵥ x)) = projector W *ᵥ x
    rw [mulVec_add,mulVec_smul,mulVec_sub,proj_eq W (proj_in W x),sub_self,smul_zero,add_zero]
  · have hz : W.mkQ (projector W *ᵥ x) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (proj_in _ _)
    change W.mkQ (projector W *ᵥ x + t • (x - projector W *ᵥ x)) = t • W.mkQ x
    rw [map_add,map_smul,map_sub,hz,zero_add,sub_zero]

theorem det_at (M : PolyMatrix ι ι) (t : ℝ) :
    eval t M.det = (atScale t M).det := (evalRingHom t).map_det M

theorem step_det (W : Direction ι) :
    (step W).det = X ^ finrank ℝ ((ι → ℝ) ⧸ W) := by
  apply Polynomial.funext
  intro t
  let e := splitEquiv W
  let f := Matrix.toLin' (atScale t (step W))
  have he : e.toLinearMap.comp (f.comp e.symm.toLinearMap) =
      LinearMap.prodMap (LinearMap.id : End ℝ W)
        (t • (LinearMap.id : End ℝ ((ι → ℝ) ⧸ W))) := by
    apply LinearMap.ext
    intro x
    change e (atScale t (step W) *ᵥ (e.symm x)) = (x.1,t • x.2)
    exact (split_scale W t (e.symm x)).trans
      (congrArg (fun y => (y.1,t • y.2)) (e.apply_symm_apply x))
  rw [det_at,← LinearMap.det_toLin',eval_pow,eval_X,← LinearMap.det_conj f e,
    he,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,one_mul,mul_one]

/-- The product of orthogonal steps, in the order of extraction. -/
def frame : ℕ → Family ι → PolyMatrix ι ι
  | 0,_ => 1
  | n+1,L => step (value L) * frame n (peel L)

def Represents (M : PolyMatrix ι κ) [Fintype κ] (L : Family ι) : Prop :=
  ∀ v, v ∈ L ↔ ∃ w, M *ᵥ w = v

theorem represents {L : Family ι} (h : Depth N L) : Represents (frame N L) L := by
  induction N generalizing L with
  | zero =>
    intro v
    rw [frame,h.zero]
    exact iff_of_true (Submodule.mem_top) ⟨v,one_mulVec v⟩
  | succ n ih =>
    intro v
    rw [frame]
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := reaches hv
      obtain ⟨x,rfl⟩ := (ih h.peel_depth w).mp hw
      exact ⟨x,(mulVec_mulVec _ _ _).symm⟩
    · rintro ⟨w,rfl⟩
      rw [← mulVec_mulVec]
      exact (in_peel _ _).mp ((ih h.peel_depth _).mpr ⟨w,rfl⟩)

theorem frame_det {L : Family ι} (h : Depth N L) :
    (frame N L).det = X ^ loss L := by
  induction N generalizing L with
  | zero =>
    have e := h.size
    rw [mul_zero] at e
    have hz : loss L = 0 := by omega
    rw [frame,det_one,hz,pow_zero]
  | succ n ih =>
    rw [frame,det_mul,step_det,ih h.peel_depth,← pow_add,← h.loss_peel]

theorem frame_det_at {L : Family ι} (h : Depth N L) (t : ℝ) :
    (atScale t (frame N L)).det = t ^ loss L := by
  rw [← det_at,frame_det h,eval_pow,eval_X]

end
end HilbertMetric.PolynomialFrame
