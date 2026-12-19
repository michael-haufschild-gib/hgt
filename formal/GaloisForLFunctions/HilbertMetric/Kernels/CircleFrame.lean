import GaloisForLFunctions.HilbertMetric.Kernels.DiskNorm

/-!
# Boundary normalization of the orthogonal frame

Each projection factor fixes its own subspace and multiplies its
orthogonal complement by the argument. On the circle this is a unitary
transformation. At 1 the entire product is the identity.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

def complexProj (W : Direction ι) := (projector W).map Complex.ofRealHom

theorem complexProj_idem (W : Direction ι) :
    complexProj W * complexProj W = complexProj W := by
  unfold complexProj
  rw [← Matrix.map_mul,proj_idem]

theorem complexProj_self (W : Direction ι) : (complexProj W)ᴴ = complexProj W := by
  ext i j
  change star ((projector W j i : ℝ) : ℂ) = ((projector W i j : ℝ) : ℂ)
  rw [Complex.star_def,Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrArg (fun M : Matrix ι ι ℝ => M i j) (symmetric W))

theorem step_disk (z : ℂ) (W : Direction ι) :
    atDisk z (step W) = complexProj W + z • (1 - complexProj W) := by
  ext i j
  simp only [atDisk,Matrix.map_apply,step,fixed,complexProj,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.one_apply,smul_eq_mul]
  change eval₂ Complex.ofRealHom z (C _ + X * ((if i = j then 1 else 0) - C _)) = _
  rw [eval₂_add,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C]
  split <;> simp

theorem step_inner (W : Direction ι) : InnerRows (step W) := by
  intro z hz
  have h : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj',hz,Complex.ofReal_one,one_pow]
  rw [step_disk,conjTranspose_add,conjTranspose_smul,conjTranspose_sub,complexProj_self,
    conjTranspose_one,add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_sub,mul_one,sub_mul,one_mul,sub_mul,one_mul,mul_sub,mul_one,
    complexProj_idem,sub_self,sub_zero,smul_zero,smul_zero,zero_add,add_zero,
    ← mul_smul,h,one_smul,add_comm,sub_add_cancel]

omit [Fintype ι] in
theorem InnerRows.product {ν : Type*} [Fintype ν] [Fintype κ] [DecidableEq κ]
    {A : PolyMatrix ι κ} {B : PolyMatrix κ ν} (ha : InnerRows A) (hb : InnerRows B) :
    InnerRows (A*B) := by
  intro z hz
  have he : atDisk z (A*B) = atDisk z A * atDisk z B := Matrix.map_mul
  rw [he,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (atDisk z B),
    hb z hz,Matrix.one_mul,ha z hz]

theorem frame_inner (N : ℕ) (L : Family ι) : InnerRows (frame N L) := by
  induction N generalizing L with
  | zero =>
    intro z _
    rw [frame,atDisk,Matrix.map_one _ (map_zero _) (map_one _),conjTranspose_one,one_mul]
  | succ n ih =>
    rw [frame]
    exact (step_inner _).product (ih _)

theorem frame_one (N : ℕ) (L : Family ι) : atScale 1 (frame N L) = 1 := by
  induction N generalizing L with
  | zero => rw [frame,atScale,Matrix.map_one _ (map_zero _) (map_one _)]
  | succ n ih =>
    rw [frame]
    exact (show atScale 1 (step (value L) * frame n (peel L)) =
      atScale 1 (step (value L)) * atScale 1 (frame n (peel L)) from Matrix.map_mul).trans
        (by rw [step_scale,ih,one_smul,add_comm,sub_add_cancel,mul_one])

end
end HilbertMetric.PolynomialFrame
