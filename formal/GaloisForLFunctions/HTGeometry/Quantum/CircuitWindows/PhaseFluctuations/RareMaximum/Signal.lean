import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Frames
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics

/-! # A rotation with controlled linear response

In the conjugated phase operator the two Taylor remainders each
cost at most half the squared angle. The quadratic cross term
costs at most one squared angle. -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local instance rotationMatrixCStar : CStarAlgebra (Matrix I I ℂ) where

open private norm_unitaryEvolution_sub_linear_le norm_unitaryEvolution_sub_one_le
  evolutionLinearTerm from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
open private projection_contractive from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.SupportedRotation

def angle : ℝ := 2/25
def tangent : ℂ := (angle : ℂ) * -Complex.I

theorem norm_tangent : ‖tangent‖ = angle := by
  rw [tangent,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (by unfold angle; norm_num)]

def rotate (H D : Matrix I I ℂ) :=
  unitaryEvolution H angle * D * star (unitaryEvolution H angle)

theorem rotation_tangent (H D : Matrix I I ℂ) (hH : IsSelfAdjoint H)
    (h : ‖H‖ ≤ 1) (hd : ‖D‖ ≤ 1) :
    ‖rotate H D - D - tangent • (H*D-D*H)‖ ≤ 2*angle^2 := by
  let S := unitaryEvolution H angle
  let U := S-1
  let F := S-(1+tangent • H)
  have ha : 0 ≤ angle := by unfold angle; norm_num
  have h₁ : angle * ‖H‖ ≤ angle := mul_le_of_le_one_right ha h
  have hu : ‖U‖ ≤ angle := (norm_unitaryEvolution_sub_one_le H hH angle ha).trans h₁
  have hf : ‖F‖ ≤ angle^2/2 := (norm_unitaryEvolution_sub_linear_le H hH angle ha).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) h₁ 2)
      (by norm_num))
  have ht : star tangent = -tangent := by
    simp only [tangent,Complex.star_def,map_mul,map_neg,Complex.conj_ofReal,
      Complex.conj_I,neg_neg,mul_neg]
  have he : rotate H D - D - tangent • (H*D-D*H) =
      (F*D + D*star F) + U*D*star U := by
    change S*D*star S-D-_ = _
    simp only [F,U,star_sub,star_one,star_add,star_smul,ht,hH.star_eq,
      sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,neg_smul,smul_mul_assoc,
      mul_smul_comm,smul_sub,mul_neg]
    abel
  have left (X : Matrix I I ℂ) : ‖X*D‖ ≤ ‖X‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hd)
  have right : ‖D*star F‖ ≤ angle^2/2 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans
      ((norm_star _).trans_le hf))
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add ((left F).trans hf) right))
    ((norm_mul_le ..).trans (mul_le_mul ((left U).trans hu) ((norm_star _).trans_le hu)
      (norm_nonneg _) ha))).trans_eq
  ring

/-- A phase operator with compression at most 1/32 moves by strictly
less than a tenth. -/
theorem small_rotation (H D P : Matrix I I ℂ) (hH : IsSelfAdjoint H)
    (h : ‖H‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hp : IsStarProjection P)
    (hl : P*H=H) (hr : H*P=H) (hc : ‖P*D*P‖ ≤ 1/32) :
    ‖rotate H D - D‖ ≤ 99/1000 := by
  have hcomm := (supported_commutator P H D hp.isSelfAdjoint
    (projection_contractive hp.one_sub) hl hr hd).trans
      (mul_le_of_le_one_left (by positivity) h)
  have h₁ : ‖tangent • (H*D-D*H)‖ ≤ angle*(1+2*(1/32)) := by
    rw [norm_smul,norm_tangent]
    exact mul_le_mul_of_nonneg_left (hcomm.trans (by linarith only [hc]))
      (by unfold angle; norm_num)
  have h₂ := rotation_tangent H D hH h hd
  have h₃ := norm_le_norm_sub_add (rotate H D-D) (tangent • (H*D-D*H))
  apply h₃.trans ((add_le_add h₂ h₁).trans _)
  unfold angle
  norm_num

#print axioms small_rotation
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum

/-! # The sign phase reads the entire variable corner

On opposite blocks the sign has eigenvalues one and minus one.
The commutator doubles the visible rotation angle. A matrix known
to error 53/500 still determines the contraction to error 3/4. -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def gain := (-2 : ℂ)*tangent

theorem gain_norm : ‖gain‖ = 4/25 := by
  rw [gain,norm_mul,norm_neg,Complex.norm_ofNat,norm_tangent,angle]
  norm_num

def readCorner (L R : Matrix I J ℂ) (Z W : Matrix I I ℂ) :=
  gain⁻¹ • (Lᴴ*(W-Z)*R)

variable {L R : Matrix I J ℂ} {Z : Matrix I I ℂ}

/-- The linearized orbit of the sign has a prescribed corner. -/
private theorem linear_corner (hL : Lᴴ*L=1) (hR : Rᴴ*R=1) (hlr : Lᴴ*R=0)
    (hzl : Lᴴ*Z=Lᴴ) (hzr : Z*R= -R) (X : Matrix J J ℂ) :
    let H := bridge L R X
    Lᴴ * (tangent • (H*Z-Z*H)) * R = gain • X := by
  intro H
  have hx : Lᴴ*H*R=X := bridge_corner hL hR hlr _
  have h₁ : Lᴴ*(H*Z)*R= -X := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc _ Z R,hzr,Matrix.mul_neg,hx]
  have h₂ : Lᴴ*(Z*H)*R=X := by rw [←Matrix.mul_assoc,hzl,hx]
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,h₁,h₂,
    gain,mul_comm (-2 : ℂ),mul_smul,neg_smul,two_smul]
  congr 1
  abel

theorem corner_resolution [Nonempty J] (hL : Lᴴ*L=1) (hR : Rᴴ*R=1) (hlr : Lᴴ*R=0)
    (hzl : Lᴴ*Z=Lᴴ) (hzr : Z*R= -R) (hz : ‖Z‖ ≤ 1)
    {X : Matrix J J ℂ} (hx : ‖X‖ ≤ 1) {W : Matrix I I ℂ}
    (hw : ‖rotate (bridge L R X) Z - W‖ ≤ 53/500) :
    ‖X-readCorner L R Z W‖ ≤ 3/4 := by
  let H := bridge L R X
  let A := tangent • (H*Z-Z*H)
  have h₁ : ‖rotate H Z-Z-A‖ ≤ 2*angle^2 := rotation_tangent _ _
    (bridge_self ..) (bridge_norm hL hR hlr hx) hz
  have h₂ : ‖A-(W-Z)‖ ≤ 2*angle^2 + 53/500 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (rotate H Z - Z) _).trans
    rw [norm_sub_rev A,sub_sub_sub_cancel_right]
    exact add_le_add h₁ hw
  have h₃ := (sandwich ((l2_opNorm_conjTranspose L).trans_le (column_norm hL))
    (column_norm hR) (A-(W-Z))).trans h₂
  have hg : gain ≠ 0 := norm_pos_iff.mp (by rw [gain_norm]; norm_num)
  have he : Lᴴ*(A-(W-Z))*R = gain • (X-readCorner L R Z W) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,show Lᴴ*A*R=gain • X from
      linear_corner hL hR hlr hzl hzr X,smul_sub,readCorner,smul_inv_smul₀ hg]
  rw [he,norm_smul,gain_norm,angle] at h₃
  linarith only [h₃]

#print axioms corner_resolution
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
