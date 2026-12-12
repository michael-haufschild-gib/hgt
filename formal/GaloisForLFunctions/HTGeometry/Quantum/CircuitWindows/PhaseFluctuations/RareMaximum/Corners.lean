import Mathlib.Analysis.CStarAlgebra.Matrix
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.SupportedRotation

/-! # Self-adjoint contractions with an arbitrary rectangular corner

The off-diagonal corner and its adjoint have orthogonal initial
and final spaces. Their sum retains the norm of the corner. -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local instance : CStarAlgebra (Matrix I I ℂ) where
open private orthogonal_corners from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.SupportedRotation

omit [DecidableEq I] in
theorem column_norm [Nonempty J] {L : Matrix I J ℂ} (hL : Lᴴ*L=1) :
    ‖L‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self L
  rw [hL,norm_one] at h
  nlinarith only [h,norm_nonneg L]

def corner (L R : Matrix I J ℂ) (X : Matrix J J ℂ) := L * X * Rᴴ

def bridge (L R : Matrix I J ℂ) (X : Matrix J J ℂ) :=
  corner L R X + star (corner L R X)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem bridge_self (L R : Matrix I J ℂ) (X : Matrix J J ℂ) :
    IsSelfAdjoint (bridge L R X) := by
  change star (bridge L R X) = _
  rw [bridge,star_add,star_star,add_comm]

theorem sandwich {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C] [DecidableEq A]
    {L : Matrix A B ℂ} {R : Matrix C A ℂ} (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (X : Matrix B C ℂ) : ‖L*X*R‖ ≤ ‖X‖ :=
  (l2_opNorm_mul ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hR).trans
    ((l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) hL)))

variable {L R : Matrix I J ℂ} {X : Matrix J J ℂ}

theorem bridge_norm [Nonempty J] (hL : Lᴴ*L=1) (hR : Rᴴ*R=1) (hlr : Lᴴ*R=0)
    (hx : ‖X‖ ≤ 1) : ‖bridge L R X‖ ≤ 1 := by
  let a := corner L R X
  have hrl : Rᴴ*L=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg Matrix.conjTranspose hlr
  have haa : a*a=0 := by
    unfold a corner
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Rᴴ L _,hrl,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]
  have ha : ‖a‖ ≤ 1 := (sandwich (column_norm hL)
    ((l2_opNorm_conjTranspose R).trans_le (column_norm hR)) X).trans hx
  have hl : star a*star a=0 := by
    rw [←star_mul,haa,star_zero]
  have hr : a*star (star a)=0 := by rwa [star_star]
  exact (orthogonal_corners a (star a) hl hr).trans
    (max_le ha ((norm_star a).trans_le ha))

omit [DecidableEq I] in
theorem bridge_corner (hL : Lᴴ*L=1) (hR : Rᴴ*R=1) (hlr : Lᴴ*R=0)
    (X : Matrix J J ℂ) : Lᴴ * bridge L R X * R = X := by
  rw [bridge,Matrix.mul_add,Matrix.add_mul,corner,star_eq_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [hR,Matrix.mul_one,←Matrix.mul_assoc Lᴴ L X,hL,Matrix.one_mul,
    ←Matrix.mul_assoc Lᴴ R _,hlr,Matrix.zero_mul,add_zero]

omit [DecidableEq I] [DecidableEq J] in
theorem bridge_supported {P : Matrix I I ℂ} (hp : IsSelfAdjoint P)
    (hl : P*L=L) (hr : P*R=R) (X : Matrix J J ℂ) :
    P*bridge L R X = bridge L R X ∧ bridge L R X*P = bridge L R X := by
  have h : P*bridge L R X = bridge L R X := by
    simp only [bridge,corner,star_eq_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_add,←Matrix.mul_assoc,hl,hr]
  refine ⟨h,?_⟩
  simpa only [star_mul,hp.star_eq,(bridge_self L R X).star_eq] using congrArg star h

#print axioms bridge_norm
#print axioms bridge_corner
#print axioms bridge_supported
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
