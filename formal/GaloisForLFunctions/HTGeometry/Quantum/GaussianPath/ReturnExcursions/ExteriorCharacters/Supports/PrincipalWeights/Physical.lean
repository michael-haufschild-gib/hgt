import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.PrincipalWeights.DiagonalTwist
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Transversals.Compression
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.Laboratory

/-! # Every principal minor of a circuit visited by the physical orbit -/

open Finset Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters
open AngularWindings.PhysicalTubes ElapsedWindow
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem principal_det (Y : unitary (Mat I)) {e : ℝ}
    (hf : ‖1-Y.val‖≤e) (hc : 0≤1-e^2/2) (S : Finset I) :
    (1-e^2/2)^S.card ≤ ‖(Y.val.submatrix (Subtype.val : S → I) Subtype.val).det‖ := by
  let f : S → I := Subtype.val
  let B := (1 : Mat I).submatrix (Equiv.refl I) f
  have ha : B.conjTranspose=(1 : Mat I).submatrix f (Equiv.refl I) := by
    dsimp only [B]
    rw [conjTranspose_submatrix,conjTranspose_one]
  have hb : B.conjTranspose*B=1 := by
    rw [ha,one_submatrix_mul]
    exact submatrix_one f Subtype.val_injective
  have h := Transversals.compression_det Y B hb hf hc
  rw [ha,one_submatrix_mul] at h
  dsimp only [B] at h
  rw [mul_submatrix_one,Fintype.card_coe] at h
  exact h

/-- A fit at a single date bounds every principal minor in the energy basis
from below. The circuit and the selected energy levels may be arbitrary. -/
theorem laboratory_principal_weight [Nonempty I] (H : selfAdjoint (Mat I))
    (W : unitary (Mat I)) {t e : ℝ} (hfit : t∈laboratoryDates H W e)
    (hc : 0≤1-e^2/2) (S : Finset I) :
    (1-e^2/2)^S.card ≤ ‖circuitMinor H W S‖ := by
  rw [laboratoryDates_eq] at hfit
  obtain ⟨g,hg⟩ := hfit
  let V := H.2.isHermitian.eigenvectorUnitary
  let R := V⁻¹*W*V
  let θ (i : I) := 2*π*(t*(-H.2.isHermitian.eigenvalues i/(2*π))-g)
  let D := anglePacket θ
  let Y := R⁻¹*D
  have hf : ‖1-Y.val‖≤e := by
    change ‖1-star R.val*D.val‖≤e
    rw [←(Unitary.mem_iff.mp R.2).1,←mul_sub]
    change ‖(R⁻¹).val*(R.val-D.val)‖≤e
    rwa [CStarRing.norm_mem_unitary_mul _ (R⁻¹).2,norm_sub_rev]
  have h := principal_det Y hf hc S
  change _≤‖((star R.val*diagonal (fun i => Complex.exp (((θ i:ℝ):ℂ)*Complex.I))).submatrix
    (Subtype.val : S → I) Subtype.val).det‖ at h
  rw [twisted_minor,norm_mul,norm_prod] at h
  simpa only [circuitMinor,R,V,Complex.norm_exp_ofReal_mul_I,prod_const_one,mul_one] using h

#print axioms laboratory_principal_weight
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters
