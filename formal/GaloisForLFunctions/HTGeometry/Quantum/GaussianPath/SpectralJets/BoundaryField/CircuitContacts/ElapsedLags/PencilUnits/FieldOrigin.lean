import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.SpectralReadings

/-! # The pole polynomial is independent of the origin of the field coordinate -/

open Polynomial Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Translating the field variable preserves the entire polynomial of candidate
pole gaps. In particular it can be read with the terminal field set to zero. -/
theorem leading_gap_translate (A Z : Matrix I I ℂ) (c : ℂ) :
    (gapCurve (A+c • Z) Z).leadingCoeff=(gapCurve A Z).leadingCoeff := by
  let P := gapCurve A Z
  let Q := gapCurve (A+c • Z) Z
  have hs (x : ℂ) : Q.map (evalRingHom x)=(P.comp (X+C (C c))).map (evalRingHom x) := by
    apply Polynomial.funext
    intro y
    simp only [map_comp,Polynomial.map_add,map_X,map_C,eval_comp,eval_add,eval_X,eval_C,
      coe_evalRingHom,eval_map,P,Q]
    rw [eval_gapCurve,eval_gapCurve,add_assoc,←add_smul,add_comm c y]
  have he : Q=P.comp (X+C (C c)) := by
    apply Polynomial.ext
    intro i
    apply Polynomial.funext
    intro x
    simpa only [coeff_map,coe_evalRingHom] using congrArg (fun p : ℂ[X] => p.coeff i) (hs x)
  change Q.leadingCoeff=P.leadingCoeff
  rw [he,Polynomial.leadingCoeff_comp (by simp)]
  simp

#print axioms leading_gap_translate
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
