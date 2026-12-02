import Mathlib.Algebra.Polynomial.Roots

/-! # Recovering the leading field coefficient from scalar specializations -/

open Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {F : Type*} [Field F] [Infinite F]

/-- If all scalar specializations have degree at most m, and their mth
coefficients evaluate a nonzero polynomial, that polynomial is the
leading coefficient before specialization, including at its zeros. -/
theorem leading_from_specializations (G : F[X][X]) (p : F[X]) (m : ℕ)
    (hp : p≠0) (hdeg : ∀ x : F, (G.map (evalRingHom x)).natDegree≤m)
    (hcoeff : ∀ x : F, (G.map (evalRingHom x)).coeff m=p.eval x) :
    G.natDegree=m ∧ G.leadingCoeff=p := by
  have hc : G.coeff m=p := by
    apply Polynomial.funext
    intro x
    simpa only [coeff_map,coe_evalRingHom] using hcoeff x
  have hle : G.natDegree≤m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.funext
    intro x
    have hz := coeff_eq_zero_of_natDegree_lt ((hdeg x).trans_lt hj)
    simpa only [coeff_map,coe_evalRingHom,eval_zero] using hz
  have he := natDegree_eq_of_le_of_coeff_ne_zero hle (by rwa [hc])
  exact ⟨he,by rwa [←coeff_natDegree,he]⟩

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
