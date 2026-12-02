import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Monic field equations for weighted sums of spectral readings -/

open Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
noncomputable section
variable {J I F : Type*} [Field F] [Fintype I]

/-- A weighted sum of arbitrary labeled roots again satisfies a single
monic equation over the field-parameter polynomial ring. The labels
can be reordered separately at every reading. -/
theorem weighted_reading_monic (t : J→F) (E : I→J→F) (c : I→F) (P : F[X][X]) (hP : P.Monic)
    (hE : ∀ i z, P.eval₂ (evalRingHom (t z)) (E i z)=0) :
    ∃ Q : F[X][X], Q.Monic ∧ ∀ z, Q.eval₂ (evalRingHom (t z)) (∑ i, c i*E i z)=0 := by
  let φ : F[X] →+* (J→F) := RingHom.pi fun z => evalRingHom (t z)
  letI : Algebra F[X] (J→F) := φ.toAlgebra
  have read (u : J→F) (Q : F[X][X]) (z : J) :
      ((aeval u Q : J→F) z)=Q.eval₂ (evalRingHom (t z)) (u z) :=
    Q.hom_eval₂ φ (Pi.evalRingHom (fun _ : J => F) z) u
  have hi (i : I) : IsIntegral F[X] (E i) := by
    refine ⟨P,hP,?_⟩
    funext z
    exact (read (E i) P z).trans (hE i z)
  have hc (i : I) : IsIntegral F[X] (φ (C (c i))) := isIntegral_algebraMap (A:=J→F)
  obtain ⟨Q,hQ,he⟩ := IsIntegral.sum (s:=Finset.univ) (fun i => φ (C (c i))*E i)
    (fun i _ => (hc i).mul (hi i))
  refine ⟨Q,hQ,fun z => ?_⟩
  have hh := (read (∑ i, φ (C (c i))*E i) Q z).symm.trans (congrFun he z)
  simpa only [Finset.sum_apply,Pi.mul_apply,φ,RingHom.pi_apply,coe_evalRingHom,eval_C,Pi.zero_apply] using hh

#print axioms weighted_reading_monic
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
