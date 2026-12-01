import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.ProjectiveProductTrace

/-! After a base change splitting a finite étale algebra as a product
of copies of the base, its trace is the sum of the coordinates. -/

noncomputable section

open scoped BigOperators

namespace GlobalTheory.SchemeCohomology

theorem finiteEtaleAlgebraTrace_split {A B C D J : Type*} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Fintype J] [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D]
    [Algebra C D] [IsScalarTower A B D] [IsScalarTower A C D] [Algebra.IsPushout A C B D]
    [Module.Finite A B] [Algebra.Etale A B] [Module.Finite C D] [Algebra.Etale C D]
    (e : D ≃ₐ[C] (J → C)) (b : B) :
    algebraMap A C (finiteEtaleAlgebraTrace A B b) = ∑ j, e (algebraMap B D b) j := by
  let r (j : J) : D →ₐ[C] C := (Pi.evalAlgHom C (fun _ : J => C) j).comp e.toAlgHom
  have hr : Function.Bijective (fun d j => r j d) := e.bijective
  rw [← finiteEtaleAlgebraTrace_baseChange (S := C) (C := D) A B b,
    finiteEtaleAlgebraTrace_sum_of_coordinates (R := C) r hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := e (algebraMap B D b) j
  change finiteEtaleAlgebraTrace C C c = c
  change projectiveAlgebraTrace C C c = c
  rw [projectiveAlgebraTrace_eq_trace, Algebra.trace_self_apply]

end GlobalTheory.SchemeCohomology

#print axioms GlobalTheory.SchemeCohomology.finiteEtaleAlgebraTrace_split
