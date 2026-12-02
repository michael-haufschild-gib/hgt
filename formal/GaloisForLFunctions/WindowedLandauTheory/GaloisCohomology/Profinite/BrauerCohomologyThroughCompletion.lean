import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerFiniteEmbeddingImage
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerEmbeddingScalarComparison

/-! After Shapiro evaluation, the map to local Brauer cohomology is
inflation from the embedded completion. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  [IsGalois F E] [IsGalois F Ω] {A : ModuleCat ℤ}
  (f : A ⟶ cohomology (galUnitsZ F E) 2) (e : E →ₐ[F] Ω)

def brauerThroughCompletion : A →+ galoisBrauerGroup F Ω :=
  (brauerMapAlong F F E Ω e).hom.toAddMonoidHom.comp
    ((continuousUnitCohomologyScalarAddEquiv (galUnitsHom F E) 2).symm.toAddMonoidHom.comp
      f.hom.toAddMonoidHom)

theorem continuousUnitCohomologyScalarAddEquiv_brauerThroughCompletion (x : A) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2 (brauerThroughCompletion f e x) =
      (cohomologyMapAlong (galRestrictAlong F F E Ω e)
        (continuous_galRestrictAlong F F E Ω e) (galUnitsZMapAlong F F E Ω e) 2).hom (f.hom x) := by
  let s := continuousUnitCohomologyScalarAddEquiv (galUnitsHom F E) 2
  change continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2
    ((brauerMapAlong F F E Ω e).hom (s.symm (f.hom x))) = _
  rw [continuousUnitCohomologyScalarAddEquiv_brauerMapAlong, s.apply_symm_apply]

theorem scalar_brauerThroughCompletion_homologyMap_comp
    {C : HomologicalComplex (ModuleCat ℤ) (ComplexShape.up ℕ)}
    (q : C ⟶ cochainsComplex (galUnitsZ F E)) (e : E →ₐ[F] Ω) (x : C.homology 2) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2
      (brauerThroughCompletion (HomologicalComplex.homologyMap q 2) e x) =
    (HomologicalComplex.homologyMap (q ≫ cochainsMapAlong (galRestrictAlong F F E Ω e)
      (continuous_galRestrictAlong F F E Ω e) (galUnitsZMapAlong F F E Ω e)) 2).hom x := by
  let t := cochainsMapAlong (galRestrictAlong F F E Ω e)
    (continuous_galRestrictAlong F F E Ω e) (galUnitsZMapAlong F F E Ω e)
  have h := congrArg (fun m : C.homology 2 ⟶ (cochainsComplex (galUnitsZ F Ω)).homology 2 =>
    m.hom x) (HomologicalComplex.homologyMap_comp q t 2)
  exact (continuousUnitCohomologyScalarAddEquiv_brauerThroughCompletion
    (HomologicalComplex.homologyMap q 2) e x).trans h.symm

variable [FiniteDimensional F E]

theorem injective_brauerThroughCompletion (hf : IsIso f) :
    Function.Injective (brauerThroughCompletion f e) := by
  letI := hf
  exact (brauerMapAlong_finite_image e).1.comp
    ((continuousUnitCohomologyScalarAddEquiv (galUnitsHom F E) 2).symm.injective.comp
      ((ModuleCat.mono_iff_injective f).1 inferInstance))

theorem range_brauerThroughCompletion (hf : IsIso f) :
    letI : FiniteDimensional F e.fieldRange :=
      FiniteDimensional.of_injective e.equivFieldRange.symm.toLinearMap e.equivFieldRange.symm.injective
    letI : IsGalois F e.fieldRange := IsGalois.of_algEquiv e.equivFieldRange
    Set.range (brauerThroughCompletion f e) = Set.range (brauerInflation e.fieldRange).hom := by
  letI := hf
  let s := continuousUnitCohomologyScalarAddEquiv (galUnitsHom F E) 2
  have h : Function.Surjective (s.symm ∘ f.hom) :=
    s.symm.surjective.comp ((ModuleCat.epi_iff_surjective f).1 inferInstance)
  exact (h.range_comp _).trans (brauerMapAlong_finite_image e).2

theorem surjective_brauerThroughCompletion (hf : IsIso f) (he : Function.Surjective e) :
    Function.Surjective (brauerThroughCompletion f e) := by
  letI := hf
  haveI : IsIso (brauerMapAlong F F E Ω e) :=
    isIso_brauerMapAlong_of_bijective e ⟨e.injective, he⟩
  exact ((ModuleCat.epi_iff_surjective (brauerMapAlong F F E Ω e)).1 inferInstance).comp
    ((continuousUnitCohomologyScalarAddEquiv (galUnitsHom F E) 2).symm.surjective.comp
      ((ModuleCat.epi_iff_surjective f).1 inferInstance))

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.continuousUnitCohomologyScalarAddEquiv_brauerThroughCompletion

#print axioms GroundTheory.ProfCoh.range_brauerThroughCompletion
