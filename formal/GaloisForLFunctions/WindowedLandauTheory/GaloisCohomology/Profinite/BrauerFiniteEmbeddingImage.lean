import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerSameBaseEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisBrauerInflationInjective

/-! A finite Galois field embedded in an algebraic closure contributes
its relative Brauer group injectively, with image given by inflation
from the embedded intermediate field. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [IsGalois K L] [IsGalois K M] [FiniteDimensional K L]

theorem brauerMapAlong_finite_image (e : L →ₐ[K] M) :
    let E := e.fieldRange
    letI : FiniteDimensional K E :=
      FiniteDimensional.of_injective e.equivFieldRange.symm.toLinearMap e.equivFieldRange.symm.injective
    letI : IsGalois K E := IsGalois.of_algEquiv e.equivFieldRange
    Function.Injective (brauerMapAlong K K L M e).hom ∧
      Set.range (brauerMapAlong K K L M e).hom = Set.range (brauerInflation E).hom := by
  let E := e.fieldRange
  let g := e.equivFieldRange
  letI : FiniteDimensional K E := FiniteDimensional.of_injective g.symm.toLinearMap g.symm.injective
  letI : IsGalois K E := IsGalois.of_algEquiv g
  letI := krullTopology_discreteTopology_of_finiteDimensional K E
  let C := brauerMapAlong K K L E g.toAlgHom
  let Q := cohomologyToGroupCohomology (galUnits.{0} K E) 2
  haveI : IsIso C := isIso_brauerMapAlong_of_bijective g.toAlgHom g.bijective
  haveI : IsIso Q := (cohomologyIsoGroupCohomology (galUnits.{0} K E) 2).isIso_hom
  have hs : Function.Surjective (C ≫ Q).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hi : Function.Injective (C ≫ Q).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have h : brauerMapAlong K K L M e = (C ≫ Q) ≫ brauerInflation E := by
    rw [Category.assoc]
    rw [← brauerMapAlong_val_eq_brauerInflation, ← brauerMapAlong_sameBase_comp]
    rfl
  change Function.Injective (brauerMapAlong K K L M e).hom ∧
    Set.range (brauerMapAlong K K L M e).hom = Set.range (brauerInflation E).hom
  rw [h]
  refine ⟨(brauerInflation_injective E).comp hi, ?_⟩
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(C ≫ Q).hom x, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hs y
    exact ⟨x, congrArg (brauerInflation E).hom hx⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerMapAlong_finite_image
