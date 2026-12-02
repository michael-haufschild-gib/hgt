import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceProjections
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedIdeleCohomologyProduct

/-! The full local projections on ideles agree with the restricted coordinate maps. Away from a restricted set the projection factors through local integral units. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

abbrev restrictedIdeleInclusion : restrictedIdeleRep K L S ⟶ finiteIdeleRep K L :=
  Rep.subtype (finiteIdeleRep K L) (restrictedIdeleSubmodule K L S) (restrictedIdeleSubmodule_stable K L S)

def integralPlaceInclusion (v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) :
    restrictedPlaceRep K L S (.inr (.inr v)) ⟶ idelePlaceRep K L (.inr v.val) :=
  Rep.ofHom ⟨(integralUnitsAboveIncl (L := L) v.val).toAdditive.toIntLinearMap,
    fun σ => LinearMap.ext fun a => by
      apply Additive.toMul.injective
      exact integralUnitsAboveIncl_smul v.val σ a.toMul⟩

theorem restrictedIdeleInclusion_comp_infinite (v : InfinitePlace K) :
    restrictedIdeleInclusion K L S ≫ idelePlaceProj K L (.inl v) =
      restrictedIdelePlaceProj K L S (.inl v) := by
  ext x w
  rfl

theorem restrictedIdeleInclusion_comp_finite (v : S) :
    restrictedIdeleInclusion K L S ≫ idelePlaceProj K L (.inr v.val) =
      restrictedIdelePlaceProj K L S (.inr (.inl v)) := by
  ext x w
  rfl

theorem restrictedIdeleInclusion_comp_integral
    (v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) :
    restrictedIdeleInclusion K L S ≫ idelePlaceProj K L (.inr v.val) =
      restrictedIdelePlaceProj K L S (.inr (.inr v)) ≫ integralPlaceInclusion K L S v := by
  ext x w
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.restrictedIdeleInclusion_comp_integral
