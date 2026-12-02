import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleGaloisModules
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleActions

/-! Equivariant projection of ideles onto the units over each base place. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)

abbrev IdelePlace := InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)

def idelePlaceRep : IdelePlace K → Rep ℤ G
  | .inl v => Rep.ofMulDistribMulAction G (InfiniteUnitsAbove L v)
  | .inr v => Rep.ofMulDistribMulAction G (FiniteUnitsAbove L v)

def idelePlaceProj : (v : IdelePlace K) → finiteIdeleRep K L ⟶ idelePlaceRep K L v
  | .inl v => Rep.ofHom ⟨(infiniteProjAbove (L := L) v).toAdditive.toIntLinearMap,
      fun σ => LinearMap.ext fun a => by
        apply Additive.toMul.injective
        exact infiniteProjAbove_smul v σ a.toMul⟩
  | .inr v => Rep.ofHom ⟨(finiteProjAbove (L := L) v).toAdditive.toIntLinearMap,
      fun σ => LinearMap.ext fun a => by
        apply Additive.toMul.injective
        exact finiteProjAbove_smul v σ a.toMul⟩

instance isDiscreteRep_idelePlaceRep (v : IdelePlace K) :
    IsDiscreteRep (idelePlaceRep K L v) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  exact ⟨fun _ => isOpen_discrete _⟩

theorem idelePlaceProj_surjective (v : IdelePlace K) :
    Function.Surjective (idelePlaceProj K L v).hom := by
  rcases v with v | v
  · exact infiniteProjAbove_surjective v
  · exact finiteProjAbove_surjective v

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.idelePlaceProj_surjective
