import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.LocalUnitValuationExactSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalRamificationValuation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-! In an unramified extension a base uniformizer splits the valuation equivariantly. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField ValuativeRel

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

noncomputable def h2Valuation :
    groupCohomology (galUnitsZ K L) 2 ⟶ groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2 :=
  (groupCohomology.functor ℤ Gal(L/K) 2).map (unitsValuation K L)

private noncomputable def valuationSection {π : 𝒪[K]} (hπ : Irreducible π) :
    Rep.trivial ℤ Gal(L/K) ℤ ⟶ galUnitsZ K L := by
  let a := Units.map (algebraMap K L : K →* L) (uniformizerUnit hπ)
  have ha (σ : Gal(L/K)) : galUnitsHom K L σ a = a := by
    apply Units.ext
    exact σ.commutes ((uniformizerUnit hπ : Kˣ) : K)
  exact Rep.ofHom ⟨(zmultiplesHom (Additive Lˣ) (Additive.ofMul a)).toIntLinearMap, fun σ => by
    apply LinearMap.ext
    intro n
    change n • Additive.ofMul a = (galUnitsZ K L).ρ σ (n • Additive.ofMul a)
    rw [map_zsmul, galUnitsZ_ρ_apply, toMul_ofMul, ha]⟩

theorem h2Valuation_surjective (he : ramificationIndex K L = 1) :
    Function.Surjective (h2Valuation K L).hom := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hs : valuationSection K L hπ ≫ unitsValuation K L = 𝟙 _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro n
    change unitsOrd L
      (n • Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit hπ))) = n
    rw [map_zsmul, unitsOrd_ofMul, Units.coe_map]
    change n • ord (algebraMap K L (π : K)) = n
    rw [ord_algebraMap_uniformizer K L hπ, he, Int.natCast_one, zsmul_eq_mul, mul_one]
    rfl
  let F := groupCohomology.functor ℤ Gal(L/K) 2
  have h : F.map (valuationSection K L hπ) ≫ h2Valuation K L = 𝟙 _ := by
    change F.map (valuationSection K L hπ) ≫ F.map (unitsValuation K L) = _
    rw [← CategoryTheory.Functor.map_comp, hs]
    exact CategoryTheory.Functor.map_id F _
  intro x
  refine ⟨(F.map (valuationSection K L hπ)).hom x, ?_⟩
  exact ConcreteCategory.congr_hom h x

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.h2Valuation_surjective
