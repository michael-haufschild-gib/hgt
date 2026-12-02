import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleLevelCochainMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.NumberFieldUnitCohomologyTransport

/-! Diagonal inclusion of units in ideles commutes with inflation
from every finite Galois level. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global FiniteSubfield

noncomputable section

variable {K : FiniteSubfield}

def unitLevelInclusion (p : GLevel K) :
    Rep.res (restrictHom (F := K) (E := p.1)) (galUnitsZ K.1 p.1.1) ⟶ unitsLimitRep K :=
  Rep.ofHom ⟨(IdeleLimit.unitsIncl p.1).toAdditive.toIntLinearMap,
    fun g => LinearMap.ext fun x => by
      change Additive (p.1.1ˣ) at x
      apply Additive.toMul.injective
      apply Units.ext
      exact (coe_restrictHom_apply g ((x.toMul : p.1.1ˣ) : p.1.1)).symm⟩

abbrev unitLevelCochainsInfl (p : GLevel K) :
    cochainsComplex (galUnitsZ K.1 p.1.1) ⟶ cochainsComplex (unitsLimitRep K) :=
  cochainsMapAlong restrictHom continuous_restrictHom (unitLevelInclusion p)

theorem finiteIdeleDiag_cochainsMap_comp_ideleLevelCochainsInfl (p : GLevel K) :
    cochainsMap (finiteIdeleDiagMor K.1 p.1.1) ≫ ideleLevelCochainsInfl p =
      unitLevelCochainsInfl p ≫ cochainsMap (show unitsLimitRep K ⟶ ideleLimitRep K from (idelesShortComplexRes K).f) := by
  ext m x : 3
  apply Subtype.ext
  funext g
  exact congrArg Additive.ofMul (IdeleLimit.diag_unitsIncl p.1
    ((x.1 fun i => restrictHom (E := p.1) (g i)).toMul)).symm

theorem finiteIdeleDiag_cohomologyMap_comp_ideleLevelInfl (p : GLevel K) (n : ℕ) :
    cohomologyMap (finiteIdeleDiagMor K.1 p.1.1) n ≫
        HomologicalComplex.homologyMap (ideleLevelCochainsInfl p) n =
      HomologicalComplex.homologyMap (unitLevelCochainsInfl p) n ≫
        cohomologyMap (show unitsLimitRep K ⟶ ideleLimitRep K from (idelesShortComplexRes K).f) n := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (finiteIdeleDiag_cochainsMap_comp_ideleLevelCochainsInfl p)
  simpa only [cohomology, cohomologyMap, HomologicalComplex.homologyMap_comp] using h

end

end GroundTheory.ProfCoh
