import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteIdeleBrauerDecomposition
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.NumberFieldFiniteUnitInflation

/-! The diagonal unit map on degree-two cohomology is the family of
absolute local Brauer restrictions under the idele decomposition. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global
open scoped DirectSum

local notation "ℚ̄" => AlgebraicClosure ℚ

variable (K : FiniteSubfield)

local instance : IsGalois K.1 ℚ̄ := IsGalois.tower_top_of_isGalois ℚ K.1 ℚ̄

def absoluteBrauerDiagonal : galoisBrauerGroup K.1 ℚ̄ →+
    ⨁ v : IdelePlace K.1, idelePlaceBrauerGroup v :=
  (absoluteIdeleBrauerIso K).toLinearEquiv.toAddEquiv.toAddMonoidHom.comp
    ((cohomologyMap (show unitsLimitRep K ⟶ ideleLimitRep K from (idelesShortComplexRes K).f)
      2).hom.toAddMonoidHom.comp (numberFieldUnitCohomologyAddEquiv K 2).symm.toAddMonoidHom)

variable {K}

private def numberFieldLocalUnitCochains (v : IdelePlace K.1) :
    cochainsComplex (galUnitsZ K.1 ℚ̄) ⟶
      cochainsComplex (galUnitsZ (idelePlaceCompletion v) (AlgebraicClosure (idelePlaceCompletion v))) :=
  let F := idelePlaceCompletion v
  let ι := idelePlaceLocalEmbedding v
  cochainsMapAlong (galRestrictAlong K.1 F ℚ̄ (AlgebraicClosure F) ι)
    (continuous_galRestrictAlong K.1 F ℚ̄ (AlgebraicClosure F) ι)
    (galUnitsZMapAlong K.1 F ℚ̄ (AlgebraicClosure F) ι)

private theorem finiteIdeleDiag_comp_toLocalCochains (p : GLevel K) (v : IdelePlace K.1) :
    cochainsMap (finiteIdeleDiagMor K.1 p.1.1) ≫ cochainsMap (idelePlaceProj K.1 p.1.1 v) ≫
        idelePlaceLevelToLocalCochains p v =
      unitLevelCochainsInfl p ≫ numberFieldUnitCochainMap K ≫ numberFieldLocalUnitCochains v := by
  unfold numberFieldLocalUnitCochains
  rw [unitLevelCochainsInfl_comp_numberFieldToLocal]
  rcases v with v | v
  · exact finiteIdeleDiag_comp_infinitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inl v)) p
  · exact finiteIdeleDiag_comp_finitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inr v)) p

theorem absoluteBrauerDiagonal_apply (x : galoisBrauerGroup K.1 ℚ̄) (v : IdelePlace K.1) :
    absoluteBrauerDiagonal K x v =
      (brauerMapAlong K.1 (idelePlaceCompletion v) ℚ̄ (AlgebraicClosure (idelePlaceCompletion v))
        (idelePlaceLocalEmbedding v)).hom x := by
  obtain ⟨p, y, hy⟩ := exists_numberFieldUnitCohomologyLevel_eq x
  let z := (HomologicalComplex.homologyMap (unitLevelCochainsInfl p) 2).hom y
  let S := numberFieldUnitCohomologyAddEquiv K 2
  let d : unitsLimitRep K ⟶ ideleLimitRep K := (idelesShortComplexRes K).f
  have hdiag := congrArg (fun f => f.hom y) (finiteIdeleDiag_cohomologyMap_comp_ideleLevelInfl p 2)
  change (ideleLevelInfl p 2).hom ((cohomologyMap (finiteIdeleDiagMor K.1 p.1.1) 2).hom y) =
    (cohomologyMap d 2).hom z at hdiag
  change ((absoluteIdeleBrauerIso K).hom.hom
    ((cohomologyMap d 2).hom (S.symm x)) :
      ⨁ w : IdelePlace K.1, idelePlaceBrauerGroup w) v = _
  have hz : S.symm x = z := (congrArg S.symm hy.symm).trans (S.symm_apply_apply z)
  rw [hz, ← hdiag, absoluteIdeleBrauerIso_levelInfl]
  let F := idelePlaceCompletion v
  let Ω := AlgebraicClosure F
  let s := continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2
  apply s.injective
  change continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2 _ =
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2 _
  rw [scalar_idelePlaceBrauerEval, continuousUnitCohomologyScalarAddEquiv_brauerMapAlong, ← hy,
    numberFieldUnitCohomologyAddEquiv_scalar_apply]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f 2)
    (finiteIdeleDiag_comp_toLocalCochains p v)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun f => f.hom y) h

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.absoluteBrauerDiagonal_apply
