import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleCohomologyDecomposition
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceBrauerCoordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleCohomologyLimit
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FilteredDirectSumCohomology

/-! Absolute degree-two idele cohomology is the direct sum of the local
Brauer groups. The isomorphism agrees with the finite-level projections. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits GroundTheory.Global
open scoped DirectSum

variable (K : FiniteSubfield)

private abbrev degreeTwoIdeleLevels :=
  ideleLevelCochains K ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2

private abbrev degreeTwoPlaceLevels (p : GLevel K) (v : IdelePlace K.1) : Type :=
  cohomology (idelePlaceRep K.1 p.1.1 v) 2

private abbrev brauerPlaceValues (v : IdelePlace K.1) : Type :=
  idelePlaceBrauerGroup v

private abbrev degreeTwoDecomposition (p : GLevel K) :
    (degreeTwoIdeleLevels K).obj p ≃+ ⨁ v : IdelePlace K.1, degreeTwoPlaceLevels K p v :=
  finiteIdeleCohomologyDecomposition K.1 p.1.1 2

private abbrev degreeTwoPlaceTransition {p q : GLevel K} (f : p ⟶ q) (v : IdelePlace K.1) :
    degreeTwoPlaceLevels K p v →+ degreeTwoPlaceLevels K q v :=
  (HomologicalComplex.homologyMap (idelePlaceLevelCochainsMap (leOfHom f) v) 2).hom.toAddMonoidHom

private theorem degreeTwoIdeleLevels_coordinates {p q : GLevel K} (f : p ⟶ q)
    (v : IdelePlace K.1) (x : (degreeTwoIdeleLevels K).obj p) :
    finiteIdeleCohomologyDecomposition K.1 q.1.1 2 (((degreeTwoIdeleLevels K).map f).hom x) v =
      degreeTwoPlaceTransition K f v (finiteIdeleCohomologyDecomposition K.1 p.1.1 2 x v) := by
  rw [finiteIdeleCohomologyDecomposition_apply, finiteIdeleCohomologyDecomposition_apply]
  have h := congrArg (fun g => HomologicalComplex.homologyMap g 2) (idelePlaceProj_map_comp (leOfHom f) v)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun g => g.hom x) h.symm

private theorem degreeTwoPlace_transition_eval {p q : GLevel K} (f : p ⟶ q)
    (v : IdelePlace K.1) (y : degreeTwoPlaceLevels K p v) :
    idelePlaceBrauerEval q v (degreeTwoPlaceTransition K f v y) = idelePlaceBrauerEval p v y :=
  idelePlaceBrauerEval_transition (leOfHom f) v y

private def ideleBrauerCocone : Cocone (degreeTwoIdeleLevels K) :=
  filteredDirectSumCocone (ι := IdelePlace K.1) (degreeTwoIdeleLevels K)
    (degreeTwoPlaceLevels K) (brauerPlaceValues K) (degreeTwoDecomposition K)
    (fun f v => degreeTwoPlaceTransition K f v) (fun p v => idelePlaceBrauerEval p v)
    (degreeTwoIdeleLevels_coordinates K) (degreeTwoPlace_transition_eval K)

private theorem degreeTwoPlaceTransition_comp {p q r : GLevel K} (f : p ⟶ q) (g : q ⟶ r)
    (v : IdelePlace K.1) (x : degreeTwoPlaceLevels K p v) :
    degreeTwoPlaceTransition K (f ≫ g) v x =
      degreeTwoPlaceTransition K g v (degreeTwoPlaceTransition K f v x) := by
  apply idelePlaceBrauerEval_injective r v
  rw [degreeTwoPlace_transition_eval, degreeTwoPlace_transition_eval, degreeTwoPlace_transition_eval]

private def isColimit_ideleBrauerCocone : IsColimit (ideleBrauerCocone K) :=
  isColimit_filteredDirectSumCocone (ι := IdelePlace K.1) (degreeTwoIdeleLevels K)
    (degreeTwoPlaceLevels K) (brauerPlaceValues K) (degreeTwoDecomposition K)
    (fun f v => degreeTwoPlaceTransition K f v) (fun p v => idelePlaceBrauerEval p v)
    (degreeTwoIdeleLevels_coordinates K) (degreeTwoPlace_transition_eval K)
    (degreeTwoPlaceTransition_comp K) (fun v z => exists_idelePlaceBrauerEval_eq v z)
    (fun p v x hx => by
      have hz : x = 0 := idelePlaceBrauerEval_injective p v (hx.trans (map_zero _).symm)
      refine ⟨p, 𝟙 p, ?_⟩
      rw [hz, map_zero])

def absoluteIdeleBrauerIso : cohomology (ideleLimitRep K) 2 ≅
    ModuleCat.of ℤ (⨁ v : IdelePlace K.1, idelePlaceBrauerGroup v) :=
  (isColimit_ideleLevelCohomology K 2).coconePointUniqueUpToIso (isColimit_ideleBrauerCocone K)

theorem absoluteIdeleBrauerIso_levelInfl (p : GLevel K)
    (x : cohomology (finiteIdeleRep K.1 p.1.1) 2) (v : IdelePlace K.1) :
    (show ⨁ w : IdelePlace K.1, idelePlaceBrauerGroup w from
      (absoluteIdeleBrauerIso K).hom.hom ((ideleLevelInfl p 2).hom x)) v =
        idelePlaceBrauerEval p v ((cohomologyMap (idelePlaceProj K.1 p.1.1 v) 2).hom x) := by
  have h : ideleLevelInfl p 2 ≫ (absoluteIdeleBrauerIso K).hom = (ideleBrauerCocone K).ι.app p :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimit_ideleLevelCohomology K 2) (isColimit_ideleBrauerCocone K) p
  have hx := congrArg (fun g : (degreeTwoIdeleLevels K).obj p ⟶ (ideleBrauerCocone K).pt =>
    let y : ⨁ w : IdelePlace K.1, idelePlaceBrauerGroup w := g.hom x
    y v) h
  refine hx.trans ?_
  change idelePlaceBrauerEval p v (finiteIdeleCohomologyDecomposition K.1 p.1.1 2 x v) = _
  rw [finiteIdeleCohomologyDecomposition_apply]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.absoluteIdeleBrauerIso
#print axioms GroundTheory.ProfCoh.absoluteIdeleBrauerIso_levelInfl
