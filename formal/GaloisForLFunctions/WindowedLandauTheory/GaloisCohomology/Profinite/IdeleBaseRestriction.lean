import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleCohomologyLimit
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdelePlaceBaseRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ClassFormationInvariants
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness

/-! Restriction of absolute idele and idele-class cohomology to a
larger base is ordinary restriction at a common finite normal level. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global GroundTheory.Global.FiniteSubfield GlobalTheory.Reciprocity

variable {K E : FiniteSubfield} (h : K ≤ E)

abbrev baseFixingInclusion : E.1.fixingSubgroup →* K.1.fixingSubgroup :=
  Subgroup.inclusion (IntermediateField.fixingSubgroup_le h)

abbrev numberFieldIdeleRes (n : ℕ) :
    cohomology (ideleLimitRep K) n ⟶ cohomology (ideleLimitRep E) n :=
  cohomologyResLE IdeleLimit.rep (IntermediateField.fixingSubgroup_le h) n

abbrev numberFieldIdeleClassRes (n : ℕ) :
    cohomology (classLimitRep K) n ⟶ cohomology (classLimitRep E) n :=
  cohomologyResLE classRep (IntermediateField.fixingSubgroup_le h) n

abbrev levelOverLargerBase (p : GLevel K) (hp : E ≤ p.1) : GLevel E :=
  ⟨p.1, hp, p.2.2⟩

section FiniteLevel

variable [hKE : Fact (K ≤ E)] (p : GLevel K) [hEp : Fact (E ≤ p.1)]

local instance : IsScalarTower K.1 E.1 p.1.1 := .of_algebraMap_eq fun _ => rfl

abbrev levelBaseRestriction : Gal(p.1.1/E.1) →* Gal(p.1.1/K.1) :=
  galRestrictScalars K.1 E.1 p.1.1

private theorem restrictHom_comp_baseFixingInclusion :
    (restrictHom (F := K) (E := p.1)).comp (baseFixingInclusion hKE.out) =
      (levelBaseRestriction (E := E) p).comp (restrictHom (F := E) (E := p.1)) := by
  ext g x
  exact (coe_restrictHom_apply (F := K) (E := p.1) (baseFixingInclusion hKE.out g) x).trans
    (coe_restrictHom_apply (F := E) (E := p.1) g x).symm

theorem continuous_levelBaseRestriction : Continuous (levelBaseRestriction (E := E) p) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional E.1 p.1.1
  exact continuous_of_discreteTopology

def finiteIdeleBaseRes : Rep.res (levelBaseRestriction (E := E) p) (finiteIdeleRep K.1 p.1.1) ⟶
    finiteIdeleRep E.1 p.1.1 :=
  finiteIdeleResScalars (K := K.1) (E := E.1) (L := p.1.1)

def finiteIdeleClassBaseRes : Rep.res (levelBaseRestriction (E := E) p) (ideleClassRep K.1 p.1.1) ⟶
    ideleClassRep E.1 p.1.1 :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

theorem ideleLevelCochainsInfl_comp_baseRes :
    ideleLevelCochainsInfl p ≫
      cochainsMapAlong (baseFixingInclusion hKE.out) (continuous_subgroup_inclusion _)
        (resResHom IdeleLimit.rep (IntermediateField.fixingSubgroup_le hKE.out)) =
    cochainsMapAlong (levelBaseRestriction (E := E) p) (continuous_levelBaseRestriction (E := E) p)
        (finiteIdeleBaseRes (E := E) p) ≫ ideleLevelCochainsInfl (levelOverLargerBase p hEp.out) := by
  unfold ideleLevelCochainsInfl
  rw [← cochainsMapAlong_comp, ← cochainsMapAlong_comp]
  exact cochainsMapAlong_congr _ _ _ _ (restrictHom_comp_baseFixingInclusion (E := E) p) (fun _ => rfl)

theorem ideleLevelInfl_comp_numberFieldIdeleRes (n : ℕ) :
    ideleLevelInfl p n ≫ numberFieldIdeleRes hKE.out n =
      cohomologyMapAlong (levelBaseRestriction (E := E) p) (continuous_levelBaseRestriction (E := E) p)
        (finiteIdeleBaseRes (E := E) p) n ≫ ideleLevelInfl (levelOverLargerBase p hEp.out) n := by
  have hc := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (ideleLevelCochainsInfl_comp_baseRes (E := E) p)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  exact hc

theorem classLevelInfl_comp_numberFieldIdeleClassRes (n : ℕ) :
    classLevelInfl K p.1 n ≫ numberFieldIdeleClassRes hKE.out n =
      cohomologyMapAlong (levelBaseRestriction (E := E) p) (continuous_levelBaseRestriction (E := E) p)
        (finiteIdeleClassBaseRes (E := E) p) n ≫ classLevelInfl E p.1 n := by
  unfold classLevelInfl numberFieldIdeleClassRes cohomologyResLE
  rw [← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (restrictHom_comp_baseFixingInclusion (E := E) p) (fun _ => rfl) n

end FiniteLevel

theorem exists_ideleLevelInfl_eq_above (n : ℕ) (x : cohomology (ideleLimitRep K) n) :
    ∃ (q : GLevel K) (_ : E ≤ q.1) (y : cohomology (finiteIdeleRep K.1 q.1.1) n),
      (ideleLevelInfl q n).hom y = x := by
  obtain ⟨p, y, rfl⟩ := exists_ideleLevelInfl_eq n x
  obtain ⟨p', hp'⟩ := GLevel.exists_le (K := K) E
  obtain ⟨q, hpq, hp'q⟩ := GLevel.exists_ge p p'
  have hEq := hp'.trans (show p'.1 ≤ q.1 from hp'q)
  refine ⟨q, hEq, (HomologicalComplex.homologyMap (ideleLevelCochainsMap hpq) n).hom y, ?_⟩
  have hc := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (ideleLevelCochainsMap_comp_ideleLevelCochainsInfl hpq)
  rw [HomologicalComplex.homologyMap_comp] at hc
  exact congrArg (fun f => f.hom y) hc

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.ideleLevelCochainsInfl_comp_baseRes
#print axioms GroundTheory.ProfCoh.classLevelInfl_comp_numberFieldIdeleClassRes
