import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleClassLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyGroupEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InjectiveCochainPullback
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteGaloisCochainFactorization

/-! Scalar extension gives a compatible, injective system of finite-level
idele cochains whose union is the absolute cochain complex. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IntermediateField GroundTheory.Global
open GlobalTheory.Reciprocity FiniteSubfield

noncomputable section

variable {K : FiniteSubfield}

instance isDiscreteRep_ideleLimitRep : IsDiscreteRep (ideleLimitRep K) :=
  isDiscreteRep_res_subtype IdeleLimit.rep K.1.fixingSubgroup

def ideleLevelInclusion (p : GLevel K) :
    Rep.res (restrictHom (F := K) (E := p.1)) (finiteIdeleRep K.1 p.1.1) ⟶ ideleLimitRep K :=
  Rep.ofHom ⟨(IdeleLimit.of p.1).toAdditive.toIntLinearMap, fun g => LinearMap.ext fun x => by
    change Additive (IdeleGroup p.1.1) at x
    apply congrArg Additive.ofMul
    change IdeleLimit.of p.1 ((restrictHom (E := p.1) g) • (x.toMul : IdeleGroup p.1.1)) =
      (g : Gal(AlgebraicClosure ℚ/ℚ)) • IdeleLimit.of p.1 x.toMul
    rw [IdeleLimit.smul_of]
    exact (IdeleLimit.of_ideleEquiv_congr (mapEquiv g.val p.1)
      (restrictHom (E := p.1) g).toRingEquiv
      (fun y => (coe_restrictHom_apply g y).symm) x.toMul).symm⟩

abbrev ideleLevelCochainsInfl (p : GLevel K) :
    cochainsComplex (finiteIdeleRep K.1 p.1.1) ⟶ cochainsComplex (ideleLimitRep K) :=
  cochainsMapAlong restrictHom continuous_restrictHom (ideleLevelInclusion p)

theorem ideleLevelCochainsInfl_injective (p : GLevel K) (m : ℕ) :
    Function.Injective ((ideleLevelCochainsInfl p).f m).hom :=
  cochainsMapAlong_f_injective _ _ _ restrictHom_surjective
    (fun _ _ h => congrArg Additive.ofMul (IdeleLimit.of_injective p.1 (congrArg Additive.toMul h))) m

def ideleLevelExtension {p q : GLevel K} (h : p ≤ q) :
    letI : Fact (p.1 ≤ q.1) := ⟨h⟩
    Rep.res (levelRestrict K p.1 q.1) (finiteIdeleRep K.1 p.1.1) ⟶ finiteIdeleRep K.1 q.1.1 := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  exact Rep.ofHom ⟨(IdeleLimit.ideleMap h).toAdditive.toIntLinearMap, fun τ => LinearMap.ext fun x => by
    apply congrArg Additive.ofMul
    exact (IdeleGroup.equivOfRingEquiv_extension (levelRestrict K p.1 q.1 τ).toRingEquiv
      τ.toRingEquiv (fun y => coe_levelRestrict_apply τ y) x.toMul).symm⟩

abbrev ideleLevelCochainsMap {p q : GLevel K} (h : p ≤ q) :
    cochainsComplex (finiteIdeleRep K.1 p.1.1) ⟶ cochainsComplex (finiteIdeleRep K.1 q.1.1) :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  cochainsMapAlong (levelRestrict K p.1 q.1) continuous_levelRestrict (ideleLevelExtension h)

theorem ideleLevelCochainsMap_comp_ideleLevelCochainsInfl {p q : GLevel K} (h : p ≤ q) :
    ideleLevelCochainsMap h ≫ ideleLevelCochainsInfl q = ideleLevelCochainsInfl p := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  unfold ideleLevelCochainsMap ideleLevelCochainsInfl
  rw [← cochainsMapAlong_comp]
  refine cochainsMapAlong_congr _ _ _ _ (MonoidHom.ext fun g => levelRestrict_restrictHom g) ?_
  intro x
  exact congrArg Additive.ofMul (IdeleLimit.of_ideleMap h x.toMul)

theorem ideleLevelCochainsInfl_comp_toClass (p : GLevel K) :
    ideleLevelCochainsInfl p ≫ cochainsMap (show ideleLimitRep K ⟶ classLimitRep K from (idelesShortComplexRes K).g) =
      cochainsMap (finiteIdeleClassMor K.1 p.1.1) ≫ classLevelCochainsInfl p := by
  ext m x : 3
  apply Subtype.ext
  funext g
  exact congrArg Additive.ofMul (IdeleLimit.toClassLimit_of p.1
    ((x.1 fun i => restrictHom (E := p.1) (g i)).toMul))

theorem exists_ideleLevelCochains_eq (m : ℕ) (x : (cochainsComplex (ideleLimitRep K)).X m) :
    ∃ (p : GLevel K) (y : (cochainsComplex (finiteIdeleRep K.1 p.1.1)).X m),
      ((ideleLevelCochainsInfl p).f m).hom y = x := by
  let f := ((cochainsComplexι (ideleLimitRep K)).f m).hom x
  have hf : IsLocallyConstant f := (show locallyConstantCochains (ideleLimitRep K) m from x).2
  obtain ⟨p, g, hg⟩ := exists_finiteLevel_of_isLocallyConstant (fun p : GLevel K => IdeleGroup p.1.1)
    (fun p y => Additive.ofMul (IdeleLimit.of p.1 y))
    (fun a => by
      obtain ⟨F, z, hz⟩ := IdeleLimit.exists_of (Additive.toMul a)
      obtain ⟨p, h⟩ := GLevel.exists_le (K := K) F
      exact ⟨p, IdeleLimit.ideleMap h z, congrArg Additive.ofMul ((IdeleLimit.of_ideleMap h z).trans hz)⟩)
    (fun h z => ⟨IdeleLimit.ideleMap h z, congrArg Additive.ofMul (IdeleLimit.of_ideleMap h z)⟩)
    f hf
  letI : DiscreteTopology Gal(p.1.1/K.1) := krullTopology_discreteTopology_of_finiteDimensional K.1 p.1.1
  refine ⟨p, ⟨fun τ => Additive.ofMul (g τ), IsLocallyConstant.of_discrete _⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι (ideleLimitRep K)).f m)).1 inferInstance
  exact funext hg

end

end GroundTheory.ProfCoh
