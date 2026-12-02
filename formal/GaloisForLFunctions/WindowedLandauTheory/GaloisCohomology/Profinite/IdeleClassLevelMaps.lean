import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteIdeleCoefficientSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleGaloisModules

/-! Inflation of a finite idele-class cochain into the absolute complex
commutes with extension to larger levels and is injective. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IntermediateField GroundTheory.Global GlobalTheory.Reciprocity FiniteSubfield

local notation "ℚ̄" => AlgebraicClosure ℚ

noncomputable section

variable {K : FiniteSubfield}

section Transition

variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]

instance : IsScalarTower K.1 F.1 E.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable (K F E) in

def levelRestrict : (E.1 ≃ₐ[K.1] E.1) →* (F.1 ≃ₐ[K.1] F.1) :=
  AlgEquiv.restrictNormalHom (F := K.1) (K₁ := E.1) F.1

theorem coe_levelRestrict_apply (τ : E.1 ≃ₐ[K.1] E.1) (x : F.1) :
    algebraMap F.1 E.1 (levelRestrict K F E τ x) = τ (algebraMap F.1 E.1 x) :=
  AlgEquiv.restrictNormal_commutes τ F.1 x

theorem levelRestrict_restrictHom (g : K.1.fixingSubgroup) :
    levelRestrict K F E (restrictHom (E := E) g) = restrictHom (E := F) g := by
  ext x
  have := coe_levelRestrict_apply (K := K) (F := F) (E := E) (restrictHom (E := E) g) x
  have h2 := congrArg Subtype.val this
  exact h2

theorem continuous_levelRestrict : Continuous (levelRestrict K F E) :=
  by
    letI : DiscreteTopology (E.1 ≃ₐ[K.1] E.1) :=
      krullTopology_discreteTopology_of_finiteDimensional K.1 E.1
    exact continuous_of_discreteTopology

end Transition

section Level

variable {F : FiniteSubfield} [Fact (K ≤ F)]
  [(F.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem classSmul_of_restrictHom (g : K.1.fixingSubgroup) (c : IdeleClassGroup F.1) :
    (g : ℚ̄ ≃ₐ[ℚ] ℚ̄) • IdeleClassLimit.of F c = IdeleClassLimit.of F (restrictHom (E := F) g • c) :=
  by
    rw [IdeleClassLimit.smul_of]
    change IdeleClassLimit.of (FiniteSubfield.map g.val F)
      (IdeleClassGroup.equivOfRingEquiv (mapEquiv g.val F) c) =
      IdeleClassLimit.of F (IdeleClassGroup.equivOfRingEquiv (restrictHom (E := F) g).toRingEquiv c)
    exact of_ideleClassEquiv_congr (mapEquiv g.val F) (restrictHom (E := F) g).toRingEquiv
      (fun x => (coe_restrictHom_apply g x).symm) c

variable (K F) in

def classLevelMor :
    Rep.res (restrictHom (F := K) (E := F)) (ideleClassRep K.1 F.1) ⟶ classLimitRep K :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (IdeleClassLimit.of F)).toIntLinearMap, fun g => LinearMap.ext fun x =>
    congrArg Additive.ofMul (classSmul_of_restrictHom g x.toMul).symm⟩

@[simp]
theorem classLevelMor_hom_apply (x : Additive (IdeleClassGroup F.1)) :
    (classLevelMor K F).hom x = Additive.ofMul (IdeleClassLimit.of F x.toMul) :=
  rfl

variable (K F) in

def classLevelInfl (n : ℕ) : cohomology (ideleClassRep K.1 F.1) n ⟶ cohomology (classLimitRep K) n :=
  cohomologyMapAlong restrictHom continuous_restrictHom (classLevelMor K F) n

end Level

section Transition

variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]

theorem ideleClassMap_smul (τ : E.1 ≃ₐ[K.1] E.1) (c : IdeleClassGroup F.1) :
    ideleClassMap (Fact.out : F ≤ E) (levelRestrict K F E τ • c) =
      τ • ideleClassMap (Fact.out : F ≤ E) c := by
  exact (IdeleClassGroup.equivOfRingEquiv_extension
    (levelRestrict K F E τ).toRingEquiv τ.toRingEquiv
    (fun y => coe_levelRestrict_apply τ y) c).symm

variable (K F E) in

def classLevelMap : Rep.res (levelRestrict K F E) (ideleClassRep K.1 F.1) ⟶ ideleClassRep K.1 E.1 :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (ideleClassMap (Fact.out : F ≤ E))).toIntLinearMap,
    fun τ => LinearMap.ext fun x => congrArg Additive.ofMul (ideleClassMap_smul τ x.toMul)⟩

@[simp]
theorem classLevelMap_hom_apply (x : Additive (IdeleClassGroup F.1)) :
    (classLevelMap K F E).hom x = Additive.ofMul (ideleClassMap (Fact.out : F ≤ E) x.toMul) :=
  rfl

variable (K F E) in

def classLevelTransition (n : ℕ) :
    cohomology (ideleClassRep K.1 F.1) n ⟶ cohomology (ideleClassRep K.1 E.1) n :=
  cohomologyMapAlong (levelRestrict K F E) continuous_levelRestrict (classLevelMap K F E) n

theorem classLevelCochains_comp :
    cochainsMapAlong (levelRestrict K F E) continuous_levelRestrict (classLevelMap K F E) ≫
      cochainsMapAlong restrictHom continuous_restrictHom (classLevelMor K E) =
      cochainsMapAlong restrictHom continuous_restrictHom (classLevelMor K F) := by
  rw [← cochainsMapAlong_comp]
  ext m x : 3
  apply Subtype.ext
  funext g
  change Additive.ofMul (IdeleClassLimit.of E (ideleClassMap (Fact.out : F ≤ E)
      ((x.1 fun i => levelRestrict K F E (restrictHom (E := E) (g i))).toMul))) =
    Additive.ofMul (IdeleClassLimit.of F ((x.1 fun i => restrictHom (E := F) (g i)).toMul))
  have hfun : (fun i => levelRestrict K F E (restrictHom (E := E) (g i))) =
      fun i => restrictHom (E := F) (g i) := funext fun i => levelRestrict_restrictHom (g i)
  refine (congrArg Additive.ofMul (IdeleClassLimit.of_ideleClassMap (Fact.out : F ≤ E) _)).trans ?_
  rw [hfun]

theorem classLevelTransition_comp_classLevelInfl (n : ℕ) :
    classLevelTransition K F E n ≫ classLevelInfl K E n = classLevelInfl K F n := by
  rw [classLevelTransition, classLevelInfl, classLevelInfl]
  unfold cohomologyMapAlong
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [classLevelCochains_comp]

end Transition

section Colimit

abbrev classLevelCochainsInfl (p : GLevel K) :
    cochainsComplex (ideleClassRep K.1 p.1.1) ⟶ cochainsComplex (classLimitRep K) :=
  cochainsMapAlong restrictHom continuous_restrictHom (classLevelMor K p.1)

abbrev classLevelCochainsMap {p q : GLevel K} (h : p ≤ q) :
    cochainsComplex (ideleClassRep K.1 p.1.1) ⟶ cochainsComplex (ideleClassRep K.1 q.1.1) :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  cochainsMapAlong (levelRestrict K p.1 q.1) continuous_levelRestrict (classLevelMap K p.1 q.1)

theorem classLevelCochainsMap_comp_classLevelCochainsInfl {p q : GLevel K} (h : p ≤ q) :
    classLevelCochainsMap h ≫ classLevelCochainsInfl q = classLevelCochainsInfl p :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  classLevelCochains_comp

theorem classLevelCochains_injective (p : GLevel K) (m : ℕ) :
    Function.Injective ((classLevelCochainsInfl p).f m).hom := by
  intro y y' h
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι (ideleClassRep K.1 p.1.1)).f m)).1 inferInstance
  funext τ
  let σ : Fin m → K.1.fixingSubgroup := fun i =>
    Function.surjInv (restrictHom_surjective (F := K) (E := p.1)) (τ i)
  have hσ : (fun i => restrictHom (E := p.1) (σ i)) = τ :=
    funext fun i => Function.surjInv_eq (restrictHom_surjective (F := K) (E := p.1)) (τ i)
  have h1 := congrFun (congrArg (fun c => ((cochainsComplexι (classLimitRep K)).f m).hom c) h) σ
  simp only at h1
  change Additive.ofMul (IdeleClassLimit.of p.1 (((cochainsComplexι _).f m).hom y
      (fun i => restrictHom (E := p.1) (σ i))).toMul) =
    Additive.ofMul (IdeleClassLimit.of p.1 (((cochainsComplexι _).f m).hom y'
      (fun i => restrictHom (E := p.1) (σ i))).toMul) at h1
  rw [hσ] at h1
  exact congrArg Additive.ofMul (IdeleClassLimit.of_injective p.1 (congrArg Additive.toMul h1))

end Colimit

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.classLevelCochains_injective
