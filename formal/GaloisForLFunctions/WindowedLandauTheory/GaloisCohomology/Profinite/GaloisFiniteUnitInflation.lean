import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCochainElements
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! Restriction of automorphisms and inclusion of field units induce inflation on cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

section Brauer

variable [IsGalois K L]

noncomputable abbrev galoisBrauerGroup : ModuleCat.{u} (ULift.{u} ℤ) :=
  cohomology (galUnits.{u} K L) 2

noncomputable abbrev cohomologicalBrauerGroup (Ksep : Type u) [Field Ksep] [Algebra K Ksep]
    [IsSepClosure K Ksep] : ModuleCat.{u} (ULift.{u} ℤ) :=
  galoisBrauerGroup K Ksep

end Brauer

section Inflation

variable {K L}

noncomputable def unitsRestrictHom (E : IntermediateField K L) [Normal K E] :
    Rep.res (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E) (galUnits.{u} K E) ⟶
      galUnits.{u} K L :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Eˣ) (B := Additive Lˣ) (MonoidHom.toAdditive
    (Units.map ((algebraMap E L : E →+* L) : E →* L))), fun σ => by
    ext x
    exact AlgEquiv.restrictNormal_commutes σ E ((Additive.toMul (α := Eˣ) x : Eˣ) : E)⟩

@[simp]
theorem unitsRestrictHom_hom_apply (E : IntermediateField K L) [Normal K E]
    (x : Additive Eˣ) :
    ((Additive.toMul (α := Lˣ) ((unitsRestrictHom E).hom x) : Lˣ) : L) =
      ((Additive.toMul (α := Eˣ) x : Eˣ) : E) :=
  rfl

theorem isLocallyConstant_unitsInflation (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] {n : ℕ} (x : (Fin n → Gal(E/K)) → Additive Eˣ) :
    IsLocallyConstant fun g : Fin n → Gal(L/K) =>
      (unitsRestrictHom E).hom (x fun i => AlgEquiv.restrictNormalHom E (g i)) :=
  (IsLocallyConstant.of_discrete fun y => (unitsRestrictHom E).hom (x y)).comp_continuous
    (continuous_pi fun i =>
      (InfiniteGalois.restrictNormalHom_continuous E).comp (continuous_apply i))

variable [IsGalois K L]

noncomputable def unitsInflationCochainsX (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] (n : ℕ) :
    (inhomogeneousCochains (galUnits.{u} K E)).X n ⟶ (cochainsComplex (galUnits.{u} K L)).X n :=
  ModuleCat.ofHom <| LinearMap.codRestrict (locallyConstantCochains _ n)
    ((groupCohomology.cochainsMap (AlgEquiv.restrictNormalHom E) (unitsRestrictHom E)).f n).hom
    fun x => (mem_locallyConstantCochains _ _).2 (isLocallyConstant_unitsInflation E x)

theorem unitsInflationCochainsX_comp_ι (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] (n : ℕ) :
    unitsInflationCochainsX E n ≫ (cochainsComplexι (galUnits.{u} K L)).f n =
      (groupCohomology.cochainsMap (AlgEquiv.restrictNormalHom E) (unitsRestrictHom E)).f n :=
  rfl

noncomputable def unitsInflationCochains (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] :
    inhomogeneousCochains (galUnits.{u} K E) ⟶ cochainsComplex (galUnits.{u} K L) where
  f n := unitsInflationCochainsX E n
  comm' i j _ := by
    rw [← cancel_mono ((cochainsComplexι (galUnits.{u} K L)).f j), Category.assoc,
      Category.assoc, ← (cochainsComplexι (galUnits.{u} K L)).comm i j, ← Category.assoc,
      unitsInflationCochainsX_comp_ι, unitsInflationCochainsX_comp_ι, HomologicalComplex.Hom.comm]

theorem unitsInflationCochains_comp_cochainsComplexι (E : IntermediateField K L)
    [FiniteDimensional K E] [Normal K E] :
    unitsInflationCochains E ≫ cochainsComplexι (galUnits.{u} K L) =
      groupCohomology.cochainsMap (AlgEquiv.restrictNormalHom E) (unitsRestrictHom E) := by
  ext n : 1
  exact unitsInflationCochainsX_comp_ι E n

@[simp]
theorem unitsInflationCochains_f_hom_apply (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] (n : ℕ) (x : (Fin n → Gal(E/K)) → Additive Eˣ) (g : Fin n → Gal(L/K)) :
    ((cochainsComplexι (galUnits.{u} K L)).f n).hom (((unitsInflationCochains E).f n).hom x) g =
      (unitsRestrictHom E).hom (x fun i => AlgEquiv.restrictNormalHom E (g i)) :=
  rfl

end Inflation

section Cohomology

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

noncomputable def unitsInflation (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E]
    (n : ℕ) : groupCohomology (galUnits.{u} K E) n ⟶ cohomology (galUnits.{u} K L) n :=
  HomologicalComplex.homologyMap (unitsInflationCochains E) n

noncomputable abbrev brauerInflation (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] : groupCohomology (galUnits.{u} K E) 2 ⟶ galoisBrauerGroup K L :=
  unitsInflation E 2

end Cohomology

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unitsInflation
