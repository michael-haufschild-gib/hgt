import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationInjective

/-! Relative Galois cohomology of field units has exact inflation and restriction in degree two. -/

namespace GroundTheory.ProfCoh

open CategoryTheory CategoryTheory.Limits

universe u

section Tower

theorem additive_units_ext {M : Type u} [Field M] {x y : Additive Mˣ}
    (h : ((Additive.toMul x : Mˣ) : M) = ((Additive.toMul y : Mˣ) : M)) : x = y :=
  Additive.toMul.injective (Units.ext h)

variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]

def galRestrictScalars : Gal(M/F) →* Gal(M/K) where
  toFun σ := σ.restrictScalars K
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem galRestrictScalars_apply (σ : Gal(M/F)) (x : M) : galRestrictScalars K F M σ x = σ x :=
  rfl

theorem galRestrictScalars_injective : Function.Injective (galRestrictScalars K F M) :=
  fun _ _ h => AlgEquiv.ext fun x => DFunLike.congr_fun h x

def unitsResScalarsHom :
    Rep.res (galRestrictScalars K F M) (galUnits.{u} K M) ⟶ galUnits.{u} F M :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

noncomputable def unitsRes (n : ℕ) :
    groupCohomology (galUnits.{u} K M) n ⟶ groupCohomology (galUnits.{u} F M) n :=
  groupCohomology.map (galRestrictScalars K F M) (unitsResScalarsHom K F M) n

variable [Normal K F]

noncomputable abbrev unitsInclHom :=
  unitsTowerHom K F M

noncomputable abbrev unitsInfl :=
  unitsInflationTower K F M

noncomputable abbrev galFixing : Subgroup Gal(M/K) :=
  (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) F).ker

noncomputable abbrev galFixingEquiv : Gal(M/F) ≃* galFixing K F M :=
  galTowerKerEquiv K F M

noncomputable def galFixingCohomologyIso (n : ℕ) :
    groupCohomology (galUnits.{u} F M) n ≅
      groupCohomology (Rep.res (galFixing K F M).subtype (galUnits.{u} K M)) n :=
  groupCohomology.mapIso (galFixingEquiv K F M) (LinearEquiv.refl _ _)
    (fun _ => LinearMap.ext fun _ => rfl) n

theorem unitsRes_eq (n : ℕ) :
    unitsRes K F M n = GroundTheory.GroupCoh.restriction (galUnits.{u} K M) (galFixing K F M) n ≫
      (galFixingCohomologyIso K F M n).inv := by
  have hinv : (galFixingCohomologyIso K F M n).inv = groupCohomology.map
      (galFixingEquiv K F M : Gal(M/F) →* galFixing K F M)
      (Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩ : Rep.res (galFixingEquiv K F M : Gal(M/F) →* _)
        (Rep.res (galFixing K F M).subtype (galUnits.{u} K M)) ⟶ galUnits.{u} F M) n := rfl
  rw [hinv, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext σ x
    rfl
  · rfl

variable [FiniteDimensional K M] [IsGalois K M]

theorem unitsInfl_two_injective : Function.Injective (unitsInfl K F M 2).hom :=
  unitsInflationTower_two_injective K F M

theorem range_unitsInfl_two_eq_ker_unitsRes :
    LinearMap.range (unitsInfl K F M 2).hom = LinearMap.ker (unitsRes K F M 2).hom := by
  obtain ⟨e, he⟩ := exists_cohomologyIso_comp_inflation
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) F)
    (AlgEquiv.restrictNormalHom_surjective M)
    (unitsTowerHom K F M) (unitsTowerHom_injective K F M)
    (exists_unitsTowerHom_eq K F M) 2
  have hsurj : Function.Surjective e.hom.hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hinj : Function.Injective (galFixingCohomologyIso K F M 2).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  change LinearMap.range (groupCohomology.map _ (unitsTowerHom K F M) 2).hom = _
  rw [he, unitsRes_eq, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.2 hsurj, Submodule.map_top, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.2 hinj, Submodule.comap_bot]
  exact GroundTheory.GroupCoh.range_inflation_two_eq_ker_restriction
    (isZero_groupCohomology_one_ker_galUnits K F M)

end Tower

section Count

variable (K E F M : Type u) [Field K] [Field E] [Field F] [Field M] [Algebra K E] [Algebra K F]
  [Algebra K M] [Algebra E M] [Algebra F M] [IsScalarTower K E M] [IsScalarTower K F M]
  [Normal K E] [Normal K F] [FiniteDimensional K M] [IsGalois K M]

theorem natCard_le_of_unitsInfl_comp_unitsRes_eq_zero
    (h : unitsInfl K E M 2 ≫ unitsRes K F M 2 = 0)
    [Finite (groupCohomology (galUnits.{u} K F) 2)] :
    Nat.card (groupCohomology (galUnits.{u} K E) 2) ≤
      Nat.card (groupCohomology (galUnits.{u} K F) 2) := by
  have hmem : ∀ y, (unitsInfl K E M 2).hom y ∈ LinearMap.range (unitsInfl K F M 2).hom := by
    intro y
    rw [range_unitsInfl_two_eq_ker_unitsRes, LinearMap.mem_ker]
    exact congrArg (fun φ => φ.hom y) h
  choose g hg using hmem
  refine Nat.card_le_card_of_injective g fun y y' hyy' => ?_
  apply unitsInfl_two_injective K E M
  rw [← hg y, ← hg y', hyy']

end Count

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.range_unitsInfl_two_eq_ker_unitsRes
