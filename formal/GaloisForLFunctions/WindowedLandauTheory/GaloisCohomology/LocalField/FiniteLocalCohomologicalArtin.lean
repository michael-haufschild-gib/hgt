import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCharacterUnitSymbol

/-! The character values of the local carry invariant determine an
automorphism of each finite abelian local extension. -/

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]

variable (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]

theorem localCharacterUnitSymbol_ofLE {E' : IntermediateField F Ω} [FiniteDimensional F E']
    [Normal F E'] (h : E ≤ E') (χ : Additive Gal(E/F) →+ QZ) (a : Additive Fˣ) :
    localCharacterUnitSymbol F Ω E' (χ.comp (galRestrictOfLE h).toAdditive) a =
      localCharacterUnitSymbol F Ω E χ a := by
  letI : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq' rfl
  let y := relativeCharacterUnitCup F E χ a
  let z := relativeCharacterUnitCup F E' (χ.comp (galRestrictOfLE h).toAdditive) a
  let f := (brauerInflation E').hom
  change brauerInv F Ω (f z) = brauerInv F Ω ((brauerInflation E).hom y)
  have hpair : (unitsInflationOfLE h 2).hom y = z :=
    unitsInflationTower_relativeCharacterUnitCup F E E' χ a
  have heq : f z = (brauerInflation E).hom y :=
    (congrArg (fun a => f a) hpair.symm).trans (brauerInflation_unitsInflationOfLE F Ω h y)
  exact congrArg (brauerInv F Ω) heq

variable [IsMulCommutative Gal(E/F)]

local instance : CommGroup Gal(E/F) :=
  { (inferInstance : Group Gal(E/F)) with mul_comm := IsMulCommutative.is_comm.comm }

private noncomputable def unitCharacterPairing :
    Additive Fˣ →+ ((Additive Gal(E/F) →+ QZ) →+ QZ) where
  toFun a := localUnitCharacterSymbol F Ω E a.toMul
  map_zero' := AddMonoidHom.ext fun χ => (localCharacterUnitSymbol F Ω E χ).map_zero
  map_add' a b := AddMonoidHom.ext fun χ => (localCharacterUnitSymbol F Ω E χ).map_add a b

noncomputable def localCohomologicalArtin : Fˣ →* Gal(E/F) :=
  (((AddEquiv.ofBijective QZ.doubleDualEval QZ.doubleDualEval_bijective).symm.toAddMonoidHom).comp
    (unitCharacterPairing F Ω E)).toMultiplicative

theorem localCohomologicalArtin_character (χ : Additive Gal(E/F) →+ QZ) (a : Fˣ) :
    χ (Additive.ofMul (localCohomologicalArtin F Ω E a)) =
      localCharacterUnitSymbol F Ω E χ (Additive.ofMul a) :=
  DFunLike.congr_fun ((AddEquiv.ofBijective QZ.doubleDualEval QZ.doubleDualEval_bijective).apply_symm_apply
    (unitCharacterPairing F Ω E (Additive.ofMul a))) χ

theorem galRestrictOfLE_localCohomologicalArtin
    {E' : IntermediateField F Ω} [FiniteDimensional F E'] [Normal F E'] [IsMulCommutative Gal(E'/F)]
    (h : E ≤ E') (a : Fˣ) :
    galRestrictOfLE h (localCohomologicalArtin F Ω E' a) = localCohomologicalArtin F Ω E a := by
  apply Additive.ofMul.injective
  apply (QZ.doubleDualEval_bijective (A := Additive Gal(E/F))).1
  ext χ
  change (χ.comp (galRestrictOfLE h).toAdditive) (Additive.ofMul (localCohomologicalArtin F Ω E' a)) =
    χ (Additive.ofMul (localCohomologicalArtin F Ω E a))
  rw [localCohomologicalArtin_character, localCohomologicalArtin_character,
    localCharacterUnitSymbol_ofLE]

theorem localCohomologicalArtin_eq_zpow_frobenius_of_unramifiedLevel
    (n : ℕ+) (hE : E = unramifiedLevel F Ω n) (he : ramificationIndex F E = 1) (a : Fˣ) :
    localCohomologicalArtin F Ω E a = frobenius F E he ^ ord (a : F) := by
  subst E
  apply Additive.ofMul.injective
  apply (QZ.doubleDualEval_bijective (A := Additive Gal(unramifiedLevel F Ω n/F))).1
  ext χ
  change χ (Additive.ofMul (localCohomologicalArtin F Ω (unramifiedLevel F Ω n) a)) =
    χ (Additive.ofMul (frobenius F (unramifiedLevel F Ω n) he ^ ord (a : F)))
  rw [localCohomologicalArtin_character, localCharacterUnitSymbol_unramifiedLevel, ofMul_zpow,
    map_zsmul]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.localCharacterUnitSymbol_ofLE
#print axioms GroundTheory.ProfCoh.localCohomologicalArtin_character
#print axioms GroundTheory.ProfCoh.galRestrictOfLE_localCohomologicalArtin

#print axioms GroundTheory.ProfCoh.localCohomologicalArtin_eq_zpow_frobenius_of_unramifiedLevel
