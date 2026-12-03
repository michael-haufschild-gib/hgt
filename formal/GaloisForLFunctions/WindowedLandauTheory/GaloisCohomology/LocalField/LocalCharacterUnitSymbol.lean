import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteLocalBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedGeneralCarryInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeCharacterUnitCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleDoubleDual

/-! The local invariant of an inflated character carry is additive,
and on an unramified level it evaluates arithmetic Frobenius. -/

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]

variable (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]

noncomputable def localCharacterUnitSymbol (χ : Additive Gal(E/F) →+ QZ) : Additive Fˣ →+ QZ :=
  (brauerInv F Ω).comp ((brauerInflation E).hom.toAddMonoidHom.comp
    (relativeCharacterUnitCup F E χ))

noncomputable def localUnitCharacterSymbol (a : Fˣ) : (Additive Gal(E/F) →+ QZ) →+ QZ :=
  (brauerInv F Ω).comp ((brauerInflation E).hom.toAddMonoidHom.comp
    (relativeUnitCharacterCup F E a))

theorem localCharacterUnitSymbol_unramifiedLevel (n : ℕ+)
    (χ : Additive Gal(unramifiedLevel F Ω n/F) →+ QZ) (a : Fˣ) :
    localCharacterUnitSymbol F Ω (unramifiedLevel F Ω n) χ (Additive.ofMul a) =
      ord (a : F) • χ (Additive.ofMul (frobenius F (unramifiedLevel F Ω n)
        (unramifiedLevel_ramification F Ω n))) := by
  let U := unramifiedLevel F Ω n
  letI : IsCyclic Gal(U/F) := (isUnramifiedSubextension_unramifiedLevel F Ω n).isCyclic
  letI : CommGroup Gal(U/F) := IsCyclic.commGroup
  letI : NeZero (Nat.card (Additive Gal(U/F))) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, rfl⟩ := QZ.exists_factor_zmod_card (A := Additive Gal(U/F)) χ
  change brauerInv F Ω ((brauerInflation U).hom (relativeCharacterUnitCup F U
      ((QZ.zmodToQZ (Nat.card (Additive Gal(U/F)))).comp c) (Additive.ofMul a))) =
    ord (a : F) • QZ.zmodToQZ _ (c (Additive.ofMul (frobenius F U
      (unramifiedLevel_ramification F Ω n))))
  rw [relativeCharacterUnitCup_zmod, brauerInv_brauerInflation, unramifiedLevelInv_apply]
  exact unramifiedInv_carry F U (unramifiedLevel_ramification F Ω n) c a

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.localCharacterUnitSymbol_unramifiedLevel
