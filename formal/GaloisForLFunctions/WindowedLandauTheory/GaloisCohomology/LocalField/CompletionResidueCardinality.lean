import GaloisForLFunctions.HTGeometry.ABHN.NumberFieldFiniteLocalField
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionReduction
import GaloisForLFunctions.WindowedLandauTheory.ConjugateSelfDual.Statement

/-! The intrinsic valuation ring of a finite completion has the original prime residue field. -/

noncomputable section

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual
open GaloisForLFunctions.HTGeometry.ABHN GlobalTheory.Reciprocity
open scoped ValuativeRel WithZero WithZeroMulInt

namespace GlobalTheory.CompanionTheory.LocalField

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

scoped instance completionValuativeRel : ValuativeRel (v.adicCompletion F) :=
  .ofValuation (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)

scoped instance completionValuationCompatible :
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).Compatible := .ofValuation _

scoped instance completionIsNonarchimedeanLocalField : IsNonarchimedeanLocalField (v.adicCompletion F) := by
  let P : HeightOneSpectrum (𝓞 F) → Prop := fun w =>
    letI := completionValuativeRel w
    IsNonarchimedeanLocalField (w.adicCompletion F)
  have hP : P (FinitePlace.mk v).maximalIdeal :=
    numberFieldAdicCompletionIsNonarchimedeanLocalField F (FinitePlace.mk v)
  change P v
  exact FinitePlace.maximalIdeal_mk v ▸ hP

theorem completionValuation_equiv :
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).IsEquiv
      (ValuativeRel.valuation (v.adicCompletion F)) := ValuativeRel.isEquiv _ _

def completionIntegerEquiv : 𝒪[v.adicCompletion F] ≃+* CompletedIntegers v where
  toFun a := ⟨a, (completionValuation_equiv v).le_one_iff_le_one.mpr a.2⟩
  invFun a := ⟨a, (completionValuation_equiv v).le_one_iff_le_one.mp a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem completion_residue_card : Nat.card 𝓀[v.adicCompletion F] = normV v :=
  Nat.card_congr (((IsLocalRing.ResidueField.mapEquiv (completionIntegerEquiv v)).trans
    (completedResidueEquiv v).symm).toEquiv)

end GlobalTheory.CompanionTheory.LocalField

end

#print axioms GlobalTheory.CompanionTheory.LocalField.completion_residue_card
