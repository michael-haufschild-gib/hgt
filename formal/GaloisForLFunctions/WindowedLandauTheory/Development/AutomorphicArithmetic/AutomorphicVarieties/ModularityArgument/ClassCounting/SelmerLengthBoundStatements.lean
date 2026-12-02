import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerOrderCountStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.IntegralGeneralLinearHomology
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.WindowExponents
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLengthInvariant
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerCyclotomicLayerGenerators

/-! The Selmer length bound combines a finite class comparison, a cyclotomic layer, and torsion cardinalities. -/

open NumberField NumberField.InfinitePlace UpperTheory.V UpperTheory.V.Tower

namespace UpperTheory.V.ZK

def SSha : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ (l c E B : ℕ) [Fact l.Prime], TopRoot l c L → 1 ≤ E →
    (∀ (F : Type) [Field F] [NumberField F] [Algebra L F] (ν : ℕ) (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F), Lay l c ν ζ γ →
      Finite (EqHom γ ((1 + l ^ c) ^ E) (l ^ ν)) ∧ Nat.card (EqHom γ ((1 + l ^ c) ^ E) (l ^ ν)) ≤ B) →
    ∃ s : ℕ, LDataCardLeFinrank.shaInv L l E = s ∧ l ^ s ≤ B

def SLayer : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (l E : ℕ) [Fact l.Prime], HasMuQ l L → 1 ≤ E →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (c d : ℕ), IsTotallyComplex L' ∧ TopRoot l c L' ∧
      2 * E + 1 < l ^ c ∧ 2 * E + 1 < nrComplexPlaces L' ∧ Module.finrank ℚ L' = d * Module.finrank ℚ L ∧
      d ≤ (Module.finrank ℚ L + 1) * (4 * E + 4) ∧ l ^ c ≤ 2 * Module.finrank ℚ L' ∧
      (discr L').natAbs ≤ (discr L).natAbs ^ d * (l ^ c) ^ Module.finrank ℚ L' ∧
      LDataCardLeFinrank.shaInv L l E ≤ LDataCardLeFinrank.shaInv L' l E

def STors : Prop :=
  ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ E : ℕ, 1 ≤ E → ∀ m : ℕ, m ≤ 2 * E + 1 →
    Real.log (tc L (4 * E + 6) m) ≤ kBound C E (Module.finrank ℚ L) (discr L).natAbs

def ShaK (C : ℝ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L], IsTotallyComplex L → HasMuQ l L → ∀ E : ℕ, 1 ≤ E →
    ∃ s : ℕ, LDataCardLeFinrank.shaInv L l E = s ∧ s * Real.log l ≤ kBound C E (Module.finrank ℚ L) (discr L).natAbs

def SNum : Prop := SFew → SCount → SSha → SLayer → STors → ∃ C, ShaK C

end UpperTheory.V.ZK
