import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerDegree
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicRootDepth
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLengthInvariant
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.DyadicCompositumIndex

/-! The dyadic base conditions record its degree, conductor and Selmer comparison. -/

open NumberField UpperTheory.V UpperTheory.V.Tower UpperTheory.V.Two
open UpperTheory.V.LDataCardLeFinrank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace UpperTheory.V.Win

def TwoBase (M : AbF) (q d : ℕ) (L : Type) [Field L] [NumberField L] : Prop :=
  HasMuQ 2 L ∧ Module.finrank ℚ L ≤ 8 * M.deg ∧
    Nonempty (L →ₐ[ℚ] CyclotomicField (4 * M.m * q * d) ℚ) ∧
    ∀ e : ℕ, 2 ≤ e → ∀ (E : Type) [Field E] [NumberField E], IsCompField M e q d E →
      ∃ (m : ℕ) (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁),
        IsLayer 2 m L L₁ ∧ m ≤ e + 2 ∧ ∀ k : ℕ, 1 ≤ k → shaInv E 2 k ≤ 1 + shaInv L₁ 2 k

end UpperTheory.V.Win
