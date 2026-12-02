import Mathlib.NumberTheory.NumberField.ClassNumber
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerPowerDetectionStatements

/-! The size bound for equivariant divisor functionals from a finite weighted-norm class bound. -/

open NumberField NumberField.InfinitePlace

namespace UpperTheory.V.ZK

noncomputable def gens (L : Type) [Field L] [NumberField L] : ℕ := 2 * Module.finrank ℚ L + Nat.log 2 (classNumber L) + 2

def SCount : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F], IsTotallyComplex L →
    ∀ (l c ν E b B : ℕ) [Fact l.Prime] (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F), Lay l c ν ζ γ → 1 ≤ E →
      Few γ ((1 + l ^ c) ^ E) (l ^ b) (l ^ ν) B →
        Finite (EqHom γ ((1 + l ^ c) ^ E) (l ^ ν)) ∧
          Nat.card (EqHom γ ((1 + l ^ c) ^ E) (l ^ ν)) * (l ^ ν) ^ nrComplexPlaces L ≤
            B * l ^ ((b + E.factorization l) * gens L + c + E.factorization l)

end UpperTheory.V.ZK
