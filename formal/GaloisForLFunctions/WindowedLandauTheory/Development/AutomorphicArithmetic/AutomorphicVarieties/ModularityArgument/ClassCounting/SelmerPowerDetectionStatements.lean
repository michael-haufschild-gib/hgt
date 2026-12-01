import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.IntegralGeneralLinearHomology
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicClassDivisors
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclicBarDeterminantEvaluation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.BarReductionSemiring

/-! Power detection and separation of cyclotomic residue norms for finite Selmer class counts. -/

namespace UpperTheory.V.ZK

open NumberField NumberField.InfinitePlace IsDedekindDomain

def SDetect : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (l ν : ℕ), l.Prime →
    ∀ ζ : (𝓞 F)ˣ, IsPrimitiveRoot ζ (l ^ ν) → ∀ (β : Fˣ) (b : 𝓞 F), b ≠ 0 →
      (∀ (P : HeightOneSpectrum (𝓞 F)) [P.asIdeal.IsMaximal], b ∉ P.asIdeal →
        Function.Surjective ((Ideal.Quotient.mk P.asIdeal).comp (algebraMap (𝓞 L) (𝓞 F))) →
        letI := Ideal.Quotient.field P.asIdeal
        ∃ s : (𝓞 F ⧸ P.asIdeal)ˣ, Res (Ideal.Quotient.mk P.asIdeal) β (s ^ l ^ ν)) → ∃ δ : Fˣ, β = δ ^ l ^ ν

def Few {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (γ : F ≃ₐ[L] F) (a s q B : ℕ) : Prop :=
  ∀ S : Finset Fˣ, (∀ α ∈ S, ∃ 𝔡, DivDel γ a α 𝔡) →
    (∀ α ∈ S, ∀ α' ∈ S, (∃ δ : Fˣ, nrm γ a α ^ s = nrm γ a α' ^ s * δ ^ q) → α = α') → S.card ≤ B

def SFew : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F], IsTotallyComplex L →
    ∀ (l c ν e : ℕ) [Fact l.Prime] (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F), Lay l c ν ζ γ → 2 * e + 3 < l ^ c →
      2 * e + 3 < nrComplexPlaces L →
        Few γ ((1 + l ^ c) ^ (e + 1)) (l ^ (2 * e + 2 + (2 * e + 3) * (c + (2 * e + 3)))) (l ^ ν)
          ((l ^ ν) ^ nrComplexPlaces L * tc L (4 * e + 10) (2 * e + 3) * tc L (4 * e + 10) (2 * e + 2))

def SFewOf : Prop := STheta → SPhi → SClass → SUpper → SDetect → SFew

end UpperTheory.V.ZK
