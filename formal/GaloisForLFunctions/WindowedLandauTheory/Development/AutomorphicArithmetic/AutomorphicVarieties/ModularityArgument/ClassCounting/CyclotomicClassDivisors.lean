import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.DeterminantConstrainedLatticeEquivalence
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclicBarDeterminantEvaluation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclicBarRelations
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.FiniteSlopeProjection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.BarReductionSemiring

/-! Cyclotomic automorphisms act on divisors, and the class-counting cycle records a weighted norm. -/

noncomputable section

open NumberField IsDedekindDomain

namespace UpperTheory.V.ZK

section Arith

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]

def actP (σ : F ≃ₐ[L] F) (P : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 F) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) P

def actU (σ : F ≃ₐ[L] F) : Fˣ →* Fˣ := Units.map (σ : F →* F)

structure Lay (l c ν : ℕ) (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F) : Prop where
  gal : IsGalois L F
  prim : IsPrimitiveRoot ζ (l ^ ν)
  gen : ∀ σ : F ≃ₐ[L] F, σ ∈ Subgroup.zpowers γ
  act : γ ((ζ : 𝓞 F) : F) = ((ζ : 𝓞 F) : F) ^ (1 + l ^ c)
  ord : orderOf γ = l ^ (ν - c)
  c_pos : 1 ≤ c
  c_two : l = 2 → 2 ≤ c
  c_le : c ≤ ν

def DivDel (γ : F ≃ₐ[L] F) (a : ℕ) (α : Fˣ) (𝔡 : HeightOneSpectrum (𝓞 F) →₀ ℤ) : Prop :=
  ∀ P, ordP P α = 𝔡 (actP γ P) - (a : ℤ) * 𝔡 P

def nrm (γ : F ≃ₐ[L] F) (a : ℕ) (α : Fˣ) : Fˣ := ∏ j ∈ Finset.range (orderOf γ), actU (γ ^ j) α ^ a ^ j

def Res {k : Type} [Field k] (r : 𝓞 F →+* k) (α : Fˣ) (u : kˣ) : Prop :=
  ∃ a b : 𝓞 F, r b ≠ 0 ∧ (α : F) * b = a ∧ r a = u * r b

def EqHom (γ : F ≃ₐ[L] F) (a q : ℕ) : Set (HeightOneSpectrum (𝓞 F) → ZMod q) :=
  {φ | (∀ α : Fˣ, ∑ᶠ P, (ordP P α : ZMod q) * φ P = 0) ∧ ∀ P, φ (actP γ⁻¹ P) = (a : ZMod q) * φ P}

def pe (κ M e : ℕ) : ℤ := ∏ j ∈ (Finset.range M).erase e, ((κ : ℤ) ^ e - (κ : ℤ) ^ j)

end Arith

def SClass : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (l c ν e : ℕ) [Fact l.Prime]
    (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F) (h : Lay l c ν ζ γ), 2 * e + 3 < l ^ c →
    ∀ (α : Fˣ) (𝔡 : HeightOneSpectrum (𝓞 F) →₀ ℤ), DivDel γ ((1 + l ^ c) ^ (e + 1)) α 𝔡 →
      ∃ (N : ℕ) (y : Ch (ZMod (l ^ ν)) (GL (Fin N) (𝓞 L)) (2 * e + 1 + 1 + 1)) (b : 𝓞 F), Cyc y ∧ b ≠ 0 ∧
        ∀ (k : Type) [Field k] [Finite k] (r : 𝓞 F →+* k), Function.Surjective (r.comp (algebraMap (𝓞 L) (𝓞 F))) →
          r b ≠ 0 → ∀ (hζ : Units.map (r : 𝓞 F →* k) ζ ^ l ^ ν = 1) (v : kˣ →* Cq (l ^ ν))
            (θ : Fam k (ZMod (l ^ ν)) (2 * e + 1 + 1 + 1)), IsAdd θ → HasVal (l ^ ν) e _ hζ v θ →
            ∃ u : kˣ, Res r (nrm γ ((1 + l ^ c) ^ (e + 1)) α) u ∧
              θ (Fin N → k) (cm _ (red (r.comp (algebraMap (𝓞 L) (𝓞 F))) N) _ y) =
                (pe (1 + l ^ c) (2 * e + 3) (e + 1) : ZMod (l ^ ν)) * Multiplicative.toAdd (v u)

def SClassOf : Prop := SChain → SPrism → SPrismMul → SZc → SRel → SEta → SStein → SClass

end UpperTheory.V.ZK
