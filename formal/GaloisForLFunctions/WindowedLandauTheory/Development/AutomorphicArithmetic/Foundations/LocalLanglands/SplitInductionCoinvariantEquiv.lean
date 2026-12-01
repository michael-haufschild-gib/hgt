import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionCoinvariantInjective
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionCoinvariantIntertwining
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreSurjective

/-! Fibre integration identifies the unipotent coinvariants of split compact induction
with compact induction of the coefficient coinvariants. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup M] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V)
    (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (K : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ L : CompactOpenSubgroup f.ker, C ⊆ L.val)

private abbrev fibreEquivSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev fibreEquivSpace := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(fibreEquivSmoothSpace P ρ) :=
  Submodule.addCommGroup (fibreEquivSmoothSpace P ρ)

local instance : AddCommGroup ↥(fibreEquivSpace P ρ) :=
  Submodule.addCommGroup (fibreEquivSpace P ρ)

local notation "τ" => kernelRestrictionRepresentation
  (V := fibreEquivSpace P ρ) f (compactInduction P ρ)
local notation "β" => splitInductionFibreCoefficients P ρ f s K
local notation "I" => splitInductionCoinvariantMap P ρ f s hs hP hf hsec hPsec K cofinal

private theorem splitInductionCoinvariantMap_surjective (J : CompactOpenSubgroup M)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) : Function.Surjective I := by
  intro v
  obtain ⟨u, hu⟩ := splitInductionFibreMap_surjective P ρ f s hs hP hf hsec hPsec K cofinal J hρ v
  exact ⟨Coinvariants.mk τ u,
    (splitInductionCoinvariantMap_mk P ρ f s hs hP hf hsec hPsec K cofinal u).trans hu⟩

/-- The quotient fibre integral is an equivalence for a smooth inducing representation. -/
def splitInductionCoinvariantEquiv (J : CompactOpenSubgroup M)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) :
    Equiv (kernelCoinvariantLeviAction (V := fibreEquivSpace P ρ) f s (compactInduction P ρ))
      (compactInduction (P.comap s) β) := by
  apply (splitInductionCoinvariantIntertwiner P ρ f s hs hP hf hsec hPsec K cofinal).ofBijective
  change Function.Bijective I
  exact ⟨splitInductionCoinvariantMap_injective P ρ f s hs hP hf hsec hPsec K cofinal J hρ,
    splitInductionCoinvariantMap_surjective P ρ f s hs hP hf hsec hPsec K cofinal J hρ⟩

end Representation

#print axioms Representation.splitInductionCoinvariantEquiv
