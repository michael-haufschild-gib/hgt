import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionCoinvariantMap
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreKernel

/-! Uniform compact averaging identifies the kernel of fibre integration
with the kernel of the unipotent coinvariant projection. -/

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

private abbrev fibreInjectiveSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev fibreInjectiveSupport := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(fibreInjectiveSmoothSpace P ρ) :=
  Submodule.addCommGroup (fibreInjectiveSmoothSpace P ρ)

local instance : AddCommGroup ↥(fibreInjectiveSupport P ρ) :=
  Submodule.addCommGroup (fibreInjectiveSupport P ρ)




local notation "τ" => kernelRestrictionRepresentation (V := fibreInjectiveSupport P ρ) f (compactInduction P ρ)

theorem splitInductionCoinvariantMap_injective
    (J : CompactOpenSubgroup M) (hρ : ∀ v : V, IsOpen {g : P | ρ g v = v}) :
    Function.Injective (splitInductionCoinvariantMap P ρ f s hs hP hf hsec hPsec K cofinal) := by
  let L := splitInductionCoinvariantMap P ρ f s hs hP hf hsec hPsec K cofinal
  change Function.Injective L
  apply (LinearMap.ker_eq_bot (f := L)).1
  apply (LinearMap.ker_eq_bot' (f := L)).2
  intro z hz
  obtain ⟨u, rfl⟩ := Coinvariants.mk_surjective τ z
  have hF : splitInductionFibreMap P ρ f s hs hP hf hsec hPsec K cofinal u = 0 := hz
  apply compactInductionFibreIntegral_mk_eq_zero P ρ f s hs hP hf hsec hPsec K cofinal J hρ u
  exact congrArg (fun v => v.val.val.val) hF

end Representation

#print axioms Representation.splitInductionCoinvariantMap_injective
