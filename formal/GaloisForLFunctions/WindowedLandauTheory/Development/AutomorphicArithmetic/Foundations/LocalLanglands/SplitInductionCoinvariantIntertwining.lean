import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionCoinvariantMap
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCoinvariantLeviAction

/-! The descended fibre integral intertwines the quotient action with
right translation on compact induction. -/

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

private abbrev fibreIntertwiningSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev fibreIntertwiningSpace := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(fibreIntertwiningSmoothSpace P ρ) :=
  Submodule.addCommGroup (fibreIntertwiningSmoothSpace P ρ)

local instance : AddCommGroup ↥(fibreIntertwiningSpace P ρ) :=
  Submodule.addCommGroup (fibreIntertwiningSpace P ρ)

local notation "σ" => compactInduction P ρ
local notation "τ" => kernelRestrictionRepresentation (V := fibreIntertwiningSpace P ρ) f σ
local notation "β" => splitInductionFibreCoefficients P ρ f s K
local notation "I" => splitInductionCoinvariantMap P ρ f s hs hP hf hsec hPsec K cofinal

private theorem splitInductionCoinvariantMap_act_mk (m : M) (u : fibreIntertwiningSpace P ρ) :
    I (kernelCoinvariantLeviAction (V := fibreIntertwiningSpace P ρ) f s σ m (Coinvariants.mk τ u)) =
      compactInduction (P.comap s) β m (I (Coinvariants.mk τ u)) := by
  have h₁ : kernelCoinvariantLeviAction (V := fibreIntertwiningSpace P ρ) f s σ m
      (Coinvariants.mk τ u) = Coinvariants.mk τ (σ (s m) u) :=
    kernelCoinvariantLeviAction_mk f s σ m u
  have h₂ := splitInductionCoinvariantMap_mk P ρ f s hs hP hf hsec hPsec K cofinal (σ (s m) u)
  have h₃ := splitInductionCoinvariantMap_mk P ρ f s hs hP hf hsec hPsec K cofinal u
  exact (congrArg I h₁).trans (h₂.trans
    ((splitInductionFibreMap_act P ρ f s hs hP hf hsec hPsec K cofinal m u).trans
      (congrArg (compactInduction (P.comap s) β m) h₃.symm)))

def splitInductionCoinvariantIntertwiner :
    IntertwiningMap (kernelCoinvariantLeviAction (V := fibreIntertwiningSpace P ρ) f s σ)
      (compactInduction (P.comap s) β) where
  toLinearMap := I
  isIntertwining' m := by
    let Q : fibreIntertwiningSpace P ρ →ₗ[ℂ] Coinvariants τ := Coinvariants.mk τ
    let A : Coinvariants τ →ₗ[ℂ] Coinvariants τ := kernelCoinvariantLeviAction f s σ m
    let B := compactInduction (P.comap s) β m
    change (I).comp A = B.comp I
    have hq : Function.Surjective Q := Coinvariants.mk_surjective τ
    apply (LinearMap.cancel_right hq).mp
    exact LinearMap.ext (splitInductionCoinvariantMap_act_mk P ρ f s hs hP hf hsec hPsec K cofinal m)

end Representation

#print axioms Representation.splitInductionCoinvariantIntertwiner
