import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalBrauerInvariantCanonical
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteBrauerInvariantRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalClosureSubextensionTopology

/-! The Brauer invariant is independent of the valuative model on the
closure. In a common closure it therefore scales by the finite local degree. -/

noncomputable section

namespace GroundTheory.ProfCoh

open GroundTheory.LocalField ValuativeRel

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]

private theorem brauerInv_eq_of_models (v₁ v₂ : ValuativeRel Ω) (t₁ t₂ : TopologicalSpace Ω)
    (h₁ : @IsValuativeTopology Ω _ v₁ t₁) (h₂ : @IsValuativeTopology Ω _ v₂ t₂)
    (e₁ : @ValuativeExtension F Ω _ _ _ v₁ _) (e₂ : @ValuativeExtension F Ω _ _ _ v₂ _) :
    @brauerInv F Ω _ _ _ _ _ _ _ v₁ t₁ h₁ e₁ =
      @brauerInv F Ω _ _ _ _ _ _ _ v₂ t₂ h₂ e₂ := by
  have hv := valuativeRel_eq_of_isAlgebraic F e₁ e₂
  subst v₂
  letI := v₁
  have ht := topologicalSpace_eq_of_isValuativeTopology h₁ h₂
  subst t₂
  rfl

theorem brauerInv_eq_brauerInvOfIsSepClosure [v : ValuativeRel Ω] [t : TopologicalSpace Ω]
    [ht : IsValuativeTopology Ω] [e : ValuativeExtension F Ω] :
    brauerInv F Ω = brauerInvOfIsSepClosure F Ω :=
  brauerInv_eq_of_models F Ω v (algebraicValuativeRel F Ω) t (algebraicTopology F Ω)
    ht (algebraicTopology_isValuativeTopology F Ω) e
    (algebraicValuativeRel_valuativeExtension F Ω)

variable (F' : Type) [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] [Algebra F F'] [ValuativeExtension F F'] [FiniteDimensional F F']
  [Algebra F' Ω] [IsScalarTower F F' Ω] [IsSepClosure F' Ω]

theorem brauerInvOfIsSepClosure_brauerRes (x : galoisBrauerGroup F Ω) :
    brauerInvOfIsSepClosure F' Ω ((brauerRes F F' Ω).hom x) =
      Module.finrank F F' • brauerInvOfIsSepClosure F Ω x := by
  letI := algebraicValuativeRel F' Ω
  letI := algebraicTopology F' Ω
  haveI := algebraicTopology_isValuativeTopology F' Ω
  haveI := algebraicValuativeRel_valuativeExtension F' Ω
  haveI : ValuativeExtension F Ω := valuativeExtension_trans F F' Ω
  have h := brauerInv_brauerRes F F' Ω x
  rw [brauerInv_eq_brauerInvOfIsSepClosure, brauerInv_eq_brauerInvOfIsSepClosure] at h
  exact h

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInvOfIsSepClosure_brauerRes
