import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem

/-! A continuous group equivalence transports degree-two cocycles, boundaries and cohomology classes. -/

noncomputable section

namespace ReciprocityTheory.Neutral.Bridge

open ReciprocityTheory.Gal

section Iso

variable {R : Type*} [CommRing R]
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  (e : H ≃ₜ* G) (rho : Representation R G M) (rho' : Representation R H M)
  (hc : ∀ h m, rho (e h) m = rho' h m)

theorem continuous_coe_iso : Continuous ((e : H →* G)) := by
  exact e.continuous

theorem continuous_coe_iso_symm : Continuous ((e.symm : G →* H)) := by
  exact e.symm.continuous

include hc in
theorem compat_symm : ∀ g m, (LinearMap.id (R := R) (M := M)) (rho' ((e.symm : G →* H) g) m) =
    rho g (LinearMap.id (R := R) (M := M) m) := by
  intro g m
  rw [LinearMap.id_apply, LinearMap.id_apply, ← hc]
  congr 2
  exact e.apply_symm_apply g

def equivH2OfIso : H2 rho ≃ₗ[R] H2 rho' :=
  LinearEquiv.ofLinear
    (compatiblePairH2 rho rho' (e : H →* G) (continuous_coe_iso e) LinearMap.id continuous_id hc)
    (compatiblePairH2 rho' rho (e.symm : G →* H) (continuous_coe_iso_symm e) LinearMap.id continuous_id
      (compat_symm e rho rho' hc))
    (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; funext g
      show f.1 (e.symm (e g.1), e.symm (e g.2)) = f.1 g
      simp))
    (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext; funext g
      show f.1 (e (e.symm g.1), e (e.symm g.2)) = f.1 g
      simp))

theorem equivH2OfIso_mk (f : Z2 rho) : equivH2OfIso e rho rho' hc (Submodule.Quotient.mk f) =
    Submodule.Quotient.mk (compatiblePairCocycles2 rho rho' (e : H →* G) (continuous_coe_iso e) LinearMap.id
      continuous_id hc f) := rfl

end Iso

end ReciprocityTheory.Neutral.Bridge

end

#print axioms ReciprocityTheory.Neutral.Bridge.equivH2OfIso_mk
