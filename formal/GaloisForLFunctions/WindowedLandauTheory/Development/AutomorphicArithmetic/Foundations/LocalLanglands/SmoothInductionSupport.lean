import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction

/-! Vanishing off a right-invariant subset is preserved by right
translations in smooth induction. -/

noncomputable section

namespace Representation

variable {G H W : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (f : H →* G) (ρ : Representation ℂ H W)

/-- Smooth induced functions vanishing off the given subset. -/
def smoothInductionSupported (S : Set G) : Submodule ℂ ((coind f ρ).smoothVectors) where
  carrier := {u | ∀ g ∉ S, u.val.val g = 0}
  add_mem' := by
    intro u v hu hv g hg
    change u.val.val g + v.val.val g = 0
    rw [hu g hg, hv g hg, add_zero]
  zero_mem' := by
    intro g _
    rfl
  smul_mem' := by
    intro c u hu g hg
    change c • u.val.val g = 0
    rw [hu g hg, smul_zero]

theorem smoothInductionSupported_mono {S T : Set G} (h : S ⊆ T) :
    smoothInductionSupported f ρ S ≤ smoothInductionSupported f ρ T :=
  fun _ hu g hg => hu g fun hs => hg (h hs)

theorem smoothInductionSupported_empty : smoothInductionSupported f ρ ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact hu g (Set.notMem_empty g)

theorem smoothInductionSupported_univ : smoothInductionSupported f ρ Set.univ = ⊤ := by
  apply eq_top_iff.mpr
  intro _ _ g hg
  exact (hg (Set.mem_univ g)).elim

theorem smoothInductionSupported_le_comap {S : Set G} (Q : Subgroup G)
    (hS : ∀ (g : G), g ∈ S → ∀ q : Q, g * q.val ∈ S) (q : Q) :
    smoothInductionSupported f ρ S ≤ (smoothInductionSupported f ρ S).comap
      (smoothInduction f ρ q.val) := by
  intro u hu g hg
  rw [smoothInduction_apply]
  exact hu (g * q.val) (fun he => hg (by
    have h := hS (g * q.val) he q⁻¹
    rwa [Subgroup.coe_inv, mul_inv_cancel_right] at h))

end Representation

#print axioms Representation.smoothInductionSupported_le_comap
