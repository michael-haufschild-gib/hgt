import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothParabolicInduction
import Mathlib.Topology.Algebra.Group.Compact

/-! Smooth coinduced functions with compact support modulo the
inducing subgroup form a translation-stable submodule. -/

noncomputable section

namespace Representation

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module ℂ W] (H : Subgroup G) (ρ : Representation ℂ H W)

def compactInductionSupport : Submodule ℂ (coind H.subtype ρ).smoothVectors where
  carrier := {u | ∃ D : Set G, IsCompact D ∧
    ∀ g : G, u.val.val g ≠ 0 → ∃ h : H, ∃ d ∈ D, g = h.val * d}
  zero_mem' := ⟨∅, isCompact_empty, fun _ h => (h rfl).elim⟩
  add_mem' := by
    rintro u v ⟨D, hD, hu⟩ ⟨E, hE, hv⟩
    refine ⟨D ∪ E, hD.union hE, fun g hg => ?_⟩
    change u.val.val g + v.val.val g ≠ 0 at hg
    by_cases h : u.val.val g = 0
    · have hv₀ : v.val.val g ≠ 0 := by simpa only [h, zero_add] using hg
      obtain ⟨k, d, hd, he⟩ := hv g hv₀
      exact ⟨k, d, Or.inr hd, he⟩
    · obtain ⟨k, d, hd, he⟩ := hu g h
      exact ⟨k, d, Or.inl hd, he⟩
  smul_mem' := by
    rintro a u ⟨D, hD, hu⟩
    refine ⟨D, hD, fun g hg => hu g ?_⟩
    change a • u.val.val g ≠ 0 at hg
    exact fun h => hg (by rw [h, smul_zero])

theorem compactInductionSupport_le_comap (a : G) :
    compactInductionSupport H ρ ≤
      (compactInductionSupport H ρ).comap (smoothInduction H.subtype ρ a) := by
  rintro u ⟨D, hD, hu⟩
  refine ⟨(fun d => d * a⁻¹) '' D, hD.image (continuous_id.mul continuous_const), fun g hg => ?_⟩
  rw [smoothInduction_apply] at hg
  obtain ⟨h, d, hd, he⟩ := hu _ hg
  refine ⟨h, d * a⁻¹, ⟨d, hd, rfl⟩, ?_⟩
  rw [← mul_assoc, ← he, mul_inv_cancel_right]

end Representation

#print axioms Representation.compactInductionSupport_le_comap
