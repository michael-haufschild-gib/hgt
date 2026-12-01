import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCongruenceSubgroups
import Mathlib.Topology.Compactness.Compact

/-! A closed matrix subgroup inherits the compact open congruence
basis from the ambient general linear group. -/

noncomputable section

open Matrix ValuativeRel Topology
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  (L : Subgroup (GL (Fin n) K))

theorem exists_localCongruence_subgroupOf_subset {S : Set L} (hS : S ∈ 𝓝 (1 : L)) :
    ∃ (r : ValueGroupWithZero K) (hr : r ≤ 1), 0 < r ∧
      ((localCongruence K hr).subgroupOf L : Set L) ⊆ S := by
  have hp : S ∈ Filter.comap (Subtype.val : L → GL (Fin n) K) (𝓝 (1 : GL (Fin n) K)) := by
    rw [← Subgroup.coe_one L, ← nhds_subtype_eq_comap]
    exact hS
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hp
  obtain ⟨r, hr, hr₀, hR⟩ := exists_localCongruence_subset K hT
  exact ⟨r, hr, hr₀, fun x hx => hTS (hR hx)⟩

theorem isCompact_localIntegralGL_subgroupOf (hL : IsClosed (L : Set (GL (Fin n) K))) :
    IsCompact ((localIntegralGL K).subgroupOf L : Set L) :=
  hL.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_localIntegralGL K)

theorem isCompact_localCongruence_subgroupOf (hL : IsClosed (L : Set (GL (Fin n) K)))
    {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) :
    IsCompact ((localCongruence K hr).subgroupOf L : Set L) :=
  hL.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_localCongruence K hr hr₀)

theorem isOpen_localCongruence_subgroupOf {r : ValueGroupWithZero K} (hr : r ≤ 1) (hr₀ : 0 < r) :
    IsOpen ((localCongruence K hr).subgroupOf L : Set L) :=
  (isOpen_localCongruence K hr hr₀).preimage continuous_subtype_val

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localCongruence_subgroupOf_subset
#print axioms GlobalTheory.GLp.isCompact_localCongruence_subgroupOf
