import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegral

/-! The orbit of a compact open subgroup under a continuous compact
family of automorphisms is compact. The subgroup it generates
is a compact open invariant enlargement. -/

noncomputable section

namespace Representation

variable {G J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group J] [TopologicalSpace J] [CompactSpace J]

theorem exists_invariant_compactOpen_enlargement
    (α : J →* MulAut G) (hα : Continuous (fun x : J × G => α x.1 x.2))
    (cofinal : ∀ S : Set G, IsCompact S → ∃ K : CompactOpenSubgroup G, S ⊆ K.val)
    (K : CompactOpenSubgroup G) :
    ∃ L : CompactOpenSubgroup G, K.val.toSubgroup ≤ L.val.toSubgroup ∧
      ∀ j, L.val.toSubgroup.map (α j).toMonoidHom = L.val.toSubgroup := by
  let S : Set G := (fun x : J × G => α x.1 x.2) '' (Set.univ ×ˢ (K.val : Set G))
  have hS : IsCompact S := (isCompact_univ.prod K.2).image hα
  obtain ⟨L, hL⟩ := cofinal S hS
  let H := Subgroup.closure S
  have hKL : K.val.toSubgroup ≤ H := by
    intro k hk
    apply Subgroup.subset_closure
    refine ⟨(1, k), ⟨Set.mem_univ _, hk⟩, ?_⟩
    change α 1 k = k
    rw [map_one]
    rfl
  have hHL : H ≤ L.val.toSubgroup := (Subgroup.closure_le L.val.toSubgroup).mpr hL
  have hHo : IsOpen (H : Set G) := Subgroup.isOpen_mono hKL K.val.isOpen'
  have hHc : IsCompact (H : Set G) := L.2.of_isClosed_subset (H.isClosed_of_isOpen hHo) hHL
  have hm (j : J) : H ≤ H.comap (α j).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨j', k⟩, ⟨_, hk⟩, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨(j * j', k), ⟨Set.mem_univ _, hk⟩, ?_⟩
    change α (j * j') k = α j (α j' k)
    rw [map_mul, MulAut.mul_apply]
  refine ⟨⟨⟨H, hHo⟩, hHc⟩, hKL, fun j => le_antisymm (Subgroup.map_le_iff_le_comap.mpr (hm j)) ?_⟩
  intro x hx
  refine ⟨α j⁻¹ x, hm j⁻¹ hx, ?_⟩
  change α j (α j⁻¹ x) = x
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end Representation

#print axioms Representation.exists_invariant_compactOpen_enlargement
