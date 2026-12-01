import Mathlib.Topology.Algebra.OpenSubgroup

/-! A compact subgroup has finitely many cosets modulo its intersection
with an open subgroup. -/

noncomputable section

namespace Subgroup

theorem exists_finset_cosetRepresentatives {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (I Q : Subgroup G)
    (hI : IsCompact (I : Set G)) (hQ : IsOpen (Q : Set G)) :
    ∃ R : Finset G, (∀ x ∈ R, x ∈ I) ∧
      ∀ k ∈ I, ∃ b ∈ R, b⁻¹ * k ∈ Q := by
  classical
  letI : CompactSpace I := isCompact_iff_compactSpace.mp hI
  have hOpen : IsOpen (Q.subgroupOf I : Set I) := hQ.preimage continuous_subtype_val
  letI : Finite (I ⧸ Q.subgroupOf I) := Subgroup.quotient_finite_of_isOpen _ hOpen
  letI : Fintype (I ⧸ Q.subgroupOf I) := Fintype.ofFinite _
  let R := Finset.univ.image fun q : I ⧸ Q.subgroupOf I => (Quotient.out q : I).val
  refine ⟨R, ?_, ?_⟩
  · intro k hk
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hk
    exact (Quotient.out q : I).property
  · intro k hk
    let q : I ⧸ Q.subgroupOf I := QuotientGroup.mk (⟨k, hk⟩ : I)
    let b : I := Quotient.out q
    have hmem : b⁻¹ * (⟨k, hk⟩ : I) ∈ Q.subgroupOf I :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact ⟨b.val, Finset.mem_image_of_mem _ (Finset.mem_univ q), hmem⟩

end Subgroup

#print axioms Subgroup.exists_finset_cosetRepresentatives
