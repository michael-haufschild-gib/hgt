import Mathlib.Topology.Algebra.Group.Quotient

/-! An open-kernel character of the intersection of descending closed
subgroups in a compact group extends to a finite level. Vanishing on a
compact set persists at a sufficiently deep level. -/

noncomputable section

open Set

namespace UpperTheory.V.Kum

variable {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group D] (H : Subgroup G) (L : ℕ → Subgroup G)
    (hL : Antitone L) (hc : ∀ n, IsClosed (L n : Set G))
    (hH : (H : Set G) = ⋂ n, (L n : Set G))

include hL hc hH in
theorem extend_character_on_descending_subgroups
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G))
    (χ : H →* D) (hχ : N.comap H.subtype ≤ χ.ker)
    (C : Set G) (hC : IsClosed C) (hvanish : ∀ x : H, x.val ∈ C → χ x = 1) :
    ∃ n, ∃ ψ : L n →* D, IsOpen (ψ.ker : Set (L n)) ∧
      (∀ x : L n, x.val ∈ C → ψ x = 1) ∧
      ∀ x : H, ∀ hx : x.val ∈ L n, ψ ⟨x.val, hx⟩ = χ x := by
  let q := QuotientGroup.mk' N
  letI := QuotientGroup.discreteTopology hN
  have hq : Continuous q := QuotientGroup.continuous_mk
  let B := H.map q
  let r : H →* B := (q.comp H.subtype).codRestrict B (fun x => ⟨x.val, x.2, rfl⟩)
  have hsurj : Function.Surjective r := by
    rintro ⟨z, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : r.ker ≤ χ.ker := by
    intro x hx
    apply hχ
    exact (QuotientGroup.eq_one_iff x.val).mp (congrArg Subtype.val (show r x = 1 from hx))
  let β := r.liftOfSurjective hsurj ⟨χ, hker⟩
  have hβ (x : H) : β (r x) = χ x :=
    r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨χ, hker⟩ x
  let Z := B.subtype '' (β.ker : Set B)
  let O := q ⁻¹' (B : Set (G ⧸ N)) ∩ (Cᶜ ∪ q ⁻¹' Z)
  have hO : IsOpen O :=
    ((isOpen_discrete _).preimage hq).inter (hC.isOpen_compl.union ((isOpen_discrete _).preimage hq))
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace
    (V := fun n => (L n : Set G))
    (fun a b => ⟨max a b, hL (le_max_left _ _), hL (le_max_right _ _)⟩) hc
    (U := O) (by
      intro x hx
      have hxH : x ∈ H := by rwa [← hH] at hx
      have hxB : q x ∈ B := ⟨x, hxH, rfl⟩
      apply hO.mem_nhds
      refine ⟨hxB, ?_⟩
      by_cases hxC : x ∈ C
      · exact Or.inr ⟨r ⟨x, hxH⟩, by change β (r ⟨x, hxH⟩) = 1; rw [hβ]; exact hvanish _ hxC, rfl⟩
      · exact Or.inl hxC)
  let s : L n →* B := (q.comp (L n).subtype).codRestrict B (fun x => (hn x.2).1)
  have hs : Continuous s := (hq.comp continuous_subtype_val).subtype_mk _
  refine ⟨n, β.comp s, ?_, ?_, ?_⟩
  · exact (isOpen_discrete (β.ker : Set B)).preimage hs
  · intro x hx
    change β (s x) = 1
    rcases (hn x.2).2 with hx' | ⟨y, hy, hey⟩
    · exact (hx' hx).elim
    · have e : y = s x := Subtype.ext hey
      rw [← e]
      exact hy
  · intro x hx
    exact hβ x

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.extend_character_on_descending_subgroups
