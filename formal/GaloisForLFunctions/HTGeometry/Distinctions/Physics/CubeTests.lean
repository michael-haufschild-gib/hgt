import GaloisForLFunctions.HTGeometry.Distinctions.Physics.FirstDifference

/-!
# Isolating a single conjunction

On the full binary answer table the signed sum of all subrows of a fixed
row, with alternating signs, annihilates every other conjunction. Its
height attains the lower bound for a first joint difference.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V]

/-- The alternating subcube with all outside answers fixed to no. -/
def contrast (s x : Finset V) : ℤ :=
  if x ⊆ s then (-1) ^ x.card else 0

variable [Fintype V]

private theorem sum_contrast (s t : Finset V) :
    tally id (contrast s) t =
      ∑ x ∈ s.powerset, if t ⊆ x then (-1 : ℤ) ^ x.card else 0 := by
  unfold tally
  rw [← sum_subset (subset_univ s.powerset) (f := fun x =>
    if t ⊆ id x then contrast s x else 0) (by
      intro x _ h
      have u : ¬ x ⊆ s := fun a => h (mem_powerset.mpr a)
      simp [contrast, u])]
  apply sum_congr rfl
  intro x h
  simp only [id_eq, contrast, if_pos (mem_powerset.mp h)]

/-- Cancellation pairs subrows differing at one unrequested position. -/
theorem tally_contrast (s t : Finset V) :
    tally id (contrast s) t = if t = s then (-1 : ℤ) ^ s.card else 0 := by
  rw [sum_contrast]
  by_cases sub : s ⊆ t
  · by_cases eq : t = s
    · subst t
      rw [if_pos rfl, sum_eq_single s]
      · rw [if_pos (Subset.refl _)]
      · intro x hx ne
        exact if_neg fun h => ne (Subset.antisymm (mem_powerset.mp hx) h)
      · exact fun h => False.elim (h (mem_powerset.mpr (Subset.refl _)))
    rw [if_neg eq]
    exact sum_eq_zero fun x hx => if_neg fun h =>
      eq (Subset.antisymm (h.trans (mem_powerset.mp hx)) sub)
  have ne : t ≠ s := fun e => sub (by rw [e])
  obtain ⟨i, his, hit⟩ := not_subset.mp sub
  rw [if_neg ne, ← insert_erase his, sum_powerset_insert (notMem_erase _ _),
    ← sum_add_distrib]
  apply sum_eq_zero
  intro x hx
  have ix : i ∉ x := fun h => notMem_erase _ _ (mem_powerset.mp hx h)
  have e : t ⊆ insert i x ↔ t ⊆ x := by
    refine ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left ?_,
      fun h => h.trans (subset_insert _ _)⟩
    exact fun k => hit (k ▸ hj)
  simp only [e, card_insert_of_notMem ix, pow_succ]
  split_ifs <;> simp

theorem contrast_balanced {s : Finset V} (hs : s.Nonempty) :
    SpectralCharacterBalanced (contrast s) := by
  unfold SpectralCharacterBalanced
  rw [← tally_empty id, tally_contrast, if_neg (nonempty_iff_ne_empty.mp hs).symm]

theorem contrast_variation (s : Finset V) :
    (∑ x, (contrast s x).natAbs) = 2 ^ s.card := by
  rw [← sum_subset (subset_univ s.powerset) (f := fun x => (contrast s x).natAbs) (by
    intro x _ h
    have u : ¬ x ⊆ s := fun a => h (mem_powerset.mpr a)
    simp [contrast, u])]
  calc
    _ = ∑ _x ∈ s.powerset, (1 : ℕ) := by
      apply sum_congr rfl
      intro x h
      simp [contrast, mem_powerset.mp h, Int.natAbs_pow]
    _ = _ := by simp

/-- The smallest possible positive mass for a nonzero first difference on this face. -/
theorem contrast_mass {s : Finset V} (hs : s.Nonempty) :
    spectralCharacterPositiveMass (contrast s) = 2 ^ (s.card - 1) := by
  have h := contrast_variation s
  rw [variation_balanced (contrast_balanced hs)] at h
  have p : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (card_pos.mpr hs)
  have q : 2 ^ (s.card - 1) * 2 = 2 ^ s.card := by rw [← pow_succ, p]
  omega

/-- Joint counts on the full cube are faithful, by descending set size. -/
theorem all_tallies_zero {z : Finset V → ℤ} (h : ∀ s, tally id z s = 0) : z = 0 := by
  by_contra n
  obtain ⟨s, hs⟩ : ∃ s, z s ≠ 0 := by
    by_contra! k
    exact n (funext k)
  let u := univ.filter (fun x => z x ≠ 0)
  obtain ⟨t, ht, large⟩ := exists_max_image u card ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  have e := h t
  unfold tally at e
  rw [sum_eq_single t, id_eq, if_pos (Subset.refl _)] at e
  · exact (mem_filter.mp ht).2 e
  · intro x hx ne
    by_cases sub : t ⊆ x
    · rw [id_eq, if_pos sub]
      exact by_contra fun k =>
        (card_lt_card (show t ⊂ x from ⟨sub,fun l => ne (Subset.antisymm l sub)⟩)).not_ge
          (large x (mem_filter.mpr ⟨hx, k⟩))
    exact if_neg sub
  · exact fun m => False.elim (m (mem_univ _))

#print axioms tally_contrast
#print axioms contrast_balanced
#print axioms contrast_mass
#print axioms all_tallies_zero

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
