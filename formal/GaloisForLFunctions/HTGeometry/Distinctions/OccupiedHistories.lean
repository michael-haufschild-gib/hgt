import GaloisForLFunctions.HTGeometry.Distinctions.LivingSupport

/-!
# How many histories must actually have weight

Remove every zero weight and every class that cancels.
The surviving histories still branch on every erasure.
This gives a bound on nonzero inputs even when there are
arbitrarily many equivalent histories.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def occupied {X R : Type*} [Zero R] (w : X → R) := {x | w x ≠ 0}

theorem weight_inside (m : total w C ≠ 0) : ∃ x ∈ C, x ∈ occupied w := by
  by_contra n
  apply m
  apply Finset.sum_eq_zero
  intro x _
  by_cases p : x ∈ C
  · rw [if_pos p]
    exact by_contra fun t => n ⟨x,p,t⟩
  exact if_neg p

theorem living_weight (m : x ∈ live F w A) :
    ∃ y ∈ occupied w ∩ live F w A, y ∈ block F A x := by
  obtain ⟨y,t,b⟩ := weight_inside (show total w (block F A x) ≠ 0 from m)
  have k : y ∈ live F w A := by
    change total w (block F A y) ≠ 0
    rw [block_eq.mpr t]
    exact m
  exact ⟨y,⟨b,k⟩,t⟩

theorem Essential.populated (h : Essential F w A) :
    (occupied w ∩ live F w A).Nonempty := by
  obtain ⟨x,p⟩ := h.1
  obtain ⟨y,l,_⟩ := living_weight (show x ∈ live F w A from p)
  exact ⟨y,l⟩

theorem Essential.occupied_branches (h : Essential F w A) :
    Branches F A (occupied w ∩ live F w A) := by
  intro x p i
  obtain ⟨y,t,q,k⟩ := h.branches x p.2 i
  obtain ⟨z,d,m⟩ := living_weight t
  exact ⟨z,d,fun j b => (F _).trans (q j b) (m j b.1),fun e =>
    k ((F _).trans e ((F _).symm (m _ i.property)))⟩

theorem Essential.occupied_size (h : Essential F w A) :
    2 ^ A.ncard ≤ (occupied w).ncard := by
  obtain ⟨x,p⟩ := h.populated
  rw [← Nat.card_coe_set_eq]
  exact (h.occupied_branches.size p (Set.toFinite _)).trans
    (Set.ncard_le_ncard Set.inter_subset_left)

theorem Essential.sharp_branches (h : Essential F w A)
    (t : (occupied w).ncard = 2 ^ A.ncard) : Branches F A (occupied w) := by
  obtain ⟨x,p⟩ := h.populated
  have b := h.occupied_branches.size p (Set.toFinite _)
  rw [Nat.card_coe_set_eq,← t] at b
  exact Set.eq_of_subset_of_ncard_le Set.inter_subset_left b ▸ h.occupied_branches


#print axioms weight_inside
#print axioms living_weight
#print axioms Essential.populated
#print axioms Essential.occupied_branches
#print axioms Essential.occupied_size
#print axioms Essential.sharp_branches

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
