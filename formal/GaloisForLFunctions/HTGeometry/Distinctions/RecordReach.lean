import GaloisForLFunctions.HTGeometry.Distinctions.RecordSlots

/-!
# Minimum propagation in a free row

Remove one reading from a determining row. Its reach is the set of
all readings that cease to be determined. At capacity, the blank and
a second free row force a lower bound. Equality at a single reference
row forces a translation law on the whole family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E : Type*} {C : Set (Set E)}

/-- Positions left undecided when a single reading is lost. -/
def reach (p : Place C) (d : E) : Set E :=
  {x | ∃ a ∈ C, ∃ b ∈ C, (∀ y ∈ p.val, y ≠ d → (y ∈ a ↔ y ∈ b)) ∧ ¬(x ∈ a ↔ x ∈ b)}

def Least (p : Place C) : Prop := ∀ d ∈ p.val, (reach p d).ncard ≤ count C - 1

/-- Disagreement of records, defined on the entire ambient powerset. -/
def toggle (a b : Set E) := {x | ¬(x ∈ a ↔ x ∈ b)}

theorem mem_toggle {x : E} {a b : Set E} : x ∈ toggle a b ↔ ¬(x ∈ a ↔ x ∈ b) := Iff.rfl

namespace Saturated
variable [Finite E] (h : Saturated C) {p q : Place C} {x d : E}

include h in
theorem propagation (z : ∅ ∈ C) (n : p ≠ q) (u : d ∈ p.val) (v : d ∈ q.val) :
    q.val ⊆ reach p d := by
  intro t w
  refine ⟨∅,z,q.val,q.property.1,fun y i j => ?_,fun e => (e.mpr w).elim⟩
  exact ⟨fun l => l.elim,fun l => (j (h.meet_unique n i l u v)).elim⟩

include h in
theorem reach_lower (z : ∅ ∈ C) (u : d ∈ p.val) :
    count C - 1 ≤ (reach p d).ncard := by
  obtain ⟨q,n,w⟩ := h.other_exists (p := p) u
  have v : q ∈ incident C d := by rw [w]; exact Set.mem_insert_of_mem _ rfl
  rw [← h.size q,Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (h.propagation z n.symm u v)

include h in
theorem reach_eq (z : ∅ ∈ C) (l : Least p) (n : p ≠ q) (u : d ∈ p.val) (v : d ∈ q.val) :
    reach p d = q.val := by
  apply Eq.symm
  apply Set.eq_of_subset_of_ncard_le (h.propagation z n u v)
  rw [← Nat.card_coe_set_eq q.val,h.size]
  exact l d u

include h in
/-- A change confined to one free row occupies every position in it. -/
theorem all_changed {a b : Set E} (i : a ∈ C) (j : b ∈ C) (k : a ≠ b)
    (w : toggle a b ⊆ q.val) : toggle a b = q.val := by
  apply Set.Subset.antisymm w
  intro t r
  obtain ⟨s,n,e⟩ := h.other_exists (p := q) r
  have v : s ∈ incident C t := by rw [e]; exact Set.mem_insert_of_mem _ rfl
  by_contra c
  apply k
  apply h.determines s i j
  intro y f
  by_contra g
  have a' : y ∈ toggle a b := g
  have l := h.meet_unique n f (w a') v r
  exact c (l ▸ a')

include h in
theorem translated (z : ∅ ∈ C) (l : Least p) (n : p ≠ q) {a : Set E} (i : a ∈ C) :
    toggle a q.val ∈ C := by
  obtain ⟨⟨b,j⟩,e⟩ := p.property.2.2 {y | y.val ∈ toggle a q.val}
  have k (t : E) (u : t ∈ p.val) : t ∈ b ↔ ¬(t ∈ a ↔ t ∈ q.val) :=
    Set.ext_iff.mp e ⟨t,u⟩
  have v := h.join_left n
  have w := h.join_right n
  have g : a ≠ b := by
    rintro rfl
    have m := k _ v
    tauto
  have s : toggle a b ⊆ q.val := by
    rw [← h.reach_eq z l n v w]
    intro t r
    refine ⟨a,i,b,j,fun y u c => ?_,r⟩
    have o : y ∉ q.val := fun m => c (h.meet_unique n u m v w)
    rw [k y u]
    tauto
  have d := h.all_changed i j g s
  rw [← d,show toggle a (toggle a b) = b from by ext t; simp only [mem_toggle]; tauto]
  exact j

end Saturated

#print axioms Saturated.propagation
#print axioms Saturated.reach_lower
#print axioms Saturated.reach_eq
#print axioms Saturated.all_changed
#print axioms Saturated.translated

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
