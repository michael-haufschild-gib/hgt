import GaloisForLFunctions.HTGeometry.Distinctions.CutTests

/-!
# Automatic rigidity on at most four places

A record other than the blank and the stars has at least two marks
and at least one omission at every place. Up to four places this
prevents it from marking just one or all three positions of a
triangle. Parity then identifies the record.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} {C : Set (Set E)}

theorem fourth_unique [Finite X] (l : Nat.card X ≤ 4) {p q r t s : X}
    (i : p ≠ q) (j : p ≠ r) (k : q ≠ r)
    (a : p ≠ t) (b : q ≠ t) (c : r ≠ t)
    (d : p ≠ s) (f : q ≠ s) (g : r ≠ s) : t = s := by
  by_contra w
  have n : t ∉ ({p,q,r,s} : Set X) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact fun h => h.elim (Ne.symm a) (fun h => h.elim (Ne.symm b)
      (fun h => h.elim (Ne.symm c) w))
  have u := Set.ncard_le_card (insert t {p,q,r,s})
  rw [Set.ncard_insert_of_notMem n,Set.ncard_eq_four.mpr ⟨p,q,r,s,i,j,d,k,f,g,rfl⟩] at u
  exact (by decide : ¬4 + 1 ≤ 4) (u.trans l)

namespace Saturated
variable [Finite E] (h : Saturated C) {a : Set E}

theorem determined_cut (p : Place C) (v : ∀ r ∈ C, r ∈ cuts h.slots) : C = cuts h.slots := by
  refine Set.Subset.antisymm (fun _ i => v _ i) ?_
  intro r i
  obtain ⟨b,w⟩ := p.property.2.2 {x | x.val ∈ r}
  have k : (⟨b.val,v _ b.property⟩ : cuts h.slots) = ⟨r,i⟩ := unique h.slots p w
  exact (show b.val = r from congrArg Subtype.val k) ▸ b.property

theorem found (z : ∅ ∈ C) (i : a ∈ C) (d : a ≠ ∅) (p : Place C) :
    ∃ q, ∃ n : p ≠ q, link h.slots n ∈ a := by
  by_contra k
  apply d
  apply h.determines p i z
  intro x u
  obtain ⟨q,n,rfl⟩ := link_from h.slots (p := p) u
  exact iff_of_false (fun v => k ⟨q,n,v⟩) (fun v => v.elim)

theorem omitted (i : a ∈ C) (p : Place C) (d : a ≠ p.val) :
    ∃ q, ∃ n : p ≠ q, link h.slots n ∉ a := by
  by_contra k
  apply d
  apply h.determines p i p.property.1
  intro x u
  obtain ⟨q,n,rfl⟩ := link_from h.slots (p := p) u
  exact iff_of_true (by_contra fun v => k ⟨q,n,v⟩) u

theorem no_two_omitted (l : count C ≤ 4) (z : ∅ ∈ C) (i : a ∈ C) (d : a ≠ ∅)
    (s : ∀ p : Place C, a ≠ p.val) {p q r : Place C}
    (u : p ≠ q) (v : p ≠ r) (w : q ≠ r)
    (m : link h.slots u ∉ a) (n : link h.slots v ∉ a) : False := by
  obtain ⟨t,b,hb⟩ := h.found z i d p
  have f : q ≠ t := by rintro rfl; exact m hb
  have g : r ≠ t := by rintro rfl; exact n hb
  apply s t
  apply h.determines p i t.property.1
  intro x hx
  obtain ⟨y,c,rfl⟩ := link_from h.slots (p := p) hx
  change link h.slots c ∈ a ↔ link h.slots c ∈ node h.slots t
  rw [link_node]
  constructor
  · intro o
    have j : q ≠ y := by rintro rfl; exact m o
    have k : r ≠ y := by rintro rfl; exact n o
    exact Or.inr (fourth_unique l u v w b f g c j k)
  rintro (e|e)
  · exact (b e.symm).elim
  subst y; exact hb

theorem fourth_omitted (l : count C ≤ 4) (i : a ∈ C) (s : ∀ p : Place C, a ≠ p.val)
    {p q r t : Place C} (u : p ≠ q) (v : p ≠ r) (w : q ≠ r)
    (b : p ≠ t) (f : q ≠ t) (g : r ≠ t)
    (m : link h.slots u ∈ a) (n : link h.slots v ∈ a) : link h.slots b ∉ a := by
  obtain ⟨y,c,k⟩ := h.omitted i p (s p)
  have j : q ≠ y := by rintro rfl; exact k m
  have r' : r ≠ y := by rintro rfl; exact k n
  have o := fourth_unique l u v w b f g c j r'
  subst y; exact k

theorem no_triangle (l : count C ≤ 4) (z : ∅ ∈ C) (i : a ∈ C) (d : a ≠ ∅)
    (s : ∀ p : Place C, a ≠ p.val) {p q r : Place C}
    (u : p ≠ q) (v : p ≠ r) (w : q ≠ r)
    (m : link h.slots u ∈ a) (n : link h.slots v ∈ a) (o : link h.slots w ∈ a) : False := by
  obtain ⟨t,b,e⟩ := h.omitted i p (s p)
  have f : q ≠ t := by rintro rfl; exact e m
  have g : r ≠ t := by rintro rfl; exact e n
  have m' : link h.slots u.symm ∈ a := by rw [link_rev]; exact m
  have k := h.fourth_omitted l i s u.symm w v f b g m' o
  apply h.no_two_omitted l z i d s b.symm f.symm u
  · rw [link_rev]; exact e
  rw [link_rev]; exact k

private theorem two_marks {A B D : Prop} (x : ¬A → ¬B → False)
    (y : ¬A → ¬D → False) (z : ¬B → ¬D → False) (w : A → B → D → False) :
    D ↔ ¬(A ↔ B) := by tauto

theorem small_cuts (l : count C ≤ 4) (z : ∅ ∈ C) (i : a ∈ C) : a ∈ cuts h.slots := by
  by_cases d : a = ∅
  · rw [d]; exact blank h.slots
  by_cases s : ∃ p : Place C, a = p.val
  · obtain ⟨p,rfl⟩ := s; exact node_mem h.slots p
  have c : ∀ p : Place C, a ≠ p.val := fun p n => s ⟨p,n⟩
  apply parity_cut
  intro p q r u v w
  have a₁ := h.no_two_omitted l z i d c u v w
  have a₂ := h.no_two_omitted l z i d c u.symm w v
  have a₃ := h.no_two_omitted l z i d c v.symm w.symm u
  rw [link_rev _ u] at a₂
  rw [link_rev _ v,link_rev _ w] at a₃
  exact two_marks a₁ a₂ a₃ (h.no_triangle l z i d c u v w)

include h in
theorem automatic [Nonempty E] (l : count C ≤ 4) (z : ∅ ∈ C) : Optimal C := by
  letI := h.1.many
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place C))
  have eq := h.determined_cut p (fun _ i => h.small_cuts l z i)
  exact ⟨z,h,p,h.least_of_cuts eq p⟩

end Saturated

#print axioms fourth_unique
#print axioms Saturated.no_two_omitted
#print axioms Saturated.no_triangle
#print axioms Saturated.small_cuts
#print axioms Saturated.automatic

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
