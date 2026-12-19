import GaloisForLFunctions.HTGeometry.Distinctions.RecordRepresentation

/-!
# Cut tests and the size of a record

A cut is characterized by parity on triangles, even on an infinite
set of places. The positions in one cut are canonically the product
of its two sides. Stars have strictly least positive size in the
finite case.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X : Type*} (e : E ≃ Slot X)

def Parity (a : Set E) : Prop :=
  ∀ {p q r : X} (i : p ≠ q) (j : p ≠ r) (k : q ≠ r),
    link e k ∈ a ↔ ¬(link e i ∈ a ↔ link e j ∈ a)

theorem cut_parity {a : Set E} (h : a ∈ cuts e) : Parity e a := by
  obtain ⟨S,rfl⟩ := h
  intro p q r i j k
  rw [link_front,link_front,link_front]
  tauto

theorem parity_cut {a : Set E} (h : Parity e a) : a ∈ cuts e := by
  by_cases m : Nonempty X
  · obtain ⟨p⟩ := m
    refine ⟨side e p a,?_⟩
    ext x
    apply every_link e _ x
    intro q r k
    by_cases i : p = q
    · subst q
      exact fits e p a _ ((link_node e k _).mpr (.inl rfl))
    by_cases j : p = r
    · subst r
      exact fits e p a _ ((link_node e k _).mpr (.inr rfl))
    rw [link_front,mem_side e i,mem_side e j]
    exact (h i j k).symm
  refine ⟨∅,?_⟩
  ext x
  exact every_link e (P := fun t => t ∈ front e ∅ ↔ t ∈ a)
    (fun p _ _ => (m ⟨p⟩).elim) x

theorem parity_iff {a : Set E} : Parity e a ↔ a ∈ cuts e := ⟨parity_cut e,cut_parity e⟩

def sides (S : Set X) : (S × ↥Sᶜ) ≃ front e S :=
  Equiv.ofBijective (fun t => ⟨link e (disagrees t.1.property t.2.property),
    crosses e t.1.property t.2.property⟩) (by
    constructor
    · rintro ⟨⟨p,h⟩,⟨q,i⟩⟩ ⟨⟨r,j⟩,⟨s,k⟩⟩ t
      have c := (link_eq e (disagrees h i) (disagrees j k)).mp (congrArg Subtype.val t)
      rcases c with ⟨rfl,rfl⟩|⟨z,_⟩
      · rfl
      exact (disagrees h k z).elim
    rintro ⟨x,⟨p,u,h⟩,q,v,i⟩
    have n := disagrees (S := S) h i
    have w := two_in (a := e x) n u v
    exact ⟨(⟨p,h⟩,⟨q,i⟩),Subtype.ext (e.symm_apply_eq.mpr (Subtype.ext w.symm))⟩)

theorem cut_size (S : Set X) : (front e S).ncard = S.ncard * Sᶜ.ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (sides e S),Nat.card_prod,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

theorem short_cut [Finite X] {a : Set E} (h : a ∈ cuts e) (t : a.Nonempty)
    (s : a.ncard ≤ Nat.card X - 1) : ∃ p, node e p = a := by
  obtain ⟨S,rfl⟩ := h
  obtain ⟨x,⟨p,_,u⟩,q,_,v⟩ := t
  by_cases i : S.Subsingleton
  · have w : S = {p} := Set.ext fun r => ⟨fun j => i j u,fun j =>
      (show r = p from j).symm ▸ u⟩
    rw [w,front_singleton]; exact ⟨p,rfl⟩
  by_cases j : Sᶜ.Subsingleton
  · have w : Sᶜ = {q} := Set.ext fun r => ⟨fun l => j l v,fun l =>
      (show r = q from l).symm ▸ v⟩
    rw [← front_compl e S,w,front_singleton]; exact ⟨q,rfl⟩
  have m : 2 ≤ S.ncard := Nat.lt_of_not_ge (fun h => i (Set.ncard_le_one_iff_subsingleton.mp h))
  have n : 2 ≤ Sᶜ.ncard := Nat.lt_of_not_ge (fun h => j (Set.ncard_le_one_iff_subsingleton.mp h))
  have a := Nat.mul_le_mul_right Sᶜ.ncard m
  have b := Nat.mul_le_mul_left S.ncard n
  rw [cut_size,← Set.ncard_add_ncard_compl S] at s
  omega

#print axioms parity_iff
#print axioms sides
#print axioms cut_size
#print axioms short_cut

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
