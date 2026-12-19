import GaloisForLFunctions.HTGeometry.Distinctions.CapacityOfASet

/-!
# Transferring the tests that are constant on a side

If the second part were split by a test constant on
the first, both pieces would be cut out by single parity
tests. They would each have the minimum size.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {m : ℕ}

theorem Wide.no_split (h : Wide F C m) (s : C.ncard < 3*m)
    (q : Query F P) (a : (C ∩ P).Nonempty)
    (t : Query F Q) (e : ∀ z ∈ C ∩ P, z ∉ Q) : Fixed (C ∩ Pᶜ) Q := by
  have l := h _ q a
  have u : C ∩ Q ⊆ (C ∩ Pᶜ) ∩ Q :=
    fun _ b => ⟨⟨b.1,fun p => e _ ⟨b.1,p⟩ b.2⟩,b.2⟩
  have v : C ∩ toggle Pᶜ Q ⊆ (C ∩ Pᶜ) ∩ Qᶜ := by
    intro z b
    have g : z ∉ P := fun p => b.2 (iff_of_false (fun w => w p) (e _ ⟨b.1,p⟩))
    exact ⟨⟨b.1,g⟩,fun w => b.2 (iff_of_true g w)⟩
  have r (x) (p : x ∈ C ∩ Pᶜ) (b : x ∈ Q) (y) (k : y ∈ C ∩ Pᶜ) : y ∈ Q := by
    by_contra n
    have c := (h _ t ⟨x,p.1,b⟩).trans (Set.ncard_le_ncard u)
    have d := (h _ (q.complement.xor t) ⟨y,k.1,fun z => n (z.mp k.2)⟩).trans
      (Set.ncard_le_ncard v)
    have j := split_size C P
    have i := split_size (C ∩ Pᶜ) Q
    omega
  exact fun x p y k => ⟨fun b => r _ p b _ k,fun b => r _ k b _ p⟩

theorem Wide.transfer (h : Wide F C m) (s : C.ncard < 3*m)
    (q : Query F P) (a : (C ∩ P).Nonempty) :
    Transfers F (C ∩ P) (C ∩ Pᶜ) := by
  intro Q t l
  obtain ⟨x,b⟩ := a
  by_cases p : x ∈ Q
  · apply Fixed.other
    exact h.no_split s q ⟨x,b⟩ t.complement (fun y g e => e ((l x b y g).mp p))
  exact h.no_split s q ⟨x,b⟩ t (l.off b p)

theorem SeparateOn.division (h : SeparateOn F C) (s : 1 < C.ncard) :
    ∃ P, Query F P ∧ (C ∩ P).Nonempty ∧ (C ∩ Pᶜ).Nonempty ∧
      (C ∩ P).ncard ≤ (C ∩ Pᶜ).ncard := by
  by_contra z
  apply s.not_ge
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  intro x a y b
  apply h x a y b
  intro i
  by_contra n
  let P := {v | F i x v}
  have p : Query F P := .atom _ _
  have l : (C ∩ P).Nonempty := ⟨x,a,(F i).refl _⟩
  have r : (C ∩ Pᶜ).Nonempty := ⟨y,b,n⟩
  rcases le_total (C ∩ P).ncard (C ∩ Pᶜ).ncard with e|e
  · exact z ⟨P,p,l,r,e⟩
  exact z ⟨Pᶜ,p.complement,r,by rw [compl_compl]; exact l,by rw [compl_compl]; exact e⟩

omit [Fintype X] in
theorem Capacity.own (h : Capacity F C m) (k : SeparateOn F C) : C.ncard ≤ m :=
  h _ k (fun _ _ l => l)

theorem parity_capacity (d : ℕ) (r : X → ZMod 2) (h : Quiet F r d)
    (k : SeparateOn F (occupied r)) (s : 2*(occupied r).ncard < 3*2^d) :
    Capacity F (occupied r) (2^d) := by
  induction d generalizing r with
  | zero =>
    rw [pow_zero] at s ⊢
    exact capacity_one _ (by omega)
  | succ d ih =>
    rw [pow_succ] at s ⊢
    by_cases n : 1 < (occupied r).ncard
    · obtain ⟨P,q,a,b,l⟩ := k.division n
      have g := (h.wide k).transfer (P := P) (by omega) q a
      have u := h.query q
      have f : SeparateOn F (occupied (mask r P)) := k.subset
        (by rw [mask_support]; exact Set.inter_subset_left)
      have j := split_size (occupied r) P
      have z := ih _ u f (by rw [mask_support]; omega)
      rw [mask_support] at z
      exact z.double g a b q
    intro V v t
    have l := capacity_one F (show (occupied r).ncard ≤ 1 by omega) V v t
    have m : 0 < 2^d := Nat.pow_pos (by decide)
    omega

theorem parity_gap (r : X → ZMod 2) (h : Quiet F r d) (k : SeparateOn F (occupied r))
    (a : (occupied r).Nonempty) :
    (occupied r).ncard = 2^d ∨ 3*2^d ≤ 2*(occupied r).ncard := by
  rcases lt_or_ge (2*(occupied r).ncard) (3*2^d) with s|s
  · exact .inl (le_antisymm ((parity_capacity d r h k s).own k) (h.separated_size k a))
  exact .inr s


#print axioms Wide.no_split
#print axioms Wide.transfer
#print axioms SeparateOn.division
#print axioms Capacity.own
#print axioms parity_capacity
#print axioms parity_gap

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
