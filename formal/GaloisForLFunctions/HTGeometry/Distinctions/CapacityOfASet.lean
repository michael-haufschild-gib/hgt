import GaloisForLFunctions.HTGeometry.Distinctions.ParityTests

/-!
# The capacity of a family of histories

A population has capacity at most m if at most m
distinguishable histories can vary only where it varies.
Capacity doubles at most when a split is added whose
two parts respect the same constant tests.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


def Fixed (C P : Set X) := ∀ x ∈ C, ∀ y ∈ C, x ∈ P ↔ y ∈ P

def Transfers (F : I → Setoid X) (U V : Set X) :=
  ∀ Q, Query F Q → Fixed U Q → Fixed V Q

def Capacity (F : I → Setoid X) (U : Set X) (m : ℕ) :=
  ∀ V, SeparateOn F V → Transfers F U V → V.ncard ≤ m

theorem Fixed.smaller (t : Fixed C Q) (s : U ⊆ C) : Fixed U Q :=
  fun x p y l => t x (s p) y (s l)

theorem Fixed.other (t : Fixed C Qᶜ) : Fixed C Q :=
  fun x p y l => not_iff_not.mp (t x p y l)

theorem Fixed.off (t : Fixed C Q) (u : x ∈ C) (n : x ∉ Q) : ∀ y ∈ C, y ∉ Q :=
  fun y v m => n ((t x u y v).mpr m)

theorem fixed_cases (u : (C ∩ P).Nonempty) (v : (C ∩ Pᶜ).Nonempty)
    (l : Fixed (C ∩ P) Q) (r : Fixed (C ∩ Pᶜ) Q) :
    Fixed C Q ∨ Fixed C (toggle P Q) := by
  obtain ⟨x,a⟩ := u
  obtain ⟨y,b⟩ := v
  by_cases e : x ∈ Q ↔ y ∈ Q
  · left
    have w (z) (p : z ∈ C) : z ∈ Q ↔ x ∈ Q := by
      by_cases t : z ∈ P
      · exact l z ⟨p,t⟩ x a
      exact (r z ⟨p,t⟩ y b).trans e.symm
    exact fun z i k j => (w z i).trans (w k j).symm
  right
  have w (z) (p : z ∈ C) : z ∈ toggle P Q ↔ x ∉ Q := by
    rw [mem_toggle]
    by_cases t : z ∈ P
    · rw [l z ⟨p,t⟩ x a]
      tauto
    rw [r z ⟨p,t⟩ y b]
    tauto
  exact fun z i k j => (w z i).trans (w k j).symm

theorem Transfers.split (s : Transfers F C U) (g : Transfers F (C ∩ P) (C ∩ Pᶜ))
    (a : (C ∩ P).Nonempty) (b : (C ∩ Pᶜ).Nonempty) (q : Query F P)
    (p : V ⊆ U) (k : Fixed V P) : Transfers F (C ∩ P) V := by
  intro Q t l
  rcases fixed_cases a b l (g Q t l) with e|e
  · exact (s _ t e).smaller p
  have h := (s _ (q.xor t) e).smaller p
  intro x m y n
  have z := h x m y n
  rw [mem_toggle,mem_toggle,k x m y n] at z
  tauto

variable [Fintype X] {m : ℕ}

theorem split_size (C P : Set X) : (C ∩ P).ncard + (C ∩ Pᶜ).ncard = C.ncard := by
  rw [← Set.ncard_union_eq (show Disjoint (C ∩ P) (C ∩ Pᶜ) from
    Set.disjoint_left.mpr fun _ h k => k.2 h.2),Set.inter_union_compl]

theorem capacity_one (F : I → Setoid X) (u : U.ncard ≤ 1) : Capacity F U 1 := by
  intro V t l
  apply (Set.ncard_le_one (Set.toFinite _)).mpr
  intro x a y b
  apply t x a y b
  intro i
  have z : Fixed U {v | F i x v} := fun p c q d => by
    rw [(Set.ncard_le_one (Set.toFinite _)).mp u p c q d]
  exact (l _ (.atom i x) z x a y b).mp ((F i).refl x)

theorem Capacity.double (k : Capacity F (C ∩ P) m)
    (g : Transfers F (C ∩ P) (C ∩ Pᶜ)) (a : (C ∩ P).Nonempty)
    (b : (C ∩ Pᶜ).Nonempty) (q : Query F P) : Capacity F C (m * 2) := by
  intro V t l
  rw [← split_size V P,Nat.mul_two]
  exact Nat.add_le_add
    (k _ (t.subset Set.inter_subset_left) (l.split g a b q Set.inter_subset_left
      (fun _ v _ w => iff_of_true v.2 w.2)))
    (k _ (t.subset Set.inter_subset_left) (l.split g a b q Set.inter_subset_left
      (fun _ v _ w => iff_of_false v.2 w.2)))


#print axioms Fixed.smaller
#print axioms Fixed.other
#print axioms Fixed.off
#print axioms fixed_cases
#print axioms Transfers.split
#print axioms split_size
#print axioms capacity_one
#print axioms Capacity.double

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
