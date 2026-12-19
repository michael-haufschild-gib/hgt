import GaloisForLFunctions.HTGeometry.Distinctions.ParityFromTwoOrientations

/-!
# Exactly which orientations admit pure exchange?

At four columns, opposite pairs of changes have the same support on
the even half of the cube. An odd edit of the odd half creates exactly
this obstruction. No other number of positions has the exception.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


open Records Laws Equiv

variable {R S T' : Set Q} {e f : Equiv.Perm Q}

open Contrast

theorem test_odd (n : Nat.card Q = 4) :
    OddRow a ↔ ∃ x, ¬Even (row a x).ncard := by
  letI := Nat.finite_of_card_ne_zero (α := Q) (by omega)
  apply exists_congr
  intro x
  have e := Set.ncard_le_ncard (Set.subset_univ (row a x))
  rw [Set.ncard_univ,n] at e
  rw [Nat.even_iff]
  omega

theorem four_rows [Nontrivial Q] (d : Reduced a) (h : Pure a) (n : Nat.card Q = 4)
    (g : EvenShifts a) (x : X) : ¬Even (row a x).ncard := by
  letI := Nat.finite_of_card_ne_zero (α := Q) (by omega)
  obtain ⟨y,b⟩ := (test_odd n).mp ((no_coincidence d h.1).mp (h.no_coincidence d) n)
  rcases (parity_iff d h).mp g with l|l
  · exact (b (l.le (Set.mem_range_self y))).elim
  exact l.le (Set.mem_range_self x)

theorem four_test [Nontrivial Q] (d : Reduced a) (h : Pure a) (n : Nat.card Q = 4)
    (s : Symmetric (orient a D)) :
    OddRow (orient a D) ↔ Even D.ncard := by
  letI := Nat.finite_of_card_ne_zero (α := Q) (by omega)
  obtain ⟨x,p⟩ := (test_odd n).mp ((no_coincidence d h.1).mp (h.no_coincidence d) n)
  have l (y : X) : Even (row (orient a D) y).ncard ↔
      (Even D.ncard ↔ Even (row a y).ncard) := by
    rw [reorient_row,toggle_even (Set.toFinite _) (Set.toFinite _)]
  rw [test_odd n]
  constructor
  · rintro ⟨y,q⟩
    rcases (symmetry_after h.1).mp s with u|u
    · rcases uniform_iff.mp u with rfl|rfl
      · rw [Set.ncard_empty]; exact ⟨0,rfl⟩
      rw [Set.ncard_univ,n]; exact ⟨2,rfl⟩
    exact by_contra fun k => q ((l y).mpr (iff_of_false k (four_rows d h n u y)))
  intro g
  exact ⟨x,fun k => p (((l x).mp k).mp g)⟩

theorem pure_after [Nontrivial Q] (d : Reduced a) (h : Pure a) (q : Third Q) (D : Set Q) :
    Pure (orient a D) ↔ (Uniform D ∨ EvenShifts a) ∧ (Nat.card Q = 4 → Even D.ncard) := by
  have r := reorient_reduced d (third h.1 d.1 q) D
  rw [pure r,← symmetry_after h.1]
  constructor
  · rintro ⟨s,_,c⟩
    refine ⟨s,fun n => ?_⟩
    letI := Nat.finite_of_card_ne_zero (α := Q) (by omega)
    exact (four_test d h n s).mp ((no_coincidence r s).mp c n)
  rintro ⟨s,b⟩
  refine ⟨s,no_copy_after q (h.no_copy d) s,?_⟩
  intro i j k l p e
  have a := exhaustive r s p e
  exact a.parity.mp e ((four_test d h a.count s).mpr (b a.count))

theorem finite_orientations [Nontrivial Q] [Finite Q]
    (d : Reduced a) (h : Pure a) (q : Third Q) (D : Set Q) :
    Pure (orient a D) ↔
      ((D = ∅ ∨ D = Set.univ) ∨ Set.range (row a) = evenReports Q ∨
        Set.range (row a) = (evenReports Q)ᶜ) ∧ (Nat.card Q = 4 → Even D.ncard) := by
  rw [pure_after d h q,uniform_iff,parity_iff d h]

#print axioms test_odd
#print axioms four_rows
#print axioms four_test
#print axioms pure_after
#print axioms finite_orientations

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
