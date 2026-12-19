import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicCompatibility

/-!
# The orientation law including zero, one or two questions

When the same cut occurs twice under opposite orientations, its two
sides must be reversed together to keep the columns distinct.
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

/-- Complementary columns may not be oriented to coincide. -/
def Coherent (a : Q → Set X) (D : Set Q) :=
  ∀ i j, a i = (a j)ᶜ → (i ∈ D ↔ j ∈ D)

theorem reduced_iff (d : Reduced a) :
    Reduced (orient a D) ↔ Coherent a D := by
  constructor
  · intro t i j h
    by_cases l : i = j
    · rw [l]
    have e : orient a D i ≠ orient a D j := fun k => l (t.1 k)
    by_cases p : i ∈ D <;> by_cases q : j ∈ D <;> simp [orient,h,p,q] at e ⊢
  intro h
  constructor
  · intro i j b
    by_cases p : i ∈ D <;> by_cases q : j ∈ D <;> simp only [orient,p,q,ite_true,ite_false] at b
    · exact d.1 (compl_injective b)
    · exact (q ((h j i b.symm).mpr p)).elim
    · exact (p ((h i j b).mpr q)).elim
    exact d.1 b
  intro x y b
  rw [reorient_row,reorient_row] at b
  exact d.2 ((toggle_twice D _).symm.trans ((congrArg (toggle D) b).trans (toggle_twice D _)))

theorem at_most_two (q : ¬ Third Q) : Finite Q := by
  unfold Third at q
  obtain ⟨i,r⟩ := not_forall.mp q
  obtain ⟨j,s⟩ := not_forall.mp r
  obtain ⟨_,b⟩ := Classical.not_imp.mp s
  apply Set.finite_univ_iff.mp
  apply (Set.finite_singleton j).insert i |>.subset
  intro k _
  by_cases t : k = i
  · exact .inl t
  exact .inr (show k = j from by_contra fun l => b ⟨k,Ne.symm t,Ne.symm l⟩)

theorem every_cardinality (d : Reduced a) (h : Pure a) (D : Set Q) :
    Reduced (orient a D) ∧ Pure (orient a D) ↔
      Coherent a D ∧ (Uniform D ∨ EvenShifts a) ∧ (Nat.card Q = 4 → Even D.ncard) := by
  have v (s : Symmetric (orient a D)) (r : Reduced (orient a D)) :
      NoCoincidence (orient a D) ↔ (Nat.card Q = 4 → Even D.ncard) := by
    constructor
    · intro t n
      letI := Nat.finite_of_card_ne_zero (α := Q) (by omega)
      haveI : Nontrivial Q := by
        apply not_subsingleton_iff_nontrivial.mp
        intro k
        obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card Q by omega)).1
        have l : ({i} : Set Q) = Set.univ := Set.eq_univ_of_forall fun j => k.elim j i
        rw [← Set.ncard_univ,← l,Set.ncard_singleton] at n
        omega
      exact (four_test d h n s).mp ((no_coincidence r s).mp t n)
    intro t i j k l b e
    letI : Nontrivial Q := ⟨i,j,b.1⟩
    have u := exhaustive r s b e
    exact u.parity.mp e ((four_test d h u.count s).mpr (t u.count))
  rw [← reduced_iff d,← symmetry_after h.1]
  refine and_congr_right fun r => ?_
  rw [pure r]
  refine and_congr_right fun s => ?_
  rw [v s r]
  have c : NoCopy (orient a D) := by
    by_cases q : Third Q
    · exact no_copy_after q (h.no_copy d) s
    letI := at_most_two q
    intro i j n g
    letI : Nontrivial Q := ⟨i,j,n⟩
    apply (no_copy r s).mpr _ i j n g
    intro f
    apply (no_copy d h.1).mp (h.no_copy d)
    intro S
    have t := reorient_pattern.mp (show Pattern (orient a D) (toggle D S) from f _)
    rwa [toggle_twice] at t
  exact and_iff_right c

#print axioms reduced_iff
#print axioms at_most_two
#print axioms every_cardinality

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
