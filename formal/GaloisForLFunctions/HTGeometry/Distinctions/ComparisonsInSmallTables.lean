import GaloisForLFunctions.HTGeometry.Distinctions.UniqueGrouping
import GaloisForLFunctions.HTGeometry.Distinctions.FourStatements

/-!
# The inferred comparisons when reconstruction is ambiguous

The candidate order is a preorder in every model. In a
square, all three nonzero statements are tied at the top.
For a trivial table all statements tie.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

open Refinements

theorem no_marker_identity :
    ¬Marker A (answers (⊥ : Loss B)) z :=
  fun h => h.1 (h.2 z (fun _ l => Eq.symm l) (fun _ _ t => t))

theorem trivial_comparison (k : regional S) (h : TrivialQuestions B) (x y : B) :
    Entails (answers '' S) x y := by
  rintro D ⟨a,R,r,t⟩ _
  obtain rfl := (one_test h k).mp r.1
  rcases t with rfl|⟨_,m,_⟩
  · exact fun _ l => Eq.symm l
  exact (no_marker_identity m).elim

theorem square_comparison (k : regional S) (h : Square B) :
    Entails (answers '' S) x y ↔ x = ⊥ ∨ y ≠ ⊥ := by
  constructor
  · intro t
    by_cases n : y = ⊥
    · subst y
      let R := answers (forget (⊤ : B))
      have m := maximum_test k ⊥
      rw [compl_bot] at m
      have a : Isolated R x := t _ ⟨_,_,m,.inl rfl⟩ m.2.1
      have l := (isolated_forget h.2).mp a
      rw [compl_top,le_bot_iff] at l
      exact .inl l
    exact .inr n
  intro t D a l
  obtain ⟨z,R,r,p⟩ := a
  rcases (two_tests h.1 k).mp r.1 with rfl|rfl
  · rcases p with rfl|⟨_,m,_⟩
    · exact fun _ g => Eq.symm g
    exact (no_marker_identity m).elim
  rcases p with rfl|⟨b,m,rfl⟩
  · have d := (isolated_forget h.2).mp l
    rw [compl_top,le_bot_iff] at d
    exact (zero_iff h.2 k).mpr (t.resolve_right (fun n => n d)) _ r.1
  by_cases v : x = ⊥
  · exact .inl ((zero_iff h.2 k).mpr v)
  exact .inr (top_answers.mpr (iff_of_false v (mt (zero_iff h.2 k).mpr m.1)))

theorem comparison_sound (k : regional S) (l : x ≤ y) :
    Entails (answers '' S) x y := by
  by_cases a : Ample B
  · exact (implication a k).mpr l
  by_cases t : Wide (⊤ : B)
  · exact (square_comparison k ⟨a,t⟩).mpr
      (or_iff_not_imp_right.mpr fun n => le_bot_iff.mp (l.trans (not_not.mp n).le))
  exact trivial_comparison k (trivial_iff.mpr t) _ _

#print axioms no_marker_identity
#print axioms trivial_comparison
#print axioms square_comparison
#print axioms comparison_sound

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
