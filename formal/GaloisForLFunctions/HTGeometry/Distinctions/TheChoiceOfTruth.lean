import GaloisForLFunctions.HTGeometry.Distinctions.ComparisonsInSmallTables

/-!
# A single choice determines the entire logic

In the inferred order, tied but distinct items can be
compared in the actual logic exactly when the greater one
is truth. Every tie lies at the very top.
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

def Highest {X : Type*} (A : Set (Setoid X)) (x : X) := ∀ y, Entails A y x

def Resolve {X : Type*} (A : Set (Setoid X)) (t x y : X) :=
  Entails A x y ∧ (x = y ∨ y = t ∨ ¬ Entails A y x)

theorem tied_above (k : regional S) (l : Entails (answers '' S) x y)
    (r : Entails (answers '' S) y x) (n : x ≠ y) : Highest (answers '' S) y := by
  by_cases a : Ample B
  · exact (n (le_antisymm ((implication a k).mp l) ((implication a k).mp r))).elim
  by_cases t : Wide (⊤ : B)
  · have m := (square_comparison k ⟨a,t⟩).mp l
    exact fun _ => (square_comparison k ⟨a,t⟩).mpr (.inr fun e =>
      n ((m.resolve_right (fun d => d e)).trans e.symm))
  exact fun _ => trivial_comparison k (trivial_iff.mpr t) _ _

theorem actual_top (k : regional S) :
    Highest (answers '' S) (⊤ : B) := fun _ => comparison_sound k le_top

theorem resolved (k : regional S) :
    Resolve (answers '' S) ⊤ x y ↔ x ≤ y := by
  by_cases a : Ample B
  · rw [Resolve,implication a k,implication a k]
    exact ⟨And.left,fun t => ⟨t,or_iff_not_imp_left.mpr fun n =>
      .inr (fun b => n (le_antisymm t b))⟩⟩
  have c : x ≤ y ↔ x = ⊥ ∨ x = y ∨ y = ⊤ :=
    eq_iff_iff.mp (congrFun (congrFun (short_order a) x) y)
  by_cases t : Wide (⊤ : B)
  · rw [Resolve,square_comparison k ⟨a,t⟩,square_comparison k ⟨a,t⟩,c]
    refine ⟨?_,?_⟩
    · rintro ⟨_,rfl|rfl|p⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      exact .inl (not_not.mp (not_or.mp p).2)
    rintro (rfl|rfl|rfl)
    · refine ⟨.inl rfl,?_⟩
      rcases eq_or_ne y ⊥ with e|n
      · exact .inl e.symm
      exact .inr (.inr (not_or.mpr ⟨n,not_not.mpr rfl⟩))
    · exact ⟨eq_or_ne _ _,.inl rfl⟩
    exact ⟨.inr t.1,.inr (.inl rfl)⟩
  have b := trivial_iff.mpr t
  refine ⟨?_,fun l => ⟨comparison_sound k l,?_⟩⟩
  · rintro ⟨_,e|e|p⟩
    · exact e.le
    · rw [e]; exact le_top
    exact (p (trivial_comparison k b _ _)).elim
  exact (b y).elim (fun e => .inl ((le_bot_iff.mp (l.trans e.le)).trans e.symm))
    (fun e => .inr (.inl e))

#print axioms tied_above
#print axioms actual_top
#print axioms resolved

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
