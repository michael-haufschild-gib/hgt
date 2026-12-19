import GaloisForLFunctions.HTGeometry.Distinctions.AnonymousAnswers

/-!
# Detecting implication by singleton answer classes

The order comparison with a visible target can be read by
checking which tests isolate each input. Tests forgetting a
region suffice. In particular, no labelling of answers or
choice of top, bottom or complement is used in the test.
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

def Zero {X : Type*} (A : Set (Setoid X)) (x : X) := ∀ R ∈ A, Isolated R x

def Small {X : Type*} (A : Set (Setoid X)) (x : X) :=
  ∃ R ∈ A, (∃ a b, a ≠ b ∧ R a b) ∧ Isolated R x

def Below {X : Type*} (A : Set (Setoid X)) (x y : X) :=
  ∀ R ∈ A, Isolated R y → Isolated R x

def Largest {X : Type*} (A : Set (Setoid X)) (x : X) (R : Setoid X) :=
  R ∈ A ∧ Isolated R x ∧ ∀ T ∈ A, Isolated T x → T ≤ R

def regional (S : Set (Loss B)) := ∀ r : B, forget r ∈ S

theorem all_regional : regional (Set.univ : Set (Loss B)) := fun _ => Set.mem_univ _

theorem regions_only : regional (Set.range (forget (B := B))) := fun _ => Set.mem_range_self _

theorem zero_test (h : Ample B) (k : regional S) :
    Zero (answers '' S) x ↔ x = ⊥ := by
  constructor
  · intro t
    have a := (isolated_forget h.wide_top).mp (t _ ⟨_,k ⊤,rfl⟩)
    rwa [compl_top,le_bot_iff] at a
  rintro rfl _ ⟨u,_,rfl⟩
  exact isolated_bound.mpr (by rw [compl_bot]; exact forget_top _)

theorem collision_exists :
    (∃ a b, a ≠ b ∧ answers u a b) ↔ u ≠ ⊥ := by
  constructor
  · rintro ⟨a,b,n,t⟩ e
    rw [e] at t
    exact n t
  intro n
  obtain ⟨x,t⟩ := changes n
  exact ⟨x,_,fun e => t e.symm,same_upper _ _⟩

theorem small_test (k : regional S) :
    Small (answers '' S) x ↔ Wide xᶜ := by
  constructor
  · rintro ⟨_,⟨u,_,rfl⟩,n,t⟩
    exact wide.mp fun e => collision_exists.mp n (bot_unique ((isolated_bound.mp t).trans e.le))
  intro a
  exact ⟨_,⟨_,k xᶜ,rfl⟩,collision_exists.mpr (wide.mpr a),isolated_bound.mpr le_rfl⟩

theorem weak (l : x ≤ y) : Below (answers '' S) x y := by
  rintro _ ⟨u,_,rfl⟩ h
  exact isolated_iff.mpr fun z t => isolated_iff.mp h _ (t.trans l)

theorem below_test (k : regional S) (a : Wide yᶜ) :
    Below (answers '' S) x y ↔ x ≤ y := by
  refine ⟨fun t => ?_,weak⟩
  have b := t _ ⟨_,k yᶜ,rfl⟩ (isolated_bound.mpr le_rfl)
  simpa only [compl_compl] using (isolated_forget a).mp b

theorem maximum_test (k : regional S) (x : B) :
    Largest (answers '' S) x (answers (forget xᶜ)) := by
  refine ⟨⟨_,k _,rfl⟩,isolated_bound.mpr le_rfl,?_⟩
  rintro _ ⟨u,_,rfl⟩ t
  exact fibers_order.mpr (isolated_bound.mp t)

theorem largest_test (k : regional S) :
    Largest (answers '' S) x R ↔ R = answers (forget xᶜ) := by
  have m := maximum_test k x
  exact ⟨fun h => le_antisymm (m.2.2 _ h.1 h.2.1) (h.2.2 _ m.1 m.2.1),
    fun t => t.symm ▸ m⟩

#print axioms zero_test
#print axioms collision_exists
#print axioms small_test
#print axioms below_test
#print axioms maximum_test
#print axioms largest_test

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
