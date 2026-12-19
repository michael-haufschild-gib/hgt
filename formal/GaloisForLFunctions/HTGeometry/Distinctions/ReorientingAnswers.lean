import GaloisForLFunctions.HTGeometry.Distinctions.NamesFromMarks
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteDifferences
import GaloisForLFunctions.HTGeometry.Distinctions.SplitParity
import GaloisForLFunctions.HTGeometry.Distinctions.SubstitutionOfOneAnswer

/-!
# Coordinates after forgetting the positive side

Any two different symmetric presentations with the same marks agree
up to relabelling positions and complementing some answers.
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

/-- Reorient any subfamily of the recovered cuts. -/
def orient (a : Q → Set X) (D : Set Q) (i : Q) := if i ∈ D then (a i)ᶜ else a i

theorem member_orient (x : X) (i : Q) :
    x ∈ orient a D i ↔ ¬ (i ∈ D ↔ x ∈ a i) := by
  by_cases h : i ∈ D <;> simp [orient,h]

theorem reorient_row (a : Q → Set X) (D : Set Q) (x : X) :
    row (orient a D) x = toggle D (row a x) := Set.ext fun i => member_orient _ _

theorem twice_orient (a : Q → Set X) (D : Set Q) : orient (orient a D) D = a := by
  funext i
  by_cases h : i ∈ D <;> simp [orient,h]

theorem same_name (a : Q → Set X) (D : Set Q) (i : Q) : cut (orient a D i) = cut (a i) := by
  by_cases h : i ∈ D <;> simp [orient,h,cut_compl]

theorem reorient_marks (a : Q → Set X) (D : Set Q) :
    missing (orient a D) = missing a := by
  apply same_bits
  ext S
  change (∃ i, S = orient a D i ∨ S = (orient a D i)ᶜ) ↔ ∃ i, S = a i ∨ S = (a i)ᶜ
  exact exists_congr fun i => by rw [← same_cut,← same_cut,same_name]

theorem Different.orient (h : Different a) (D : Set Q) : Different (orient a D) := by
  intro i j l
  rw [← same_cut,same_name,same_name] at l
  exact h _ _ (same_cut.mp l)

theorem reorient_reduced (d : Reduced a) (h : Different a) (D : Set Q) :
    Reduced (orient a D) := by
  refine ⟨(h.orient D).injective,fun x y g => d.2 ?_⟩
  rw [reorient_row,reorient_row] at g
  exact (toggle_twice D _).symm.trans ((congrArg (toggle D) g).trans (toggle_twice D _))

theorem reorient_pattern :
    Pattern (orient a D) S ↔ Pattern a (toggle D S) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,by rw [reorient_row,toggle_twice]⟩
  rintro ⟨x,g⟩
  exact ⟨x,by rw [reorient_row,g,toggle_twice]⟩

theorem same_marks (h : Symmetric a) (k : Symmetric c) (m : Different a)
    (n : Different c) (w : missing a = missing c) :
    ∃ e : Q ≃ P, ∃ D, c ∘ e = orient a D := by
  obtain ⟨e,b,_⟩ := correspondence h k m n w
  refine ⟨e,{i | c (e i) ≠ a i},?_⟩
  funext i
  rw [Function.comp_apply,orient,Set.mem_setOf_eq]
  split
  next u =>
    rw [(b i).resolve_left (Ne.symm u),compl_compl]
  next u => exact not_not.mp u

/-- The valid substitutions for a new orientation, in the original coordinates. -/
theorem reorient_valid :
    Valid (orient a D) s ↔
      ∀ S, Pattern a S → Pattern a (toggle D (s ⁻¹' toggle D S)) := by
  constructor
  · intro h S g
    exact reorient_pattern.mp (h _ (reorient_pattern.mpr (by rw [toggle_twice]; exact g)))
  intro h S b
  exact reorient_pattern.mpr (by simpa only [toggle_twice] using h _ (reorient_pattern.mp b))

theorem swap_signs (s : Q → Q) (D S : Set Q) :
    toggle D (s ⁻¹' toggle D S) = toggle (toggle D (s ⁻¹' D)) (s ⁻¹' S) := by
  rw [toggle_assoc]
  rfl

#print axioms member_orient
#print axioms reorient_row
#print axioms twice_orient
#print axioms same_name
#print axioms reorient_marks
#print axioms Different.orient
#print axioms reorient_reduced
#print axioms reorient_pattern
#print axioms same_marks
#print axioms reorient_valid
#print axioms swap_signs

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
