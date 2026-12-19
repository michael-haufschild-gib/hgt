import GaloisForLFunctions.HTGeometry.Distinctions.AmbiguousOrientations
import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfTwoExchanges

/-!
# Copying and the two possible parity tables

On a proper nonempty finite table, even edits leave just one choice of
parity. Prohibition of copies already forces properness.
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

/-- Reorientation preserves an ordinary substitution exactly when the affected
pairs keep their relative polarity, for a table with at least one row. -/
theorem oriented_code (g : Code a p s) [Nonempty X] :
    Code (orient a D) p s ↔ ∀ i, i ∈ D ↔ s i ∈ D := by
  rw [code]
  constructor
  · intro t i
    obtain ⟨x⟩ := ‹Nonempty X›
    have r := Set.ext_iff.mp (t x) i
    rw [reorient_row,reorient_row,mem_toggle,Set.mem_preimage,mem_toggle,g.rows] at r
    tauto
  intro h x
  rw [reorient_row,reorient_row]
  apply Set.ext
  intro i
  rw [mem_toggle,Set.mem_preimage,mem_toggle,h,g.rows]

theorem aligned_valid (e : ∀ i, i ∈ D ↔ s i ∈ D) :
    Valid (orient a D) s ↔ Valid a s := by
  have g : s ⁻¹' D = D := Set.ext fun i => (e i).symm
  rw [reorient_valid]
  simp only [swap_signs,g,toggle_same,zero_toggle]
  rfl

theorem two_agree (q : Third Q) (D : Set Q) (n : i ≠ j) :
    ∃ p r, p ≠ r ∧ (p ∈ D ↔ r ∈ D) := by
  obtain ⟨k,b,c⟩ := q _ _ n
  by_cases e : i ∈ D ↔ j ∈ D
  · exact ⟨i,j,n,e⟩
  by_cases f : i ∈ D ↔ k ∈ D
  · exact ⟨i,k,b,f⟩
  exact ⟨j,k,c,by tauto⟩

theorem no_copy_after (q : Third Q) (t : NoCopy a) (b : Symmetric (orient a D)) :
    NoCopy (orient a D) := by
  intro i j n u
  obtain ⟨r,s,m,e⟩ := two_agree q D n
  apply t _ _ m
  have l (k : Q) : k ∈ D ↔ send r s k ∈ D := by
    by_cases g : k = r
    · rw [g,sends]; exact e
    rw [unchanged g]
  exact (aligned_valid l).mp (b.copies n u m)

theorem Shift.mixed (h : Symmetric a) (g : Shift a D) (b : ¬ Uniform D) : EvenShifts a := by
  obtain ⟨i,m⟩ := not_forall.mp b
  obtain ⟨j,n⟩ := not_forall.mp m
  have e := g.combine (g.conjugate h i j)
  rw [opposite_polarity n] at e
  exact one_pair h (fun k => n (by rw [k])) e

theorem EvenShifts.transfer (h : EvenShifts a)
    (g : Even R.ncard ↔ Even S.ncard)
    (f : R.Finite) (l : S.Finite) :
    Pattern a R ↔ Pattern a S := by
  have k := (h _ ⟨toggle_finite f l,(toggle_even f l).mpr g⟩).valid S
  rw [return_diff] at k
  exact k

theorem EvenShifts.finite [Finite Q] (h : EvenShifts a)
    (u : ∃ S, Pattern a S) (v : ∃ T, ¬ Pattern a T) :
    Completes (Set.range (row a)) := by
  obtain ⟨S,s⟩ := u
  obtain ⟨T,t⟩ := v
  have l (R U : Set Q) (e : Even R.ncard ↔ Even U.ncard) : Pattern a R ↔ Pattern a U :=
    h.transfer e (Set.toFinite _) (Set.toFinite _)
  have b : ¬ (Even S.ncard ↔ Even T.ncard) := fun e => t ((l _ _ e).mp s)
  have r (R : Set Q) : Pattern a R ↔ (Even R.ncard ↔ Even S.ncard) := by
    refine ⟨fun a => by_contra fun g => t ((l R T (by tauto)).mp a),fun g => (l R S g).mpr s⟩
  apply finite_completion.mpr
  intro R
  change Pattern a R ↔ (Even R.ncard ↔ Pattern a ∅)
  rw [r,r ∅,Set.ncard_empty]
  have g : Even (0 : ℕ) := ⟨0,rfl⟩
  tauto

theorem complete_shifts (h : Completes (Set.range (row a))) : EvenShifts a :=
  fun _ g S => (h.moves g S).mpr

theorem proper_table [Nontrivial Q] (h : NoCopy a) : ∃ S, ¬ Pattern a S := by
  by_contra b
  obtain ⟨i,j,n⟩ := exists_pair_ne Q
  exact h _ _ n fun S _ => by_contra fun l => b ⟨_,l⟩

theorem parity_iff [Nontrivial Q] [Finite Q] (d : Reduced a) (h : Pure a) :
    EvenShifts a ↔ Set.range (row a) = evenReports Q ∨
      Set.range (row a) = (evenReports Q)ᶜ := by
  rw [← finite_form]
  refine ⟨fun g => g.finite ?_ (proper_table (h.no_copy d)),complete_shifts⟩
  obtain ⟨i,j,n⟩ := exists_pair_ne Q
  obtain ⟨U,k,_⟩ := h.1.oriented d n
  exact ⟨U,k⟩

#print axioms oriented_code
#print axioms aligned_valid
#print axioms two_agree
#print axioms no_copy_after
#print axioms Shift.mixed
#print axioms EvenShifts.transfer
#print axioms EvenShifts.finite
#print axioms complete_shifts
#print axioms proper_table
#print axioms parity_iff

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
