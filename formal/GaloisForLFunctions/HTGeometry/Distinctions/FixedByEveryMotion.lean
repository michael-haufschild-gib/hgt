import GaloisForLFunctions.HTGeometry.Distinctions.FromTheNakedSets

/-!
# The two labels fixed by all reversals

The ends of the order are fixed by every reversal.
The reversal of the coarsest reading moves every other
label. If any block is present only one end is isolated.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

variable {x y z : X}

open Loss

variable {R T : Setoid X}

def Motion (L : BooleanAlgebra X) (R : Setoid X) (x y : X) :=
  letI := L
  ∃ u : Loss X, answers u = R ∧ u.turn x = y

def Still (A : Set (Setoid X)) (L : BooleanAlgebra X) (x : X) :=
  ∀ R ∈ A, Motion L R x x

def zeroLabel (L : BooleanAlgebra X) : X :=
  letI := L
  ⊥

theorem motion [h : BooleanAlgebra X] {u : Loss X} :
    Motion h (answers u) x y ↔ u.turn x = y := by
  constructor
  · rintro ⟨v,e,t⟩
    rwa [Answers.faithful e] at t
  exact fun k => ⟨_,rfl,k⟩

theorem Interprets.reverse (m : Interprets A L) (r : R ∈ A) (x : X) :
    ∃! y, Motion L R x y := by
  letI := L
  obtain ⟨u,rfl,_⟩ := by_maxima.mpr (m.2 R r)
  exact ⟨_,motion.mpr rfl,fun _ l => (motion.mp l).symm⟩

theorem Interprets.reversible (m : Interprets A L) (r : R ∈ A) :
    Motion L R x y ↔ Motion L R y x := by
  letI := L
  obtain ⟨u,rfl,_⟩ := by_maxima.mpr (m.2 R r)
  rw [motion,motion]
  exact ⟨by rintro rfl; exact u.reversal _,by rintro rfl; exact u.reversal _⟩

theorem still_iff (m : Interprets A L) :
    Still A L x ↔ x = zeroLabel L ∨ x = truth L := by
  letI := L
  obtain ⟨S,k,rfl⟩ := legal_iff.mp m
  constructor
  · intro t
    have g := stationary.mp (motion.mp (t _ ⟨_,k ⊤,rfl⟩))
    rcases forget_keeps.mp g with h|h
    · exact .inr (top_unique h)
    exact .inl (compl_eq_top.mp (top_unique h))
  rintro (rfl|rfl) _ ⟨u,_,rfl⟩
  · exact motion.mpr (stationary.mpr u.keeps_bot)
  exact motion.mpr (stationary.mpr u.keeps_top)

theorem still_truth (m : Interprets A L) (b : (ungroup A).Nonempty) :
    x = truth L ↔ Still A L x ∧ ¬Zero A x := by
  letI := L
  rw [still_iff m]
  obtain ⟨S,k,rfl⟩ := legal_iff.mp m
  have t := (Blocks.nonempty (from_regional k)).mp b
  rw [zero_iff t k]
  exact ⟨by rintro rfl; exact ⟨.inr rfl,t.1⟩,fun w => w.1.resolve_left w.2⟩

#print axioms motion
#print axioms Interprets.reverse
#print axioms Interprets.reversible
#print axioms still_iff
#print axioms still_truth

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
