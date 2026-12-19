import GaloisForLFunctions.HTGeometry.Distinctions.SufficientQuestions

/-!
# An irreplaceable question must isolate one atom

A question indispensable for one comparison remains the only
witness on every smaller affirmative item and every smaller
retained part. A split of that part would both require and
forbid a yes answer. The remaining part is an atom.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Bases

def Alone (S : Set (Loss B)) (u : Loss B) (i : Item B) (r : B) :=
  ∀ v ∈ S, Sees v i r → v = u

theorem indispensable (_h : Faithful S) :
    ¬ Faithful (S \ {u}) ↔ ∃ i : Item B, ∃ r ≠ (⊥ : B), r < i.val ∧ Alone S u i r := by
  constructor
  · intro n
    by_contra a
    apply n
    apply sufficient.mpr
    intro i r e l
    by_contra g
    exact a ⟨i,r,e,l,fun v m t => by_contra fun d => g ⟨v,⟨m,d⟩,t⟩⟩
  rintro ⟨i,r,e,l,t⟩ k
  obtain ⟨v,m,b⟩ := sufficient.mp k i _ e l
  exact m.2 (t _ m.1 b)

theorem Alone.smaller (k : Alone S u i r) (h : Faithful S)
    (a : j ≤ i) (b : c ≤ r) (n : c ≠ ⊥) (l : c ≤ j.val) : Sees u j c := by
  obtain ⟨v,m,t⟩ := enough h n l
  exact k _ m (t.above a b) ▸ t

theorem Alone.atom (k : Alone S u i r) (h : Faithful S) (n : r ≠ ⊥)
    (t : r < i.val) : IsAtom r := by
  refine ⟨n,fun c l => by_contra fun m => ?_⟩
  have a : r ⊓ cᶜ ≠ ⊥ := mt without.mpr l.not_ge
  have b : r ⊓ cᶜ < i.val ⊓ cᶜ := by
    refine lt_of_le_of_ne (inf_le_inf_right _ t.le) fun e => t.not_ge ?_
    exact cases_le (inf_le_right.trans l.le) (e.ge.trans inf_le_left)
  let j : Item B := ⟨_,bigger a b,fun e => i.property.2
    (top_unique (e.ge.trans inf_le_left))⟩
  have d := k.smaller h (j := j) (show j.val ≤ i.val from inf_le_left) inf_le_left a b.le
  have g := k.smaller h le_rfl l.le m (l.le.trans t.le)
  exact misses.mp g.2 (top_unique ((yes_iff.mp d.1).ge.trans (u.mono inf_le_right)))

theorem marked_atom (a : IsAtom r) : u.must r ≠ ⊥ ↔ u.Keeps r := by
  refine ⟨fun n => fixed_lower.mpr ((a.le_iff_eq n).mp (u.below r)),fun g => ?_⟩
  rw [g.lower]
  exact a.1

#print axioms indispensable
#print axioms Alone.smaller
#print axioms Alone.atom
#print axioms marked_atom

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
