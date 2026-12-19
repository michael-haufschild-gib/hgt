import GaloisForLFunctions.HTGeometry.Distinctions.QuandleOfLosses

/-!
# Three possible return laws for a repeated pair

Alternate the elementary reversals and compare all statements
after one, two or three repetitions. The least common return
is prescribed by equality and recovery, with no assigned clock.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def alternate (u v : Step B) (x : B) := u.val.turn (v.val.turn x)

theorem one_return : (∀ x, alternate u v x = x) ↔ u = v := by
  refine ⟨fun h => Subtype.ext (turn_injective (funext fun x => ?_)),?_⟩
  · have t := h (v.val.turn x)
    rwa [alternate,v.val.reversal] at t
  rintro rfl
  exact u.val.reversal

theorem two_returns :
    (∀ x, alternate u v (alternate u v x) = x) ↔ u = v ∨ Adequate {u,v} := by
  rw [← fixed_iff,reflect_fixed]
  constructor
  · intro h x
    have t := congrArg u.val.turn (h (v.val.turn x))
    rw [alternate,alternate,v.val.reversal,u.val.reversal] at t
    exact t.symm
  intro h x
  rw [alternate,alternate,h _,u.val.reversal,v.val.reversal]

theorem turn_braid (h : reflect u v ≠ v) (x : B) :
    u.val.turn (v.val.turn (u.val.turn x)) = v.val.turn (u.val.turn (v.val.turn x)) := by
  rw [← conjugate,third h,conjugate]

theorem triple_return (h : reflect u v ≠ v) (x : B) :
    alternate u v (alternate u v (alternate u v x)) = x := by
  rw [alternate,alternate,alternate,turn_braid h,v.val.reversal,u.val.reversal,v.val.reversal]

theorem three_returns :
    (∀ x, alternate u v (alternate u v (alternate u v x)) = x) ↔ ¬Adequate {u,v} := by
  constructor
  · intro h a
    have t := (two_returns (u := u) (v := v)).mpr (.inr a)
    exact (pair_reflect.mp a).1 (one_return.mp fun x => (t (alternate u v x)).symm.trans (h x))
  intro a
  by_cases n : u = v
  · subst v
    intro x
    rw [one_return.mpr rfl,one_return.mpr rfl,one_return.mpr rfl]
  exact triple_return fun t => a ((fixed_iff.mp t).resolve_left n)

theorem two_exact :
    (¬(∀ x, alternate u v x = x) ∧ (∀ x, alternate u v (alternate u v x) = x)) ↔
      Adequate {u,v} := by
  rw [one_return,two_returns]
  exact ⟨fun ⟨n,t⟩ => t.resolve_left n,fun k => ⟨(pair_reflect.mp k).1,.inr k⟩⟩

theorem three_exact :
    (¬(∀ x, alternate u v x = x) ∧ ¬(∀ x, alternate u v (alternate u v x) = x) ∧
      (∀ x, alternate u v (alternate u v (alternate u v x)) = x)) ↔ reflect u v ≠ v := by
  rw [one_return,two_returns,three_returns,← fixed_iff]
  exact ⟨fun h => h.2.1,fun h => ⟨fun e => h (fixed_iff.mpr (.inl e)),h,
    fun t => h (fixed_iff.mpr (.inr t))⟩⟩

#print axioms one_return
#print axioms two_returns
#print axioms turn_braid
#print axioms three_returns
#print axioms two_exact
#print axioms three_exact

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
