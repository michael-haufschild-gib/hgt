import GaloisForLFunctions.HTGeometry.Distinctions.ForcedReversal

/-!
# The Boolean distance of a reversal

Symmetric difference measures which answers change. The order
interval of possible completions of x is precisely the ball of
radius given by its uncertainty. These balls are nested at each
contained point and have a unique farthest element.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

def Inside (u : Loss B) (x y : B) := u.must x ≤ y ∧ y ≤ u.may x

theorem ball : u.Inside x y ↔ y ∆ x ≤ u.doubt x := by
  rw [Inside,symmDiff_le_iff,← range]
  have k : x ≤ y ⊔ u.doubt x ↔ u.must x ≤ y := by
    rw [sup_comm,with_alternative]
    have a : x ⊓ (u.doubt x)ᶜ = u.must x := by
      rw [doubt_lower,compl_inf,compl_compl,inf_sup_left,without.mp (u.above x),
        bot_sup_eq,inf_eq_right.mpr (u.below _)]
    rw [a]
  rw [k,and_comm]

theorem Inside.tighten (h : u.Inside x y) :
    u.must x ≤ u.must y ∧ u.may y ≤ u.may x :=
  ⟨(u.keeps_must _).ge.mpr h.1,(u.keeps_may _).le.mpr h.2⟩

theorem Inside.nested (h : u.Inside x y) (k : u.Inside y z) : u.Inside x z :=
  ⟨h.tighten.1.trans k.1,k.2.trans h.tighten.2⟩

theorem Inside.smaller (h : u.Inside x y) : u.doubt y ≤ u.doubt x := by
  rw [doubt_lower,doubt_lower]
  exact inf_le_inf h.tighten.2 (compl_le_compl h.tighten.1)

theorem same_interval : (u.Inside x y ∧ u.Inside y x) ↔
    u.must x = u.must y ∧ u.may x = u.may y := by
  refine ⟨fun ⟨k,t⟩ => ⟨le_antisymm k.tighten.1 t.tighten.1,
    le_antisymm t.tighten.2 k.tighten.2⟩,fun ⟨a,b⟩ => ?_⟩
  exact ⟨⟨a.le.trans (u.below _),(u.above _).trans b.ge⟩,
    ⟨a.ge.trans (u.below _),(u.above _).trans b.le⟩⟩

theorem farthest : (u.Inside x y ∧ ∀ z, u.Inside x z → z ∆ x ≤ y ∆ x) ↔
    y = u.turn x := by
  constructor
  · rintro ⟨h,k⟩
    have a := k _ (ball.mpr (u.turn_difference x).le)
    have e := le_antisymm (ball.mp h) ((u.turn_difference x).ge.trans a)
    rw [turn_formula,← e,symmDiff_comm x,symmDiff_symmDiff_cancel_right]
  rintro rfl
  exact ⟨ball.mpr (u.turn_difference _).le,
    fun _ h => (ball.mp h).trans (u.turn_difference x).ge⟩

theorem displacement : u ≤ v ↔ ∀ x, u.turn x ∆ x ≤ v.turn x ∆ x := by
  simp only [turn_difference]
  refine ⟨doubt_mono,fun h => order.mpr fun x => ?_⟩
  rw [range,range v]
  exact sup_le_sup_left (h x) _

theorem disjoint_reversals : Recovers {u,v} ↔
    ∀ x y, Disjoint (u.turn x ∆ x) (v.turn y ∆ y) := by
  simp only [recovery,Apart,turn_difference]

end Loss

#print axioms Loss.ball
#print axioms Loss.Inside.tighten
#print axioms Loss.Inside.nested
#print axioms Loss.Inside.smaller
#print axioms Loss.same_interval
#print axioms Loss.farthest
#print axioms Loss.displacement
#print axioms Loss.disjoint_reversals

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
