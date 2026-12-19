import GaloisForLFunctions.HTGeometry.Distinctions.ReversalComposition

/-!
# One-statement test and the geodesic equality

It suffices to compare the two reversals on the same statement.
The reversal distance between their outputs is the union of the
two distances to the input exactly under joint recovery.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

theorem common_blind (a : u.must x = ⊥) (b : v.must x = ⊥) :
    x ≤ u.doubt x ⊓ v.doubt x := by
  rw [doubt_lower,doubt_lower,a,b,compl_bot,inf_top_eq,inf_top_eq]
  exact le_inf (u.above x) (v.above x)

theorem same_input : Apart u v ↔ ∀ x, Disjoint (u.doubt x) (v.doubt x) := by
  refine ⟨fun h x => h x x,fun k => Detects.apart ?_⟩
  exact fun x a b => le_bot_iff.mp ((common_blind a b).trans (k x).eq_bot.le)

theorem difference_between (u v : Loss B) (x : B) :
    u.turn x ∆ v.turn x = u.doubt x ∆ v.doubt x := by
  rw [← turn_difference,← turn_difference v,symmDiff_assoc,
    symmDiff_comm (v.turn x),symmDiff_symmDiff_cancel_left]

theorem geodesic : Recovers {u,v} ↔
    ∀ x, u.turn x ∆ v.turn x = (u.turn x ∆ x) ⊔ (v.turn x ∆ x) := by
  simp only [recovery,same_input,difference_between,turn_difference,symmDiff_eq_sup]

theorem complete_disagreement : ¬Recovers {u,v} ↔
    ∃ x : B, x ≠ ⊥ ∧ Disjoint x (u.turn x) ∧ Disjoint x (v.turn x) := by
  have k (w : Loss B) (x : B) : Disjoint x (w.turn x) ↔ w.must x = ⊥ := by
    rw [disjoint_iff,inf_comm,turn_meet]
  simp only [k,separates,Detects]
  constructor
  · intro h
    by_contra n
    exact h fun x a b => by_contra fun l => n ⟨x,l,a,b⟩
  rintro ⟨x,n,a,b⟩ h
  exact n (h _ a b)

theorem elementary_overlap (a : IsAtom u) (b : IsAtom v) (h : u ≤ v) : u = v :=
  (b.le_iff_eq a.ne_bot).mp h

theorem comparable (h : u ≤ v) : Permutes u v := by
  intro x
  rw [(weaker.mp h _ (v.keeps_may x)).eq]
  exact le_antisymm (v.mono (u.above _)) ((v.keeps_may _).le.mpr (order.mp h x))

theorem laminar :
    Permutes (forget r) (forget s) ↔ Disjoint r s ∨ r ≤ s ∨ s ≤ r := by
  constructor
  · intro h
    by_cases a : Disjoint r s
    · exact .inl a
    by_cases k : r ≤ s
    · exact .inr (.inl k)
    right; right
    have e : (forget s).Keeps (r ⊓ sᶜ) :=
      forget_keeps.mpr (.inr (le_compl_iff_le_compl.mpr inf_le_right))
    have f : (forget r).may (r ⊓ sᶜ) = r := by
      have b : ¬Disjoint (r ⊓ sᶜ) r := by
        intro d
        exact k (without.mpr (le_bot_iff.mp ((le_inf le_rfl inf_le_left).trans d.eq_bot.le)))
      change flatten r _ = _
      rw [flatten,if_neg b,sup_eq_right.mpr inf_le_left]
    have m := (valid_iff.mpr h).preserves e
    rw [f,forget_keeps] at m
    exact m.resolve_right fun t => a (le_compl_iff_disjoint_left.mp t)
  rintro (h|h|h)
  · have t : Apart (forget r) (forget s) :=
      fun x y => Disjoint.mono (forget_doubt _ x) (forget_doubt _ y) h
    exact t.mixed.swap
  · exact comparable (forget_mono h)
  exact fun x => (comparable (forget_mono h) x).symm

end Loss

#print axioms Loss.common_blind
#print axioms Loss.same_input
#print axioms Loss.difference_between
#print axioms Loss.geodesic
#print axioms Loss.complete_disagreement
#print axioms Loss.comparable
#print axioms Loss.laminar

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
