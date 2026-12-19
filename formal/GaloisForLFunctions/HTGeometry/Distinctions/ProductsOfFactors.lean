import GaloisForLFunctions.HTGeometry.Distinctions.IndependentFactors

/-!
# The algebra of reversals belonging to one factorization

Factors need not be disjoint. Reversals of any two factors of
one parent compose by symmetric difference of the parts they
reverse. This works even when the parent is not binary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

theorem Keeps.doubt_cut (k : u.Keeps r) (x : B) :
    u.doubt (x ⊓ r) = u.doubt x ⊓ r := by
  rw [doubt,compl_inf,k.restrict,alternative,k.neg.eq,inf_sup_left,
    inf_assoc _ r rᶜ,inf_compl_eq_bot,inf_bot_eq,sup_bot_eq,inf_right_comm]
  rfl

theorem exclusive_inside (x r : B) : (x ∆ r) ⊓ r = xᶜ ⊓ r := by
  rw [exclusive,inf_sup_right,inf_assoc,compl_inf_eq_bot,inf_bot_eq,bot_sup_eq,
    inf_comm r xᶜ,inf_assoc,inf_idem]

theorem exclusive_outside (x r : B) : (x ∆ r) ⊓ rᶜ = x ⊓ rᶜ := by
  rw [exclusive,inf_sup_right,inf_assoc,inf_idem,inf_comm r xᶜ,inf_assoc,
    inf_compl_eq_bot,inf_bot_eq,sup_bot_eq]

theorem Keeps.invariant (k : u.Keeps r) (x : B) : u.doubt (x ∆ r) = u.doubt x := by
  have a : u.doubt (x ∆ r) ⊓ r = u.doubt x ⊓ r := by
    rw [← k.doubt_cut,exclusive_inside,k.doubt_cut,doubt_neg]
  have b : u.doubt (x ∆ r) ⊓ rᶜ = u.doubt x ⊓ rᶜ := by
    rw [← k.neg.doubt_cut,exclusive_outside,k.neg.doubt_cut]
  exact (split_at _ r).symm.trans ((congrArg₂ (· ⊔ ·) a b).trans (split_at _ _))

theorem Factor.stable (h : w.Factor u) (l : v ≤ w) (x : B) :
    v.doubt (u.turn x) = v.doubt x := by
  rw [turn_formula]
  exact (weaker.mp l _ ((section_factor.mp h).2.1 x)).invariant x

theorem Factor.commute (h : w.Factor u) (k : w.Factor v) :
    Function.Commute u.turn v.turn := by
  intro x
  rw [turn_formula,k.stable h.le,turn_formula v (u.turn x),h.stable k.le,
    turn_formula,turn_formula,symmDiff_assoc,symmDiff_assoc,symmDiff_comm (v.doubt x)]

theorem Factor.compose (h : w.Factor u) (k : w.Factor v) :
    ∃! t : Loss B, w.Factor t ∧ t.turn = u.turn ∘ v.turn := by
  have a := (section_factor.mp h).add (section_factor.mp k)
  have eq : a.induced.turn = u.turn ∘ v.turn := by
    funext x
    rw [Function.comp_apply,turn_formula,a.realized,turn_formula,k.stable h.le,
      turn_formula,symmDiff_assoc,symmDiff_comm (v.doubt x)]
  exact ⟨_,⟨section_factor.mpr (by rw [a.realized]; exact a),eq⟩,
    fun _ m => turn_injective (m.2.trans eq.symm)⟩

theorem Factor.sum (h : w.Factor u) (k : w.Factor v) {t : Loss B} :
    t.turn = u.turn ∘ v.turn ↔ ∀ x, t.doubt x = u.doubt x ∆ v.doubt x := by
  have e (x : B) : u.turn (v.turn x) = x ∆ (u.doubt x ∆ v.doubt x) := by
    rw [turn_formula,k.stable h.le,turn_formula,symmDiff_assoc,symmDiff_comm (v.doubt x)]
  constructor
  · intro t1 x
    rw [← turn_difference,t1,Function.comp_apply,e,symmDiff_comm x,symmDiff_symmDiff_cancel_right]
  exact fun b => funext fun x => by rw [turn_formula,b,Function.comp_apply,e]

end Loss

#print axioms Loss.Keeps.doubt_cut
#print axioms Loss.exclusive_inside
#print axioms Loss.exclusive_outside
#print axioms Loss.Keeps.invariant
#print axioms Loss.Factor.stable
#print axioms Loss.Factor.commute
#print axioms Loss.Factor.compose
#print axioms Loss.Factor.sum

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
