import GaloisForLFunctions.HTGeometry.Distinctions.LocalDecisions

/-!
# The portions added at one iteration

The second test on a statement demands the original
condition and that it contain every invisible region which
has become freely replaceable. Every subregion of such a
region has become free as well.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

def New (D : Set B) (r : B) := Free (normalize D) r ∧ Invisible D r

theorem New.down (h : New D x) (a : y ≤ x) : New D y :=
  ⟨hereditary h.1 h.2 a,invisible_down h.2 a⟩

theorem New.exact (h : New D r) (a : x ∈ normalize (normalize D)) : r ≤ x := by
  apply without.mpr
  by_contra n
  exact a _ (h.down (show r ⊓ xᶜ ≤ r from inf_le_left)).1 n
    (le_compl_iff_disjoint_left.mp inf_le_right)

theorem second : x ∈ normalize (normalize D) ↔
    x ∈ normalize D ∧ ∀ r, New D r → r ≤ x := by
  refine ⟨fun t => ⟨contracts _ t,fun _ k => k.exact t⟩,?_⟩
  rintro ⟨t,f⟩ p b n d
  have h : Invisible D p := fun q k m l => t _ k m (Disjoint.mono le_rfl l d)
  exact n (d.symm.eq_bot_of_le (f p ⟨b,h⟩))

theorem stabilization : normalize (normalize D) = normalize D ↔ ∀ r, New D r → r = ⊥ := by
  constructor
  · intro e r h
    have t := hidden.mp h.2
    rw [← e] at t
    exact le_bot_iff.mp ((le_inf le_rfl (h.exact t)).trans inf_compl_eq_bot.le)
  intro g
  exact Set.Subset.antisymm (contracts _) fun x t =>
    second.mpr ⟨t,fun _ h => (g _ h).le.trans bot_le⟩

theorem nowhere : New D r ↔
    ∀ p, Free D p → p ≠ ⊥ → ∃ q, Free D q ∧ q ≠ ⊥ ∧ q ≤ p ∧ Disjoint q r := by
  constructor
  · rintro ⟨h,t⟩ p i j
    obtain ⟨q,a,n,b,l⟩ := necessary h p i j
    exact ⟨q,a,n,b,le_compl_iff_disjoint_right.mp (l.resolve_left (t _ a n))⟩
  intro h
  constructor
  · apply sufficient
    intro p i j
    obtain ⟨q,a,n,b,l⟩ := h p i j
    exact ⟨q,a,n,b,.inr l.le_compl_right⟩
  intro p t n k
  obtain ⟨q,_,m,l,d⟩ := h p t n
  exact m (d.eq_bot_of_le (l.trans k))

theorem separate (h : New D r) (k : New (normalize D) s) : Disjoint r s :=
  disjoint_iff.mpr (by_contra fun n => k.2 _ (h.down inf_le_left).1 n inf_le_right)

#print axioms New.down
#print axioms New.exact
#print axioms second
#print axioms stabilization
#print axioms nowhere
#print axioms separate

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
