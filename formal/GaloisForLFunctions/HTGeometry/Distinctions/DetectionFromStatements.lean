import GaloisForLFunctions.HTGeometry.Distinctions.WitnessInequality

/-!
# Compatibility as joint recovery of every assertion

Call a loss exact on a region when it retains all substatements
there. The union of two retained languages is order dense exactly
when each is exact on every region of uncertainty of the other.
Each statement is then a union of two retained statements.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def ExactOn (u : Loss B) (r : B) := ∀ x, x ≤ r → u.Keeps x

def Detects (u v : Loss B) := ∀ x, u.must x = ⊥ → v.must x = ⊥ → x = ⊥

theorem ExactOn.disjoint (k : u.ExactOn r) (x : B) : Disjoint r (u.doubt x) := by
  apply disjoint_iff.mpr
  rw [doubt,← inf_assoc,inf_comm r,← (k r le_rfl).restrict,
    (k _ inf_le_right).eq]
  have e : (x ⊓ r) ⊓ (u.must x)ᶜ = ⊥ := without.mp
    ((k _ inf_le_right).ge.mpr inf_le_left)
  rw [may_compl]
  exact e

theorem exact_on : u.ExactOn r ↔ ∀ x, Disjoint r (u.doubt x) :=
  ⟨ExactOn.disjoint,fun h x l => untouched (Disjoint.mono l le_rfl (h x))⟩

theorem Uniform.detects (h : Uniform u v) : Detects u v := by
  intro x a b
  have k := h.opposite (h.symm.propagate a) (h.propagate b) (v.keeps_may x) (u.keeps_may x)
  exact le_bot_iff.mp ((le_inf (v.above x) (u.above x)).trans k.eq_bot.le)

theorem Detects.symm (h : Detects u v) : Detects v u := fun x a b => h x b a

theorem Detects.fills (h : Detects u v) (a : u.must x = ⊥) : v.Keeps x := by
  apply fixed_lower.mpr
  refine le_antisymm (v.below x) (without.mpr (h _ ?_ ?_))
  · exact le_bot_iff.mp ((u.lower_mono inf_le_left).trans a.le)
  rw [conjunction,(v.keeps_must x).neg.lower,inf_compl_eq_bot]

theorem Detects.exactOn (h : Detects u v) (x : B) : v.ExactOn (u.doubt x) := by
  intro r k
  have t (y : B) (a : r ≤ u.doubt y) : v.Keeps (r ⊓ y) := by
    apply h.fills
    exact le_bot_iff.mp ((u.lower_mono (le_inf inf_le_right (inf_le_of_left_le a))).trans
      (u.neither y).le)
  have b := (t x k).join (t xᶜ (by rw [doubt_neg]; exact k))
  rwa [split_at] at b

theorem Detects.apart (h : Detects u v) : Apart u v := fun x => (h.exactOn x).disjoint

theorem Detects.recover (h : Detects u v) (x : B) : u.must x ⊔ v.must x = x := by
  refine le_antisymm (sup_le (u.below x) (v.below x)) (with_alternative.mpr ?_)
  have k : u.must (x ⊓ (u.must x)ᶜ) = ⊥ := by
    rw [conjunction,(u.keeps_must x).neg.lower,inf_compl_eq_bot]
  exact (h.fills k).ge.mpr inf_le_left

theorem Detects.recover_upper (h : Detects u v) (x : B) : u.may x ⊓ v.may x = x := by
  have a := congrArg compl (h.recover xᶜ)
  simpa only [must_compl,compl_sup,compl_compl] using a

end Loss

#print axioms Loss.ExactOn.disjoint
#print axioms Loss.exact_on
#print axioms Loss.Uniform.detects
#print axioms Loss.Detects.fills
#print axioms Loss.Detects.exactOn
#print axioms Loss.Detects.apart
#print axioms Loss.Detects.recover
#print axioms Loss.Detects.recover_upper

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
