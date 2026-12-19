import GaloisForLFunctions.HTGeometry.Distinctions.OnePassComposition

/-!
# The converse to the single-pass law

Take the two possible directions of strict excess. Each
excess is retained by the opposite language. If the two
directions meet, there are inputs which can communicate
in two steps despite being separated in each one.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Answers

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z r : B} {u v : Loss B} {R T : Setoid B}

namespace Simultaneous

variable {w : Loss B} {S : Set (Loss B)}

def extra (u v : Loss B) (x : B) := u.may x ⊓ (v.may x)ᶜ

theorem OnePass.opposite (h : OnePass u v) (x y : B) :
    Disjoint (extra u v x) (extra v u y) := by
  let a := x ⊓ extra v u y
  let b := y ⊓ extra u v x
  have p : Disjoint a (u.may b) :=
    Disjoint.mono (inf_le_right.trans inf_le_right) (u.mono inf_le_left) disjoint_compl_left
  have q : Disjoint b (v.may a) :=
    Disjoint.mono (inf_le_right.trans inf_le_right) (v.mono inf_le_left) disjoint_compl_left
  have d : Disjoint (u.may a) (v.may b) := by
    rw [slide,h b,disjoint_sup_right]
    exact ⟨p,((v.slide _ _).mpr q).symm⟩
  have t : extra u v x ⊓ extra v u y ≤ u.may a := by
    unfold a extra
    rw [(h.stable y).restrict]
    exact inf_le_inf_right _ inf_le_left
  have l : extra u v x ⊓ extra v u y ≤ v.may b := by
    unfold b extra
    rw [(h.symm.stable x).restrict]
    exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
  exact disjoint_iff.mpr (le_bot_iff.mp ((le_inf t l).trans d.eq_bot.le))

theorem nesting :
    Nested u v ↔ ∀ x y, Disjoint (extra u v x) (extra v u y) := by
  refine ⟨fun h => h.once.opposite,fun h x y => ?_⟩
  rw [without,compl_sup,inf_inf_inf_comm]
  exact (h x y).eq_bot

theorem OnePass.nested (h : OnePass u v) : Nested u v :=
  nesting.mpr h.opposite

theorem joint_iff : OnePass u v ↔ ∃ w : Loss B, ∀ x, w.may x = u.may x ⊔ v.may x := by
  refine ⟨fun h => ⟨h.commutes.joint,h⟩,?_⟩
  rintro ⟨w,k⟩ x
  have a : u ≤ w := order.mpr fun t => le_sup_left.trans (k t).ge
  have b : v ≤ w := order.mpr fun t => le_sup_right.trans (k t).ge
  exact le_antisymm (((weaker.mp a _ (w.keeps_may x)).le.mpr (order.mp b x)).trans
    (k x).le) (sup_le (u.mono (v.above _)) (u.above _))

theorem composite_iff : OnePass u v ↔ Nested u v := ⟨OnePass.nested,Nested.once⟩

#print axioms OnePass.opposite
#print axioms nesting
#print axioms OnePass.nested
#print axioms joint_iff
#print axioms composite_iff

end Simultaneous

end Statements.Answers

end GaloisForLFunctions.HTGeometry.Distinctions
