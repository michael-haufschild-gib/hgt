import GaloisForLFunctions.HTGeometry.Distinctions.RetainAStatement

/-!
# A splitting test using only order

Inside the interval up to w, compare two elements by
their common lower bounds with each proposed factor.
No underlying statements or operators occur in the test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {P : Type*} [PartialOrder P] [OrderBot P]

def Separate (a b : P) := ∀ z, z ≤ a → z ≤ b → z = ⊥

def Determines (a b c : P) :=
  ∀ d ≤ c, ∀ e ≤ c,
    (∀ z, z ≤ d → z ≤ a → z ≤ e) →
    (∀ z, z ≤ d → z ≤ b → z ≤ e) → d ≤ e

def Splits (a b c : P) := a ≤ c ∧ b ≤ c ∧ Separate a b ∧ Determines a b c

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem Apart.splits (h : Apart u v) : Splits u v h.combine := by
  refine ⟨h.left.le,h.right.le,fun z a b => self_apart.mp ((h.down a).symm.down b),
    fun z l t _ a b => (h.project_order l t).mpr ?_⟩
  have r := h.left.components l
  have s := h.right.components l
  exact ⟨a _ r.1 r.2,b _ s.1 s.2⟩

theorem keeps_across (x y : B) (k : Disjoint (u.may x) y) : (u.restrict (x ⊔ y)).Keeps x := by
  apply cut_kept.mpr
  rw [inf_sup_self,inf_sup_left,k.eq_bot,sup_bot_eq]
  exact inf_le_right

theorem keep_bridge (l : u ≤ w) (k : Disjoint (u.may x) y)
    (z : Loss B) (a : z ≤ w.restrict (x ⊔ y)) (b : z ≤ u) : z ≤ w.retain x := by
  have t := (restrict_greatest.mp a).2
  exact retain_greatest.mpr ⟨b.trans l,weaker.mp (restrict_greatest.mpr ⟨b,t⟩) _
    (keeps_across x y k)⟩

theorem separated_answers (h : Splits u v w) (k : Disjoint (u.may x) y)
    (l : Disjoint (v.may x) y) : Disjoint (w.may x) y := by
  have a := h.2.2.2 _ (w.restrict_le (x ⊔ y)) _ (w.retain_le x)
    (keep_bridge h.1 k) (keep_bridge h.2.1 l)
  have b := (retain_greatest.mp a).2.eq
  rw [restrict_on le_sup_left] at b
  have r : w.may x ⊓ y ≤ x := (inf_le_inf_left _ le_sup_right).trans b.le
  exact disjoint_iff_inf_le.mpr ((le_inf (r.trans (u.above x)) inf_le_right).trans k.eq_bot.le)

theorem upper_union (h : Splits u v w) (x : B) : w.may x = u.may x ⊔ v.may x := by
  apply le_antisymm _ (sup_le (order.mp h.1 x) (order.mp h.2.1 x))
  have a : Disjoint (w.may x) (u.may x ⊔ v.may x)ᶜ := separated_answers h
    (Disjoint.mono le_sup_left le_rfl disjoint_compl_right)
    (Disjoint.mono le_sup_right le_rfl disjoint_compl_right)
  exact a.le_compl_right.trans (compl_compl _).le

end Loss

#print axioms Loss.Apart.splits
#print axioms Loss.keeps_across
#print axioms Loss.keep_bridge
#print axioms Loss.separated_answers
#print axioms Loss.upper_union

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
