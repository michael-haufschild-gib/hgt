import GaloisForLFunctions.HTGeometry.Distinctions.RecognizingReversal

/-!
# When reversal respects implication

The reversal always acts on individual statements. It respects
implication exactly when three mutually exclusive alternatives
are never possible together in the reduced language.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

def Binary (u : Loss B) := ∀ x y z : B, Disjoint x y → Disjoint x z → Disjoint y z →
  Disjoint (u.may x ⊓ u.may y) (u.may z)

theorem turn_disjoint :
    Monotone u.turn ↔ ∀ x y, Disjoint x y → Disjoint (u.turn x) (u.turn y) := by
  refine ⟨fun h x y t => le_compl_iff_disjoint_right.mp ?_,fun h x y t => ?_⟩
  · rw [← turn_neg]
    exact h t.le_compl_right
  have k := (h _ _ (Disjoint.mono t le_rfl disjoint_compl_right)).le_compl_right
  rwa [turn_neg,compl_compl] at k

theorem monotone_two :
    Monotone u.turn ↔ ∀ x y, Disjoint x y → u.may x ⊓ u.may y ≤ x ⊔ y := by
  rw [turn_disjoint]
  constructor
  · intro h x y t
    rw [← turn_join,← turn_join u y,inf_sup_right,inf_sup_left,(h _ _ t).eq_bot,bot_sup_eq]
    exact sup_le (le_sup_of_le_right inf_le_right) (le_sup_of_le_left inf_le_left)
  intro h x y t
  have a : u.turn x ⊓ u.turn y ≤ x ⊔ y :=
    ((inf_le_inf (le_sup_left.trans (u.turn_join x).le)
      (le_sup_left.trans (u.turn_join y).le))).trans (h x y t)
  have k {p q : B} (d : Disjoint p q) : u.turn p ⊓ u.turn q ≤ qᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    rw [inf_assoc,turn_meet]
    have e : u.turn p ≤ (u.must q)ᶜ := by
      rw [← may_compl]
      exact le_sup_left.trans ((u.turn_join p).le.trans (u.mono d.le_compl_right))
    exact (le_compl_iff_disjoint_right.mp e).eq_bot
  have b : u.turn x ⊓ u.turn y ≤ (x ⊔ y)ᶜ := by
    rw [compl_sup]
    exact le_inf (by rw [inf_comm]; exact k t.symm) (k t)
  exact disjoint_iff_inf_le.mpr ((le_inf a b).trans inf_compl_eq_bot.le)

theorem binary : Monotone u.turn ↔ u.Binary := by
  rw [monotone_two]
  constructor
  · intro h x y z a b c
    rw [← slide,((u.keeps_may x).meet (u.keeps_may y)).eq]
    exact le_compl_iff_disjoint_right.mp ((h _ _ a).trans
      (sup_le b.le_compl_right c.le_compl_right))
  intro h x y k
  have a := h x y (x ⊔ y)ᶜ k (le_compl_iff_disjoint_left.mp (compl_le_compl le_sup_left))
    (le_compl_iff_disjoint_left.mp (compl_le_compl le_sup_right))
  rw [← slide,((u.keeps_may x).meet (u.keeps_may y)).eq] at a
  exact a.le_compl_right.trans (compl_compl _).le

theorem Binary.down (h : u.Binary) (k : v ≤ u) : v.Binary :=
  fun x y z a b c => Disjoint.mono (inf_le_inf (order.mp k _) (order.mp k _))
    (order.mp k _) (h x y z a b c)

end Loss

#print axioms Loss.turn_disjoint
#print axioms Loss.monotone_two
#print axioms Loss.binary
#print axioms Loss.Binary.down

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
