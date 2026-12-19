import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfLanguages

/-!
# Covers of a lower interval

Two smaller losses cover a loss if it is their only common
upper bound inside its lower interval. For binary losses all
such covers determine comparisons throughout that interval.
In particular, the upper approximation of the parent must be
the pointwise union of the upper approximations of the covering pair.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {P : Type*} [PartialOrder P]

def Covers (a b c : P) :=
  a ≤ c ∧ b ≤ c ∧ ∀ z ≤ c, a ≤ z → b ≤ z → c ≤ z

def AllCovers (c : P) := ∀ a b, Covers a b c → Determines a b c

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem Binary.union (a : w.Binary) (c : Covers u v w) (x : B) :
    w.doubt x = u.doubt x ⊔ v.doubt x := by
  have h := a.sectionOf c.1
  have k := a.sectionOf c.2.1
  have l := (h.upper_bounds k _).mp le_rfl
  have m := c.2.2 _ (h.union k).le l.1 l.2
  exact (congrFun (congrArg doubt (le_antisymm m (h.union k).le)) x).trans
    (congrFun (h.union k).realized x)

theorem Binary.covers (a : w.Binary) : AllCovers w := by
  intro u v c d l e _ i j
  have h := (binary_factors a).mpr c.1
  have k := (binary_factors a).mpr c.2.1
  have p := i _ (h.components l).1 (h.components l).2
  have q := j _ (k.components l).1 (k.components l).2
  apply movement_order.mpr
  intro x
  have b := doubt_mono l x
  rw [a.union c] at b
  have m := doubt_mono p x
  have n := doubt_mono q x
  rw [h.regions] at m
  rw [k.regions] at n
  exact (inf_eq_left.mpr b).ge.trans (by rw [inf_sup_left]; exact sup_le m n)

theorem determines_union (c : Covers u v w) (h : Determines u v w) (x : B) :
    w.may x = u.may x ⊔ v.may x := by
  apply le_antisymm _ (sup_le (order.mp c.1 x) (order.mp c.2.1 x))
  let y := (u.may x ⊔ v.may x)ᶜ
  have k : Disjoint (u.may x) y := Disjoint.mono le_sup_left le_rfl disjoint_compl_right
  have l : Disjoint (v.may x) y := Disjoint.mono le_sup_right le_rfl disjoint_compl_right
  have m := h _ (w.restrict_le (x ⊔ y)) _ (w.retain_le x)
    (keep_bridge c.1 k) (keep_bridge c.2.1 l)
  have e := (retain_greatest.mp m).2.eq
  rw [restrict_on le_sup_left] at e
  have b : w.may x ⊓ y ≤ x := (inf_le_inf_left _ le_sup_right).trans e.le
  exact without.mpr (le_bot_iff.mp ((le_inf (b.trans (u.above x)) inf_le_right).trans k.eq_bot.le))

end Loss

#print axioms Loss.Binary.union
#print axioms Loss.Binary.covers
#print axioms Loss.determines_union

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
