import GaloisForLFunctions.HTGeometry.Distinctions.KeptStatements

/-!
# Where a language leaves a question undecided

The uncertainty of a statement is expressible. Restricting the
statement to that region makes it nowhere necessary and possible
throughout the region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def doubt (u : Loss B) (x : B) := u.may x ⊓ u.may xᶜ

theorem keeps_doubt (u : Loss B) (x : B) : u.Keeps (u.doubt x) :=
  (u.keeps_may x).meet (u.keeps_may xᶜ)

theorem doubt_neg (u : Loss B) (x : B) : u.doubt xᶜ = u.doubt x := by
  rw [doubt,doubt,compl_compl,inf_comm]

theorem doubt_lower (u : Loss B) (x : B) : u.doubt x = u.may x ⊓ (u.must x)ᶜ := by
  rw [doubt,may_compl]

theorem zero : u.doubt x = ⊥ ↔ u.Keeps x := by
  rw [doubt_lower,← without]
  exact ⟨fun h => fixed.mpr (h.trans (u.below x)),fun h => h.eq.le.trans h.lower.ge⟩

theorem gain (u : Loss B) (x : B) : u.may x ⊓ xᶜ ≤ u.doubt x :=
  inf_le_inf_left _ (u.above _)

theorem range (u : Loss B) (x : B) : u.may x = x ⊔ u.doubt x := by
  refine le_antisymm (with_alternative.mpr (u.gain x)) ?_
  exact sup_le (u.above x) inf_le_left

theorem doubt_mono (h : u ≤ v) (x : B) : u.doubt x ≤ v.doubt x :=
  inf_le_inf (order.mp h _) (order.mp h _)

theorem inside (u : Loss B) (x : B) : u.may (x ⊓ u.doubt x) = u.doubt x :=
  ((u.keeps_doubt _).restrict _).trans (inf_eq_right.mpr inf_le_left)

theorem neither (u : Loss B) (x : B) : u.must (x ⊓ u.doubt x) = ⊥ := by
  rw [(u.keeps_doubt _).both,doubt_lower,inf_left_comm,inf_compl_eq_bot,inf_bot_eq]

theorem untouched (d : Disjoint x (u.doubt x)) : u.Keeps x := by
  apply fixed_lower.mpr
  refine le_antisymm (u.below _) ?_
  rw [without]
  apply le_bot_iff.mp
  exact (le_inf inf_le_left (show x ⊓ (u.must x)ᶜ ≤ u.doubt x by
    rw [doubt_lower]; exact inf_le_inf_right _ (u.above x))).trans d.eq_bot.le

def Apart (u v : Loss B) := ∀ x y, Disjoint (u.doubt x) (v.doubt y)

theorem Apart.symm (h : Apart u v) : Apart v u := fun x y => (h y x).symm

theorem Apart.keeps (h : Apart u v) (k : x ≤ u.doubt y) : v.Keeps x :=
  untouched (Disjoint.mono k le_rfl (h y x))

theorem Apart.down (h : Apart u v) (a : w ≤ u) : Apart w v :=
  fun x y => Disjoint.mono (doubt_mono a x) le_rfl (h x y)

theorem self_apart : Apart u u ↔ u = ⊥ := by
  rw [exact_iff]
  refine ⟨fun h x => zero.mp ?_,fun h x _ => ?_⟩
  · have k := (h x x).eq_bot
    rw [inf_idem] at k
    exact k
  rw [zero.mpr (h x)]
  exact disjoint_iff.mpr (bot_inf_eq _)

end Loss

#print axioms Loss.doubt_lower
#print axioms Loss.zero
#print axioms Loss.gain
#print axioms Loss.range
#print axioms Loss.doubt_mono
#print axioms Loss.inside
#print axioms Loss.neither
#print axioms Loss.untouched
#print axioms Loss.Apart.keeps
#print axioms Loss.Apart.down
#print axioms Loss.self_apart

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
