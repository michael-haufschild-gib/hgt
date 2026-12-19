import GaloisForLFunctions.HTGeometry.Distinctions.UncertainStatements

/-!
# Mixed order for independent losses of expression

One language may admit any weakening of a statement and
the other requires certainty. Disjoint uncertainty makes the
two orders agree. Their common answer has a closed formula.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def Mixed (u v : Loss B) := ∀ x, v.must (u.may x) = u.may (v.must x)

theorem Mixed.symm (h : Mixed u v) : Mixed v u := by
  intro x
  have k := h xᶜ
  rw [u.may_compl,v.must_compl,v.must_compl,u.may_compl] at k
  exact (compl_injective k).symm

theorem Mixed.preserves (h : Mixed u v) (k : v.Keeps x) : v.Keeps (u.may x) :=
  fixed_lower.mpr (by rw [h x,k.lower])

theorem Mixed.swap_le (h : Mixed u v) (x : B) : u.may (v.may x) ≤ v.may (u.may x) :=
  (h.symm.preserves (u.keeps_may x)).le.mpr (v.mono (u.above x))

theorem Mixed.swap (h : Mixed u v) (x : B) : u.may (v.may x) = v.may (u.may x) :=
  le_antisymm (h.swap_le x) (h.symm.swap_le x)

theorem decompose (u : Loss B) (x : B) : u.may x = u.doubt x ⊔ u.must x := by
  have a : u.must x ≤ u.may x := (u.below x).trans (u.above x)
  rw [doubt_lower,sup_comm]
  exact (split_at (u.may x) (u.must x)).symm.trans
    (congrArg (fun z => z ⊔ (u.may x ⊓ (u.must x)ᶜ)) (inf_eq_right.mpr a))

theorem Apart.preserves (h : Apart u v) (k : v.Keeps x) : v.Keeps (u.may x) := by
  rw [u.range x]
  exact k.join (h.keeps (y := x) le_rfl)

theorem Apart.lower_first (h : Apart u v) (x : B) :
    v.must (u.may x) = v.must x ⊔ u.doubt x := by
  rw [u.range x]
  exact (h.keeps (y := x) le_rfl).either x

theorem Apart.remaining (h : Apart u v) (x : B) : u.doubt x ≤ u.may (v.must x) := by
  have a : x ≤ v.doubt x ⊔ v.must x := (v.above _).trans (v.decompose x).le
  have k := u.mono a
  rw [alternative,(h.symm.keeps (y := x) le_rfl).eq] at k
  have r : u.doubt x ≤ v.doubt x ⊔ u.may (v.must x) := inf_le_left.trans k
  have t := with_alternative.mp r
  rwa [inf_eq_left.mpr (h x x).le_compl_right] at t

theorem Apart.mixed (h : Apart u v) : Mixed u v := by
  intro x
  refine le_antisymm ?_ ((h.preserves (v.keeps_must x)).ge.mpr (u.mono (v.below x)))
  rw [h.lower_first]
  exact sup_le (u.above _) (h.remaining _)

theorem Mixed.expands (h : Mixed u v) (x : B) :
    u.doubt (v.may (x ⊓ u.doubt x)) = v.may (u.doubt x) := by
  rw [doubt_lower,h.swap,u.inside,h.symm _,u.neither,v.keeps_bot.eq,compl_bot,inf_top_eq]

end Loss

#print axioms Loss.Mixed.symm
#print axioms Loss.Mixed.preserves
#print axioms Loss.Mixed.swap
#print axioms Loss.decompose
#print axioms Loss.Apart.preserves
#print axioms Loss.Apart.lower_first
#print axioms Loss.Apart.remaining
#print axioms Loss.Apart.mixed
#print axioms Loss.Mixed.expands

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
