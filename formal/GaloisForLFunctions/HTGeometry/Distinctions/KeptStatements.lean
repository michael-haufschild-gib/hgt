import GaloisForLFunctions.HTGeometry.Distinctions.Expressible

/-!
# Calculation with expressible statements

An existential approximation preserves alternatives. Intersecting
with an expressible statement commutes with approximation. These
facts use finite Boolean operations only.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

theorem split_at (x y : B) : x ⊓ y ⊔ x ⊓ yᶜ = x := by
  rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]

theorem cases_le (h : x ⊓ y ≤ z) (k : x ⊓ yᶜ ≤ z) : x ≤ z :=
  (split_at x y).ge.trans (sup_le h k)

theorem without : x ≤ y ↔ x ⊓ yᶜ = ⊥ := by
  rw [← disjoint_iff,← le_compl_iff_disjoint_right,compl_compl]

theorem with_alternative : x ≤ y ⊔ z ↔ x ⊓ yᶜ ≤ z := by
  constructor
  · intro h
    refine (inf_le_inf_right yᶜ h).trans ?_
    rw [inf_sup_right,inf_compl_eq_bot,bot_sup_eq]
    exact inf_le_left
  exact fun h => cases_le (y := y) (le_sup_of_le_left inf_le_right) (le_sup_of_le_right h)

theorem keeps_top (u : Loss B) : u.Keeps ⊤ := fixed.mpr le_top

theorem keeps_bot (u : Loss B) : u.Keeps ⊥ := by
  simpa only [compl_top] using u.keeps_top.neg

theorem Keeps.meet (h : u.Keeps x) (k : u.Keeps y) : u.Keeps (x ⊓ y) :=
  fixed.mpr (le_inf (h.le.mpr inf_le_left) (k.le.mpr inf_le_right))

theorem Keeps.join (h : u.Keeps x) (k : u.Keeps y) : u.Keeps (x ⊔ y) := by
  simpa only [compl_inf,compl_compl] using (h.neg.meet k.neg).neg

theorem alternative (u : Loss B) (x y : B) : u.may (x ⊔ y) = u.may x ⊔ u.may y := by
  apply le_antisymm
  · exact ((u.keeps_may x).join (u.keeps_may y)).le.mpr (sup_le_sup (u.above x) (u.above y))
  exact sup_le (u.mono le_sup_left) (u.mono le_sup_right)

theorem conjunction (u : Loss B) (x y : B) : u.must (x ⊓ y) = u.must x ⊓ u.must y := by
  rw [must,compl_inf,alternative,compl_sup]
  rfl

theorem Keeps.restrict (k : u.Keeps r) (x : B) :
    u.may (x ⊓ r) = u.may x ⊓ r := by
  refine le_antisymm (le_inf (u.mono inf_le_left) (k.le.mpr inf_le_right)) ?_
  have e : u.may x ≤ rᶜ ⊔ u.may (x ⊓ r) := by
    apply (k.neg.join (u.keeps_may _)).le.mpr
    rw [with_alternative,compl_compl]
    exact u.above _
  simpa only [compl_compl] using with_alternative.mp e

theorem Keeps.both (k : u.Keeps r) (x : B) : u.must (x ⊓ r) = u.must x ⊓ r := by
  rw [conjunction,k.lower]

theorem Keeps.either (k : u.Keeps r) (x : B) : u.must (x ⊔ r) = u.must x ⊔ r := by
  rw [must,compl_sup,k.neg.restrict,compl_inf,compl_compl]
  rfl

theorem slide (u : Loss B) (x y : B) :
    Disjoint (u.may x) y ↔ Disjoint x (u.may y) := by
  rw [← le_compl_iff_disjoint_right,adjoint,must_compl,le_compl_iff_disjoint_right]

end Loss

#print axioms Loss.split_at
#print axioms Loss.cases_le
#print axioms Loss.without
#print axioms Loss.with_alternative
#print axioms Loss.Keeps.meet
#print axioms Loss.Keeps.join
#print axioms Loss.alternative
#print axioms Loss.conjunction
#print axioms Loss.Keeps.restrict
#print axioms Loss.Keeps.either
#print axioms Loss.slide

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
