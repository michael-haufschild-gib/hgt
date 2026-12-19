import GaloisForLFunctions.HTGeometry.Distinctions.ElementaryCompatibility

/-!
# How one binary loss factors inside another

Every subordinate uncertainty is retained by the parent.
On overlaps of two parent uncertainty regions the corresponding
parts agree. This is the consistency law for a factor and
does not require a largest uncertainty region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

theorem movement_order : u ≤ v ↔ ∀ x, u.doubt x ≤ v.doubt x := by
  simp only [displacement,turn_difference]

theorem Binary.common_bound (a : w.Binary) (l : u ≤ w) (k : u.Keeps y) (x : B) :
    u.may x ⊓ w.may y ≤ y ⊔ x := by
  rw [with_alternative,inf_right_comm,← k.neg.restrict]
  have t : Disjoint (x ⊓ yᶜ) y := Disjoint.mono inf_le_right le_rfl disjoint_compl_right.symm
  have f := monotone_two.mp (binary.mpr a) _ _ t
  have g : u.may (x ⊓ yᶜ) ⊓ w.may y ≤ y ⊔ x :=
    (inf_le_inf_right _ (order.mp l _)).trans (f.trans (sup_le
      (le_sup_of_le_right inf_le_left) le_sup_left))
  have t := with_alternative.mp g
  rwa [inf_eq_left.mpr (inf_le_of_left_le (k.neg.le.mpr inf_le_right))] at t

theorem Binary.no_new (a : w.Binary) (l : u ≤ w) (k : u.Keeps y) (x : B) :
    u.doubt x ⊓ w.may y ≤ y := by
  have b : u.doubt x ⊓ w.may y ≤ (y ⊔ x) ⊓ (y ⊔ xᶜ) :=
    le_inf ((inf_le_inf_right _ inf_le_left).trans (a.common_bound l k x))
      ((inf_le_inf_right _ inf_le_right).trans (a.common_bound l k xᶜ))
  rwa [← sup_inf_left,inf_compl_eq_bot,sup_bot_eq] at b

theorem Binary.exact (a : w.Binary) (l : u ≤ w) (k : u.Keeps y) : u.ExactOn (w.doubt y) := by
  apply exact_on.mpr
  intro x
  apply Disjoint.symm
  rw [disjoint_iff_inf_le]
  have m : u.doubt x ⊓ (w.may y ⊓ w.may yᶜ) ≤ y :=
    (inf_le_inf_left _ inf_le_left).trans (a.no_new l k x)
  have n : u.doubt x ⊓ (w.may y ⊓ w.may yᶜ) ≤ yᶜ :=
    (inf_le_inf_left _ inf_le_right).trans (a.no_new l k.neg x)
  exact (le_inf m n).trans inf_compl_eq_bot.le

theorem Binary.retains (a : w.Binary) (l : u ≤ w) (x : B) : w.Keeps (u.doubt x) :=
  untouched ((a.exact l (u.keeps_doubt x)).disjoint _).symm

theorem Binary.cut (a : w.Binary) (l : u ≤ w) (x y : B) :
    u.doubt x ⊓ w.may y ≤ u.may y :=
  (inf_le_inf_left _ (w.mono (u.above y))).trans (a.no_new l (u.keeps_may y) x)

theorem Binary.overlap (a : w.Binary) (l : u ≤ w) (x y : B) :
    u.doubt x ⊓ w.doubt y ≤ u.doubt y :=
  le_inf ((inf_le_inf_left _ inf_le_left).trans (a.cut l x y))
    ((inf_le_inf_left _ inf_le_right).trans (a.cut l x yᶜ))

theorem Binary.consistency (a : w.Binary) (l : u ≤ w) (x y : B) :
    u.doubt x ⊓ w.doubt y = u.doubt y ⊓ w.doubt x :=
  le_antisymm (le_inf (a.overlap l _ _) (inf_le_of_left_le (doubt_mono l _)))
    (le_inf (a.overlap l _ _) (inf_le_of_left_le (doubt_mono l _)))

end Loss

#print axioms Loss.movement_order
#print axioms Loss.Binary.common_bound
#print axioms Loss.Binary.no_new
#print axioms Loss.Binary.exact
#print axioms Loss.Binary.retains
#print axioms Loss.Binary.cut
#print axioms Loss.Binary.overlap
#print axioms Loss.Binary.consistency

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
