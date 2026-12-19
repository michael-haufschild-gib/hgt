import GaloisForLFunctions.HTGeometry.Distinctions.SplittingTest

/-!
# Why a product excludes shared uncertainty

A retained assertion on one side stays retained there when
weakened on the other. Applying the union formula to two such
assertions gives a rectangular identity. Their uncertainties
cannot overlap in any of the four possible truth regions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

theorem union_preserves (h : Splits u v w) (k : u.Keeps y) :
    w.may y = v.may y := by
  rw [upper_union h,k.eq,sup_eq_right.mpr (v.above _)]

theorem rectangle (h : Splits u v w) (a : v.Keeps x) (b : u.Keeps y) :
    w.may (x ⊓ y) = u.may x ⊓ v.may y := by
  have k : u.Keeps (v.may y) := by
    rw [← union_preserves h b]
    exact weaker.mp h.1 _ (w.keeps_may _)
  apply le_antisymm
  · have t : w.may x = u.may x := by
      rw [upper_union h,a.eq,sup_eq_left.mpr (u.above _)]
    exact le_inf ((w.mono inf_le_left).trans t.le)
      ((w.mono inf_le_right).trans (union_preserves h b).le)
  rw [← k.restrict]
  apply (weaker.mp h.1 _ (w.keeps_may _)).le.mpr
  rw [inf_comm x,← a.restrict,inf_comm y]
  exact order.mp h.2.1 _

theorem square (h : Splits u v w) (a : v.Keeps x) (b : u.Keeps y) :
    u.doubt x ⊓ v.doubt y ≤ x ⊔ y := by
  refine (inf_le_inf inf_le_left inf_le_left).trans (show u.may x ⊓ v.may y ≤ _ from ?_)
  rw [← rectangle h a b,upper_union h,b.restrict,inf_comm x y,a.restrict]
  exact sup_le (le_sup_of_le_right inf_le_right) (le_sup_of_le_left inf_le_right)

theorem cross_bound (h : Splits u v w) (a : v.Keeps x) (b : u.Keeps y) :
    u.doubt x ⊓ v.doubt y ≤ x := by
  have d := square h a b.neg
  rw [doubt_neg] at d
  simpa only [← sup_inf_left,inf_compl_eq_bot,sup_bot_eq] using le_inf (square h a b) d

theorem cross_disjoint (h : Splits u v w) (a : v.Keeps x) (b : u.Keeps y) :
    Disjoint (u.doubt x) (v.doubt y) := by
  have d := cross_bound h a.neg b
  rw [doubt_neg] at d
  exact disjoint_iff_inf_le.mpr ((le_inf (cross_bound h a b) d).trans inf_compl_eq_bot.le)

theorem exact_from_tests (t : Separate u v) (k : u.Keeps r)
    (h : ∀ y, u.Keeps y → Disjoint r (v.doubt y)) : v.ExactOn r := by
  have b : v.restrict r ≤ u := by
    apply weaker.mpr
    intro y m
    apply cut_kept.mpr
    refine (inf_le_inf_right _ (v.mono inf_le_left)).trans ?_
    rw [range,inf_sup_right,(h y m).symm.eq_bot,sup_bot_eq]
    exact inf_le_left
  have e := t _ b (v.restrict_le r)
  have a := untouched (h r k)
  intro x l
  have s := (exact_iff.mp e x).eq
  rwa [restrict_on l,inf_eq_left.mpr (a.le.mpr l)] at s

theorem factors_apart (h : Splits u v w) : Apart u v := by
  have t (y : B) (b : u.Keeps y) : u.ExactOn (v.doubt y) :=
    exact_from_tests (fun z l m => h.2.2.1 z m l) (v.keeps_doubt y)
      fun _ k => (cross_disjoint h k b).symm
  intro x
  exact (exact_from_tests h.2.2.1 (u.keeps_doubt x)
    (fun y b => ((t y b).disjoint x).symm)).disjoint

theorem order_only : Splits u v w ↔ ∃ h : Apart u v, h.combine = w := by
  refine ⟨fun h => ⟨factors_apart h,ext fun x => ?_⟩,?_⟩
  · exact ((factors_apart h).composite x).trans (upper_union h x).symm
  rintro ⟨h,rfl⟩
  exact h.splits

end Loss

#print axioms Loss.union_preserves
#print axioms Loss.rectangle
#print axioms Loss.square
#print axioms Loss.cross_bound
#print axioms Loss.cross_disjoint
#print axioms Loss.exact_from_tests
#print axioms Loss.factors_apart
#print axioms Loss.order_only

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
