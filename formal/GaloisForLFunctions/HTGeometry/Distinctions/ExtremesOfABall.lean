import GaloisForLFunctions.HTGeometry.Distinctions.AgreementRegions

/-!
# The extreme observations in a ball

On the largest certifiable subregion of the radius, either
keep all statements or forget every distinction. Elsewhere
both endpoints have exactly the reports of the centre.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

def least (u : Loss B) (r : B) : Loss B := (u.keeps_must r).neg.within

theorem least_report (u : Loss B) (r x : B) :
    (least u r).may x = x ⊔ (u.may x ⊓ (u.must r)ᶜ) := by
  change localize u _ x = _
  rw [localize,(u.keeps_must r).neg.restrict]

theorem least_le : least u r ≤ v ↔ excess u v ≤ r := by
  rw [← shrink,directed,order]
  refine forall_congr' fun x => ?_
  rw [least_report,sup_le_iff,and_iff_right (v.above x),sup_comm,with_alternative]

theorem split (u : Loss B) (r : B) : (least u r).Apart (forget (u.must r)) := by
  refine confined (x := (u.must r)ᶜ) ?_ le_rfl disjoint_compl_left
  exact exact_outside.mpr (u.keeps_must r).neg.outside

def greatest (u : Loss B) (r : B) := (split u r).combine

theorem greatest_report (u : Loss B) (r x : B) :
    (greatest u r).may x = (least u r).may x ⊔ (forget (u.must r)).may x :=
  (split u r).composite x

theorem local_ceiling (k : v.Keeps r) (x : B) :
    v.may x ⊓ r ≤ (forget r).may x := by
  change _ ≤ flatten r x
  rw [flatten]
  split
  · rename_i d
    rw [← k.restrict,d.eq_bot,v.keeps_bot.eq]
    exact bot_le
  exact le_sup_of_le_right inf_le_right

theorem respects_region (k : u.Keeps r) (l : excess v u ≤ r) : v.Keeps r := by
  have h := directed.mp l r
  rw [k.eq,sup_idem] at h
  exact fixed.mpr h

theorem le_greatest : v ≤ greatest u r ↔ excess v u ≤ u.must r := by
  constructor
  · intro h
    have t : excess (greatest u r) u ≤ u.must r := by
      apply directed.mpr
      intro x
      rw [greatest_report]
      exact sup_le (le_sup_of_le_left (order.mp (u.keeps_must r).neg.within_le _))
        (by rw [Loss.range]; exact sup_le_sup (u.above _) (forget_doubt _ _))
    exact directed.mpr fun x => (order.mp h x).trans (directed.mp t x)
  intro h
  apply order.mpr
  intro x
  rw [greatest_report,least_report]
  exact cases_le (y := u.must r)
    (le_sup_of_le_right (local_ceiling (respects_region (u.keeps_must _) h) x))
    (le_sup_of_le_left (le_sup_of_le_right (local_order.mp h x)))

theorem ball :
    distance u v ≤ r ↔ least u r ≤ v ∧ v ≤ greatest u r := by
  rw [← tighten,distance,sup_le_iff,shrink,least_le,le_greatest]

#print axioms least_report
#print axioms least_le
#print axioms split
#print axioms greatest_report
#print axioms local_ceiling
#print axioms respects_region
#print axioms le_greatest
#print axioms ball

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
