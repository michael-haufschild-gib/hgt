import GaloisForLFunctions.HTGeometry.Distinctions.PreservingLocalOperations

/-!
# How to move inside a ball

Every observation in a ball inherits its two endpoints.
Inside the free region one may keep more details or erase
an entire retained part while staying in the same ball.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

theorem least_inside (u : Loss B) (r : B) : distance u (least u r) ≤ r := by
  have h := ball.mp (center u r)
  exact ball.mpr ⟨le_rfl,h.1.trans h.2⟩

theorem greatest_inside (u : Loss B) (r : B) : distance u (greatest u r) ≤ r := by
  have h := ball.mp (center u r)
  exact ball.mpr ⟨h.1.trans h.2,le_rfl⟩

theorem common_least (h : distance u v ≤ r) : least u r = least v r :=
  le_antisymm (ball.mp ((recenter h).mpr (least_inside v r))).1
    (ball.mp ((recenter h).mp (least_inside u r))).1

theorem common_greatest (h : distance u v ≤ r) : greatest u r = greatest v r :=
  le_antisymm (ball.mp ((recenter h).mp (greatest_inside u r))).2
    (ball.mp ((recenter h).mpr (greatest_inside v r))).2

theorem common_kept (h : distance u v ≤ r) (k : u.Keeps r) : v.Keeps r :=
  fixed_lower.mpr ((inner h).symm.trans k.lower)

theorem on_region (h : distance u v ≤ r) (k : u.Keeps r) (l : x ≤ rᶜ) :
    u.may x = v.may x := by
  have e := agree.mp h x
  rwa [inf_eq_left.mpr (k.neg.le.mpr l),
    inf_eq_left.mpr ((common_kept h k).neg.le.mpr l)] at e

theorem least_exact (u : Loss B) (r : B) : (least u r).ExactOn (u.must r) := by
  simpa only [least,compl_compl] using (u.keeps_must r).neg.outside

theorem keep_more (l : s ≤ u.must r) : distance u (u.retain s) ≤ r :=
  ball.mpr ⟨retain_greatest.mpr ⟨(ball.mp (center _ _)).1,least_exact u r s l⟩,
    (u.retain_le s).trans (ball.mp (center _ _)).2⟩

theorem erase_more (l : s ≤ r) : distance u (greatest u s) ≤ r :=
  (greatest_inside _ _).trans l

theorem greatest_order :
    greatest u r ≤ v ↔ u ≤ v ∧ forget (u.must r) ≤ v := by
  refine ⟨fun h => ⟨(ball.mp (center u r)).2.trans h,((split u r).order.mp h).2⟩,?_⟩
  exact fun h => (split u r).order.mpr ⟨(ball.mp (center u r)).1.trans h.1,h.2⟩

theorem at_left : u = least u r ↔ u.ExactOn (u.must r) := by
  refine ⟨fun h x k => weaker.mp h.le x (least_exact _ _ _ k),fun k => ?_⟩
  apply le_antisymm _ (ball.mp (center u r)).1
  apply order.mpr
  intro x
  rw [least_report]
  have e := (u.keeps_must r).restrict x
  exact cases_le (y := u.must r)
    (le_sup_of_le_left (e.ge.trans ((k _ inf_le_right).eq.le.trans inf_le_left))) le_sup_right

theorem at_right : u = greatest u r ↔ forget (u.must r) ≤ u :=
  ⟨fun h => (greatest_order.mp h.ge).2,
    fun m => le_antisymm (ball.mp (center u r)).2 (greatest_order.mpr ⟨le_rfl,m⟩)⟩

#print axioms common_least
#print axioms common_greatest
#print axioms common_kept
#print axioms on_region
#print axioms least_exact
#print axioms keep_more
#print axioms erase_more
#print axioms greatest_order
#print axioms at_left
#print axioms at_right

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
