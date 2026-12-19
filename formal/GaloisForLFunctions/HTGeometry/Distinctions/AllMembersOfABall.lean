import GaloisForLFunctions.HTGeometry.Distinctions.ExtremalSolutions

/-!
# Parametrizing the members of a ball

An arbitrary observation supported on the free part of a ball
determines one member. Restriction gives the inverse. This
parametrization respects both order and directed distance.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

def fill (u : Loss B) (r : B) (w : Below (forget (u.must r))) :=
  ((split u r).symm.down w.property).symm.combine

variable {p q : Below (forget (u.must r))}

theorem fill_order :
    fill u r p ≤ v ↔ least u r ≤ v ∧ p.val ≤ v := Apart.order _

theorem filled (u : Loss B) (r : B) (p : Below (forget (u.must r))) :
    distance u (fill u r p) ≤ r := by
  have h := fill_order.mp (le_refl (fill u r p))
  have k := (split u r).order.mp (le_refl (greatest u r))
  exact ball.mpr ⟨h.1,fill_order.mpr ⟨k.1,p.property.trans k.2⟩⟩

theorem fill_report (p : Below (forget (u.must r))) (x : B) :
    (fill u r p).may x = (u.may x ⊓ (u.must r)ᶜ) ⊔ p.val.may x := by
  have h : (fill u r p).may x = (least u r).may x ⊔ p.val.may x :=
    ((split u r).symm.down p.property).symm.composite x
  rw [h,least_report,sup_comm x,sup_assoc,sup_eq_right.mpr (p.val.above _)]

theorem fill_onto (h : distance u v ≤ r) :
    ∃ p : Below (forget (u.must r)), fill u r p = v := by
  have k := ball.mp h
  let e := (split u r).right.project k.2
  have m : e ≤ v ∧ e ≤ forget (u.must r) := (split u r).right.components k.2
  refine ⟨⟨e,m.2⟩,le_antisymm (fill_order.mpr ⟨k.1,m.1⟩) ?_⟩
  have l := fill_order.mp (le_refl (fill u r ⟨e,m.2⟩))
  exact ((split u r).project_order k.2 _).mpr
    ⟨((split u r).left.components k.2).2.trans l.1,l.2⟩

theorem ceiling_of_piece (h : v ≤ forget r) (x : B) : v.may x ≤ x ⊔ r := by
  rw [range]
  exact sup_le_sup le_rfl (under_forget.mp h x)

theorem fill_distance (p q : Below (forget (u.must r))) :
    excess (fill u r p) (fill u r q) = excess p.val q.val := by
  apply le_antisymm
  · apply directed.mpr
    intro x
    rw [fill_report,fill_report,sup_assoc]
    exact sup_le_sup le_rfl (directed.mp le_rfl _)
  apply directed.mpr
  intro x
  have l := directed.mp (le_refl (excess (fill u r p) (fill u r q))) x
  rw [fill_report,fill_report,sup_assoc] at l
  have j : p.val.may x ⊓ u.must r ≤ q.val.may x ⊔ excess (fill u r p) (fill u r q) := by
    have b := (le_sup_right.trans l)
    have c := b.trans (sup_le_sup inf_le_right le_rfl)
    rwa [with_alternative,compl_compl] at c
  refine cases_le j (le_sup_of_le_left (le_trans ?_ (q.val.above _)))
  exact with_alternative.mp ((ceiling_of_piece p.property x).trans (sup_comm _ _).le)

theorem fill_reflects : fill u r p ≤ fill u r q ↔ p ≤ q := by
  rw [← at_zero,fill_distance,at_zero]
  rfl

theorem fill_unique (h : distance u v ≤ r) :
    ∃! p : Below (forget (u.must r)), fill u r p = v := by
  obtain ⟨p,rfl⟩ := fill_onto h
  exact ⟨p,rfl,fun q k => le_antisymm (fill_reflects.mp k.le) (fill_reflects.mp k.ge)⟩

#print axioms fill_order
#print axioms filled
#print axioms fill_report
#print axioms fill_onto
#print axioms fill_distance
#print axioms fill_reflects
#print axioms fill_unique

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
