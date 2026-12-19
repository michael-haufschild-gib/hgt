import GaloisForLFunctions.HTGeometry.Distinctions.VectorAndComposition

/-!
# Directed distance between languages

Collect all uncertainties of the first language on questions
retained by the second. Their union is exactly the smallest
region one must remove for the first upper answers to lie
below the second. Symmetrization gives a Boolean-valued metric.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers.Simultaneous

variable {B : Type*} [CompleteBooleanAlgebra B] {u v w t : Loss B} {x y r s d : B}

def excess (u v : Loss B) := ⨆ x : B, ⨆ _ : v.Keeps x, u.doubt x

def distance (u v : Loss B) := excess u v ⊔ excess v u

theorem test : excess u v ≤ r ↔ ∀ x, v.Keeps x → u.doubt x ≤ r :=
  iSup₂_le_iff

theorem retained (u v : Loss B) : u.Keeps (excess u v) :=
  fixed_lower.mpr (le_antisymm (u.below _) (test.mpr fun x m =>
    (u.keeps_doubt x).ge.mpr (test.mp le_rfl x m)))

theorem directed : excess u v ≤ r ↔ ∀ x, u.may x ≤ v.may x ⊔ r := by
  constructor
  · intro t x
    exact (u.mono (v.above x)).trans ((u.range (v.may x)).le.trans
      (sup_le_sup le_rfl (test.mp t _ (v.keeps_may x))))
  intro h
  apply test.mpr
  intro x k
  have l := inf_le_inf (h x) (h xᶜ)
  rw [k.eq,k.neg.eq,← sup_inf_right,inf_compl_eq_bot,bot_sup_eq] at l
  exact l

theorem from_extra : excess u v = ⨆ x, extra u v x := by
  apply le_antisymm
  · exact directed.mpr fun x => with_alternative.mpr (le_iSup (extra u v) x)
  exact iSup_le fun _ => with_alternative.mp (directed.mp le_rfl _)

theorem at_zero : excess u v = ⊥ ↔ u ≤ v := by
  rw [← le_bot_iff,directed,order]
  simp only [sup_bot_eq]

theorem directed_triangle (u v w : Loss B) :
    excess u w ≤ excess u v ⊔ excess v w := by
  apply directed.mpr
  intro x
  rw [sup_comm (excess u v),← sup_assoc]
  exact (directed.mp le_rfl x).trans (sup_le_sup (directed.mp le_rfl x) le_rfl)

theorem zero : distance u v = ⊥ ↔ u = v := by
  rw [distance,← le_bot_iff,sup_le_iff,le_bot_iff,le_bot_iff,at_zero,at_zero]
  exact le_antisymm_iff.symm

theorem symmetric (u v : Loss B) : distance u v = distance v u := sup_comm _ _

theorem triangle (u v w : Loss B) :
    distance u w ≤ distance u v ⊔ distance v w :=
  sup_le ((directed_triangle u v w).trans (sup_le_sup le_sup_left le_sup_left))
    ((directed_triangle w v u).trans (by
      rw [sup_comm (distance u v)]
      exact sup_le_sup le_sup_right le_sup_right))

theorem support (u : Loss B) : distance u ⊥ = u.support := by
  rw [distance,at_zero.mpr (show (⊥ : Loss B) ≤ u from bot_le),sup_bot_eq]
  exact le_antisymm (test.mpr fun _ _ => u.within_support _)
    (iSup_le fun x => test.mp le_rfl x rfl)

theorem partners :
    u.Apart v ↔ Disjoint (distance u ⊥) (distance v ⊥) := by
  rw [support,support,support_disjoint]

#print axioms retained
#print axioms directed
#print axioms from_extra
#print axioms at_zero
#print axioms directed_triangle
#print axioms zero
#print axioms symmetric
#print axioms triangle
#print axioms support
#print axioms partners

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
