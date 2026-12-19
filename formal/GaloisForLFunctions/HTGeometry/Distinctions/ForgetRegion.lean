import GaloisForLFunctions.HTGeometry.Distinctions.CompositeLanguage

/-!
# Forgetting every refinement of one statement

Inside r retain only the whole region and the impossible statement.
Outside r retain everything. This is the largest possible loss
whose uncertainties are confined to r.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def flatten (r x : B) := if Disjoint x r then x else x ⊔ r

theorem flatten_fix : flatten r x = x ↔ r ≤ x ∨ r ≤ xᶜ := by
  rw [flatten,le_compl_iff_disjoint_left]
  split
  · rename_i h; exact iff_of_true rfl (.inr h)
  rename_i h
  exact ⟨fun k => .inl (le_sup_right.trans k.le),fun k => sup_eq_left.mpr (k.resolve_right h)⟩

theorem flatten_spreads (r x : B) : x ≤ flatten r x := by
  rw [flatten]
  split
  · exact le_rfl
  exact le_sup_left

theorem flatten_law (r : B) : Language (flatten r) := by
  refine ⟨flatten_spreads _,?_,?_,?_⟩
  · intro x y h
    by_cases a : Disjoint x r
    · exact (if_pos a : flatten r x = x).le.trans (h.trans (flatten_spreads _ _))
    have b : ¬Disjoint y r := fun k => a (Disjoint.mono h le_rfl k)
    rw [flatten,flatten,if_neg a,if_neg b]
    exact sup_le_sup_right h _
  · intro x
    apply flatten_fix.mpr
    by_cases a : Disjoint x r
    · rw [flatten,if_pos a]
      exact .inr a.le_compl_left
    rw [flatten,if_neg a]
    exact .inl le_sup_right
  intro x e
  rw [flatten_fix] at e ⊢
  rw [compl_compl,or_comm]
  exact e

def forget (r : B) : Loss B := ⟨_,flatten_law r⟩

theorem forget_keeps : (forget r).Keeps x ↔ r ≤ x ∨ r ≤ xᶜ := flatten_fix

theorem forget_mono : Monotone (forget (B := B)) := by
  intro r s l
  exact weaker.mpr fun _ h => forget_keeps.mpr ((forget_keeps.mp h).imp (l.trans) (l.trans))

theorem forget_doubt (r x : B) : (forget r).doubt x ≤ r := by
  have k (x : B) : (forget r).may x ≤ x ⊔ r := by
    change flatten r x ≤ _
    rw [flatten]
    split
    · exact le_sup_left
    exact le_rfl
  exact (inf_le_inf (k x) (k xᶜ)).trans (by rw [← sup_inf_right,inf_compl_eq_bot,bot_sup_eq])

theorem forget_cross (h : ¬ (forget r).Keeps x) : (forget r).doubt x = r := by
  rw [forget_keeps] at h
  have a : ¬Disjoint x r := fun t => h (.inr t.le_compl_left)
  have b : ¬Disjoint xᶜ r := fun t => h (.inl (by simpa only [compl_compl] using t.le_compl_left))
  change flatten r x ⊓ flatten r xᶜ = r
  rw [flatten,flatten,if_neg a,if_neg b,← sup_inf_right,inf_compl_eq_bot,bot_sup_eq]

theorem under_forget : u ≤ forget r ↔ ∀ x, u.doubt x ≤ r := by
  refine ⟨fun h x => (doubt_mono h x).trans (forget_doubt _ _),fun h => weaker.mpr ?_⟩
  intro x k
  rcases forget_keeps.mp k with t|t
  · exact fixed.mpr (by rw [range]; exact sup_le le_rfl ((h x).trans t))
  exact untouched (le_compl_iff_disjoint_left.mp ((h x).trans t))

theorem forget_order (h : forget r ≠ ⊥) : forget r ≤ forget s ↔ r ≤ s := by
  refine ⟨fun k => ?_,fun t => forget_mono t⟩
  obtain ⟨x,a⟩ := not_forall.mp (mt exact_iff.mpr h)
  exact (forget_cross a).ge.trans (under_forget.mp k x)

theorem exact_outside : u ≤ forget r ↔ u.ExactOn rᶜ := by
  rw [under_forget,exact_on]
  exact forall_congr' fun x => by rw [← le_compl_iff_disjoint_left,compl_compl]

end Loss

#print axioms Loss.flatten_fix
#print axioms Loss.flatten_law
#print axioms Loss.forget_keeps
#print axioms Loss.forget_mono
#print axioms Loss.forget_doubt
#print axioms Loss.forget_cross
#print axioms Loss.under_forget
#print axioms Loss.forget_order
#print axioms Loss.exact_outside

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
