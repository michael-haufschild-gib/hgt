import GaloisForLFunctions.HTGeometry.Distinctions.ProductsOfFactors

/-!
# Local restriction without expressibility of the region

Intersect inputs and outputs with an arbitrary region and leave
the exterior unchanged. This gives a genuine smaller loss.
The only condition for the original language to allow every
such restriction as a factor will be binary uncertainty.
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

def cut (w : Loss B) (r x : B) := x ⊔ w.may (x ⊓ r) ⊓ r

theorem cut_fixed : cut w r x = x ↔ Disjoint (w.may (x ⊓ r)) (xᶜ ⊓ r) := by
  rw [cut,sup_eq_left,without,disjoint_iff,inf_assoc,inf_comm r xᶜ]

theorem cut_kept : cut w r x = x ↔ w.may (x ⊓ r) ⊓ r ≤ x := by
  rw [cut,sup_eq_left]

theorem cut_law (w : Loss B) (r : B) : Language (cut w r) := by
  refine ⟨fun _ => le_sup_left,fun _ _ l =>
    sup_le_sup l (inf_le_inf_right r (w.mono (inf_le_inf_right r l))),?_,?_⟩
  · intro x
    apply cut_kept.mpr
    have b : cut w r x ⊓ r ≤ w.may (x ⊓ r) := by
      rw [cut,inf_sup_right]
      exact sup_le (w.above _) (inf_le_of_left_le inf_le_left)
    exact le_sup_of_le_right (inf_le_inf_right _ ((w.keeps_may _).le.mpr b))
  intro x k
  rw [cut_fixed,compl_compl,slide,disjoint_comm]
  exact cut_fixed.mp k

def restrict (w : Loss B) (r : B) : Loss B := ⟨_,cut_law w r⟩

theorem restrict_le (w : Loss B) (r : B) : w.restrict r ≤ w :=
  order.mpr fun x => sup_le (w.above x) (inf_le_of_left_le (w.mono inf_le_left))

theorem restrict_region (w : Loss B) (r : B) : w.restrict r ≤ forget r := by
  apply exact_outside.mpr
  intro x l
  apply cut_kept.mpr
  rw [(le_compl_iff_disjoint_right.mp l).eq_bot,w.keeps_bot.eq,bot_inf_eq]
  exact bot_le

theorem restrict_on (h : x ≤ r) : (w.restrict r).may x = w.may x ⊓ r := by
  change cut w r x = _
  rw [cut,inf_eq_left.mpr h,sup_eq_right.mpr (le_inf (w.above _) h)]

theorem restrict_greatest :
    u ≤ w.restrict r ↔ u ≤ w ∧ u ≤ forget r := by
  refine ⟨fun h => ⟨h.trans (w.restrict_le _),h.trans (w.restrict_region _)⟩,?_⟩
  rintro ⟨k,l⟩
  have t := exact_outside.mp l
  have a : u.Keeps r := by simpa only [compl_compl] using (t _ le_rfl).neg
  apply order.mpr
  intro x
  have b := t (x ⊓ rᶜ) inf_le_right
  have e := u.alternative (x ⊓ r) (x ⊓ rᶜ)
  rw [split_at,b.eq] at e
  change u.may x ≤ cut w r x
  rw [e,cut]
  exact sup_le (le_sup_of_le_right (le_inf (order.mp k _) (a.le.mpr inf_le_right)))
    (le_sup_of_le_left inf_le_left)

end Loss

#print axioms Loss.cut_fixed
#print axioms Loss.cut_law
#print axioms Loss.restrict_le
#print axioms Loss.restrict_region
#print axioms Loss.restrict_on
#print axioms Loss.restrict_greatest

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
