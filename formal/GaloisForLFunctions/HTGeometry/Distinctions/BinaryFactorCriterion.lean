import GaloisForLFunctions.HTGeometry.Distinctions.ArbitraryRestriction

/-!
# An intrinsic test for generation by independent factors

Every subloss splits off exactly in the binary case. It is
enough to test restrictions to arbitrary regions. A three-way
ambiguity obstructs splitting, even on a space with no atoms.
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

theorem restriction_lower (l : x ≤ r) (m : y ≤ r) (d : Disjoint x y) :
    x ⊓ w.may y ≤ (w.restrict r).doubt x := by
  have b : x ⊓ w.may y ≤ (w.restrict r).may y := by
    rw [restrict_on m]
    exact le_inf inf_le_right (inf_le_of_left_le l)
  exact le_inf (inf_le_of_left_le ((w.restrict r).above _))
    (b.trans ((w.restrict r).mono d.le_compl_left))

theorem restriction_bound (d : Disjoint x y) (l : x ≤ r) (m : y ≤ r)
    (t : w.Keeps ((w.restrict r).doubt x)) : w.may x ⊓ w.may y ≤ r := by
  have h := t.le.mpr (restriction_lower (w := w) l m d)
  rw [(w.keeps_may y).restrict] at h
  exact h.trans (under_forget.mp (w.restrict_region r) x)

theorem restricted_binary :
    w.Binary ↔ ∀ r, w.Factor (w.restrict r) := by
  refine ⟨fun a r => (binary_factors a).mpr (w.restrict_le r),fun h => ?_⟩
  rw [← binary,monotone_two]
  exact fun _ _ d => restriction_bound d le_sup_left le_sup_right
    ((section_factor.mp (h _)).2.1 _)

theorem all_factors : w.Binary ↔ ∀ u ≤ w, w.Factor u :=
  ⟨fun a _ h => (binary_factors a).mpr h,
    fun h => restricted_binary.mpr fun _ => h _ (w.restrict_le _)⟩

theorem order_from_factors :
    Monotone w.turn ↔ ∀ u ≤ w, ∃! v, ∃ h : Apart u v, h.combine = w := by
  rw [binary,all_factors]
  exact ⟨fun h u l => (h u l).partner,fun h u l => (h u l).exists⟩

theorem Factor.restrict (k : w.Keeps r) : w.Factor (w.restrict r) := by
  have h := (whole w).restrict k
  have t : w.restrict r = h.induced := by
    apply ext
    intro x
    change cut w r x = _
    rw [cut,k.restrict,inf_assoc,inf_idem,h.definition,w.range x,inf_sup_right]
    rw [← sup_assoc,sup_inf_self]
  rw [t,section_factor,h.realized]
  exact h

end Loss

#print axioms Loss.restriction_lower
#print axioms Loss.restriction_bound
#print axioms Loss.restricted_binary
#print axioms Loss.all_factors
#print axioms Loss.order_from_factors
#print axioms Loss.Factor.restrict

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
