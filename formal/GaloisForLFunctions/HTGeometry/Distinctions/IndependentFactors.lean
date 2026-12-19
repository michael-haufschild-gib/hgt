import GaloisForLFunctions.HTGeometry.Distinctions.BooleanRegions

/-!
# Unique complementary factors of any loss

A factor has a disjoint partner whose combination is the
given loss. Equivalently its uncertainty regions are retained
and agree on overlaps. The partner is then forced.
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

def Factor (w u : Loss B) := ∃ v, ∃ h : Apart u v, h.combine = w

theorem Apart.factors (h : Apart u v) : h.combine.Section u.doubt := by
  have k := h.order.mp (show h.combine ≤ h.combine from le_rfl)
  refine ⟨doubt_mono k.1,fun x => ?_,fun x y => ?_⟩
  · exact common_keeps.mpr ⟨u.keeps_doubt x,h.keeps (y := x) le_rfl⟩
  rw [h.full,inf_sup_left,(h _ _).eq_bot,sup_bot_eq]
  exact inf_le_right

theorem Apart.remainder (h : Apart u v) (x : B) :
    u.doubt x ∆ h.combine.doubt x = v.doubt x := by
  rw [h.full,← (symmDiff_eq_sup _ _).mpr (h x x),symmDiff_symmDiff_cancel_left]

theorem section_factor : w.Factor u ↔ w.Section u.doubt := by
  constructor
  · rintro ⟨v,h,rfl⟩
    exact h.factors
  intro t
  let v := t.rest.induced
  have r (x : B) : v.doubt x = w.doubt x ⊓ (u.doubt x)ᶜ := congrFun t.rest.realized _
  have h : Apart u v := same_input.mpr fun x => by
    rw [r]
    exact Disjoint.mono le_rfl inf_le_right disjoint_compl_right
  refine ⟨v,h,doubt_injective (funext fun x => ?_)⟩
  rw [h.full,r]
  exact ((congrArg (fun z => z ⊔ w.doubt x ⊓ (u.doubt x)ᶜ)
    (inf_eq_right.mpr (t.1 x))).symm).trans (split_at _ _)

theorem Factor.partner (t : w.Factor u) : ∃! v, ∃ h : Apart u v, h.combine = w := by
  obtain ⟨v,h,rfl⟩ := t
  refine ⟨v,⟨h,rfl⟩,?_⟩
  rintro s ⟨k,e⟩
  exact doubt_injective (funext fun x => by rw [← k.remainder,e,h.remainder])

theorem Factor.le (t : w.Factor u) : u ≤ w := movement_order.mpr (section_factor.mp t).1

theorem binary_factors (a : w.Binary) : w.Factor u ↔ u ≤ w :=
  section_factor.trans a.subordinate.symm

theorem Factor.trans (h : w.Factor v) (k : v.Factor u) : w.Factor u := by
  have a := section_factor.mp h
  have b := section_factor.mp k
  refine section_factor.mpr ⟨fun x => (b.1 x).trans (a.1 x),?_,?_⟩
  · intro x
    obtain ⟨z,r,rfl⟩ := h
    exact common_keeps.mpr ⟨b.2.1 x,r.keeps (b.1 _)⟩
  intro x y
  exact (le_inf inf_le_left ((inf_le_inf_right _ (b.1 x)).trans (a.2.2 _ _))).trans (b.2.2 x y)

theorem Factor.below (h : w.Factor v) (k : w.Factor u) (l : u ≤ v) : v.Factor u := by
  have a := section_factor.mp k
  exact section_factor.mpr ⟨doubt_mono l,fun x => weaker.mp h.le _ (a.2.1 x),
    fun x y => (inf_le_inf_left _ (doubt_mono h.le y)).trans (a.2.2 x y)⟩

end Loss

#print axioms Loss.Apart.factors
#print axioms Loss.Apart.remainder
#print axioms Loss.section_factor
#print axioms Loss.Factor.partner
#print axioms Loss.Factor.le
#print axioms Loss.binary_factors
#print axioms Loss.Factor.trans
#print axioms Loss.Factor.below

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
