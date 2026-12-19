import GaloisForLFunctions.HTGeometry.Distinctions.ReconstructionOfStatements
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# The full region of uncertainty in a complete algebra

Arbitrary joins give each language a least region carrying
all its uncertainty. The nonzero such regions are exactly
the divisible statements. Compatibility becomes disjointness
of these regions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {u v w : Loss B} {x y r s : B}

namespace Loss

def support (u : Loss B) := ⨆ x, u.doubt x

theorem support_le : u.support ≤ r ↔ u ≤ forget r := by
  rw [support,iSup_le_iff,under_forget]

theorem within_support (u : Loss B) (x : B) : u.doubt x ≤ u.support := le_iSup _ x

theorem support_mono (l : u ≤ v) : u.support ≤ v.support :=
  support_le.mpr (l.trans (support_le.mp le_rfl))

theorem supported_exact : u.support = ⊥ ↔ u = ⊥ := by
  simp only [support,iSup_eq_bot,zero,exact_iff]

theorem support_wide (h : u ≠ ⊥) : Wide u.support := by
  obtain ⟨x,n⟩ := changes h
  exact (wide.mp (uncertain_moves n)).up (u.within_support x)

theorem supported_region (k : Wide r) : (forget r).support = r :=
  le_antisymm (support_le.mpr le_rfl) (k.le.mp (support_le.mp le_rfl))

theorem support_disjoint :
    Apart u v ↔ Disjoint u.support v.support := by
  rw [Apart,support,support,iSup_disjoint_iff]
  exact forall_congr' fun _ => disjoint_iSup_iff.symm

theorem exact_region : u.ExactOn r ↔ Disjoint r u.support := by
  rw [exact_on,support,disjoint_iSup_iff]

theorem keeps_sup {I : Type*} {f : I → B} (k : ∀ i, u.Keeps (f i)) : u.Keeps (⨆ i, f i) :=
  fixed_lower.mpr (le_antisymm (u.below _) (iSup_le fun i => (k i).ge.mpr (le_iSup f i)))

theorem keeps_support (u : Loss B) : u.Keeps u.support := keeps_sup u.keeps_doubt

theorem Apart.support_join (h : Apart u v) :
    h.combine.support = u.support ⊔ v.support := by
  refine le_antisymm (support_le.mpr (under_forget.mpr fun x => ?_))
    (sup_le (support_mono h.left.le) (support_mono h.right.le))
  rw [h.full]
  exact sup_le_sup (u.within_support _) (v.within_support _)

theorem Factor.retains_support (h : w.Factor u) : w.Keeps u.support :=
  keeps_sup (section_factor.mp h).2.1

theorem Factor.part (h : w.Factor u) (x : B) :
    u.doubt x = w.doubt x ⊓ u.support := by
  refine le_antisymm (le_inf (doubt_mono h.le _) (u.within_support _)) ?_
  rw [inf_comm,support,iSup_inf_eq]
  exact iSup_le fun y => (section_factor.mp h).2.2 y x

theorem Factor.located (h : w.Factor u) : u = w.restrict u.support := by
  apply le_antisymm (restrict_greatest.mpr ⟨h.le,support_le.mp le_rfl⟩)
  apply movement_order.mpr
  intro x
  rw [h.part]
  exact le_inf (doubt_mono (restrict_le _ _) _) (under_forget.mp (restrict_region _ _) _)

theorem supported_factor :
    w.Factor u ↔ ∃ r, w.Keeps r ∧ u = w.restrict r := by
  refine ⟨fun h => ⟨_,h.retains_support,h.located⟩,?_⟩
  rintro ⟨r,k,rfl⟩
  exact Factor.restrict k

end Loss

#print axioms Loss.support_le
#print axioms Loss.supported_exact
#print axioms Loss.support_wide
#print axioms Loss.supported_region
#print axioms Loss.support_disjoint
#print axioms Loss.keeps_sup
#print axioms Loss.keeps_support
#print axioms Loss.Apart.support_join
#print axioms Loss.Factor.retains_support
#print axioms Loss.Factor.part
#print axioms Loss.Factor.located
#print axioms Loss.supported_factor

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
