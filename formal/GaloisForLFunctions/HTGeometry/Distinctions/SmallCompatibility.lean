import GaloisForLFunctions.HTGeometry.Distinctions.FourAtomObstruction
import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityReconstruction

/-!
# Matchings and the four-atom ambiguity

With no chain of two visible regions, each visible loss
has a unique nonzero partner. Exchanging the two ends of
every edge preserves compatibility, but changes incidence
with the atoms whenever there is an edge.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {u v w : Loss B} {x y r s : B}

namespace Profiles

variable {f : Loss B ≃ Loss C}

theorem no_partners (h : ¬Nonempty (Core B)) :
    u.Apart v ↔ u = ⊥ ∨ v = ⊥ := by
  have k : ¬Visible u := fun l => h ⟨⟨_,visible.mp l⟩⟩
  rw [apart_cases]
  simp only [k,false_and,or_false]

theorem single (h : ¬Rich B) (k : Visible u) : u = forget u.support :=
  ((pair_region h ⟨_,visible.mp k⟩).minimal.le_iff_eq k.1).mp (support_le.mp le_rfl)

theorem matching (h : ¬Rich B) (k : Visible u) (n : v ≠ ⊥) :
    u.Apart v ↔ v = forget u.supportᶜ := by
  have b := (visible.mp k).2
  rw [support_disjoint]
  refine ⟨fun d => ((pair_region h (flip ⟨_,visible.mp k⟩)).minimal.le_iff_eq n).mp
    (support_le.mp d.le_compl_left),fun e => ?_⟩
  rw [e,supported_region b]
  exact disjoint_compl_right

def oppositeLoss (u : Loss B) := if Visible u then forget u.supportᶜ else u

theorem changes_side (k : Visible u) : (oppositeLoss u).support = u.supportᶜ := by
  rw [oppositeLoss,if_pos k,supported_region (visible.mp k).2]

theorem same_visibility (u : Loss B) : Visible (oppositeLoss u) ↔ Visible u := by
  by_cases k : Visible u
  · rw [visible,changes_side k]
    exact iff_of_true (flip ⟨_,visible.mp k⟩).property k
  rw [oppositeLoss,if_neg k]

theorem reverse_twice (h : ¬Rich B) : Function.Involutive (oppositeLoss (B := B)) := by
  intro u
  by_cases k : Visible u
  · unfold oppositeLoss at *
    rw [if_pos k]
    have t := (same_visibility _).mpr k
    rw [oppositeLoss,if_pos k] at t
    rw [if_pos t,supported_region (visible.mp k).2,compl_compl,← single h k]
  unfold oppositeLoss
  rw [if_neg k,if_neg k]

def reflect (h : ¬Rich B) : Equiv.Perm (Loss B) := (reverse_twice h).toPerm _

theorem reflects (h : ¬Rich B) : Preserves (reflect h) := by
  have z (u : Loss B) : oppositeLoss u = ⊥ ↔ u = ⊥ := by
    by_cases l : Visible u
    · exact iff_of_false ((same_visibility u).mpr l).1 l.1
    rw [oppositeLoss,if_neg l]
  intro u v
  change (oppositeLoss u).Apart (oppositeLoss v) ↔ _
  rw [apart_cases,apart_cases,z,z,same_visibility,same_visibility]
  by_cases l : Visible u
  · by_cases m : Visible v
    · have k := (dual_iff.mp (flip_dual h)) ⟨_,visible.mp l⟩ ⟨_,visible.mp m⟩
      rw [changes_side l,changes_side m]
      change Disjoint u.supportᶜ v.supportᶜ ↔ Disjoint u.support v.support at k
      rw [k]
    simp only [m,false_and,and_false]
  simp only [l,false_and]

theorem four_exception (h : ¬Rich B) (p : Core B) :
    ∃ f : Equiv.Perm (Loss B), Preserves f ∧ ¬∃ i : B ≃o B, OnVisible f i := by
  refine ⟨_,reflects h,?_⟩
  rintro ⟨i,k⟩
  apply no_total_flip h p i
  intro q
  rw [k.on_region]
  change (oppositeLoss (forget q.val)).support = _
  rw [changes_side (region_visible q),supported_region q.property.1]

#print axioms no_partners
#print axioms single
#print axioms matching
#print axioms same_visibility
#print axioms reverse_twice
#print axioms reflects
#print axioms four_exception

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
