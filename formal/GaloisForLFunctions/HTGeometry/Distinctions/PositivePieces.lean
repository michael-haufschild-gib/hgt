import GaloisForLFunctions.HTGeometry.Distinctions.RestrictedRecords

/-!
# Removing matching parts of two populations

Two positive populations agreeing on a region can be reduced
by cancelling equal amounts on two occupied records with the
same answers there. At least one of the records disappears.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem Agree.add {u z : Set I → R} (a : Agree w v A) (b : Agree u z A) :
    Agree (w+u) (v+z) A := by
  refine agree_complete.mpr fun B l => ?_
  rw [moment_sum,moment_sum,a.sample l,b.sample l]

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem Agree.sub {u z : Set I → R} (a : Agree w v A) (b : Agree u z A) :
    Agree (w-u) (v-z) A := by
  refine agree_complete.mpr fun B l => ?_
  rw [moment_sub,moment_sub,a.sample l,b.sample l]

def occupied (w : Set I → R) := {S | w S ≠ 0}

omit [Fintype I] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem on_occupied (w : Set I → R) : Supported (occupied w) w :=
  fun _ n => by_contra fun k => n k

theorem Positive.partner (p : Positive w) (a : Agree w v A) (s : w S ≠ 0) :
    ∃ T, v T ≠ 0 ∧ T ∈ block entry A S :=
  p.local_record (on_occupied v) a s

omit [Fintype I] in
theorem Positive.remove (p : Positive w) (h : r ≤ w S) : Positive (w - pointMass S r) := by
  intro T
  simp only [Pi.sub_apply,pointMass,sub_nonneg]
  split
  · next e => exact e ▸ h
  exact p T

omit [Fintype I] [LinearOrder R] [IsOrderedAddMonoid R] in
theorem reduced (s : w S ≠ 0) (r : R) : occupied (w - pointMass S r) ⊆ occupied w := by
  intro T n
  by_cases e : S = T
  · exact e ▸ s
  change w T ≠ 0
  change w T - pointMass S r T ≠ 0 at n
  simpa only [pointMass,if_neg e,sub_zero] using n

omit [LinearOrder R] [IsOrderedAddMonoid R] in
theorem consumed (s : w S ≠ 0) :
    (occupied (w - pointMass S (w S))).ncard < (occupied w).ncard := by
  refine Set.ncard_lt_ncard ?_
  refine ⟨reduced s _,fun t => t (show S ∈ occupied w from s) ?_⟩
  simp only [Pi.sub_apply,pointMass,if_true,sub_self]

theorem Positive.remove_both (p : Positive w) (q : Positive v)
    (s : w S ≠ 0) (t : v T ≠ 0) :
    ∃ r : R, 0 ≤ r ∧ Positive (w - pointMass S r) ∧ Positive (v - pointMass T r) ∧
      (occupied (w - pointMass S r)).ncard + (occupied (v - pointMass T r)).ncard <
        (occupied w).ncard + (occupied v).ncard := by
  rcases le_total (w S) (v T) with h|h
  · exact ⟨_,p _,p.remove le_rfl,q.remove h,add_lt_add_of_lt_of_le (consumed s)
      (Set.ncard_le_ncard (reduced t _))⟩
  refine ⟨_,q _,p.remove h,q.remove le_rfl,?_⟩
  rw [add_comm,add_comm (occupied w).ncard]
  exact add_lt_add_of_lt_of_le (consumed t) (Set.ncard_le_ncard (reduced s _))

#print axioms Agree.add
#print axioms Agree.sub
#print axioms Positive.partner
#print axioms Positive.remove
#print axioms reduced
#print axioms consumed
#print axioms Positive.remove_both

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
