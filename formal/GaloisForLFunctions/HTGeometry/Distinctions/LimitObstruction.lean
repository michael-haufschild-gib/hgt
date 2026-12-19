import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteMarkers

/-!
# A failure with no diagonal in any minor

This example has independent records, independent completion,
and commuting single-place tests on every minor. Full witness
order fails. The change from finite to arbitrary tests therefore
requires care even under all three of those conditions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

theorem same_intersection (k : T ∈ block entry A S) : T ∩ A = S ∩ A := by
  ext i
  exact ⟨fun t => ⟨(match_iff.mp k _ t.2).mp t.1,t.2⟩,fun t =>
    ⟨(match_iff.mp k _ t.2).mpr t.1,t.2⟩⟩

theorem inactive_markers :
    S ∈ face (guarded A B M) M ∅ ↔
      S ∩ M = ∅ ∧ ((S ∩ A).Finite ↔ (S ∩ B).Finite) := by
  constructor
  · rintro ⟨s,b⟩
    have k := (same_intersection b).trans (Set.empty_inter M)
    exact ⟨k,s.2.resolve_left (fun t => t.ne_empty k)⟩
  rintro ⟨k,b⟩
  refine ⟨⟨by rw [k]; exact Set.finite_empty,.inr b⟩,match_iff.mpr fun i m => ?_⟩
  exact ⟨fun h => k.le ⟨h,m⟩,fun h => h.elim⟩

theorem inactive_shattered (b : B.Infinite)
    (d : Disjoint A B) (l : Disjoint A M) (r : Disjoint B M) :
    A ∈ shattered (face (guarded A B M) M ∅) := by
  intro S
  by_cases h : (S ∩ A).Finite
  · refine ⟨S ∩ A,inactive_markers.mpr ⟨?_,iff_of_true (h.inter_of_left _) (h.inter_of_left _)⟩,
      match_iff.mpr fun _ u => ⟨And.left,fun t => ⟨t,u⟩⟩⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ y => Set.disjoint_left.mp l y.1.2 y.2
  refine ⟨(S ∩ A) ∪ B,inactive_markers.mpr ⟨?_,iff_of_false ?_ ?_⟩,
    match_iff.mpr fun _ u => ⟨fun t => (t.resolve_right (Set.disjoint_left.mp d u)).1,
      fun t => .inl ⟨t,u⟩⟩⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr fun _ y => y.1.elim
      (fun t => Set.disjoint_left.mp l t.2 y.2) (fun t => Set.disjoint_left.mp r t y.2)
  · exact fun k => h (k.subset fun _ u => ⟨.inl u,u.2⟩)
  exact fun k => b (k.subset fun _ u => ⟨.inr u,u⟩)

theorem guarded_failure (a : A.Infinite) (b : B.Infinite)
    (d : Disjoint A B) (l : Disjoint A M) (r : Disjoint B M) :
    ¬Commuting (guarded A B M) := by
  intro p
  obtain ⟨S,s⟩ := witness_orders.mp p M ∅ (inactive_shattered b d l r)
  have t (U : Set I) : (U ∩ A).Finite ↔ (S ∩ B).Finite := by
    have k := (inactive_markers.mp (s (patch_out A S U))).2
    have v : patch A S U ∈ block entry B S :=
      fun _ h => patch_out A S U _ (Set.disjoint_right.mp d h)
    rwa [same_intersection (patch_in A S U),same_intersection v] at k
  have u := (t Set.univ).mpr ((t ∅).mp (by rw [Set.empty_inter]; exact Set.finite_empty))
  rw [Set.univ_inter] at u
  exact a u

theorem limit_example :
    ∃ C : Set (Set (ℕ × ℕ)), Independent C ∧ completion C = Set.univ ∧
      LocalOrders C ∧ ¬Commuting C := by
  let col (n : ℕ) := Set.range fun k : ℕ => (n,k)
  have h (n : ℕ) : (col n).Infinite :=
    Set.infinite_range_of_injective fun _ _ e => congrArg Prod.snd e
  have d {i j : ℕ} (n : i ≠ j) : Disjoint (col i) (col j) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,rfl⟩ ⟨l,t⟩
    exact n (congrArg Prod.fst t.symm)
  exact ⟨_,guarded_independent (col 0) (col 1) (h 2),guarded_dense _ _ (h 2),
    (guarded_unate _ _ _).localOrders,guarded_failure (h 0) (h 1)
      (d (by decide)) (d (by decide)) (d (by decide))⟩

#print axioms inactive_markers
#print axioms inactive_shattered
#print axioms guarded_failure
#print axioms limit_example

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
