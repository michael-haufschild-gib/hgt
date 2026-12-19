import GaloisForLFunctions.HTGeometry.Distinctions.AritiesOfRecovery

/-!
# When zero, one and two languages suffice

Arity zero detects the trivial algebra, arity one the identity
loss. Two indispensable losses exist precisely when there are
four disjoint nonzero parts.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

variable {S T : Set (Loss B)} {I : Type*} {i j k : I} {F : I → Loss B}

theorem empty_recovery : Recovers (∅ : Set (Loss B)) ↔ Subsingleton B := by
  constructor
  · intro h
    have t (x : B) : x = ⊥ := by
      by_contra n
      obtain ⟨u,k,_⟩ := h x n
      exact Set.notMem_empty u k
    exact ⟨fun x y => (t x).trans (t y).symm⟩
  exact fun k x n => (n (k.elim _ _)).elim

theorem one_minimal : MinimalRecovery {u} ↔ u = ⊥ ∧ ¬Subsingleton B := by
  constructor
  · intro h
    exact ⟨one_recovers.mp h.1,fun k => Set.notMem_empty u
      (h.2 ∅ (fun _ a => a.elim) (empty_recovery.mpr k) rfl)⟩
  rintro ⟨rfl,t⟩
  refine ⟨one_recovers.mpr rfl,?_⟩
  intro T l h v a
  by_contra m
  have z : T = ∅ := Set.ext fun w => ⟨fun k =>
    (m (((Set.mem_singleton_iff.mp (l k)).trans (Set.mem_singleton_iff.mp a).symm) ▸ k)).elim,
    fun k => k.elim⟩
  exact t (empty_recovery.mp (z ▸ h))

theorem two_minimal :
    (u ≠ v ∧ MinimalRecovery {u,v}) ↔ u ≠ ⊥ ∧ v ≠ ⊥ ∧ u.Apart v := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨fun k => n ?_,fun k => n ?_,recovery.mp h.1⟩
    · exact (Set.mem_singleton_iff.mp (h.2 {u} (Set.singleton_subset_iff.mpr (.inl rfl))
        (one_recovers.mpr k) (.inr rfl))).symm
    exact Set.mem_singleton_iff.mp (h.2 {v} (Set.singleton_subset_iff.mpr (.inr rfl))
      (one_recovers.mpr k) (.inl rfl))
  rintro ⟨a,b,d⟩
  refine ⟨fun e => a (self_apart.mp (e.symm ▸ d)),recovery.mpr d,?_⟩
  intro T l h w k
  by_contra n
  rcases k with rfl|rfl
  · exact b (one_recovers.mp (h.mono fun z t =>
      (l t).resolve_left (fun e => n (e ▸ t))))
  exact a (one_recovers.mp (h.mono fun z t =>
    (l t).resolve_right (fun e => n (Set.mem_singleton_iff.mp e ▸ t))))

theorem pair_threshold :
    (∃ u v : Loss B, u ≠ v ∧ MinimalRecovery {u,v}) ↔ Nonempty (Profiles.Core B) := by
  rw [Profiles.four_parts]
  constructor
  · rintro ⟨u,v,k⟩
    obtain ⟨a,b,d⟩ := two_minimal.mp k
    obtain ⟨x,l⟩ := changes a
    obtain ⟨y,m⟩ := changes b
    exact ⟨_,_,wide.mp (uncertain_moves l),wide.mp (uncertain_moves m),d x y⟩
  rintro ⟨r,s,a,b,d⟩
  exact ⟨_,_,two_minimal.mpr ⟨wide.mpr a,wide.mpr b,confined le_rfl le_rfl d⟩⟩

#print axioms empty_recovery
#print axioms one_minimal
#print axioms two_minimal
#print axioms pair_threshold

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
