import GaloisForLFunctions.HTGeometry.Distinctions.PoolingWithoutOperations

/-!
# One output is forced for one input

A point has no indistinguishable arbitrary substitute exactly when the bottom and singleton sets are closed. With finitely many profiles, this intrinsic property forces each allowed sample change to induce a permutation of points.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

/-- A one-item sample is determined even among arbitrary samples. -/
def Simple (M : Set (Set X)) :=
  ∀ (x : X) (S : Set X), profile M S = profile M {x} → S = {x}

theorem Simple.bottom (s : Simple M) : hull M ∅ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x h
  change profile M (insert x ∅) = profile M ∅ at h
  rw [← Set.singleton_union,Set.union_empty] at h
  have e := s x ∅ h.symm
  exact Set.notMem_empty x (e.ge (Set.mem_singleton x))

theorem Simple.point (s : Simple M) (x : X) : hull M {x} = {x} := by
  refine Set.Subset.antisymm ?_ (holds _ _)
  exact fun y g => (s x _ g).le (.inl rfl)

theorem simple_iff :
    Simple M ↔ hull M ∅ = ∅ ∧ ∀ x, hull M {x} = {x} := by
  refine ⟨fun s => ⟨s.bottom,s.point⟩,?_⟩
  rintro ⟨b,h⟩ x S e
  have a := (holds M S).trans ((same_hull e).trans (h x)).le
  have k : S.Nonempty := by
    by_contra g
    rw [Set.not_nonempty_iff_eq_empty.mp g] at e
    exact Set.notMem_empty x (b.le (show x ∈ hull M ∅ by
      change profile M (insert x ∅) = profile M ∅
      rw [← Set.singleton_union,Set.union_empty,e]))
  obtain ⟨y,t⟩ := k
  exact Set.Subset.antisymm a (Set.singleton_subset_iff.mpr
    (Set.mem_singleton_iff.mp (a t) ▸ t))

theorem Simple.finite (s : Simple M) (h : Few M) : Finite X := by
  let f : X → Set.range (profile M) := fun x => ⟨_,Set.mem_range_self {x}⟩
  haveI : Finite (Set.range (profile M)) := h
  exact Finite.of_injective f fun x y e =>
    Set.singleton_injective (s y {x} (congrArg Subtype.val e))

theorem Simple.ne_empty (s : Simple M) (x : X) :
    profile M {x} ≠ profile M ∅ := by
  intro g
  exact Set.notMem_empty x ((s x _ g.symm).ge (Set.mem_singleton x))

/-- A preimage of any one output item must be the entire input point.
This forces each point to have exactly one output. -/
theorem Permitted.point (h : Permitted M F) (c : Covers M F) (s : Simple M) (x : X) :
    ∃ y, F {x} = {y} := by
  have l : (F {x}).Nonempty := by
    by_contra g
    exact s.ne_empty x (h.reflects
      ((congrArg _ (Set.not_nonempty_iff_eq_empty.mp g)).trans (h.empty c).symm))
  obtain ⟨y,u⟩ := l
  obtain ⟨Z,t⟩ := c {y}
  have b : F Z = {y} := s y _ t
  have a : Z ∪ {x} = {x} := s _ _ (h.reflects (by
    rw [h.binary c,b,Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr u)]))
  have k : Z.Nonempty := by
    by_contra g
    rw [Set.not_nonempty_iff_eq_empty.mp g] at t
    exact s.ne_empty y (t.symm.trans (h.empty c))
  obtain ⟨w,v⟩ := k
  have sub : Z ⊆ {x} := Set.subset_union_left.trans a.le
  have zv := Set.Subset.antisymm sub
    (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (sub v) ▸ v))
  exact ⟨y,zv ▸ b⟩

theorem Permitted.points (h : Permitted M F) (k : Few M) (s : Simple M) :
    ∃ p : Equiv.Perm X, ∀ x, F {x} = {p x} := by
  haveI := s.finite k
  choose p t using h.point (h.covers k) s
  have inj : Function.Injective p := by
    intro x y e
    exact Set.singleton_injective (s _ _ (h.reflects (by rw [t,t,e])))
  exact ⟨Equiv.ofBijective p inj.bijective_of_finite,t⟩

#print axioms Simple.bottom
#print axioms Simple.point
#print axioms simple_iff
#print axioms Simple.finite
#print axioms Simple.ne_empty
#print axioms Permitted.point
#print axioms Permitted.points

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
