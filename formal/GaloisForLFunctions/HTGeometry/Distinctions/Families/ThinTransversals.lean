import GaloisForLFunctions.HTGeometry.Distinctions.Families.Conditioning

/-!
# Boolean rigidity on a transversal

If no two columns of a minimal transversal lose more than two distinct
intersections to coinciding cores, then either some column exceeds half
or each binary pattern on the transversal has exactly one row.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Margins

variable {I : Type*} {C : Set (Set I)} {H K S T : Set I} {x y : I}

def Hits (C : Set (Set I)) (H : Set I) :=
  ∀ S ∈ C, S.Nonempty → ∃ x ∈ H, x ∈ S

def PrivateRow (C : Set (Set I)) (H : Set I) (x : I) (K : Set I) :=
  K ∈ C ∧ x ∈ K ∧ ∀ y ∈ H, y ∈ K → y = x

def Irredundant (C : Set (Set I)) (H : Set I) :=
  ∀ x ∈ H, ∃ K, PrivateRow C H x K

def Thin (C : Set (Set I)) (H : Set I) :=
  ∀ x ∈ H, ∀ y ∈ H, y ≠ x → meetLoss C x y ≤ 2

theorem Hits.remove (h : Hits C H) (x : I) : Hits (negative C x) (H \ {x}) := by
  intro S s n
  obtain ⟨y,q,v⟩ := h S s.1 n
  exact ⟨y,⟨q,fun e => s.2 ((show y = x from e) ▸ v)⟩,v⟩

theorem Irredundant.remove (r : Irredundant C H) (p : x ∈ H) :
    Irredundant (negative C x) (H \ {x}) := by
  intro y q
  obtain ⟨K,k,t,b⟩ := r y q.1
  exact ⟨K,⟨k,fun v => q.2 (b x p v).symm⟩,t,fun i m => b i m.1⟩

theorem PrivateRow.erase_trace (k : PrivateRow C H x K)
    (a : T ∪ K ∈ Contrast.block entry H (S ∪ K)) :
    T ∈ Contrast.block entry (H \ {x}) S := by
  refine match_iff.mpr fun i p => ?_
  have n : i ∉ K := fun v => p.2 (k.2.2 i p.1 v)
  have e := match_iff.mp a i p.1
  exact ⟨fun b => (e.mp (Or.inl b)).resolve_right n,
    fun b => (e.mpr (Or.inl b)).resolve_right n⟩

variable [Finite I]

theorem minimal_hit (h : Hits C H) : ∃ R ⊆ H, Hits C R ∧ Irredundant C R := by
  let U := {R | R ⊆ H ∧ Hits C R}
  obtain ⟨R,⟨v,b⟩,m⟩ := (Set.toFinite U).exists_minimal ⟨H,Set.Subset.rfl,h⟩
  refine ⟨R,v,b,fun x p => ?_⟩
  by_contra n
  have a : Hits C (R \ {x}) := by
    intro S s t
    obtain ⟨y,q,f⟩ := b S s t
    by_contra z
    have d : ∀ j ∈ R, j ∈ S → j = x := fun j l u =>
      by_contra fun g => z ⟨j,⟨l,g⟩,u⟩
    exact n ⟨S,s,d y q f ▸ f,d⟩
  have w : R \ {x} ∈ U := ⟨Set.sdiff_subset.trans v,a⟩
  exact (Set.sdiff_singleton_ssubset.mpr p).2 (m w Set.sdiff_subset)

theorem Thin.remove (t : Thin C H) (x : I) : Thin (negative C x) (H \ {x}) :=
  fun i p j q n => (meetLoss_negative C i j x).trans (t i p.1 j q.1 n)

theorem Thin.weak (t : Thin C H) (u : UnionClosed C) (e : ∅ ∈ C)
    (w : ∀ x ∈ H, Weak C x) (p : x ∈ H) :
    ∀ y ∈ H \ {x}, Weak (negative C x) y :=
  fun y q => weak_after_two u e (w _ p) (w _ q.1) (t x p y q.1 q.2)

/-- If the negative rows are already determined by the remaining
positions, adjoining a private row is injective. Weakness forces it onto. -/
private theorem pair_private (u : UnionClosed C) (w : Weak C x) (k : PrivateRow C H x K)
    (d : ∀ S ∈ negative C x, ∀ T ∈ negative C x,
      T ∈ Contrast.block entry (H \ {x}) S → S = T) :
    (fun S => S ∪ K) '' negative C x = affirmative C x ∧
      (negative C x).ncard = frequency C x := by
  have a : (fun S => S ∪ K) '' negative C x ⊆ affirmative C x := by
    rintro _ ⟨S,s,rfl⟩
    exact ⟨u _ s.1 _ k.1,Or.inr k.2.1⟩
  have b : Set.InjOn (fun S => S ∪ K) (negative C x) := by
    intro S s T t v
    have p : T ∪ K ∈ Contrast.block entry H (S ∪ K) := by
      change S ∪ K = T ∪ K at v
      rw [v]
      exact match_iff.mpr (fun _ _ => Iff.rfl)
    exact d S s T t (k.erase_trace p)
  have r := Set.eq_of_subset_of_ncard_le a (b.ncard_image.symm ▸
    (show (affirmative C x).ncard ≤ (negative C x).ncard from w))
  exact ⟨r,b.ncard_image.symm.trans (congrArg Set.ncard r)⟩

private theorem lift_unique (u : UnionClosed C) (w : Weak C x) (p : x ∈ H)
    (k : PrivateRow C H x K)
    (d : ∀ S ∈ negative C x, ∀ T ∈ negative C x,
      T ∈ Contrast.block entry (H \ {x}) S → S = T) :
    ∀ S ∈ C, ∀ T ∈ C, T ∈ Contrast.block entry H S → S = T := by
  intro S s T t a
  have g := match_iff.mp a x p
  by_cases n : x ∈ S
  · have b := (pair_private u w k d).1
    obtain ⟨P,l,rfl⟩ := b.ge (show S ∈ affirmative C x from ⟨s,n⟩)
    obtain ⟨Q,r,rfl⟩ := b.ge (show T ∈ affirmative C x from ⟨t,g.mpr n⟩)
    exact congrArg (fun R => R ∪ K) (d P l Q r (k.erase_trace a))
  exact d S ⟨s,n⟩ T ⟨t,fun v => n (g.mp v)⟩ (fun _ q => a _ q.1)

/-- Iterating negative answers leaves only the empty row. Lifting the
unique pattern representatives in reverse order forces uniqueness. -/
theorem thin_unique (u : UnionClosed C) (e : ∅ ∈ C)
    (h : Hits C H) (r : Irredundant C H) (t : Thin C H) (w : ∀ x ∈ H, Weak C x) :
    ∀ S ∈ C, ∀ T ∈ C, T ∈ Contrast.block entry H S → S = T := by
  generalize a : H.ncard = n
  induction n using Nat.strong_induction_on generalizing C H with
  | h n ih =>
    by_cases m : H.Nonempty
    · obtain ⟨x,p⟩ := m
      obtain ⟨K,k⟩ := r x p
      have b : (H \ {x}).ncard < n := a ▸
        Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr p)
      apply lift_unique u (w _ p) p k
      exact ih _ b (u.negative_column x) ⟨e,Set.notMem_empty _⟩ (h.remove x)
        (r.remove p) (t.remove x) (t.weak u e w p) rfl
    have z (S) (s : S ∈ C) : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun b => by
      obtain ⟨x,p,_⟩ := h S s b
      exact m ⟨x,p⟩
    exact fun S s T l _ => (z S s).trans (z T l).symm

/-- Private witnesses and union closure realize every trace. -/
theorem Irredundant.shatters (r : Irredundant C H) (u : UnionClosed C) (e : ∅ ∈ C) :
    H ∈ shattered C := by
  intro S
  let D := {T ∈ C | T ∩ H ⊆ S}
  have a : ∅ ∈ D := ⟨e,fun _ q => (Set.notMem_empty _ q.1).elim⟩
  obtain ⟨T,⟨t,l⟩,m⟩ := (Set.toFinite D).exists_maximal ⟨_,a⟩
  refine ⟨T,t,match_iff.mpr fun j p => ⟨fun v => l ⟨v,p⟩,fun v => ?_⟩⟩
  obtain ⟨K,k⟩ := r j p
  have b : T ∪ K ∈ D := ⟨u _ t _ k.1,fun i q =>
    q.1.elim (fun b => l ⟨b,q.2⟩) (fun b => (k.2.2 i q.2 b).symm ▸ v)⟩
  exact m b Set.subset_union_left (Or.inr k.2.1)

theorem thin_half (u : UnionClosed C) (e : ∅ ∈ C)
    (h : Hits C H) (r : Irredundant C H) (t : Thin C H) (w : ∀ x ∈ H, Weak C x) :
    ∀ x ∈ H, 2 * frequency C x = C.ncard := by
  intro x p
  obtain ⟨K,k⟩ := r x p
  have d := thin_unique (u.negative_column x) ⟨e,Set.notMem_empty _⟩ (h.remove x)
    (r.remove p) (t.remove x) (t.weak u e w p)
  have a := (pair_private u (w _ p) k d).2
  have b := frequency_add_negative C x
  omega

#print axioms Hits.remove
#print axioms Irredundant.remove
#print axioms PrivateRow.erase_trace
#print axioms minimal_hit
#print axioms Thin.remove
#print axioms Thin.weak
#print axioms thin_unique
#print axioms Irredundant.shatters
#print axioms thin_half

end GaloisForLFunctions.HTGeometry.Distinctions.Families
