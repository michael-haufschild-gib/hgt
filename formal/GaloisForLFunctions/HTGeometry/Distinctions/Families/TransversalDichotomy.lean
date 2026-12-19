import GaloisForLFunctions.HTGeometry.Distinctions.Families.ThinTransversals

/-!
# Alternatives for an arbitrary incidence table

On all unions of an arbitrary list of generators, any proposed
transversal misses a generator, exhibits three collisions, contains
a strictly abundant column, or has a subtransversal which records
every row uniquely and realizes all binary patterns.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Margins

variable {I J : Type*} {C : Set (Set I)} {H S : Set I}

theorem Hits.add_empty (h : Hits C H) : Hits (insert ∅ C) H := by
  rintro S (rfl|s) n
  · obtain ⟨x,p⟩ := n
    exact (Set.notMem_empty x p).elim
  exact h S s n

theorem Thin.add_empty (t : Thin C H) : Thin (insert ∅ C) H :=
  fun x p y q n => (meetLoss_empty C x y).le.trans (t x p y q n)

variable [Finite I]

/-- One row for every pattern and half of all rows for every column
in a minimal transversal unless a column exceeds half. -/
theorem transversal_rigidity (u : UnionClosed C) (e : ∅ ∈ C)
    (h : Hits C H) (r : Irredundant C H) (t : Thin C H) :
    (∃ x ∈ H, C.ncard < 2 * frequency C x) ∨
      (∀ O, ∃! S, S ∈ C ∧ S ∈ Contrast.block entry H O) ∧
      ∀ x ∈ H, 2 * frequency C x = C.ncard := by
  refine or_iff_not_imp_left.mpr fun n => ?_
  have w : ∀ x ∈ H, Weak C x :=
    fun x p => weak_iff.mpr (le_of_not_gt fun q => n ⟨x,p,q⟩)
  refine ⟨fun O => ?_,thin_half u e h r t w⟩
  obtain ⟨S,s,v⟩ := r.shatters u e O
  refine ⟨S,⟨s,v⟩,fun T b => (thin_unique u e h r t w S s T b.1 ?_).symm⟩
  rw [Contrast.block_eq.mpr v]
  exact b.2

/-- Unconditional alternatives on the union family of any incidence table. -/
theorem generator_alternatives (G : J → Set I) (H : Set I) :
    (∃ j, (G j).Nonempty ∧ ∀ x ∈ H, x ∉ G j) ∨
    (∃ x ∈ H, (generated G).ncard < 2 * frequency (generated G) x) ∨
    (∃ x ∈ H, ∃ y ∈ H, y ≠ x ∧ 3 ≤ meetLoss (generated G) x y) ∨
    ∃ K ⊆ H, Hits (generated G) K ∧
      (∀ O, ∃! S, S ∈ generated G ∧ S ∈ Contrast.block entry K O) ∧
      ∀ x ∈ K, 2 * frequency (generated G) x = (generated G).ncard := by
  refine or_iff_not_imp_left.mpr fun n => ?_
  have h : Hits (generated G) H := by
    rintro S s ⟨x,p⟩
    obtain ⟨j,q,l⟩ := s x p
    exact by_contra fun v => n ⟨j,⟨x,q⟩,fun y m b => v ⟨y,m,l b⟩⟩
  obtain ⟨K,l,b,r⟩ := minimal_hit h
  by_cases t : Thin (generated G) K
  · rcases transversal_rigidity (generated_closed G) (empty_generated G) b r t with
      ⟨x,p,q⟩|v
    · exact .inl ⟨x,l p,q⟩
    exact .inr (.inr ⟨K,l,b,v⟩)
  right
  left
  exact by_contra fun v => t (fun x p y q m => by
    have a : ¬ 3 ≤ meetLoss (generated G) x y := fun w => v ⟨x,l p,y,l q,m,w⟩
    omega)

theorem abundant_normalized (u : UnionClosed C) (e : ∅ ∈ C) (s : S ∈ C) (p : S.Nonempty)
    (h : Hits C H) (t : Thin C H) : ∃ x ∈ H, Abundant C x := by
  obtain ⟨K,l,b,r⟩ := minimal_hit h
  have k : Thin C K := fun _ m _ n => t _ (l m) _ (l n)
  rcases transversal_rigidity u e b r k with ⟨x,m,w⟩|⟨_,a⟩
  · exact ⟨x,l m,w.le⟩
  obtain ⟨x,m,_⟩ := b _ s p
  exact ⟨x,l m,(a _ m).ge⟩

/-- No assumption on the empty row. If every pair in a transversal loses
at most two intersections on passing to cores, one column there is abundant. -/
theorem abundant_of_transversal (u : UnionClosed C) (s : S ∈ C) (p : S.Nonempty)
    (h : Hits C H) (t : Thin C H) : ∃ x ∈ H, Abundant C x := by
  obtain ⟨x,m,a⟩ := abundant_normalized u.empty (Set.mem_insert _ _)
    (Or.inr s) p h.add_empty t.add_empty
  have eq : affirmative (insert ∅ C) x = affirmative C x := Set.ext fun T =>
    ⟨fun q => ⟨q.1.resolve_left (fun e => Set.notMem_empty x (e ▸ q.2)),q.2⟩,
      fun q => ⟨Or.inr q.1,q.2⟩⟩
  change (insert ∅ C).ncard ≤ 2 * (affirmative (insert ∅ C) x).ncard at a
  rw [eq] at a
  exact ⟨x,m,(Set.ncard_le_ncard (Set.subset_insert ∅ C)).trans a⟩

#print axioms Hits.add_empty
#print axioms Thin.add_empty
#print axioms transversal_rigidity
#print axioms generator_alternatives
#print axioms abundant_normalized
#print axioms abundant_of_transversal

end GaloisForLFunctions.HTGeometry.Distinctions.Families
