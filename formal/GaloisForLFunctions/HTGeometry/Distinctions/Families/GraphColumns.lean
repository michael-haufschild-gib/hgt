import GaloisForLFunctions.HTGeometry.Distinctions.Families.DeletionCounts
import GaloisForLFunctions.HTGeometry.Distinctions.Families.AtomCollisions

/-!
# Unions of incidence stars

If each column occurs on at most two generating rows, an abundant
column exists. This includes arbitrary finite graphs with loops and
parallel edges. A more general alternative applies whenever every
generator has a pair of entries occurring together only there.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I J : Type*} {G : I → Set J} {x y : J} {i : I}

theorem incidence_same (h : transpose G x = transpose G y) :
    affirmative (generated G) x = affirmative (generated G) y := by
  refine Set.ext fun S => ⟨fun s => ?_,fun s => ?_⟩
  · obtain ⟨j,v,l⟩ := s.1 x s.2
    exact ⟨s.1,l (show j ∈ transpose G y from h.le v)⟩
  obtain ⟨j,v,l⟩ := s.1 y s.2
  exact ⟨s.1,l (show j ∈ transpose G x from h.ge v)⟩

variable [Finite I] [Finite J]

theorem separate_edges (g : ∀ z, (transpose G z).ncard ≤ 2)
    (n : ∀ z, ¬ Abundant (generated G) z) (t : i ∈ active G) :
    ∃ x ∈ G i, ∃ y ∈ G i, ∀ j, x ∈ G j → y ∈ G j → j = i := by
  obtain ⟨x,p⟩ := t
  have u := generated_closed G
  have e := empty_generated G
  obtain ⟨y,q,w,_⟩ := third_profile u e (generator G i) p p (n x) (n x)
  refine ⟨x,p,y,q,fun j a b => ?_⟩
  by_contra h
  have s (z) (m : z ∈ G j) (r : z ∈ G i) : {j,i} = transpose G z := by
    have l : {j,i} ⊆ transpose G z := by
      rintro _ (rfl|rfl)
      · exact m
      exact r
    exact Set.eq_of_subset_of_ncard_le l ((g z).trans (Set.ncard_pair h).ge)
  exact w ((lastNo_eq_iff u e).mpr (incidence_same ((s y b q).symm.trans (s x a p))))

/-- Either a vertex has no private pair of incident columns, or each
missing vote must be charged to an excess of blocked vertices in
the transpose. The inequality holds on the entire family. -/
theorem deletion_alternatives (G : I → Set J) :
    (∃ i ∈ active G, ∀ x ∈ G i, ∀ y ∈ G i, ∃ j, j ≠ i ∧ x ∈ G j ∧ y ∈ G j) ∨
    ∀ d, (∃ z, (generated G).ncard < 2 * frequency (generated G) z + d) ∨
      sumOn (generated (transpose G)) (fun T => (dependent (generated (transpose G)) T).ncard) +
        (active G).ncard * d ≤
          sumOn (generated (transpose G)) (fun T => (locked (generated (transpose G)) T).ncard) := by
  refine or_iff_not_imp_left.mpr fun n d => or_iff_not_imp_left.mpr fun h => ?_
  apply deletion_balance G _ (fun z => le_of_not_gt (fun r => h ⟨z,r⟩))
  intro i p
  by_contra f
  exact n ⟨i,p,fun x v y w => by_contra fun g =>
    f ⟨x,v,y,w,fun j a b => by_contra fun l => g ⟨j,l,a,b⟩⟩⟩

theorem abundant_of_deletions (a : (active G).Nonempty)
    (h : ∀ i ∈ active G, ∃ x ∈ G i, ∃ y ∈ G i, ∀ j, x ∈ G j → y ∈ G j → j = i)
    (w : ∀ T ∈ generated (transpose G),
      (locked (generated (transpose G)) T).ncard ≤
        (dependent (generated (transpose G)) T).ncard) :
    ∃ z, Abundant (generated G) z := by
  by_contra n
  have b := deletion_balance G h (d := 1) (fun z => Nat.succ_le_of_lt
    (lt_of_not_ge (show ¬ Abundant (generated G) z from fun r => n ⟨z,r⟩)))
  have v := sumOn_le (A := generated (transpose G))
    (f := fun T => (locked (generated (transpose G)) T).ncard)
    (g := fun T => (dependent (generated (transpose G)) T).ncard) w
  have t := (Set.ncard_pos (Set.toFinite _)).mpr a
  dsimp only at b
  omega

theorem graph_abundant (a : (active G).Nonempty) (g : ∀ z, (transpose G z).ncard ≤ 2) :
    ∃ z, Abundant (generated G) z := by
  by_contra n
  have f (z) : ¬ Abundant (generated G) z := fun v => n ⟨z,v⟩
  exact n (abundant_of_deletions a (fun _ p => separate_edges g f p)
    (fun _ t => graph_deletions g t))

/-- An arbitrary incidence table is empty, has an abundant column,
or has a column on at least three different generating rows. -/
theorem graph_alternatives (G : I → Set J) :
    (∀ i, G i = ∅) ∨ (∃ z, Abundant (generated G) z) ∨
      ∃ z, 3 ≤ (transpose G z).ncard := by
  by_cases a : (active G).Nonempty
  · right
    by_cases g : ∀ z, (transpose G z).ncard ≤ 2
    · exact Or.inl (graph_abundant a g)
    exact Or.inr (by_contra fun n => g (fun z => by
      have h : ¬ 3 ≤ (transpose G z).ncard := fun t => n ⟨z,t⟩
      omega))
  exact Or.inl fun i => Set.not_nonempty_iff_eq_empty.mp fun q => a ⟨i,q⟩

/-- All edges incident to a vertex. Equal endpoints and repeated
endpoint pairs are allowed. -/
def stars (s t : J → I) (i : I) := {z | s z = i ∨ t z = i}

/-- Every finite graph with a specified edge has an edge occurring
in at least half the distinct unions of vertex stars. -/
theorem abundant_edge (s t : J → I) (j : J) :
    ∃ z, Abundant (generated (stars s t)) z := by
  have a : (active (stars s t)).Nonempty := ⟨s j,j,Or.inl rfl⟩
  refine graph_abundant a fun z => ?_
  have l : transpose (stars s t) z ⊆ {s z,t z} :=
    fun i v => v.elim (fun p => Or.inl p.symm) (fun p => Or.inr p.symm)
  have b := (Set.ncard_le_ncard l).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at b
  exact b

#print axioms incidence_same
#print axioms separate_edges
#print axioms deletion_alternatives
#print axioms abundant_of_deletions
#print axioms graph_abundant
#print axioms graph_alternatives
#print axioms abundant_edge

end GaloisForLFunctions.HTGeometry.Distinctions.Families
