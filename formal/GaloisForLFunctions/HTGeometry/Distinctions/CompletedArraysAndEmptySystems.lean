import GaloisForLFunctions.HTGeometry.Distinctions.AllFreedomBetweenComponents

/-!
# Complete arrays and the exact uniqueness criterion

Complete data need only be tested on triples. With partial data each component has its own coordinate freedom. There are two empty-index records because the bit on the empty sample is then unspecified.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {req : I → I → Set (Set (Set (Bool × X)))} {k : I}

/-- A complete array of two-population restrictions. -/
def Describes (M : Set (Set X)) (A : I → I → Set (Set (Bool × X)))
    (K : Set (Set (I × X))) :=
  Exhaustive M K ∧ Complete K ∧ ∀ i j, pair K i j = A i j

theorem complete_array [Finite X] (M : Set (Set X))
    (A : I → I → Set (Set (Bool × X))) (i : I) :
    (∃! K, Describes M A K) ↔ ∀ i j k, Then M (A i j) (A j k) (A i k) := by
  constructor
  · rintro ⟨K,⟨h,c,t⟩,_⟩ j k l
    have w : Fits M (fun _ _ => ∅) K := ⟨h,c,fun _ _ b e => (Set.notMem_empty b e).elim⟩
    rw [← t,← t,← t]
    exact w.step _ _ _
  intro p
  let g := finite_complete M
  have r (j : I) : ∃ e, Symmetry M e ∧ A i j = link g e :=
    ((two_finite M (A i j)).mp (p i j j).valid.1).exists
  choose E h b using r
  have q : Family M E := h
  have t (j k) : pair (jointBit g E) j k = A j k := by
    have l := p i j k
    rw [b j,b k] at l
    obtain ⟨e,⟨u,c⟩,_⟩ := (two_finite M (A j k)).mp l.valid.2.1
    rw [c] at l
    have v := link_unique (h k) (u.then_do (h j)) ((then_link g (h j) u).mp l)
    rw [q.two,c,v]
    exact congrArg _ (Equiv.ext fun _ => (E j).symm_apply_apply _)
  refine ⟨_,⟨q.exhaustive g,q.stable g i,t⟩,?_⟩
  rintro K ⟨u,c,w⟩
  exact (two_determine g i u c (q.exhaustive g) (q.stable g i)).mpr
    (fun j => (w i j).trans (t i j).symm)

theorem complete_array_finite [Finite X] [Finite I] (M : Set (Set X))
    (A : I → I → Set (Set (Bool × X))) (i : I) :
    (∃! K, Minimum M K ∧ ∀ j k, pair K j k = A j k) ↔
      ∀ j k l, Then M (A j k) (A k l) (A j l) := by
  have h : Describes M A = fun K => Minimum M K ∧ ∀ j k, pair K j k = A j k := by
    funext K
    apply propext
    rw [minimum_iff i]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,finite_complete K,t.2⟩⟩
  rw [← complete_array M A i,h]

theorem all_index_sets [Finite X] (M : Set (Set X))
    (req : I → I → Set (Set (Set (Bool × X)))) :
    (∃ K, Fits M req K) ↔ Flat M req := by
  refine ⟨by rintro ⟨_,p⟩; exact p.flat,fun a => ?_⟩
  by_cases u : Nonempty I
  · exact (exists_fit M req u.some).mpr a
  have n (i : I) : False := u ⟨i⟩
  refine ⟨∅,⟨fun i => (n i).elim,fun i => (n i).elim⟩,?_,fun i => (n i).elim⟩
  intro S
  exact profiles.mpr fun _ => iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)

theorem empty_indices (M : Set (Set X))
    (req : I → I → Set (Set (Set (Bool × X)))) (n : ¬Nonempty I) :
    ¬ ∃! K, Fits M req K := by
  intro h
  have a : Fits M req ∅ := by
    refine ⟨⟨fun i => (n ⟨i⟩).elim,fun i => (n ⟨i⟩).elim⟩,?_,fun i => (n ⟨i⟩).elim⟩
    intro S
    exact profiles.mpr fun _ => iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)
  have b : Fits M req Set.univ := by
    refine ⟨⟨fun i => (n ⟨i⟩).elim,fun i => (n ⟨i⟩).elim⟩,?_,fun i => (n ⟨i⟩).elim⟩
    intro S
    exact profiles.mpr fun _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  exact Set.notMem_empty _ ((h.unique a b).ge (Set.mem_univ ∅))

theorem unique_at_all_ranks [Finite X] (M : Set (Set X))
    (req : I → I → Set (Set (Set (Bool × X)))) :
    (∃! K, Fits M req K) ↔
      Flat M req ∧ Nonempty I ∧ ((∀ i j, Joined M req i j) ∨ Rigid M) := by
  constructor
  · intro t
    have h : Nonempty I := Classical.byContradiction fun n => empty_indices M req n t
    obtain ⟨b,l⟩ := (unique_fit M req h.some).mp t
    exact ⟨b,h,l.imp_left fun p i j => (p i).symm.trans b.1 (p j)⟩
  rintro ⟨a,⟨i⟩,w⟩
  exact (unique_fit M req i).mpr ⟨a,w.imp_left fun p => p i⟩

#print axioms complete_array
#print axioms complete_array_finite
#print axioms all_index_sets
#print axioms empty_indices
#print axioms unique_at_all_ranks

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
