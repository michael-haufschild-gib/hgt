import GaloisForLFunctions.HTGeometry.Distinctions.Families.IncidenceBalance
import GaloisForLFunctions.HTGeometry.Distinctions.TwoPlaceTests

/-!
# Which triples obstruct insertion?

Adjoining the empty row leaves every positive occurrence unchanged.
Each minimal impossible observation in the enlarged table has exactly
one affirmative answer. Its other positions form a minimal set meeting
every row with that answer. These sets decide whether a cyclic insertion
can ever fail, without enumerating proposed changes of whole rows.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

open Contrast.Margins

variable {I : Type*} {K A B D S T : Set I} {C : Set (Set I)}
  {x i y : I} {π : Set I → Equiv.Perm I}

/-- A minimal impossible observation with i affirmative and all of D negative. -/
def Blocker (C : Set (Set I)) (i : I) (D : Set I) :=
  i ∉ D ∧ Excluded (insert ∅ C) {i} (insert i D)

theorem UnionClosed.empty (u : UnionClosed C) : UnionClosed (insert ∅ C) := by
  rintro S (rfl|s) T t
  · rw [Set.empty_union]; exact t
  rcases t with rfl|t
  · rw [Set.union_empty]; exact Or.inr s
  exact Or.inr (u _ s _ t)

theorem UnionClosed.section (u : UnionClosed C) (K B : Set I) :
    UnionClosed (fibre C K B) := by
  rintro S ⟨s,e⟩ T ⟨t,f⟩
  exact ⟨u _ s _ t,by rw [Set.union_sdiff_distrib,e,f,Set.union_self]⟩

/-- Two positive positions could be supplied by uniting the two records
that realize the observations omitting each of them in turn. -/
private theorem one_positive (u : UnionClosed C) (e : Excluded C S A)
    (a : i ∈ A) (p : i ∈ S) {j : I} (b : j ∈ A) (q : j ∈ S) : i = j := by
  by_contra n
  obtain ⟨U,r,v⟩ := e.2.2 _ (Set.sdiff_singleton_ssubset.mpr a)
  obtain ⟨V,s,w⟩ := e.2.2 _ (Set.sdiff_singleton_ssubset.mpr b)
  refine e.2.1 ⟨_,u _ r _ s,match_iff.mpr fun k m => ?_⟩
  by_cases h : k = i
  · subst k
    exact iff_of_true (Or.inr ((match_iff.mp w _ ⟨m,n⟩).mpr p)) p
  have l := match_iff.mp v _ ⟨m,h⟩
  refine ⟨fun t => t.elim l.mp (fun d => ?_),fun d => Or.inl (l.mpr d)⟩
  by_cases g : k = j
  · exact g.symm ▸ q
  exact (match_iff.mp w _ ⟨m,g⟩).mp d

/-- All minimal failures are recovered from the rooted ones. -/
theorem rooted (u : UnionClosed C) (e : Excluded (insert ∅ C) S A) :
    ∃ i ∈ A, i ∈ S ∧ Blocker C i (A \ {i}) ∧ Disjoint (A \ {i}) S := by
  have exists_pos : ∃ i ∈ A, i ∈ S := by
    by_contra n
    exact e.2.1 ⟨∅,Or.inl rfl,match_iff.mpr fun j b =>
      iff_of_false (Set.notMem_empty _) (fun q => n ⟨j,b,q⟩)⟩
  obtain ⟨i,a,p⟩ := exists_pos
  have l (j) (b : j ∈ A) : j ∈ S ↔ j ∈ ({i} : Set I) :=
    ⟨fun q => (one_positive u.empty e a p b q).symm,fun r => (show j = i from r).symm ▸ p⟩
  refine ⟨i,a,p,⟨fun m => m.2 rfl,?_⟩,Set.disjoint_left.mpr
    fun _ m q => m.2 ((l _ m.1).mp q)⟩
  rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem a]
  exact ⟨e.1,fun t => e.2.1 (t.transport (match_iff.mpr fun j b => (l j b).symm)),
    fun D d => (e.2.2 D d).transport (match_iff.mpr fun j b => l j (d.1 b))⟩

theorem Blocker.hits (b : Blocker C i D) (s : S ∈ insert ∅ C) (p : i ∈ S) :
    ¬ Disjoint D S := by
  intro d
  refine b.2.2.1 ⟨_,s,match_iff.mpr fun j m => ?_⟩
  rcases m with rfl|m
  · exact iff_of_true p rfl
  exact iff_of_false (Set.disjoint_left.mp d m) (fun q => b.1 ((show j = i from q) ▸ m))

variable [Finite I]

/-- The blockers and the empty-row bit recover the original table. -/
theorem record_iff (u : UnionClosed C) :
    S ∈ insert ∅ C ↔ ∀ i ∈ S, ∀ D, Blocker C i D → ¬ Disjoint D S := by
  refine ⟨fun s _ p _ b => b.hits s p,fun h => ?_⟩
  by_contra n
  have k : ¬ Contrast.Margins.Possible (insert ∅ C) Set.univ S := by
    rintro ⟨T,t,w⟩
    have e : T = S := Set.ext fun j => match_iff.mp w _ (Set.mem_univ j)
    exact n (e ▸ t)
  obtain ⟨A,_,e⟩ := Contrast.Margins.Possible.minimal (Set.toFinite _) k
  obtain ⟨i,_,p,b,d⟩ := rooted u e
  exact h i p _ b d

/-- To insert one affirmative answer, only its own blockers matter. -/
theorem insertion_iff (u : UnionClosed C) (s : S ∈ C) :
    insert i S ∈ C ↔ ∀ D, Blocker C i D → ¬ Disjoint D S := by
  constructor
  · intro t D b d
    exact b.hits (Or.inr t) (Or.inl rfl)
      (Set.disjoint_insert_left.mpr ⟨b.1,d.symm⟩).symm
  intro h
  have t : insert i S ∈ insert ∅ C := by
    apply (record_iff u).mpr
    rintro j (rfl|p) D b d
    · exact h D b (Set.disjoint_insert_left.mp d.symm).2.symm
    exact b.hits (Or.inr s) p (Set.disjoint_insert_left.mp d.symm).2.symm
  exact t.resolve_left (fun e => Set.notMem_empty i (e ▸ (show i ∈ insert i S from Or.inl rfl)))

/-- A witness for y avoiding all positions in A exists exactly when no
blocker of y fits in A and y itself was not forbidden. -/
theorem avoid_iff (u : UnionClosed C) :
    (∃ S ∈ C, y ∈ S ∧ Disjoint A S) ↔
      y ∉ A ∧ ∀ D, Blocker C y D → ¬ D ⊆ A := by
  constructor
  · rintro ⟨S,s,p,d⟩
    exact ⟨Set.disjoint_right.mp d p,fun _ b l =>
      b.hits (Or.inr s) p (Set.disjoint_left.mpr fun _ m => Set.disjoint_left.mp d (l m))⟩
  rintro ⟨n,h⟩
  by_contra v
  have k : ¬ Contrast.Margins.Possible (insert ∅ C) (insert y A) {y} := by
    rintro ⟨T,t,w⟩
    have p : y ∈ T := (match_iff.mp w y (Or.inl rfl)).mpr rfl
    have r := t.resolve_left (fun e => Set.notMem_empty y (e ▸ p))
    refine v ⟨T,r,p,Set.disjoint_left.mpr fun j m q => ?_⟩
    have e : j = y := (match_iff.mp w _ (Or.inr m)).mp q
    exact n (e ▸ m)
  obtain ⟨B,l,e⟩ := Contrast.Margins.Possible.minimal (Set.toFinite _) k
  obtain ⟨j,_,r,b,_⟩ := rooted u e
  have a : j = y := r
  subst j
  exact h _ b fun _ m => (l m.1).resolve_left m.2

/-- In the ordered triple x,i,y, a blocker of i can be avoided together
with x and i while y remains possible. This test uses only blockers. -/
def Obstructs (C : Set (Set I)) (x i y : I) :=
  ∃ D, Blocker C i D ∧ y ∉ insert x (insert i D) ∧
    ∀ E, Blocker C y E → ¬ E ⊆ insert x (insert i D)

theorem obstructs_iff (u : UnionClosed C) :
    Obstructs C x i y ↔ ∃ S ∈ C, x ∉ S ∧ i ∉ S ∧ y ∈ S ∧ insert i S ∉ C := by
  constructor
  · rintro ⟨D,b,q⟩
    obtain ⟨S,s,p,d⟩ := (avoid_iff u).mpr q
    obtain ⟨n,t⟩ := Set.disjoint_insert_left.mp d
    obtain ⟨v,r⟩ := Set.disjoint_insert_left.mp t
    exact ⟨_,s,n,v,p,fun w => (insertion_iff u s).mp w _ b r⟩
  rintro ⟨S,s,n,v,p,w⟩
  have k : ¬ ∀ D, Blocker C i D → ¬ Disjoint D S := mt (insertion_iff u s).mpr w
  obtain ⟨D,t⟩ := not_forall.mp k
  obtain ⟨b,q⟩ := Classical.not_imp.mp t
  have r := not_not.mp q
  exact ⟨D,b,(avoid_iff u).mp ⟨_,s,p,Set.disjoint_insert_left.mpr
    ⟨n,Set.disjoint_insert_left.mpr ⟨v,r⟩⟩⟩⟩

/-- Test only consecutive triples of each circle in the forbidden observations
of its exterior fibre. Union with K supplies the constant case. -/
theorem cycle_test (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty) (h : Orders K π) :
    exits C K π = ∅ ↔ ∀ B, ∀ x ∈ K,
      ¬ Obstructs (fibre C K B) x (π B x) (π B (π B x)) := by
  rw [no_exits h p]
  constructor
  · intro g B x a b
    obtain ⟨S,s,n,v,w,t⟩ := (obstructs_iff (u.section K B)).mp b
    exact t ((g B S s).2 x a n v w)
  rintro f B S ⟨s,r⟩
  refine ⟨fun _ => ⟨u _ s _ k,?_⟩,fun x a n v w => ?_⟩
  · rw [Set.union_sdiff_distrib,r,Set.sdiff_self,Set.union_empty]
  exact by_contra fun t => f B x a ((obstructs_iff (u.section K B)).mpr
    ⟨S,⟨s,r⟩,n,v,w,t⟩)

/-- A nonempty observed K suffices if each exterior admits some circle
without an obstructed consecutive triple. -/
theorem abundant_of_orders (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (a : ∀ B, ∃ σ : Equiv.Perm I, σ.IsCycleOn K ∧
      ∀ x ∈ K, ¬ Obstructs (fibre C K B) x (σ x) (σ (σ x))) :
    (no C K).ncard ≤ (yes C K).ncard ∧ ∃ i ∈ K, Abundant C i := by
  choose π h r using a
  exact abundant_of_growth h p ((no_exits h p).mp ((cycle_test u k p h).mpr r))

/-- In a counterexample, one and the same exterior fibre must obstruct
every cyclic order of K. -/
theorem common_obstruction (u : UnionClosed C) (k : K ∈ C) (p : K.Nonempty)
    (a : ∀ i ∈ K, ¬ Abundant C i) :
    ∃ B, ∀ σ : Equiv.Perm I, σ.IsCycleOn K →
      ∃ x ∈ K, Obstructs (fibre C K B) x (σ x) (σ (σ x)) := by
  by_contra! n
  obtain ⟨i,m,q⟩ := (abundant_of_orders u k p n).2
  exact a _ m q

#print axioms UnionClosed.empty
#print axioms UnionClosed.section
#print axioms rooted
#print axioms Blocker.hits
#print axioms record_iff
#print axioms insertion_iff
#print axioms avoid_iff
#print axioms obstructs_iff
#print axioms cycle_test
#print axioms abundant_of_orders
#print axioms common_obstruction

end GaloisForLFunctions.HTGeometry.Distinctions.Families
