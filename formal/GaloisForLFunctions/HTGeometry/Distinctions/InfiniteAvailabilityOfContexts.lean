import GaloisForLFunctions.HTGeometry.Distinctions.AResultWithoutAPrescribedProduct

/-!
# A sharp infinite criterion for reversibility

An allowed set of outputs per item must be a permutation precisely when all distinguishable contexts remain available, provided points are closed and the bottom is empty. For the test of being the whole space the exact extra freedom is a cover with private representatives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {u v w : X → Set X}

open Incomplete

theorem Permitted.onto_points (h : Permitted M F) (b : Covers M F) (s : Simple M)
    (t : ∀ x, F {x} = {p x}) : Function.Bijective p := by
  have inj : Function.Injective p := by
    intro x y e
    exact Set.singleton_injective (s _ _ (h.reflects (by rw [t,t,e])))
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨U,a⟩ := b {y}
  have m : p '' U = {y} := s y _ ((h.from_points b t U).symm.trans a)
  obtain ⟨x,_,l⟩ := m.ge (Set.mem_singleton y)
  exact ⟨x,l⟩

/-- The exact additional condition at infinite cardinalities. -/
theorem point_test (s : Simple M) (a : Possible M u) :
    Covers M (out u) ↔ ∃ p : Equiv.Perm X, Keeps M p ∧ u = pure p := by
  constructor
  · intro b
    have h := possible_iff.mp a
    choose p t using h.point b s
    have f : u = pure p := funext fun x => (out_one _ _).symm.trans (t x)
    exact ⟨Equiv.ofBijective p (h.onto_points b s t),pure_possible.mp (f ▸ a),f⟩
  rintro ⟨p,_,rfl⟩ T
  rw [pure_out]
  refine ⟨p.symm '' T,?_⟩
  have e : (fun x => p (p.symm x)) = id := funext fun x => p.apply_symm_apply x
  rw [Set.image_image,e,Set.image_id]

theorem inverse_test (s : Simple M) (a : Possible M u) :
    Covers M (out u) ↔ ∃ v, Possible M v ∧ After M (out u) (out v) id ∧
      After M (out v) (out u) id := by
  constructor
  · intro c
    obtain ⟨p,h,rfl⟩ := (point_test s a).mp c
    obtain ⟨q,b,t,r⟩ := h.inverse p.bijective
    refine ⟨pure q,pure_possible.mpr b,after_iff.mpr ?_,after_iff.mpr ?_⟩
    · intro S
      rw [pure_out,pure_out,id_eq,Function.comp_apply,← Set.image_comp,r,Set.image_id]
    intro S
    rw [pure_out,pure_out,id_eq,Function.comp_apply,← Set.image_comp,t,Set.image_id]
  rintro ⟨v,_,t,_⟩ S
  exact ⟨out v S,((after_iff.mp t) S).symm⟩

/-- The full-set detector distinguishes all samples. -/
def full (X : Type*) : Set (Set X) := {Set.univ}

theorem full_hull (S : Set X) : hull (full X) S = S := by
  refine Set.Subset.antisymm ?_ (holds _ _)
  intro x g
  by_contra n
  have h := (profiles.mp g {x}ᶜ).mp
  have a : insert x S ∪ {x}ᶜ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases b : y = x
    · exact .inl (.inl b)
    exact .inr b
  have u : S ∪ {x}ᶜ = Set.univ := h a
  exact (u.ge (Set.mem_univ x)).elim n fun t => t rfl

theorem full_simple : Simple (full X) :=
  simple_iff.mpr ⟨full_hull _,fun _ => full_hull _⟩

theorem full_complete : Complete (full X) := fun S => congrArg _ (full_hull S)

/-- A family covers precisely on the entire input if it covers and
each member contains a point belonging to no other member. -/
theorem full_changes :
    Possible (full X) u ↔ out u Set.univ = Set.univ ∧
      ∀ i, ∃ x ∈ u i, ∀ j, x ∈ u j → j = i := by
  constructor
  · intro h
    have a : out u Set.univ = Set.univ := (h _).mpr rfl
    refine ⟨a,fun i => ?_⟩
    by_contra n
    have t : out u {i}ᶜ = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨j,_,g⟩ := out_mem.mp (a.ge (Set.mem_univ x))
      by_contra f
      have eq (k : X) (m : x ∈ u k) : k = i :=
        Classical.byContradiction fun l => f (out_mem.mpr ⟨k,l,m⟩)
      exact n ⟨x,eq j g ▸ g,eq⟩
    have l : ({i}ᶜ : Set X) = Set.univ := (h _).mp t
    exact l.ge (Set.mem_univ i) rfl
  rintro ⟨a,b⟩ S
  constructor
  · intro t
    apply Set.mem_singleton_iff.mpr
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨x,_,f⟩ := b i
    have r : out u S = Set.univ := t
    obtain ⟨j,l,m⟩ := out_mem.mp (r.ge (Set.mem_univ x))
    exact f j m ▸ l
  rintro rfl
  exact a

/-- Even exact observation of every sample does not force an inverse. -/
theorem infinite_split :
    ∃ u : ℕ → Set ℕ, Possible (full ℕ) u ∧ ¬ Covers (full ℕ) (out u) ∧
      0 ∈ u 0 ∧ 1 ∈ u 0 := by
  let u : ℕ → Set ℕ := fun i => {j | Nat.pred j = i}
  have a : Possible (full ℕ) u := by
    apply full_changes.mpr
    refine ⟨Set.eq_univ_of_forall fun x => out_mem.mpr ⟨x.pred,Set.mem_univ _,rfl⟩,?_⟩
    exact fun i => ⟨i+1,rfl,fun _ t => Eq.symm t⟩
  refine ⟨u,a,?_,rfl,rfl⟩
  intro b
  obtain ⟨p,_,l⟩ := (point_test full_simple a).mp b
  have h : (0 : ℕ) ∈ pure p 0 := l ▸ (show 0 ∈ u 0 from rfl)
  have r : (1 : ℕ) ∈ pure p 0 := l ▸ (show 1 ∈ u 0 from rfl)
  exact Nat.succ_ne_zero _ ((Set.mem_singleton_iff.mp r).trans (Set.mem_singleton_iff.mp h).symm)


/-- Only the finiteness of a sample is observable. -/
def bounded (X : Type*) : Set (Set X) := {S | S.Finite}

theorem bounded_hull (S : Set X) : hull (bounded X) S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply redundant.mpr
  exact fun _ _ => Set.finite_insert

theorem bounded_few (X : Type*) : Few (bounded X) := by
  apply ((Set.finite_singleton (∅ : Set (Set X))).insert (bounded X)).subset
  rintro _ ⟨S,rfl⟩
  by_cases b : S.Finite
  · left
    exact Set.ext fun T => Set.finite_union.trans (and_iff_right b)
  right
  apply Set.mem_singleton_iff.mpr
  exact Set.eq_empty_of_forall_notMem fun _ h => b (Set.finite_union.mp h).1

theorem bounded_failure (X : Type*) [Infinite X] :
    Few (bounded X) ∧ ¬ Stable (bounded X) := by
  refine ⟨bounded_few X,fun h => ?_⟩
  have l := stable_iff.mp h ∅
  rw [bounded_hull] at l
  exact Set.infinite_univ ((same_mark l).mpr Set.finite_empty)

#print axioms bounded_hull
#print axioms bounded_few
#print axioms bounded_failure
#print axioms Permitted.onto_points
#print axioms point_test
#print axioms inverse_test
#print axioms full_hull
#print axioms full_simple
#print axioms full_complete
#print axioms full_changes
#print axioms infinite_split

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
