import GaloisForLFunctions.HTGeometry.Distinctions.ProductsOnIndividualPoints

/-!
# A symmetry can move the state of one item to a composite

When the bit tests whether the items together supply all features, the states are the feature sets. An observation of least point count respects the subset of states realized by one item. A four-item example separates both minima.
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

/-- Each item supplies a set of features. The bit tests whether all
features are supplied. -/
def coversAll (r : X → Set Y) := {S | out r S = Set.univ}

theorem onto_out {r : X → Set Y} (h : ∀ y, ∃ x, r x = {y}) :
    Function.Surjective (out r) := by
  choose f b using h
  intro S
  refine ⟨f '' S,?_⟩
  rw [out_maps]
  have p : r ∘ f = pure id := funext b
  rw [p,pure_out,Set.image_id]

theorem same_output {r : X → Set Y} (h : Function.Surjective (out r)) :
    profile (coversAll r) S = profile (coversAll r) T ↔ out r S = out r T := by
  constructor
  · intro b
    have l : profile (full Y) (out r S) = profile (full Y) (out r T) := by
      apply profiles.mpr
      intro U
      obtain ⟨V,rfl⟩ := h U
      change out r S ∪ out r V = Set.univ ↔ out r T ∪ out r V = Set.univ
      rw [← out_union,← out_union]
      exact profiles.mp b V
    have m := same_hull l
    rwa [full_hull,full_hull] at m
  intro b
  apply profiles.mpr
  intro U
  change out r (S ∪ U) = Set.univ ↔ out r (T ∪ U) = Set.univ
  rw [out_union,out_union,b]

theorem project_out {r : X → Set Y} (e : Equiv.Perm Y) (S : Set X) :
    out (fun x => e '' r x) S = e '' out r S := by
  rw [out,out,← Set.image_image (Set.image e) r,spread]

/-- Give the two populations different names for the same features. -/
def shifted (r : X → Set Y) (e : Equiv.Perm Y) : Bool × X → Set Y
  | (false,x) => r x
  | (true,x) => e '' r x

theorem shifted_one {r : X → Set Y} (e : Equiv.Perm Y) (S : Set X) :
    out (shifted r e) (port true '' S) = e '' out r S := by
  rw [out_maps]
  exact project_out _ _

theorem onto_image (e : Equiv.Perm Y) (T : Set Y) :
    e '' T = Set.univ ↔ T = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,t,b⟩ := h.ge (Set.mem_univ (e x))
    exact e.injective b ▸ t
  rintro rfl
  exact Set.eq_univ_of_forall fun y => ⟨_,Set.mem_univ _,e.apply_symm_apply y⟩

theorem shifted_onto {r : X → Set Y} (b : Function.Surjective (out r))
    (e : Equiv.Perm Y) : Function.Surjective (out (shifted r e)) := by
  intro S
  obtain ⟨U,u⟩ := b S
  exact ⟨port false '' U,(out_maps _ _ _).trans u⟩

theorem shifted_exhaustive {r : X → Set Y} (b : Function.Surjective (out r))
    (e : Equiv.Perm Y) : Exhaustive (coversAll r) (coversAll (shifted r e)) := by
  constructor
  · rintro (_|_) S
    · change out _ _ = Set.univ ↔ out _ _ = Set.univ
      rw [out_maps]
      rfl
    change out _ _ = Set.univ ↔ out _ _ = Set.univ
    rw [shifted_one,onto_image]
  intro i S
  have a := shifted_onto b e
  cases i
  · obtain ⟨T,u⟩ := b (out (shifted r e) S)
    exact ⟨T,(same_output a).mpr ((out_maps _ _ _).trans u)⟩
  obtain ⟨T,u⟩ := b (e.symm '' out (shifted r e) S)
  refine ⟨T,(same_output a).mpr ?_⟩
  have q : e ∘ e.symm = id := funext fun y => e.apply_symm_apply y
  rw [shifted_one,u,← Set.image_comp,q,Set.image_id]

theorem gap_test [Finite X] {r : X → Set Y} (b : Function.Surjective (out r))
    (e : Equiv.Perm Y) :
    MinimumPoints (coversAll r) (coversAll (shifted r e)) ↔
      ∀ x, ∃ y, r y = e '' r x := by
  have a := shifted_onto b e
  have l (x y : X) : point (coversAll (shifted r e)) (port false y) =
      point (coversAll (shifted r e)) (port true x) ↔ r y = e '' r x := by
    rw [point,point,same_output a,out_one,out_one]
    rfl
  constructor
  · intro h x
    obtain ⟨y,t⟩ := ((point_exhaustion false).mp h).2 false (port true x)
    exact ⟨y,(l x y).mp t⟩
  intro w
  have u : AllPoints (coversAll (shifted r e)) (port false) := by
    rintro ⟨_|_,x⟩
    · exact ⟨x,rfl⟩
    obtain ⟨y,t⟩ := w x
    exact ⟨y,(l x y).mpr t⟩
  have h := (shifted_exhaustive b e).1
  exact (point_minimum false).mpr ⟨h,u.count (h false) (finite_complete _)⟩

/-- Three individual features and a fourth item supplying the first two. -/
def exampleFeatures : Option (Option Bool) → Set (Option Bool)
  | none => {none, some true}
  | some i => {i}

theorem feature_gap :
    ∃ M : Set (Set (Option (Option Bool))), Separate M ∧
      ∃ B : Set (Set (Bool × Option (Option Bool))), Minimum M B ∧ ¬MinimumPoints M B := by
  let r := exampleFeatures
  have b : Function.Surjective (out r) := onto_out fun x => ⟨some x,rfl⟩
  have d (i : Option Bool) : r none ≠ r (some i) := by
    intro e
    have a : none = i := e.le (.inl rfl)
    have z : some true = i := e.le (.inr rfl)
    cases a.trans z.symm
  have sep : Separate (coversAll r) := by
    intro x y e
    have l := (same_output b).mp e
    rw [out_one,out_one] at l
    rcases x with _|x <;> rcases y with _|y
    · rfl
    · exact (d y l).elim
    · exact (d x l.symm).elim
    exact congrArg some (Set.singleton_injective l)
  let p := Equiv.swap (some true) (some false)
  have q : p '' r none = {none, some false} := by
    change p '' ({none,some true} : Set (Option Bool)) = _
    rw [Set.image_insert_eq,Set.image_singleton]
    unfold p
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  refine ⟨_,sep,_,(shifted_exhaustive b p).minimum false,fun h => ?_⟩
  obtain ⟨y,e⟩ := (gap_test b p).mp h none
  rw [q] at e
  cases y with
  | none =>
    have a : some true ∈ ({none,some false} : Set (Option Bool)) := e.le (.inr rfl)
    rcases a with h|h <;> cases h
  | some k =>
    have a : none = k := e.ge (.inl rfl)
    have z : some false = k := e.ge (.inr rfl)
    cases a.trans z.symm

#print axioms onto_out
#print axioms same_output
#print axioms project_out
#print axioms shifted_one
#print axioms onto_image
#print axioms shifted_onto
#print axioms shifted_exhaustive
#print axioms gap_test
#print axioms feature_gap

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
