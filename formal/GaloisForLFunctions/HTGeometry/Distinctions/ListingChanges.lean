import GaloisForLFunctions.HTGeometry.Distinctions.FiniteObstructions

/-!
# What forces the algebra of a finite sequence of changes?

A listing uses each of its finitely many indications once, in
any order. No law on sets of indications is imposed. Moving one
change through a listing derives cancellation and the
symmetric-difference rule whenever the changes commute and square
to the identity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def CommutingInvolutions (F : I → X → X) (A : Set I) :=
  (∀ i ∈ A, ∀ x, F i (F i x) = x) ∧
  ∀ i ∈ A, ∀ j ∈ A, ∀ x, F i (F j x) = F j (F i x)

def Surjections (F : I → X → X) (A : Set I) :=
  ∀ i ∈ A, Function.Surjective (F i)

theorem CommutingInvolutions.down (h : CommutingInvolutions F A) (l : B ⊆ A) : CommutingInvolutions F B :=
  ⟨fun _ b => h.1 _ (l b),fun _ b _ c => h.2 _ (l b) _ (l c)⟩

theorem CommutingInvolutions.onto (h : CommutingInvolutions F A) : Surjections F A :=
  fun i a y => ⟨F i y,h.1 _ a y⟩

theorem Surjections.down (h : Surjections F A) (l : B ⊆ A) : Surjections F B :=
  fun _ a => h _ (l a)

theorem Observable.involutions (h : Observable F A) (r : Surjections F A) : CommutingInvolutions F A :=
  ⟨fun _ a => h.unit_square (onto_unit (basic a) (r _ a)),
    fun _ a _ b => h.unit_commute (onto_unit (basic a) (r _ a)) (onto_unit (basic b) (r _ b))⟩

inductive Listing (F : I → X → X) : Set I → (X → X) → Prop
  | nil : Listing F ∅ id
  | add {i : I} {D : Set I} {f : X → X} : i ∉ D → Listing F D f → Listing F (insert i D) (F i ∘ f)

theorem listing (F : I → X → X) (d : D.Finite) : ∃ f, Listing F D f := by
  induction D,d using Set.Finite.induction_on with
  | empty => exact ⟨_,.nil⟩
  | insert n _ ih =>
    obtain ⟨f,p⟩ := ih
    exact ⟨_,.add n p⟩

namespace Listing

theorem finite (p : Listing F D f) : D.Finite := by
  induction p with
  | nil => exact Set.finite_empty
  | add _ _ h => exact h.insert _

theorem empty (h : Listing F D f) (e : D = ∅) : f = id := by
  cases h with
  | nil => rfl
  | @add i D _ _ _ =>
    have t : i ∈ insert i D := Or.inl rfl
    rw [e] at t
    exact t.elim

theorem one (F : I → X → X) (i : I) : Listing F {i} (F i) := by
  rw [show ({i} : Set I) = insert i ∅ by ext; simp]
  exact Listing.add (F := F) (i := i) (D := ∅) (fun e => e.elim) .nil

theorem unit (p : Listing F D f) (d : D ⊆ A) (r : Surjections F A) : f ∈ units F A := by
  induction p with
  | nil => exact fun _ _ _ _ => Iff.rfl
  | @add i D _ _ _ ih =>
    have a := d (Set.mem_insert _ _)
    exact comp_units (onto_unit (basic a) (r _ a)) (ih ((Set.subset_insert _ _).trans d))

theorem prepend (p : Listing F D f) (r : CommutingInvolutions F A) (d : D ⊆ A) (a : i ∈ A) :
    Listing F (toggle {i} D) (F i ∘ f) := by
  induction p with
  | nil => rw [toggle_zero]; exact one _ _
  | @add j D f n q ih =>
    have b : j ∈ A := d (Or.inl rfl)
    by_cases e : i = j
    · subst j
      rw [insert_toggle n,toggle_twice,
        show F i ∘ (F i ∘ f) = f from funext fun x => r.1 i a _]
      exact q
    have v : j ∉ toggle {i} D := fun k =>
      k (iff_of_false (show j ∉ ({i} : Set I) from Ne.symm e) n)
    have w : toggle {i} (insert j D) = insert j (toggle {i} D) := by
      rw [insert_toggle n,insert_toggle v,← toggle_assoc,toggle_commute {i} {j},toggle_assoc]
    rw [w,show F i ∘ (F j ∘ f) = F j ∘ (F i ∘ f) from funext fun x => r.2 _ a _ b (f x)]
    exact .add v (ih ((Set.subset_insert _ _).trans d))

theorem combine (p : Listing F D f) (q : Listing F E g) (r : CommutingInvolutions F A)
    (d : D ⊆ A) (e : E ⊆ A) : Listing F (toggle D E) (f ∘ g) := by
  induction p with
  | nil => rw [zero_toggle]; exact q
  | @add i D f n _ ih =>
    have b : i ∈ A := d (Or.inl rfl)
    have l := (Set.subset_insert i D).trans d
    have k : toggle D E ⊆ A := (toggle_subset _ _).trans (Set.union_subset l e)
    rw [insert_toggle n,toggle_assoc]
    exact (ih l).prepend r k b

theorem square (p : Listing F D f) (r : CommutingInvolutions F A) (d : D ⊆ A) (x : X) : f (f x) = x :=
  congrFun ((p.combine p r d d).empty (toggle_same _)) x

theorem unique (p : Listing F D f) (q : Listing F D g) (r : CommutingInvolutions F A) (d : D ⊆ A) :
    f = g := by
  have u := (p.combine q r d d).empty (toggle_same _)
  funext x
  exact (congrArg f (q.square r d x)).symm.trans (congrFun u (g x))

end Listing

#print axioms Observable.involutions
#print axioms listing
#print axioms Listing.unit
#print axioms Listing.prepend
#print axioms Listing.combine
#print axioms Listing.square
#print axioms Listing.unique

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
