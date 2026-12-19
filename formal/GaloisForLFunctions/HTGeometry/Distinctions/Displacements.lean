import GaloisForLFunctions.HTGeometry.Distinctions.ListingChanges

/-!
# Displacements and their stabilizers

For commuting involutions all ways of listing a finite collection
give the same movement. Keeping all stabilizers records the
difference between a loop based at one state and a law valid at
every state.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def parts (A : Set I) := {D : Set I | D.Finite ∧ D ⊆ A}

def move (F : I → X → X) (D : Set I) :=
  if d : D.Finite then (listing F d).choose else id

theorem listed (F : I → X → X) (d : D.Finite) :
    Listing F D (move F D) := by
  rw [move,dif_pos d]
  exact (listing F d).choose_spec

theorem move_zero (F : I → X → X) : move F ∅ = id :=
  (listed F Set.finite_empty).empty rfl

theorem parts_linear (A : Set I) : Linear (parts A) :=
  ⟨⟨Set.finite_empty,Set.empty_subset _⟩,fun _ _ d e =>
    ⟨toggle_finite d.1 e.1,(toggle_subset _ _).trans (Set.union_subset d.2 e.2)⟩⟩

theorem part_one (a : i ∈ A) : ({i} : Set I) ∈ parts A :=
  ⟨Set.finite_singleton _,Set.singleton_subset_iff.mpr a⟩

theorem whole (d : D.Finite) : D ∈ parts D := ⟨d,Set.Subset.rfl⟩

theorem part_subset (d : D ∈ parts A) (l : A ⊆ B) : D ∈ parts B :=
  ⟨d.1,d.2.trans l⟩

theorem move_one (F : I → X → X) (i : I) : move F {i} = F i := by
  have e : Listing F {i} (move F {i}) := listed _ (Set.finite_singleton _)
  generalize move F {i} = f at e ⊢
  generalize m : ({i} : Set I) = D at e
  cases e with
  | nil =>
    have a : i ∈ ({i} : Set I) := rfl
    rw [m] at a
    exact a.elim
  | @add j D f n p =>
    have b : j ∈ ({i} : Set I) := m.ge (Or.inl rfl)
    have e' : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun d a =>
      n (((show d = i from m.ge (Or.inr a)).trans (show j = i from b).symm) ▸ a)
    rw [p.empty e',show j = i from b]
    rfl

def stabilizer (F : I → X → X) (A : Set I) (x : X) :=
  {D ∈ parts A | move F D x = x}

def identities (F : I → X → X) (A : Set I) :=
  {D ∈ parts A | move F D = id}

def localLoops (F : I → X → X) (A : Set I) :=
  {D ∈ parts A | ∃ x, move F D x = x}

def NoPartial (F : I → X → X) (A : Set I) :=
  ∀ D ∈ parts A, ∀ x, move F D x = x → move F D = id

theorem no_partial_iff :
    NoPartial F A ↔ ∀ x, stabilizer F A x = identities F A :=
  ⟨fun h x => Set.ext fun D =>
    ⟨fun v => ⟨v.1,h D v.1 x v.2⟩,fun v => ⟨v.1,congrFun v.2 x⟩⟩,
    fun t _ d x e => (show _ ∈ identities F A from (t x).le ⟨d,e⟩).2⟩

theorem Observable.no_partial (h : Observable F A) (r : Surjections F A) : NoPartial F A :=
  fun _ d _ t => h.free ((listed F d.1).unit d.2 r) t

namespace CommutingInvolutions

theorem combine (h : CommutingInvolutions F A) (d : D ∈ parts A) (e : E ∈ parts A) :
    move F (toggle D E) = move F D ∘ move F E := by
  have a := (parts_linear A).2 d e
  exact (listed F a.1).unique ((listed F d.1).combine (listed F e.1) h d.2 e.2) h a.2

theorem square (h : CommutingInvolutions F A) (d : D ∈ parts A) (x : X) :
    move F D (move F D x) = x := (listed _ d.1).square h d.2 x

theorem commute (h : CommutingInvolutions F A) (d : D ∈ parts A) (e : E ∈ parts A) (x : X) :
    move F D (move F E x) = move F E (move F D x) :=
  by
    have v : move F D ∘ move F E = move F E ∘ move F D :=
      (h.combine d e).symm.trans (by rw [toggle_commute,h.combine e d])
    exact congrFun v x

theorem equal (h : CommutingInvolutions F A) (d : D ∈ parts A) (e : E ∈ parts A) (x : X) :
    move F D x = move F E x ↔ toggle D E ∈ stabilizer F A x := by
  refine ⟨fun t => ⟨(parts_linear _).2 d e,?_⟩,fun t => ?_⟩
  · rw [h.combine d e,Function.comp_apply,← t,h.square d]
  have v := t.2
  rw [h.combine d e,Function.comp_apply] at v
  exact (congrArg (move F D) v).symm.trans (h.square d _)

theorem stabilizer_linear (h : CommutingInvolutions F A) (x : X) :
    Linear (stabilizer F A x) := by
  refine ⟨⟨(parts_linear _).1,by rw [move_zero]; rfl⟩,?_⟩
  rintro D E ⟨d,p⟩ ⟨e,q⟩
  exact (h.equal d e x).mp (p.trans q.symm)

theorem all_linear (h : CommutingInvolutions F A) : Linear (identities F A) := by
  refine ⟨⟨(parts_linear _).1,move_zero _⟩,?_⟩
  rintro D E ⟨d,p⟩ ⟨e,q⟩
  exact ⟨(parts_linear _).2 d e,by rw [h.combine d e,p,q]; rfl⟩

end CommutingInvolutions

#print axioms parts_linear
#print axioms move_one
#print axioms no_partial_iff
#print axioms Observable.no_partial
#print axioms CommutingInvolutions.combine
#print axioms CommutingInvolutions.equal
#print axioms CommutingInvolutions.stabilizer_linear
#print axioms CommutingInvolutions.all_linear

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
