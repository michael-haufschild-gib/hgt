import GaloisForLFunctions.HTGeometry.Distinctions.CompositionByUniqueExtension

/-!
# Associativity, identity and inverses without a prescribed operation

Extension and restriction recover all three group laws. The unit forgets the copy labels and the inverse interchanges them. These descriptions refer only to the bits.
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

/-- Forget which population an item came from. -/
def eraseIndex (M : Set (Set X)) : Set (Set (Bool × X)) :=
  {S | Prod.snd '' S ∈ M}

/-- Exchange the populations, without changing any of the bits. -/
def reverse (B : Set (Set (Bool × X))) := pair B true false

theorem link_id (g : Complete M) :
    link g (Equiv.refl _) = eraseIndex M := by
  let E := chooseCopy (Equiv.refl (Closed M)) (Equiv.refl (Closed M))
  have l : read g E = fun p => hull M {p.2} := by
    funext p
    rcases p with ⟨_|_,_⟩ <;> rfl
  apply Set.ext
  intro S
  change (close g (out (read g E) S)).val ∈ M ↔ Prod.snd '' S ∈ M
  rw [colour,l,← out_ordinary Prod.snd]
  apply same_mark
  apply g.stable
  simp only [Set.image_image]
  exact congrArg (fun r => r '' S) (funext fun _ => g _)

theorem reverse_link (g : Complete M) (h : Symmetry M e) :
    reverse (link g e) = link g e.symm := by
  rw [reverse,link,h.on_two.two]
  rfl

theorem Then.valid [Finite X] (p : Then M B C D') :
    Minimum M B ∧ Minimum M C ∧ Minimum M D' := by
  obtain ⟨_,⟨h,rfl,rfl⟩,rfl⟩ := p
  exact ⟨h.part _ _,h.part _ _,h.part _ _⟩

theorem Then.unique [Finite X] (p : Then M B C D') (q : Then M B C A') :
    D' = A' :=
  ((unique_product _ _ _).mp ⟨p.valid.1,p.valid.2.1⟩).unique p q

theorem neutral_left [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Then M (eraseIndex M) B C ↔ Minimum M B ∧ C = B := by
  have a (h : Minimum M B) : Then M (eraseIndex M) B B := by
    obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp h
    rw [← link_id (finite_complete M),then_link _ (identity_symmetry _) s]
    rfl
  exact ⟨fun t => ⟨t.valid.2.1,t.unique (a t.valid.2.1)⟩,by rintro ⟨h,rfl⟩; exact a h⟩

theorem neutral_right [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Then M B (eraseIndex M) C ↔ Minimum M B ∧ C = B := by
  have a (h : Minimum M B) : Then M B (eraseIndex M) B := by
    obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp h
    rw [← link_id (finite_complete M),then_link _ s (identity_symmetry _)]
    rfl
  exact ⟨fun t => ⟨t.valid.1,t.unique (a t.valid.1)⟩,by rintro ⟨h,rfl⟩; exact a h⟩

theorem reversal [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Then M B C (eraseIndex M) ↔ Minimum M B ∧ C = reverse B := by
  constructor
  · intro p
    have h := p.valid
    refine ⟨h.1,?_⟩
    obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp h.1
    obtain ⟨f,⟨t,rfl⟩,_⟩ := (two_finite _ _).mp h.2.1
    rw [then_link _ s t,← link_id (finite_complete M)] at p
    have u := link_unique (identity_symmetry _) (t.then_do s) p
    have b : f = e.symm := by
      apply Equiv.ext
      intro R
      apply e.eq_symm_apply.mpr
      exact congrArg (fun v : Equiv.Perm (Closed M) => v R) u.symm
    rw [reverse_link _ s,b]
  rintro ⟨h,rfl⟩
  obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp h
  rw [reverse_link _ s,then_link _ s s.inverse,← link_id (finite_complete M)]
  exact congrArg _ (Equiv.ext fun _ => (e.apply_symm_apply _).symm)

theorem both_directions [Finite X] (M : Set (Set X)) (B : Set (Set (Bool × X))) :
    Minimum M B ↔ Then M B (reverse B) (eraseIndex M) ∧ Then M (reverse B) B (eraseIndex M) := by
  refine ⟨fun t => ⟨(reversal _ _ _).mpr ⟨t,rfl⟩,?_⟩,fun p => p.1.valid.1⟩
  obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp t
  rw [reverse_link _ s,then_link _ s.inverse s,← link_id (finite_complete M)]
  exact congrArg _ (Equiv.ext fun _ => (e.symm_apply_apply _).symm)

theorem associative [Finite X] (M : Set (Set X)) (A B C D : Set (Set (Bool × X))) :
    (∃ P, Then M A B P ∧ Then M P C D) ↔ (∃ Q, Then M B C Q ∧ Then M A Q D) := by
  have a : (Minimum M A ∧ Minimum M B ∧ Minimum M C) →
      ((∃ P, Then M A B P ∧ Then M P C D) ↔ (∃ Q, Then M B C Q ∧ Then M A Q D)) := by
    rintro ⟨x,y,z⟩
    obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp x
    obtain ⟨f,⟨t,rfl⟩,_⟩ := (two_finite _ _).mp y
    obtain ⟨k,⟨u,rfl⟩,_⟩ := (two_finite _ _).mp z
    simp only [then_link _ s t,then_link _ t u,exists_eq_left,
      then_link _ (t.then_do s) u,then_link _ s (u.then_do t)]
    rfl
  constructor
  · rintro ⟨P,b,d⟩
    exact (a ⟨b.valid.1,b.valid.2.1,d.valid.2.1⟩).mp ⟨_,b,d⟩
  rintro ⟨Q,b,d⟩
  exact (a ⟨d.valid.1,b.valid.1,b.valid.2.1⟩).mpr ⟨_,b,d⟩

#print axioms link_id
#print axioms reverse_link
#print axioms Then.valid
#print axioms Then.unique
#print axioms neutral_left
#print axioms neutral_right
#print axioms reversal
#print axioms both_directions
#print axioms associative

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
