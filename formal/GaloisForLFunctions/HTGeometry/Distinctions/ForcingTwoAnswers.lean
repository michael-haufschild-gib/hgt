import GaloisForLFunctions.HTGeometry.Distinctions.ChoosingByTheReport

/-!
# The number of answers forced by unrestricted rigidity

Without a monotonicity axiom, every available response
must be one whole reading for every presentation precisely
up to two answer values. Empty domains and at most one
reading permit every answer alphabet.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


theorem Rigid.keeps (h : Rigid F) (t : Available F T) : Retains T :=
  (global_iff.mpr (h T t)).2

theorem Binary.rigid (h : Binary Z) (F : I → X → Z) : Rigid F :=
  fun _ => (binary_global h).mp

theorem rigid_single [Subsingleton I] (F : I → X → Z) : Rigid F := by
  intro T t
  obtain ⟨i,_⟩ := t.owner ∅
  refine ⟨i,?_⟩
  funext A
  obtain ⟨j,p⟩ := t.owner A
  rw [Subsingleton.elim i j]
  exact p _ rfl

theorem rigid_empty [IsEmpty X] (F : I → X → Z) : Rigid F :=
  fun _ t => t.global_reading fun x => isEmptyElim x

theorem Rigid.shared (h : Rigid F) (t : ∀ x, F i x = c ↔ F j x = c) :
    F i = F j := by
  funext x
  by_contra n
  have l : F i x ≠ c := fun e => n (e.trans ((t _).mp e).symm)
  have m : F j x ≠ c := fun e => n (((t _).mpr e).trans e.symm)
  exact change_at_reference n l m (h.keeps (Common.selectable (Common.fibre t)))

theorem rigid_alphabet [Nontrivial I] [Nonempty X] :
    (∀ F : I → X → Z, Rigid F) ↔ Binary Z := by
  refine ⟨fun h a b l c => ?_,Binary.rigid⟩
  by_contra p
  obtain ⟨i,j,m⟩ := Nontrivial.exists_pair_ne (α := I)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let D := fun k : I => fun _ : X => if k = i then a else b
  have t : ∀ k y, D k y ≠ c := by
    intro k y
    by_cases d : k = i
    · exact fun e => p (.inl (e.symm.trans (if_pos d)))
    exact fun e => p (.inr (e.symm.trans (if_neg d)))
  have q := congrFun ((h D).shared (i := i) (j := j)
    (fun y => iff_of_false (t i y) (t j y))) x
  exact l (((show D i x = a from if_pos rfl).symm.trans q).trans (if_neg m.symm))

theorem all_rigid :
    (∀ F : I → X → Z, Rigid F) ↔ IsEmpty X ∨ Subsingleton I ∨ Binary Z := by
  rcases isEmpty_or_nonempty X with h|h
  · exact iff_of_true rigid_empty (.inl h)
  rcases subsingleton_or_nontrivial I with t|t
  · exact iff_of_true rigid_single (.inr (.inl t))
  exact ⟨fun k => .inr (.inr (rigid_alphabet.mp k)),fun k =>
    k.elim (fun d => by letI := d; exact rigid_empty) fun p => p.elim (fun d => by letI := d; exact rigid_single) Binary.rigid⟩

#print axioms Rigid.keeps
#print axioms Binary.rigid
#print axioms rigid_single
#print axioms rigid_empty
#print axioms Rigid.shared
#print axioms rigid_alphabet
#print axioms all_rigid

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
