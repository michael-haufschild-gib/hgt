import GaloisForLFunctions.HTGeometry.Distinctions.StarsOfValues

/-!
# Every partition into the indicated stars occurs

With just one item the reference cube accounts for
all remaining samples. The resulting description is
one-to-one and works for any answer alphabet.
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


variable {G : I → Unit → Z} {h : Set Z → Set Z} {R : Sample Unit Z → Set Z}

theorem marks_reference (X : Type*) (U : Set Z) : marks (reference X U) = U :=
  Set.preimage_image_eq _ Sum.inr_injective

theorem marks_at (x : X) (U : Set Z) : marks (testAt x U) = U := by
  apply Set.ext
  intro a
  refine ⟨?_,fun l => .inr ⟨a,l,rfl⟩⟩
  rintro (t|⟨b,k,e⟩)
  · cases t
  cases e
  exact k

theorem one_item (A : Sample Unit Z) :
    A = reference Unit (marks A) ∨ A = testAt () (marks A) := by
  by_cases t : Sum.inl () ∈ A
  · right
    apply Set.ext
    rintro (x|z)
    · cases x
      exact iff_of_true t (.inl rfl)
    change z ∈ marks A ↔ z ∈ marks (testAt () (marks A))
    rw [marks_at]
  left
  apply Set.ext
  rintro (x|z)
  · cases x
    refine iff_of_false t ?_
    rintro ⟨_,_,e⟩
    cases e
  change z ∈ marks A ↔ z ∈ marks (reference Unit (marks A))
  rw [marks_reference]

def extend (h : Set Z → Set Z) (A : Sample Unit Z) :=
  if Sum.inl () ∈ A then h (marks A) else marks A

theorem extended (h : Set Z → Set Z) : Calibrated (extend h) ∧ traceAt (extend h) () = h := by
  constructor
  · intro U
    have n : Sum.inl () ∉ reference Unit U := by rintro ⟨_,_,e⟩; cases e
    rw [extend,if_neg n,marks_reference]
  funext U
  rw [traceAt,extend,if_pos (show Sum.inl () ∈ testAt () U from .inl rfl),marks_at]

theorem answer_at_one :
    Available G R ↔ Calibrated R ∧
      Stars (Set.range (fun i => G i ())) (traceAt R ()) := by
  refine ⟨fun p => ⟨p.1,p.stars _⟩,fun ⟨k,t⟩ => ?_⟩
  apply available_iff.mpr
  intro A
  obtain ⟨a,⟨i,rfl⟩,b⟩ := stars_iff.mp t (marks A)
  refine ⟨i,fun B e => ?_⟩
  rcases one_item B with d|d
  · rw [d,k]
    rwa [d,reference_report] at e
  rw [d,at_item] at e
  rw [d]
  have m : insert (G i ()) (marks A) = report (G i) A ∨ G i () ∉ report (G i) A := by
    rcases one_item A with q|q
    · have d := (congrArg (report (G i)) q).trans (reference_report _ _)
      rw [d]
      by_cases a : G i () ∈ marks A
      · exact .inl (Set.insert_eq_of_mem a)
      exact .inr a
    exact .inl ((congrArg (report (G i)) q).trans (at_item _ _ _)).symm
  have l := m.resolve_right (fun v => v (e ▸ Set.mem_insert _ _))
  exact (b _ (e.trans l.symm)).trans l

theorem one_classification :
    Stars (Set.range (fun i => G i ())) h ↔
      ∃! T, Available G T ∧ traceAt T () = h := by
  refine ⟨fun k => ?_,fun ⟨T,⟨p,e⟩,_⟩ => e ▸ p.stars ()⟩
  obtain ⟨a,b⟩ := extended h
  refine ⟨extend h,⟨answer_at_one.mpr ⟨a,b.symm ▸ k⟩,b⟩,?_⟩
  rintro R ⟨p,e⟩
  funext A
  rcases one_item A with q|q
  · rw [q,p.1,a]
  rw [q]
  exact congrFun (e.trans b.symm) _

#print axioms one_classification
#print axioms marks_reference
#print axioms marks_at
#print axioms one_item
#print axioms extended
#print axioms answer_at_one

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
