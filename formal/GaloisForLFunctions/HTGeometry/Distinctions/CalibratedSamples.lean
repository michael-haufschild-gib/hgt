import GaloisForLFunctions.HTGeometry.Distinctions.OneClosure

/-!
# Adjoining reference answers to unnamed samples

A sample may contain any items and any reference
answers. Each reference always reports itself. Separate
recordings forget all correspondence between answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

abbrev Sample (X Z : Type*) := Set (X ⊕ Z)

def label (f : X → Z) : X ⊕ Z → Z := Sum.elim f id

def report (f : X → Z) (A : Sample X Z) := label f '' A

def readings (F : I → X → Z) (i : I) := report (F i)

def closure (F : I → X → Z) := hull (readings F)

def logbook (F : I → X → Z) := recording (readings F)

def reference (X : Type*) (U : Set Z) : Sample X Z := Sum.inr '' U

def testAt (x : X) (U : Set Z) := insert (Sum.inl x) (reference X U)

def sample (S : Set X) (U : Set Z) := (Sum.inl '' S) ∪ reference X U

def items (A : Sample X Z) := Sum.inl ⁻¹' A

def marks (A : Sample X Z) := Sum.inr ⁻¹' A

def Calibrated (T : Sample X Z → Set Z) := ∀ U, T (reference X U) = U

def Available (F : I → X → Z) (T : Sample X Z → Set Z) :=
  Calibrated T ∧ Respects (closure F) T
variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

theorem by_insertion (F : I → X → Z) : unseen (logbook F) = closure F := unseen_eq _

theorem reference_report (f : X → Z) (U : Set Z) : report f (reference X U) = U := by
  rw [report,reference,Set.image_image]
  exact Set.image_id _

theorem at_item (f : X → Z) (x : X) (U : Set Z) :
    report f (testAt x U) = insert (f x) U := by
  rw [testAt,report,Set.image_insert_eq]
  exact congrArg (insert (f x)) (reference_report f U)

theorem at_sample (f : X → Z) (S : Set X) (U : Set Z) :
    report f (sample S U) = f '' S ∪ U := by
  rw [sample,report,Set.image_union,Set.image_image]
  exact congrArg (fun B => f '' S ∪ B) (reference_report f U)

theorem partition (A : Sample X Z) : sample (items A) (marks A) = A := by
  apply Set.ext
  rintro (x|u)
  · refine ⟨?_,fun h => .inl ⟨x,h,rfl⟩⟩
    rintro (⟨_,h,t⟩|⟨_,_,t⟩)
    · cases t
      exact h
    cases t
  refine ⟨?_,fun h => .inr ⟨u,h,rfl⟩⟩
  rintro (⟨_,_,t⟩|⟨_,h,t⟩)
  · cases t
  cases t
  exact h

theorem report_parts (f : X → Z) (A) : report f A = f '' items A ∪ marks A :=
  (congrArg (report f) (partition A)).symm.trans (at_sample _ _ _)

theorem report_injective : Function.Injective (report (X := X) (Z := Z)) := by
  intro f g e
  funext x
  have t := congrFun e ({Sum.inl x} : Sample X Z)
  rw [report,report,Set.image_singleton,Set.image_singleton] at t
  exact Set.singleton_eq_singleton_iff.mp t

theorem Available.localizes (h : Available F T) (A : Sample X Z) :
    ∃ i, ∀ B, report (F i) B = report (F i) A → T B = report (F i) A := by
  obtain ⟨i,t⟩ := local_test.mp h.2 A
  have e := (t (reference X (report (F i) A)) (reference_report _ _).symm).trans (h.1 _)
  exact ⟨i,fun B p => (t _ p.symm).symm.trans e⟩

theorem available (F : I → X → Z) (i : I) : Available F (report (F i)) :=
  ⟨reference_report _,fun _ _ t => t i⟩

#print axioms by_insertion
#print axioms reference_report
#print axioms at_item
#print axioms at_sample
#print axioms partition
#print axioms report_parts
#print axioms report_injective
#print axioms Available.localizes
#print axioms available

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
