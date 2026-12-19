import GaloisForLFunctions.HTGeometry.Distinctions.OneAnonymousRecording
import GaloisForLFunctions.HTGeometry.Distinctions.ForcingTwoAnswers

/-!
# Changes that cannot reveal invisible additions

Start with any transformation of samples that fixes
the reference samples. The only observational condition
is that adding an invisible sample stays invisible.
Direct images of item maps provide examples.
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

variable {G : J → Y → Z} {p q : X → Y}
  {M N : Sample X Z → Sample Y Z} {D : X → Set Y}
  {C : Set (Sample Y Z) → Set (Sample Y Z)}

def Pinned (M : Sample X Z → Sample Y Z) :=
  ∀ U, M (reference X U) = reference Y U

def Actual (M : Sample X Z → Sample Y Z) :=
  ∀ x, marks (M {Sum.inl x}) = ∅

def Acting (L : Set (Sample X Z) → Set (Sample X Z))
    (C : Set (Sample Y Z) → Set (Sample Y Z)) (M : Sample X Z → Sample Y Z) :=
  Pinned M ∧ Actual M ∧ Preserves L C M

def Sends (F : I → X → Z) (G : J → Y → Z) (p : X → Y) :=
  ∀ j, G j ∘ p ∈ Set.range F

def pureMap (Z : Type*) (p : X → Y) (A : Sample X Z) : Sample Y Z :=
  Sum.map p id '' A

def SameReports (G : J → Y → Z) (M N : Sample X Z → Sample Y Z) :=
  ∀ j A, report (G j) (M A) = report (G j) (N A)

def Faithful (G : J → Y → Z) := ∀ y z, (∀ j, G j y = G j z) → y = z

theorem pure_reference (Z : Type*) (p : X → Y) : Pinned (pureMap Z p) := by
  intro U
  rw [pureMap,reference,Set.image_image]
  rfl

theorem pure_at (Z : Type*) (p : X → Y) (x) :
    pureMap Z p {Sum.inl x} = {Sum.inl (p x)} :=
  Set.image_singleton

theorem pure_actual (Z : Type*) (p : X → Y) : Actual (pureMap Z p) := by
  intro x
  rw [pure_at]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z h
  cases (show Sum.inr z = Sum.inl (p x) from h)

theorem pure_report (g : Y → Z) (p : X → Y) :
    report g ∘ pureMap Z p = report (g ∘ p) := by
  funext A
  change label g '' (Sum.map p id '' A) = label (g ∘ p) '' A
  rw [Set.image_image]
  have e : (fun x => label g (Sum.map p id x)) = label (g ∘ p) := by
    funext x
    cases x <;> rfl
  rw [e]

theorem pure_iff :
    Acting (closure F) (closure G) (pureMap Z p) ↔ Sends F G p := by
  have k : Preserves (closure F) (closure G) (pureMap Z p) ↔ Sends F G p := by
    rw [closure,closure,preserves]
    exact forall_congr' fun j => by
      change Respects (closure F) (report (G j) ∘ pureMap Z p) ↔ _
      rw [pure_report,known]
  exact ⟨fun m => k.mp m.2.2,fun t => ⟨pure_reference _ _,pure_actual _ _,k.mpr t⟩⟩

theorem by_record :
    Preserves (closure F) (closure G) M ↔
      ∀ A B, logbook F A = logbook F B → logbook G (M '' A) = logbook G (M '' B) :=
  preserve_record

theorem Acting.project (h : Acting (closure F) (closure G) M) (j : J) :
    Available F (report (G j) ∘ M) := by
  refine ⟨fun U => ?_,preserves.mp h.2.2 j⟩
  rw [Function.comp_apply,h.1,reference_report]

#print axioms pure_reference
#print axioms pure_at
#print axioms pure_actual
#print axioms pure_report
#print axioms pure_iff
#print axioms by_record
#print axioms Acting.project

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
