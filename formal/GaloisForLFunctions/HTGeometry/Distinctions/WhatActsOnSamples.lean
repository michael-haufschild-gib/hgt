import GaloisForLFunctions.HTGeometry.Distinctions.OneOutput

/-!
# All observable changes of samples

When adding references cannot remove an item's
answer, any choice of one possible output represents
the transformation on every report. This is automatic
on a binary scale or for monotone transformations.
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


def KeepsAnswers (G : J → Y → Z) (M : Sample X Z → Sample Y Z) :=
  ∀ j, Retains (report (G j) ∘ M)

def Chooses (M : Sample X Z → Sample Y Z) (p : X → Y) :=
  ∀ x, Sum.inl (p x) ∈ M {Sum.inl x}

theorem Realizes.chooses (h : Realizes M p) : Chooses M p :=
  fun x => by rw [h x]; exact rfl

theorem monotone_keeps (G : J → Y → Z) (h : Monotone M) : KeepsAnswers G M := by
  intro _ x U
  apply Set.image_mono
  apply h
  rw [at_zero]
  exact Set.singleton_subset_iff.mpr (.inl rfl)

theorem Acting.keeps (h : Acting (closure F) (closure G) M) (b : Binary Z) :
    KeepsAnswers G M := fun j => (h.project j).binary b

theorem Represents.keeps (h : Represents G M p) : KeepsAnswers G M := by
  intro j
  rw [h j]
  exact report_retains _

theorem Represents.same (h : Represents G M p) : SameReports G M (pureMap Z p) :=
  fun j => congrFun ((h j).trans (pure_report _ _).symm)

theorem Acting.represent (h : Acting (closure F) (closure G) M) (k : KeepsAnswers G M)
    (q : Chooses M p) : Represents G M p := by
  intro j
  obtain ⟨i,e⟩ := (h.project j).global_reading (k j)
  have s : F i = G j ∘ p := by
    funext x
    have m := congrFun e {Sum.inl x}
    rw [Function.comp_apply,report,report,Set.image_singleton] at m
    have t : label (G j) (Sum.inl (p x)) ∈ label (G j) '' M {Sum.inl x} :=
      ⟨_,q x,rfl⟩
    rw [m] at t
    exact (Set.mem_singleton_iff.mp t).symm
  exact e.trans (congrArg report s)

theorem by_substitution (m : Pinned M) (d : Actual M) (t : Represents G M p) :
    Acting (closure F) (closure G) M ↔ Sends F G p := by
  have w : Preserves (closure F) (closure G) M ↔ Sends F G p := by
    rw [closure,closure,preserves]
    exact forall_congr' fun j => by
      change Respects (closure F) (report (G j) ∘ M) ↔ _
      rw [t j,known]
  exact ⟨fun h => w.mp h.2.2,fun h => ⟨m,d,w.mpr h⟩⟩

theorem Acting.forces (h : Acting (closure F) (closure G) M) (k : KeepsAnswers G M)
    (q : Chooses M p) : Sends F G p :=
  (by_substitution h.1 h.2.1 (h.represent k q)).mp h

theorem Acting.represents_iff [Nonempty J] (h : Acting (closure F) (closure G) M) :
    KeepsAnswers G M ↔ ∃ p, Chooses M p ∧ Sends F G p ∧ Represents G M p := by
  refine ⟨fun k => ?_,fun ⟨_,_,_,l⟩ => l.keeps⟩
  choose p q using h.total
  exact ⟨p,q,h.forces k q,h.represent k q⟩

theorem Acting.deterministic [Nonempty J] (h : Acting (closure F) (closure G) M)
    (l : Faithful G) (k : KeepsAnswers G M) :
    ∃! p, Realizes M p ∧ Sends F G p ∧ Represents G M p := by
  obtain ⟨p,q,t⟩ := h.unique l
  exact ⟨p,⟨q,h.forces k q.chooses,h.represent k q.chooses⟩,fun r w => t r w.1⟩

#print axioms Realizes.chooses
#print axioms monotone_keeps
#print axioms Acting.keeps
#print axioms Represents.keeps
#print axioms Represents.same
#print axioms Acting.represent
#print axioms by_substitution
#print axioms Acting.forces
#print axioms Acting.represents_iff
#print axioms Acting.deterministic

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
