import GaloisForLFunctions.HTGeometry.Distinctions.ChangingTruth

/-!
# Parametrization of all possible logics

The only parameter needed to recover a logic on the
original labels is the choice of one greatest item in
the inferred preorder.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tables

open Answers Blocks Refinements

variable {X Y : Type*} {H : Set (Set X)} {A D : Set (Setoid X)}
  {L M : BooleanAlgebra X}

variable {x y z : X}

def truth (L : BooleanAlgebra X) : X :=
  letI := L
  ⊤

def Interprets (A : Set (Setoid X)) (L : BooleanAlgebra X) := @Legal X L A

theorem has_interpretation :
    grouped A ↔ ∃ L, Interprets A L := by
  rw [grouped_test]
  exact exists_congr fun b => (@legal_iff X b A).symm

theorem Interprets.highest (h : Interprets A L) : Highest A (truth L) := by
  letI := L
  obtain ⟨S,k,rfl⟩ := legal_iff.mp h
  exact actual_top k

theorem Interprets.order (h : Interprets A L) :
    comparison L = Resolve A (truth L) := by
  letI := L
  obtain ⟨S,k,rfl⟩ := legal_iff.mp h
  exact funext fun _ => funext fun _ => propext (resolved k).symm

theorem Interprets.unique (l : Interprets A L) (m : Interprets A M)
    (e : truth L = truth M) : L = M :=
  unique_logic (l.order.trans ((congrArg (Resolve A) e).trans m.order.symm))

theorem Interprets.promote (l : Interprets A L) (t : Highest A x) :
    ∃ M, Interprets A M ∧ truth M = x := by
  letI := L
  obtain ⟨S,k,rfl⟩ := legal_iff.mp l
  obtain ⟨e,a,b⟩ := move_truth k t
  refine ⟨e.booleanAlgebra,pullback_test e l b,?_⟩
  change e.symm ⊤ = x
  rw [← a,e.symm_apply_apply]

theorem truth_parametrizes (k : grouped A) :
    Highest A x ↔ ∃! L, Interprets A L ∧ truth L = x := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨L,l⟩ := has_interpretation.mp k
    obtain ⟨M,m,rfl⟩ := l.promote h
    exact ⟨_,⟨m,rfl⟩,fun _ t => t.1.unique m t.2⟩
  rintro ⟨L,⟨m,rfl⟩,_⟩
  exact m.highest

#print axioms has_interpretation
#print axioms Interprets.highest
#print axioms Interprets.order
#print axioms Interprets.unique
#print axioms Interprets.promote
#print axioms truth_parametrizes

end Tables

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
