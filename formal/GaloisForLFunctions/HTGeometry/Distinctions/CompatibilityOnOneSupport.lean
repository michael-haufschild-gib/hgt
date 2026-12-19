import GaloisForLFunctions.HTGeometry.Distinctions.GraphOfFirstChanges
import Mathlib.Data.Finite.Sum

/-!
# Every symmetric compatibility graph is realized

There is one separating family of unary tests and there
are distinct self-inverse first movements with identical
support. The graph of order-independent execution on these
movements is any prescribed symmetric reflexive relation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Patterns

variable {R : X → X → Prop} {i j l : X}

def change (R : X → X → Prop) (i : X) := regular (paint R i)

def data (X : Type*) := regularTable (Sym X)

theorem reversible (R : X → X → Prop) (i : X) : Function.Involutive (change R i) :=
  fun x => congrFun ((regular_mul _ _).symm.trans
    ((congrArg regular (square R i)).trans regular_one)) x

theorem first (R : X → X → Prop) (i : X) : FirstMove (data X) (change R i) :=
  regular_first.mpr (nonidentity R i)

theorem same_support (R : X → X → Prop) (i : X) :
    moved (change R i) = activePart (Sym X) := regular_support (nonidentity R i)

theorem all_patterns (R : X → X → Prop) (s : ∀ i j, R i j → R j i) (h : ∀ i, R i i) :
    ∃ H : Set (Set (Carrier (Sym X))), ∃ S : Set (Carrier (Sym X)),
    ∃ F : X → Carrier (Sym X) → Carrier (Sym X),
      Separates H ∧ Function.Injective F ∧
      (∀ i, FirstMove H (F i) ∧ Function.Involutive (F i) ∧ moved (F i) = S) ∧
      ∀ i j, (∃ k, After H (F i) (F j) k ∧ After H (F j) (F i) k) ↔ R i j := by
  refine ⟨data X,_,change R,table_separates (mult_closed _),
    regular_faithful.comp (faithful R),fun i =>
      ⟨first _ _,reversible _ _,same_support _ _⟩,fun i j => ?_⟩
  rw [data,change,change,regular_compatibility,compatibility s]
  exact ⟨fun e => e.elim (fun t => by rw [t]; exact h _) id, Or.inr⟩

theorem finite_markers (X : Type*) [Finite X] : Finite (Marker X) := by
  let f : Option (Option (Option X)) → Marker X
    | none => .data
    | some none => .cylinder
    | some (some none) => .graph
    | some (some (some x)) => .row x
  apply Finite.of_surjective f
  intro i
  cases i with
  | data => exact ⟨none,rfl⟩
  | row x => exact ⟨some (some (some x)),rfl⟩
  | cylinder => exact ⟨some none,rfl⟩
  | graph => exact ⟨some (some none),rfl⟩

theorem finite_examples (X : Type*) [Finite X] : Finite (Carrier (Sym X)) := by
  letI := finite_markers (Sym X)
  infer_instance

#print axioms reversible
#print axioms first
#print axioms same_support
#print axioms all_patterns
#print axioms finite_examples

end Patterns

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
