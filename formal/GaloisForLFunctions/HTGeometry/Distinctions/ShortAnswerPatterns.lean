import GaloisForLFunctions.HTGeometry.Distinctions.PositioningAnswers
import Mathlib.Tactic.FinCases

/-!
# Two short tests for distinct disagreement sets

Use three positions for two comparisons with one common
end, and four for disjoint comparisons. Any location
of the required pattern serves, since the positions
can be moved.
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

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

open Statements.Experiments


def Fits (I : Type*) (n : ℕ) := ∃ u : Fin n → I, Function.Injective u

def ThreeSlots (r : Set (Sample X Z) → W) :=
  ∃ (x : X) (u : Fin 3 → decoded r), Function.Injective u ∧
    family r (u 0) x = family r (u 1) x ∧ family r (u 0) x ≠ family r (u 2) x

def FourSlots (r : Set (Sample X Z) → W) :=
  ∃ (x : X) (u : Fin 4 → decoded r), Function.Injective u ∧
    family r (u 0) x = family r (u 1) x ∧ family r (u 2) x ≠ family r (u 3) x

def ShortPatterns (r : Set (Sample X Z) → W) :=
  (Fits (decoded r) 3 → ThreeSlots r) ∧ (Fits (decoded r) 4 → FourSlots r)

theorem inject_three {o : I} (a : i ≠ j) (b : i ≠ o) (c : j ≠ o) :
    Function.Injective ![i,j,o] := by
  intro k l
  fin_cases k <;> fin_cases l <;> simp [a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

theorem inject_four {o w : I} (a : i ≠ j) (b : i ≠ o) (c : i ≠ w)
    (d : j ≠ o) (e : j ≠ w) (f : o ≠ w) :
    Function.Injective ![i,j,o,w] := by
  intro k l
  fin_cases k <;> fin_cases l <;>
    simp [a,b,c,d,e,f,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

theorem AllSwaps.triple (h : AllSwaps r) (t : ThreeSlots r)
    {u : Fin 3 → decoded r} (m : Function.Injective u) :
    ∃ y, family r (u 0) y = family r (u 1) y ∧ family r (u 0) y ≠ family r (u 2) y := by
  obtain ⟨x,v,n,a,b⟩ := t
  obtain ⟨y,p⟩ := h.arrange m n x
  exact ⟨y,by rw [p,p]; exact a,by rw [p,p]; exact b⟩

theorem AllSwaps.four (h : AllSwaps r) (t : FourSlots r)
    {u : Fin 4 → decoded r} (m : Function.Injective u) :
    ∃ y, family r (u 0) y = family r (u 1) y ∧ family r (u 2) y ≠ family r (u 3) y := by
  obtain ⟨x,v,n,a,b⟩ := t
  obtain ⟨y,p⟩ := h.arrange m n x
  exact ⟨y,by rw [p,p]; exact a,by rw [p,p]; exact b⟩

#print axioms inject_three
#print axioms inject_four
#print axioms AllSwaps.triple
#print axioms AllSwaps.four

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
