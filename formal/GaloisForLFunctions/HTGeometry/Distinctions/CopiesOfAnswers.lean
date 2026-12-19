import GaloisForLFunctions.HTGeometry.Distinctions.PositioningAnswers

/-!
# One-way copies and allowed sets of answers

Closure under all exchanges makes all single copies
equivalent by relabelling.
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


theorem AllSwaps.move_copy (t : AllSwaps r) (d : Possible r (send i₁ i₂))
    (i j : decoded r) : Possible r (send (switch i j i₁) (switch i j i₂)) := by
  have h : send (switch i j i₁) (switch i j i₂) =
      switch i j ∘ send i₁ i₂ ∘ switch i j := by
    funext k
    rw [Function.comp_apply,Function.comp_apply]
    by_cases e : k = switch i j i₁
    · rw [e,sends,switch_cancel,sends]
    have n : switch i j k ≠ i₁ := fun q => e ((switch_cancel i j k).symm.trans
      (congrArg _ q))
    rw [unchanged e,unchanged n,switch_cancel]
  rw [h]
  exact (t i j).comp (d.comp (t i j))

theorem AllSwaps.every_copy (t : AllSwaps r) (n : i₁ ≠ i₂)
    (d : Possible r (send i₁ i₂)) (i j : decoded r) (m : i ≠ j) : Possible r (send i j) := by
  have e := t.move_copy d i₁ i
  have a : i ≠ switch i₁ i i₂ := fun b =>
    n (switch_inj i₁ i ((switch_left i₁ i).trans b))
  rw [switch_left] at e
  have k := t.move_copy e (switch i₁ i i₂) j
  rwa [switch_out a m,switch_left] at k


variable {R : Set (decoded r)} {z : R → Z}

def chart (r : Set (Sample X Z) → W) (x : X) (R : Set (decoded r)) : R → Z :=
  fun i => family r i x

def realizes (r : Set (Sample X Z) → W) (x : X) (R : Set (decoded r)) (z : R → Z) :=
  ∃ y, (∀ i, i ∉ R → family r i y = family r i x) ∧ ∀ i : R, family r i y = z i

def Downward (r : Set (Sample X Z) → W) :=
  ∀ (x : X) (R : Set (decoded r)), R.Finite → ∀ z : R → Z,
    Set.range z ⊆ Set.range (chart r x R) → realizes r x R z

theorem Downward.copy (h : Downward r) (i j : decoded r) : Possible r (send i j) := by
  intro x
  let R : Set (decoded r) := {i,j}
  let z : R → Z := fun k => family r (send i j k) x
  have a : Set.range z ⊆ Set.range (chart r x R) := by
    rintro _ ⟨k,rfl⟩
    have t : send i j k ∈ R := by
      by_cases m : k.val = i
      · rw [m,sends]
        exact .inr rfl
      rw [unchanged m]
      exact k.property
    exact ⟨⟨_,t⟩,rfl⟩
  obtain ⟨y,m,n⟩ := h x R ((Set.finite_singleton j).insert i) z a
  refine ⟨y,fun k => ?_⟩
  by_cases e : k ∈ R
  · exact n ⟨_,e⟩
  rw [unchanged (show k ≠ i from fun l => e (.inl l)),m k e]

#print axioms Downward.copy
#print axioms AllSwaps.move_copy
#print axioms AllSwaps.every_copy

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
