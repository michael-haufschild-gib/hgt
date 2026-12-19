import GaloisForLFunctions.HTGeometry.Distinctions.TwoOperationsOnLabels

/-!
# What a change of one question forces on the items

If one label is read at the position of another, every
item distinguishing them has to move. Exchanging and
copying realize this same lower bound.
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


def disagree (r : Set (Sample X Z) → W) (i j : decoded r) :=
  {x | family r i x ≠ family r j x}

def AllSwaps (r : Set (Sample X Z) → W) :=
  ∀ i j, Possible r (switch i j)

def NoCopies (r : Set (Sample X Z) → W) :=
  ∀ i j, i ≠ j → ¬Possible r (send i j)

def DistinctCuts (r : Set (Sample X Z) → W) :=
  ∀ i j k l, i ≠ j → k ≠ l → disagree r i j ⊆ disagree r k l → switch i j = switch k l

theorem First.smaller (h : First r D) (a : Allows r E) (n : E ≠ point id)
    (t : support E ⊆ support D) : First r E :=
  ⟨a,n,fun _ m p q => t.trans (h.2.2 _ m p (q.trans t))⟩

theorem union_support (p q : X → X) :
    support (point (p ∘ q)) ⊆ support (point p) ∪ support (point q) := by
  rw [support_point,support_point,support_point]
  intro x n
  by_cases l : p x = x
  · exact .inr (show q x ≠ x from fun t => n (by rw [Function.comp_apply,t,l]))
  exact .inl l

theorem Interprets.below (h : Interprets r p s) (i : decoded r) :
    disagree r i (s i) ⊆ support (point p) := by
  rw [support_point]
  exact fun x m e => m ((congrArg (family r i) e).symm.trans (h _ _))

theorem fixed_outside (k : Faithful (family r)) (h : Interprets r p s)
    (l : ∀ i, i = s i ∨ (i = i₁ ∧ s i = i₂) ∨ (i = i₂ ∧ s i = i₁)) :
    support (point p) ⊆ disagree r i₁ i₂ := by
  rw [support_point]
  intro x t
  change family r i₁ x ≠ family r i₂ x
  intro e
  apply t
  apply k
  intro i
  rw [h i x]
  rcases l i with a|⟨u,v⟩|⟨u,v⟩
  · rw [← a]
  · rw [v,u]
    exact e.symm
  rw [v,u]
  exact e

theorem switch_support (k : Faithful (family r)) (h : Interprets r p (switch i₁ i₂)) :
    support (point p) = disagree r i₁ i₂ := by
  refine Set.Subset.antisymm (fixed_outside k h ?_) ?_
  · intro i
    by_cases u : i = i₁
    · exact .inr (.inl ⟨u,by rw [u,switch_left]⟩)
    by_cases v : i = i₂
    · exact .inr (.inr ⟨v,by rw [v,switch_comm,switch_left]⟩)
    exact .inl (switch_out u v).symm
  have t := h.below i₁
  rwa [switch_left] at t

theorem copy_support (k : Faithful (family r)) (h : Interprets r p (send i₁ i₂)) :
    support (point p) = disagree r i₁ i₂ := by
  refine Set.Subset.antisymm (fixed_outside k h ?_) ?_
  · intro i
    by_cases u : i = i₁
    · exact .inr (.inl ⟨u,by rw [u,sends]⟩)
    exact .inl (unchanged u _).symm
  have t := h.below i₁
  rwa [sends] at t

#print axioms First.smaller
#print axioms union_support
#print axioms Interprets.below
#print axioms fixed_outside
#print axioms switch_support
#print axioms copy_support

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
