import GaloisForLFunctions.HTGeometry.Distinctions.DetectingAnIdleAction

/-!
# Minimal changes without a prescribed action

Measure a proposed change by the items whose sets
of outputs differ from their original singleton. An
indistinguishable twin already permits a first change
with two outputs.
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


def support (D : X → Set X) := {x | D x ≠ {x}}

def First (r : Set (Sample X Z) → W) (D : X → Set X) :=
  Allows r D ∧ D ≠ point id ∧
    ∀ E, Allows r E → E ≠ point id → support E ⊆ support D → support D ⊆ support E

def split (x y : X) (a : X) : Set X := if a = x then {x,y} else {a}

theorem first_one (a : Allows r D) (n : D x ≠ {x}) (t : ∀ y, y ≠ x → D y = {y}) :
    First r D := by
  refine ⟨a,fun e => n (congrFun e x),?_⟩
  intro E _ m k y h
  have b : y = x := by_contra fun v => h (t y v)
  subst y
  intro l
  apply m
  funext z
  by_cases p : z = x
  · subst z
    exact l
  exact by_contra fun u => k u (t _ p)

theorem split_at (x y : X) : split x y x = {x,y} := if_pos rfl

theorem not_point (m : x ≠ y) : ¬∃ p, split x y = point p := by
  rintro ⟨p,t⟩
  have h := (split_at x y).symm.trans (congrFun t x)
  have l : x ∈ point p x := h ▸ (show x ∈ ({x,y} : Set X) from .inl rfl)
  have k : y ∈ point p x := h ▸ (show y ∈ ({x,y} : Set X) from .inr rfl)
  exact m ((show x = p x from l).trans (show y = p x from k).symm)

theorem Adequate.split_first (h : Adequate r) (m : x ≠ y)
    (t : ∀ i, family r i x = family r i y) : First r (split x y) := by
  have e : Allows r (split x y) := by
    apply h.allows.mpr
    apply possible_iff.mpr
    intro i
    refine ⟨i,fun z => ?_⟩
    by_cases p : z = x
    · subst z
      rw [split_at,Set.image_insert_eq,Set.image_singleton,t]
      exact Set.insert_eq_of_mem rfl
    rw [split,if_neg p,Set.image_singleton]
  refine first_one (x := x) e ?_ (fun z n => if_neg n)
  rw [split_at]
  intro l
  have k : y ∈ ({x} : Set X) := l ▸ (show y ∈ ({x,y} : Set X) from .inr rfl)
  exact m (Set.mem_singleton_iff.mp k).symm

theorem first_determines [Nonempty (decoded r)] (h : Adequate r) :
    (∀ D, First r D → ∃ p, D = point p) ↔ UniqueOutputs r := by
  refine ⟨fun l => h.unique_outputs.mpr (.inr ⟨inferInstance,fun x y k => ?_⟩),
    fun l D m => l D m.1⟩
  exact by_contra fun n => not_point n (l _ (h.split_first n k))

#print axioms first_one
#print axioms split_at
#print axioms not_point
#print axioms Adequate.split_first
#print axioms first_determines

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
