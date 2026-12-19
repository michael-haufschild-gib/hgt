import GaloisForLFunctions.HTGeometry.Distinctions.RecoveredMovements

/-!
# An exchange law stated entirely by answers

For a proposed set of outputs, exchanging questions
means every possible output gives the specified answers.
Neither uniqueness of the output nor reversibility is
part of this test.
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


open Statements.Readings.Incidence.Changes Statements.Experiments.Rows
open Equiv

variable {i₀ i₁ : decoded r}

/-- Use the same equality decision as for an arbitrary set of questions. -/
local instance {X Z W : Type*} {r : Set (Sample X Z) → W} : DecidableEq (decoded r) :=
  fun _ _ => Classical.propDecidable _

def Exchanges (r : Set (Sample X Z) → W) (D : X → Set X) (i j : decoded r) :=
  (∀ x, (D x).Nonempty) ∧
    ∀ x y, y ∈ D x → ∀ k, family r k y = family r (swap i j k) x

def ExchangeLaw (r : Set (Sample X Z) → W) :=
  (∀ i j : decoded r, i ≠ j → ∃ D, First r D ∧ Exchanges r D i j) ∧
    ∀ D, First r D → ∃ i j, i ≠ j ∧ Exchanges r D i j

theorem exchange_point (b : Binary Z) (a : Z) :
    Exchanges r (point p) i₀ i₁ ↔ Code (questions r a) p (swap i₀ i₁) := by
  constructor
  · intro h k
    apply Set.ext
    intro x
    change family r k (p x) = a ↔ family r (swap i₀ i₁ k) x = a
    rw [h.2 x (p x) rfl k]
  intro t
  refine ⟨fun _ => ⟨_,rfl⟩,fun x y z k => ?_⟩
  cases (show y = p x from z)
  exact b.test (a := a) (Set.ext_iff.mp (t k) x)

theorem Exchanges.moves (h : Exchanges r D i₀ i₁) (n : i₀ ≠ i₁) :
    ¬∀ x, x ∈ D x := by
  intro t
  apply n
  apply Subtype.ext
  funext x
  have q := h.2 x x (t x) i₀
  rw [swap_apply_left] at q
  exact q

theorem ExchangeLaw.faithful (k : ExchangeLaw r) (h : Adequate r) :
    Faithful (family r) := by
  intro x y t
  by_contra n
  obtain ⟨i,j,l,e⟩ := k.2 _ (h.split_first n t)
  apply e.moves l
  intro z
  by_cases m : z = x
  · subst z
    rw [split_at]
    exact .inl rfl
  rw [split,if_neg m]
  exact rfl

theorem ExchangeLaw.deterministic [Nonempty (decoded r)] (k : ExchangeLaw r)
    (h : Adequate r) : UniqueOutputs r :=
  h.unique_outputs.mpr (.inr ⟨inferInstance,k.faithful h⟩)

theorem ExchangeLaw.elementary [Nonempty (decoded r)] (k : ExchangeLaw r)
    (h : Adequate r) (b : Binary Z) (a : Z) (t : First r D) :
    ∃ p, D = point p ∧ Elementary (questions r a) p := by
  obtain ⟨p,rfl⟩ := k.deterministic h _ t.1
  obtain ⟨i,j,n,e⟩ := k.2 _ t
  exact ⟨p,rfl,i,j,n,(exchange_point b a).mp e⟩

#print axioms exchange_point
#print axioms Exchanges.moves
#print axioms ExchangeLaw.faithful
#print axioms ExchangeLaw.deterministic
#print axioms ExchangeLaw.elementary

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
