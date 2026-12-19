import GaloisForLFunctions.HTGeometry.Distinctions.ReversalBalls

/-!
# Intrinsic recognition of a reversal

A transformation of statements qualifies exactly when it
respects negation, leaves the union of a statement and its
transform fixed, and those unions respect implication.
Involutivity follows from these conditions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

def Envelope (f : B → B) (x : B) := f x ⊔ x

def Reversal (f : B → B) :=
  (∀ x, f xᶜ = (f x)ᶜ) ∧ (∀ x, f (Envelope f x) = Envelope f x) ∧ Monotone (Envelope f)

theorem envelope (u : Loss B) : Envelope u.turn = u.may := funext u.turn_join

theorem recognized (u : Loss B) : Reversal u.turn := by
  refine ⟨u.turn_neg,?_,?_⟩
  · rw [envelope]
    exact fun x => stationary.mpr (u.keeps_may _)
  rw [envelope]
  exact u.mono

variable {f : B → B}

theorem Reversal.language (h : Reversal f) : Language (Envelope f) := by
  refine ⟨fun _ => le_sup_right,h.2.2,?_,?_⟩
  · intro x
    change f (Envelope f x) ⊔ Envelope f x = _
    rw [h.2.1,sup_idem]
  intro x k
  have e := h.2.1 x
  rw [k] at e
  rw [Envelope,h.1,e,sup_idem]

def Reversal.loss (h : Reversal f) : Loss B := ⟨_,h.language⟩

theorem Reversal.identity (h : Reversal f) : h.loss.turn = f := by
  funext x
  apply unique_turn.mpr
  refine ⟨?_,rfl⟩
  change f x ⊓ x = (f xᶜ ⊔ xᶜ)ᶜ
  rw [h.1,compl_sup,compl_compl,compl_compl]

theorem recognition : Reversal f ↔ ∃! u : Loss B, u.turn = f := by
  refine ⟨fun h => ⟨_,h.identity,fun v k => turn_injective (k.trans h.identity.symm)⟩,?_⟩
  rintro ⟨u,rfl,_⟩
  exact u.recognized

theorem Reversal.involutive (h : Reversal f) : Function.Involutive f := by
  rw [← h.identity]
  exact h.loss.reversal

end Loss

#print axioms Loss.envelope
#print axioms Loss.recognized
#print axioms Loss.Reversal.language
#print axioms Loss.Reversal.identity
#print axioms Loss.recognition
#print axioms Loss.Reversal.involutive

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
