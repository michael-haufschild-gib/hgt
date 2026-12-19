import GaloisForLFunctions.HTGeometry.UniformObservations.ExclusionResponse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Choosing the middle input

Fixing an amplitude in the middle gives an associative binary product.
A unit is precisely an inverse to the adjoint of that amplitude when
both endpoint sets are inhabited. In contrast, simultaneous negation
is a symmetry of the ternary law and rules out a nonzero bilinear
product equivariant under all its symmetries.
-/

open Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order

universe u
variable {X Y : Type u} {T : Law X Y}

def pin (T : Law X Y) (W A B : Space X Y) := T A W B

def Neutral (T : Law X Y) (W U : Space X Y) : Prop :=
  ∀ A, pin T W U A = A ∧ pin T W A U = A

theorem negation (p : Superposes T) (A B C : Space X Y) :
    T (-A) (-B) (-C) = - T A B C := by
  have h := p.scaleL (-1) A (-B) (-C)
  rw [neg_one_smul,neg_one_smul] at h
  rw [h,← neg_one_smul ℂ B,p.scaleM,← neg_one_smul ℂ C,p.scaleR,map_neg,map_one,
    neg_one_smul,neg_one_smul,neg_neg]

/-- Even separate oddness in both slots suffices for the obstruction. -/
theorem no_invariant_binary (mul : Space X Y → Space X Y → Space X Y)
    (l : ∀ A B, mul (-A) B = - mul A B)
    (r : ∀ A B, mul A (-B) = - mul A B)
    (sym : ∀ A B, mul (-A) (-B) = - mul A B) : mul = 0 := by
  funext A B
  have e := sym A B
  rw [l,r,neg_neg] at e
  apply Matrix.ext
  intro i j
  exact neg_eq_self.mp (congrArg (fun M : Space X Y => M i j) e.symm)

variable [Fintype X] [Fintype Y]

theorem Fits.pin_associates (h : Fits T) (W A B C : Space X Y) :
    pin T W (pin T W A B) C = pin T W A (pin T W B C) :=
  (h.associative _ _ _ _ _).1

theorem Fits.pin_formula (h : Fits T) (W : Space X Y) :
    (∀ A B, pin T W A B = A * Wᴴ * B) ∨ (∀ A B, pin T W A B = B * Wᴴ * A) := by
  rcases (classification _).mp h with rfl|rfl
  · exact .inl fun _ _ => rfl
  exact .inr fun _ _ => rfl

theorem Fits.neutral_iff (h : Fits T) (i : X) (j : Y) (W U : Space X Y) :
    Neutral T W U ↔ U * Wᴴ = 1 ∧ Wᴴ * U = 1 := by
  have ordinary : Neutral T W U ↔ ∀ A : Space X Y, U * Wᴴ * A = A ∧ A * Wᴴ * U = A := by
    rcases h.pin_formula W with l|r
    · simp only [Neutral,l]
    simp only [Neutral,r,and_comm]
  rw [ordinary]
  constructor
  · intro e
    constructor
    · apply Matrix.ext
      intro a b
      have v := (e (single b j 1)).1
      have q : U * Wᴴ * single b j (1 : ℂ) = (1 : Matrix X X ℂ) * single b j (1 : ℂ) :=
        v.trans (Matrix.one_mul _).symm
      have g := congrArg (fun M : Space X Y => M a j) q
      simpa only [mul_single_apply_same,mul_one] using g
    apply Matrix.ext
    intro a b
    have v := (e (single i a 1)).2
    rw [Matrix.mul_assoc] at v
    have q : single i a (1 : ℂ) * (Wᴴ * U) = single i a (1 : ℂ) * (1 : Matrix Y Y ℂ) :=
      v.trans (Matrix.mul_one _).symm
    have g := congrArg (fun M : Space X Y => M i b) q
    simpa only [single_mul_apply_same,one_mul] using g
  · rintro ⟨l,r⟩ A
    rw [l,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]
    exact ⟨rfl,rfl⟩

theorem Fits.neutral_size (h : Fits T) (i : X) (j : Y) {W U : Space X Y}
    (u : Neutral T W U) : Fintype.card X = Fintype.card Y := by
  obtain ⟨l,r⟩ := (h.neutral_iff i j W U).mp u
  have e := trace_mul_comm U Wᴴ
  rw [l,r,trace_one,trace_one] at e
  exact_mod_cast e

omit [Fintype Y] in
theorem pin_identity {V : Law X X} (h : Fits V) :
    (∀ A B, pin V 1 A B = A * B) ∨ (∀ A B, pin V 1 A B = B * A) := by
  simpa only [conjTranspose_one,Matrix.mul_one] using h.pin_formula 1

#print axioms negation
#print axioms no_invariant_binary
#print axioms Fits.pin_associates
#print axioms Fits.neutral_iff
#print axioms Fits.neutral_size
#print axioms pin_identity

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order
