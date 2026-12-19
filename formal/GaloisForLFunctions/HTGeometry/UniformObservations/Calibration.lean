import GaloisForLFunctions.HTGeometry.UniformObservations.Reversal
import GaloisForLFunctions.HTGeometry.UniformObservations.Ternary

/-!
# One unit of calibration on a connected source

To compare two row names seen with a common column, use amplitudes i and 1
there, varying the column through the generated space. Demand reality
of the sum of the opposite return entries. Do the same on the other side.
Together with diagonal reality, these comparisons synchronize every
weight. A single observed unit return determines the entire reversal.
-/

open Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

namespace Reversal

variable {X Y : Type*} [Fintype X] [Fintype Y]

def rowTest (F : Map X Y) (i k : X) (j : Y) : ℝ :=
  let A := single i j I + single k j (1 : ℂ)
  ((A * F A) i k + (A * F A) k i).im

def colTest (F : Map X Y) (i : X) (j l : Y) : ℝ :=
  let A := single i j I + single i l (1 : ℂ)
  ((F A * A) j l + (F A * A) l j).im

def UnitAt (F : Map X Y) (i : X) (j : Y) : Prop :=
  (single i j (1 : ℂ) * F (single i j 1)) i i = 1

variable {F : Map X Y}

theorem UnitAt.weight_eq {i : X} {j : Y} (h : UnitAt F i j) : weight F i j = 1 := by
  rw [UnitAt, single_mul_apply_same, one_mul] at h
  rw [weight, h, one_re]

theorem Diagonal.row_test (h : Diagonal F) (i k : X) (j : Y) :
    rowTest F i k j = weight F k j - weight F i j := by
  by_cases e : i = k
  · subst k
    simp only [rowTest, add_im, (h i j i j I 1).1, add_zero, sub_self]
  simp only [rowTest, Matrix.add_mul, Matrix.add_apply, single_mul_apply_same,
    single_mul_apply_of_ne I i j k i (Ne.symm e), single_mul_apply_of_ne (1 : ℂ) k j i k e,
    zero_add, add_zero, one_mul, h.apply, single_apply, e, Ne.symm e, false_and, and_self,
    if_false, if_true, map_one, mul_one, conj_I, mul_neg, add_im, I_mul_im, ofReal_re,
    neg_im, mul_I_im, sub_eq_add_neg]

theorem Diagonal.col_test (h : Diagonal F) (i : X) (j l : Y) :
    colTest F i j l = weight F i l - weight F i j := by
  by_cases e : j = l
  · subst l
    simp only [colTest, add_im, (h i j i j I 1).2, add_zero, sub_self]
  simp only [colTest, Matrix.mul_add, Matrix.add_apply, mul_single_apply_same,
    mul_single_apply_of_ne I i j j l (Ne.symm e), mul_single_apply_of_ne (1 : ℂ) i l l j e,
    zero_add, add_zero, mul_one, h.apply, single_apply, e, Ne.symm e, true_and, and_self,
    if_false, if_true, map_one, conj_I, mul_neg, add_im, neg_im, mul_I_im, ofReal_re,
    sub_eq_add_neg, add_comm]

def adjoint (X Y : Type*) : Map X Y :=
  (Matrix.conjTransposeAddEquiv X Y ℂ).toAddMonoidHom

omit [Fintype X] [Fintype Y] in
theorem adjoint_apply (A : Matrix X Y ℂ) : adjoint X Y A = Aᴴ := rfl

theorem diagonal_adjoint (X Y : Type*) [Fintype X] [Fintype Y] :
    Diagonal (adjoint X Y) := by
  intro _ _ _ _ _ _
  apply real_of_weight (g := fun _ _ => 1)
  intro A i j
  rw [adjoint_apply, conjTranspose_apply, Complex.star_def, ofReal_one, one_mul]

theorem weight_adjoint (i : X) (j : Y) : weight (adjoint X Y) i j = 1 := by
  rw [weight, adjoint_apply, conjTranspose_apply, single_apply_same, star_one, one_re]

theorem unit_adjoint (i : X) (j : Y) : UnitAt (adjoint X Y) i j := by
  rw [UnitAt, single_mul_apply_same, one_mul, adjoint_apply,
    conjTranspose_apply, single_apply_same, star_one]

end Reversal

open Reversal

namespace Roles

variable {E : Type*} [Fintype E] {N : Set (Set E)} (s : Roles N)

/-- Compare only pairs of names whose coincidence on the opposite side is witnessed. -/
def Tests (F : Reversal.Map s.L s.R) : Prop :=
  Diagonal F ∧
    (∀ a b, s.col a = s.col b → ∀ j, rowTest F (s.row a) (s.row b) j = 0) ∧
    (∀ a b, s.row a = s.row b → ∀ i, colTest F i (s.col a) (s.col b) = 0)

theorem adjoint_tests : s.Tests (Reversal.adjoint s.L s.R) := by
  have h := diagonal_adjoint s.L s.R
  refine ⟨h, fun a b _ j => ?_, fun a b _ i => ?_⟩
  · rw [h.row_test, weight_adjoint, weight_adjoint, sub_self]
  · rw [h.col_test, weight_adjoint, weight_adjoint, sub_self]

variable {s} {F : Reversal.Map s.L s.R}

theorem Tests.along (h : s.Tests F) {a b : E} (p : Joined N a b) :
    (∀ j, weight F (s.row a) j = weight F (s.row b) j) ∧
    (∀ i, weight F i (s.col a) = weight F i (s.col b)) := by
  induction p with
  | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @tail x y _ t ih =>
    rcases (s.touch _ _).mp t with l|r
    · refine ⟨fun j => (ih.1 j).trans (by rw [l]), fun i => (ih.2 i).trans ?_⟩
      have e := h.2.2 x y l i
      rw [h.1.col_test, sub_eq_zero] at e
      exact e.symm
    · refine ⟨fun j => (ih.1 j).trans ?_, fun i => (ih.2 i).trans (by rw [r])⟩
      have e := h.2.1 x y r j
      rw [h.1.row_test, sub_eq_zero] at e
      exact e.symm

/-- Before calibration a single real scalar is the complete freedom. -/
theorem Tests.scalar (h : s.Tests F) (c : Connected N) (a : E)
    (A : Matrix s.L s.R ℂ) (j : s.R) (i : s.L) :
    F A j i = (weight F (s.row a) (s.col a) : ℂ) * conj (A i j) := by
  obtain ⟨x, rfl⟩ := s.row_onto i
  obtain ⟨y, rfl⟩ := s.col_onto j
  rw [h.1.apply, (h.along (c x a)).1, (h.along (c y a)).2]

theorem calibrated_iff (c : Connected N) (a : E) :
    s.Tests F ∧ UnitAt F (s.row a) (s.col a) ↔ F = Reversal.adjoint s.L s.R := by
  refine ⟨fun ⟨h, norm⟩ => ?_, fun e => e.symm ▸ ⟨s.adjoint_tests, unit_adjoint _ _⟩⟩
  apply AddMonoidHom.ext
  intro A
  apply Matrix.ext
  intro j i
  rw [h.scalar c a, norm.weight_eq, ofReal_one, one_mul, adjoint_apply,
    conjTranspose_apply, Complex.star_def]

theorem unique_reversal (s : Roles N) (c : Connected N) (a : E) :
    ∃! F, s.Tests F ∧ UnitAt F (s.row a) (s.col a) :=
  ⟨_, ⟨s.adjoint_tests, unit_adjoint _ _⟩, fun _ h => (calibrated_iff c a).mp h⟩

#print axioms Reversal.Diagonal.row_test
#print axioms Reversal.Diagonal.col_test
#print axioms Tests.scalar
#print axioms calibrated_iff
#print axioms unique_reversal

end Roles

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
