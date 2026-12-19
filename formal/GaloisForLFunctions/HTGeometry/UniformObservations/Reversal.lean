import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Basis

/-!
# What reality of a return forces on reversal

Let reversal be merely additive on finite rectangular complex amplitudes.
Demand real diagonal entries on both return products, even just for sums
of two single-entry amplitudes. These probes force conjugate linearity
and transposition with one real weight per entry. No inner product,
positivity, continuity or scalar compatibility of reversal is assumed.
-/

open Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reversal

variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev Map (X Y : Type*) := Matrix X Y ℂ →+ Matrix Y X ℂ

def RealOn (F : Map X Y) (A : Matrix X Y ℂ) : Prop :=
  (∀ i, ((A * F A) i i).im = 0) ∧ (∀ j, ((F A * A) j j).im = 0)

def Diagonal (F : Map X Y) : Prop :=
  ∀ (i : X) (j : Y) (k : X) (l : Y) (z w : ℂ), RealOn F (single i j z + single k l w)

def weight (F : Map X Y) (i : X) (j : Y) : ℝ := (F (single i j 1) j i).re

variable {F : Map X Y}

theorem Diagonal.one (h : Diagonal F) (i : X) (j : Y) (z : ℂ) : RealOn F (single i j z) := by
  simpa only [single_zero, add_zero] using h i j i j z 0

/-- Polarization by addition at each endpoint separately. -/
private theorem mix {A B : Matrix X Y ℂ} (a : RealOn F A) (b : RealOn F B)
    (c : RealOn F (A+B)) :
    (∀ i, ((A * F B) i i).im + ((B * F A) i i).im = 0) ∧
    (∀ j, ((F A * B) j j).im + ((F B * A) j j).im = 0) := by
  constructor
  · intro i
    have e := c.1 i
    rw [add_comm]
    simpa only [map_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, add_im,
      a.1 i, b.1 i, zero_add, add_zero] using e
  · intro j
    have e := c.2 j
    rw [add_comm]
    simpa only [map_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, add_im,
      a.2 j, b.2 j, zero_add, add_zero] using e

/-- Either missing endpoint rules out a response away from the reversed entry. -/
theorem Diagonal.away (h : Diagonal F) (i : X) (j : Y) (z : ℂ) (k : X) (l : Y)
    (ne : ¬(i = k ∧ j = l)) : F (single i j z) l k = 0 := by
  have q (w : ℂ) : (w * F (single i j z) l k).im = 0 := by
    have m := mix (h.one i j z) (h.one k l w) (h i j k l z w)
    by_cases e : i = k
    · have p : l ≠ j := fun b => ne ⟨e, b.symm⟩
      simpa only [mul_single_apply_same, mul_single_apply_of_ne z i j l l p, zero_im,
        add_zero, mul_comm w] using m.2 l
    · simpa only [single_mul_apply_same, single_mul_apply_of_ne z i j k k (Ne.symm e),
        zero_im, zero_add] using m.1 k
  exact Complex.ext (by simpa only [I_mul_im, zero_re] using q I)
    (by simpa only [one_mul, zero_im] using q 1)

/-- The probes with phases 1 and i recover the imaginary and real parts. -/
theorem Diagonal.entry (h : Diagonal F) (i : X) (j : Y) (z : ℂ) :
    F (single i j z) j i = (weight F i j : ℂ) * conj z := by
  let f (w : ℂ) := F (single i j w) j i
  have self (a : ℂ) : (a * f a).im = 0 := by
    simpa only [f, single_mul_apply_same] using (h.one i j a).1 i
  have cross (a b : ℂ) : (a * f b).im + (b * f a).im = 0 := by
    simpa only [f, single_mul_apply_same] using
      (mix (h.one i j a) (h.one i j b) (h i j i j a b)).1 i
  have real : (f 1).im = 0 := by simpa only [one_mul] using self 1
  have pure : (f I).re = 0 := by simpa only [I_mul_im] using self I
  have im (a : ℂ) : (f a).im = -(a.im * (f 1).re) := by
    have p := cross 1 a
    rw [one_mul, mul_im, real, mul_zero, zero_add] at p
    exact eq_neg_of_add_eq_zero_left p
  have re := cross I z
  rw [I_mul_im, mul_im, im I, I_im, one_mul, pure, mul_zero, add_zero, mul_neg,
    ← sub_eq_add_neg, sub_eq_zero] at re
  change f z = ((f 1).re : ℂ) * conj z
  apply Complex.ext
  · rw [re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re, mul_comm]
  · rw [im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, conj_im, mul_neg, mul_comm]

theorem Diagonal.apply (h : Diagonal F) (A : Matrix X Y ℂ) (i : X) (j : Y) :
    F A j i = (weight F i j : ℂ) * conj (A i j) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j), h.entry]
  · exact fun l _ ne => h.away _ _ _ _ _ (fun eq => ne eq.2)
  · exact fun k _ ne => Finset.sum_eq_zero (fun l _ => h.away _ _ _ _ _ (fun eq => ne eq.1))

theorem real_of_weight {g : X → Y → ℝ}
    (h : ∀ (A : Matrix X Y ℂ) (i : X) (j : Y), F A j i = (g i j : ℂ) * conj (A i j))
    (A : Matrix X Y ℂ) : RealOn F A := by
  have q (i : X) (j : Y) : (A i j * F A j i).im = 0 := by
    rw [h, mul_left_comm, Complex.mul_conj, ← ofReal_mul, ofReal_im]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply, im_sum]
    exact Finset.sum_eq_zero fun j _ => q i j
  · rw [Matrix.mul_apply, im_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, q]

theorem diagonal_iff (F : Map X Y) :
    Diagonal F ↔ ∃! g : X → Y → ℝ,
      ∀ (A : Matrix X Y ℂ) (i : X) (j : Y), F A j i = (g i j : ℂ) * conj (A i j) := by
  refine ⟨fun h => ⟨weight F, h.apply, ?_⟩, fun ⟨_, h, _⟩ _ _ _ _ _ _ => real_of_weight h _⟩
  intro g h
  funext i j
  rw [weight, h, single_apply_same, map_one, mul_one, ofReal_re]

#print axioms Diagonal.entry
#print axioms Diagonal.apply
#print axioms diagonal_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reversal
