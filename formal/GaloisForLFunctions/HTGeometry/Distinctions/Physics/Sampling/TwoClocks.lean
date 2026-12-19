import GaloisForLFunctions.HTGeometry.IncommensuratePhaseClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative phases and integer relations from pair return probabilities

At one time, a row of pair probabilities fixes all cosines relative to
a reference. A second row fixes the sine vector up to common negation.
Every balanced phase product is thereby determined up to inversion.
Two incommensurate times detect every exact integral relation.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real Finset _root_.HTGeometry

variable {X : Type*} {E F : X → ℝ} {t u : ℝ} {a b : X}

def response (r : ℝ) : ℝ := (1 + cos r) / 2

def reading (t : ℝ) (E : X → ℝ) (x y : X) := response (t * (E x - E y))

/-- A reference label a and a second label b. The second row is
needed only if some phase relative to a has a nonzero imaginary part. -/
def Pivot (t : ℝ) (E : X → ℝ) (a b : X) :=
  (∀ x, sin (t * (E x - E a)) = 0) ∨ sin (t * (E b - E a)) ≠ 0

theorem exists_pivot (t : ℝ) (E : X → ℝ) (a : X) : ∃ b, Pivot t E a b := by
  by_cases h : ∀ x, sin (t * (E x - E a)) = 0
  · exact ⟨a,.inl h⟩
  push Not at h
  obtain ⟨b,q⟩ := h
  exact ⟨b,.inr q⟩

/-- Validity of the second label is itself read from the first row. -/
theorem pivot_test :
    Pivot t E a b ↔
      (∀ x, (2 * reading t E x a - 1) ^ 2 = 1) ∨
        (2 * reading t E b a - 1) ^ 2 ≠ 1 := by
  have e (x : X) : sin (t * (E x - E a)) = 0 ↔ (2 * reading t E x a - 1) ^ 2 = 1 := by
    have c : 2 * reading t E x a - 1 = cos (t * (E x - E a)) := by
      unfold reading response
      ring
    rw [c,← sq_eq_zero_iff]
    have q := sin_sq_add_cos_sq (t * (E x - E a))
    constructor <;> intro h <;> linarith only [q,h]
  simp only [Pivot,e,Ne]

private theorem cos_same (x y : X) (h : reading t E x y = reading t F x y) :
    cos (t * (E x - E y)) = cos (t * (F x - F y)) := by
  unfold reading response at h
  linarith only [h]

private theorem sine_square (x : X) (h : reading t E x a = reading t F x a) :
    sin (t * (E x - E a)) ^ 2 = sin (t * (F x - F a)) ^ 2 := by
  have e := sin_sq_add_cos_sq (t * (E x - E a))
  rw [cos_same _ _ h] at e
  exact add_right_cancel (e.trans (sin_sq_add_cos_sq _).symm)

private theorem sine_product (h : ∀ x, reading t E x a = reading t F x a)
    (g : ∀ x, reading t E x b = reading t F x b) (x : X) :
    sin (t * (E x - E a)) * sin (t * (E b - E a)) =
      sin (t * (F x - F a)) * sin (t * (F b - F a)) := by
  have e := cos_same _ _ (g x)
  have q (D : X → ℝ) : t * (D x - D b) = t * (D x - D a) - t * (D b - D a) := by ring
  rw [q E,q F,cos_sub,cos_sub,cos_same _ _ (h x),cos_same _ _ (h b)] at e
  exact add_left_cancel e

private theorem sines (p : Pivot t E a b)
    (h : ∀ x, reading t E x a = reading t F x a)
    (g : ∀ x, reading t E x b = reading t F x b) :
    (∀ x, sin (t * (E x - E a)) = sin (t * (F x - F a))) ∨
    (∀ x, sin (t * (E x - E a)) = -sin (t * (F x - F a))) := by
  rcases p with all|nz
  · left
    intro x
    have q := sine_square x (h x)
    rw [all x]
    exact (sq_eq_zero_iff.mp (q.symm.trans (sq_eq_zero_iff.mpr (all x)))).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sine_square b (h b)) with e|e
  · left
    intro x
    have d := sine_product h g x
    rw [← e] at d
    exact mul_right_cancel₀ nz d
  right
  intro x
  have d := sine_product h g x
  apply mul_right_cancel₀ nz
  rw [d,e,neg_mul_neg]

/-- The sign at a given time is common to all labels, including
labels with phase 0 or π relative to the reference. -/
theorem oriented (p : Pivot t E a b)
    (h : ∀ x, reading t E x a = reading t F x a)
    (g : ∀ x, reading t E x b = reading t F x b) :
    (∀ x, phaseClockValue t (E x - E a) = phaseClockValue t (F x - F a)) ∨
    (∀ x, phaseClockValue t (E x - E a) = (phaseClockValue t (F x - F a))⁻¹) := by
  rcases sines p h g with e|e
  · left
    intro x
    apply Complex.ext
    · simpa only [phaseClockValue,Complex.exp_ofReal_mul_I_re] using cos_same _ _ (h x)
    simpa only [phaseClockValue,Complex.exp_ofReal_mul_I_im] using e x
  right
  intro x
  have n : (phaseClockValue t (F x - F a))⁻¹ = phaseClockValue t (-(F x - F a)) := by
    rw [phaseClockValue,phaseClockValue,mul_neg,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  rw [n]
  apply Complex.ext
  · simp only [phaseClockValue,Complex.exp_ofReal_mul_I_re,mul_neg,cos_neg,cos_same _ _ (h x)]
  simp only [phaseClockValue,Complex.exp_ofReal_mul_I_im,mul_neg,sin_neg,e x]

variable [Fintype X] {z : X → ℤ}

/-- A balanced product is independent of the choice of reference label. -/
theorem phase_product (h : (∑ i, z i) = 0) (E : X → ℝ) (t : ℝ) (a : X) :
    phaseClockValue t (∑ i, (z i : ℝ) * E i) =
      ∏ i, phaseClockValue t (E i - E a) ^ z i := by
  have zero : ∑ i, (z i : ℝ) = 0 := by rw [← Int.cast_sum,h,Int.cast_zero]
  have q : ∑ i, (z i : ℝ) * E i = ∑ i, (z i : ℝ) * (E i - E a) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
  rw [q,phaseClockValue,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [phaseClockValue,← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

/-- The two selected rows determine the kernel of the observed
balanced phases at this time. -/
theorem phase_one (hz : (∑ i, z i) = 0) (p : Pivot t E a b)
    (h : ∀ x, reading t E x a = reading t F x a)
    (g : ∀ x, reading t E x b = reading t F x b) :
    phaseClockValue t (∑ i, (z i : ℝ) * E i) = 1 ↔
      phaseClockValue t (∑ i, (z i : ℝ) * F i) = 1 := by
  rw [phase_product hz E t a,phase_product hz F t a]
  rcases oriented p h g with e|e
  · simp only [e]
  simp only [e,inv_zpow,prod_inv_distrib,inv_eq_one]

/-- A sampling schedule of two rows per time, with the second
label chosen separately at each time. -/
def Matched (t : ℝ) (E F : X → ℝ) (a b : X) :=
  (∀ x, reading t E x a = reading t F x a) ∧ ∀ x, reading t E x b = reading t F x b

theorem two_clocks {c : X} (ht : t ≠ 0) (hu : Irrational (u / t))
    (pt : Pivot t E a b) (pu : Pivot u E a c)
    (r : Matched t E F a b) (s : Matched u E F a c) (hz : (∑ i, z i) = 0) :
    (∑ i, (z i : ℝ) * E i) = 0 ↔ (∑ i, (z i : ℝ) * F i) = 0 := by
  have test (x : ℝ) : x = 0 ↔ phaseClockValue t x = 1 ∧ phaseClockValue u x = 1 := by
    rw [← phaseClockPair_eq_iff ht hu x 0,phaseClockPair,phaseClockPair,Prod.mk.injEq]
    simp only [phaseClockValue,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  exact (test _).trans ((and_congr (phase_one hz pt r.1 r.2)
    (phase_one hz pu s.1 s.2)).trans (test _).symm)

#print axioms pivot_test
#print axioms oriented
#print axioms phase_product
#print axioms two_clocks

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
