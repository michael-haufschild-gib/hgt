import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.TwoClocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering squared angles with uniform error

On the interval of angles from −π/2 to π/2 the squared angle has a
Lipschitz inverse as a function of the survival probability. In particular
the estimate stays well conditioned at zero gap. Clipping a noisy sample
to the physical range on this band does not enlarge its error.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real

variable {a b : ℝ}

private theorem half_bound (h : |a| ≤ π / 2) : 2 * |a| ≤ π * |sin a| := by
  have q := Real.mul_le_sin (abs_nonneg a) h
  have e : sin |a| ≤ |sin a| := by
    rcases le_or_gt 0 a with p|n
    · rw [abs_of_nonneg p]
      exact le_abs_self _
    rw [abs_of_neg n,sin_neg]
    exact neg_le_abs _
  have f := (div_le_iff₀ Real.pi_pos).mp (show 2 * |a| / π ≤ |sin a| by
    rw [mul_div_right_comm]
    exact q.trans e)
  exact f.trans_eq (mul_comm _ _)

/-- Squaring before comparing suppresses the singular derivative of
the inverse cosine near a zero gap. -/
theorem angle_bound (ha : |a| ≤ π / 2) (hb : |b| ≤ π / 2) :
    |a ^ 2 - b ^ 2| ≤ π ^ 2 * |response a - response b| := by
  have h : |(a + b) / 2| ≤ π / 2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [ha,hb,abs_add_le a b]
  have g : |(a - b) / 2| ≤ π / 2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [ha,hb,abs_sub a b]
  have j := mul_le_mul (half_bound h) (half_bound g) (by positivity) (by positivity)
  have e : a ^ 2 - b ^ 2 = 2 * ((a + b) / 2) * (2 * ((a - b) / 2)) := by ring
  have r : response a - response b = -(sin ((a + b) / 2) * sin ((a - b) / 2)) := by
    unfold response
    linarith only [cos_sub_cos a b]
  rw [e,r,abs_neg,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact j.trans_eq (by ring)

theorem response_loss (a : ℝ) : 1 - response a = sin (a / 2) ^ 2 := by
  have q := cos_two_mul' (a / 2)
  rw [show 2 * (a / 2) = a by ring] at q
  unfold response
  linarith only [q,sin_sq_add_cos_sq (a / 2)]

theorem response_loss_upper (a : ℝ) : |response a - 1| ≤ (a / 2) ^ 2 := by
  rw [abs_sub_comm,response_loss,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr Real.abs_sin_le_abs

/-- Clipping to the range of pair populations on this band. -/
def clip (p : ℝ) := min 1 (max (1 / 2) p)

/-- Squared angle estimated directly from a possibly noisy survival probability. -/
def squaredAngle (p : ℝ) := (arccos (2 * clip p - 1)) ^ 2

private theorem clip_bounds (p : ℝ) : 1 / 2 ≤ clip p ∧ clip p ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

private theorem clip_error (p : ℝ) (h : |a| ≤ π / 2) :
    |clip p - response a| ≤ |p - response a| := by
  have d : 1 / 2 ≤ response a := by
    unfold response
    linarith only [cos_nonneg_of_mem_Icc (abs_le.mp h)]
  have e : response a ≤ 1 := by
    unfold response
    linarith only [cos_le_one a]
  by_cases t : p ≤ 1 / 2
  · rw [clip,max_eq_left t,min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      abs_of_nonpos (sub_nonpos.mpr d),abs_of_nonpos (sub_nonpos.mpr (t.trans d))]
    linarith only [t]
  rw [clip,max_eq_right (le_of_not_ge t)]
  rcases le_total p 1 with q|q
  · rw [min_eq_right q]
  rw [min_eq_left q,abs_of_nonneg (sub_nonneg.mpr e),abs_of_nonneg (sub_nonneg.mpr (e.trans q))]
  linarith only [q]

theorem squaredAngle_error (p : ℝ) (h : |a| ≤ π / 2) :
    |squaredAngle p - a ^ 2| ≤ π ^ 2 * |p - response a| := by
  obtain ⟨lo,hi⟩ := clip_bounds p
  let u := 2 * clip p - 1
  have d : 0 ≤ u := by unfold u; linarith only [lo]
  have e : u ≤ 1 := by unfold u; linarith only [hi]
  have a' : |arccos u| ≤ π / 2 := by
    rw [abs_of_nonneg (arccos_nonneg _)]
    exact arccos_le_pi_div_two.mpr d
  have eq : response (arccos u) = clip p := by
    rw [response,cos_arccos (by linarith only [d]) e]
    unfold u
    ring
  have q := angle_bound a' h
  rw [eq] at q
  exact q.trans (mul_le_mul_of_nonneg_left (clip_error p h) (sq_nonneg _))

#print axioms angle_bound
#print axioms response_loss_upper
#print axioms squaredAngle_error

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
