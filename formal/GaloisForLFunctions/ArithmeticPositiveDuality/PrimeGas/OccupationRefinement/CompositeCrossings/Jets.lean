import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.PrimeErrors
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Taylor coefficients of the elementary survival errors at time one -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings

open MovingTime Filter
open scoped Topology

private theorem prime_analytic (c p : ℝ) (hp : 1 < p) : AnalyticAt ℝ (primeError c p) 1 := by
  have pos : 0 < Real.exp (1*Real.log p)-1 := by
    rw [one_mul,Real.exp_log (zero_lt_one.trans hp)]
    exact sub_pos.mpr hp
  have den (x : ℝ) : 1+Real.exp x ≠ 0 := (add_pos zero_lt_one (Real.exp_pos x)).ne'
  unfold primeError
  fun_prop (disch := first | exact pos | apply den)

private theorem analytic_slope {f : ℝ → ℝ} {a : ℝ} (h : AnalyticAt ℝ f a) :
    AnalyticAt ℝ (dslope f a) a := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

def curvature (c : ℝ) := dslope (dslope (primeError c 2) 1) 1

def tangentThree (c : ℝ) := dslope (primeError c 3) 1

theorem curvature_continuous (c : ℝ) : ContinuousAt (curvature c) 1 :=
  (analytic_slope (analytic_slope (prime_analytic c 2 (by norm_num)))).continuousAt

theorem tangent_continuous (c : ℝ) : ContinuousAt (tangentThree c) 1 :=
  (analytic_slope (prime_analytic c 3 (by norm_num))).continuousAt

/-- The Taylor identity holds even at the balance, since the divided difference
has its derivative value there. -/
theorem two_jet (c x : ℝ) : primeError c 2 x =
    -(1-x)*slopeTwo c + (1-x)^2*curvature c x := by
  have first := sub_smul_dslope (primeError c 2) 1 x
  have second := sub_smul_dslope (dslope (primeError c 2) 1) 1 x
  rw [dslope_same,(two_derivative c).deriv] at second
  rw [balanced,sub_zero] at first
  change (x-1)*dslope (primeError c 2) 1 x = _ at first
  change (x-1)*curvature c x = dslope (primeError c 2) 1 x - slopeTwo c at second
  rw [← first,show dslope (primeError c 2) 1 x = (x-1)*curvature c x + slopeTwo c
    from (eq_sub_iff_add_eq.mp second).symm]
  ring

theorem three_jet (c x : ℝ) : primeError c 3 x = errorThree c - (1-x)*tangentThree c x := by
  have first := sub_smul_dslope (primeError c 3) 1 x
  rw [three_at_one] at first
  change (x-1)*tangentThree c x = primeError c 3 x-errorThree c at first
  linarith only [first]

#print axioms two_jet
#print axioms curvature_continuous
#print axioms three_jet

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings
