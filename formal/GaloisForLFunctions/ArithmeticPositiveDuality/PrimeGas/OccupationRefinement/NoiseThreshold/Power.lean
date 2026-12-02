import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Odds
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SurvivalClock.LinearClock

/-! # Nonnegative real exponents of contractive multiplicative squared amplitudes -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration
open scoped NNReal

def hasExponent (A : ℝ → ℂ) (a : ℝ) := ∀ x ∈ Shares, ReferenceDuration.weight A x=x^a

/-- Positive logarithmic attenuation is additive. Its nonnegativity determines its value
at every real duration from its value at duration one. -/
theorem contractive_iff_exponent {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) :
    contractive A ↔ ∃! a : ℝ, 0 ≤ a ∧ hasExponent A a := by
  constructor
  · intro bound
    let q (t : ℝ≥0) := ReferenceDuration.weight A (Real.exp (-(t:ℝ)))
    have inside (t : ℝ≥0) : Real.exp (-(t:ℝ))∈Shares :=
      ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.property)⟩
    have pos (t : ℝ≥0) : 0 < q t := weight_positive seq half (inside t)
    have unit : q 0=1 := by simpa only [q,NNReal.coe_zero,neg_zero,Real.exp_zero] using weight_one seq half
    have add (t r : ℝ≥0) : q (t+r)=q t*q r := by
      simp only [q,NNReal.coe_add,neg_add,Real.exp_add,weight_mul seq (inside t) (inside r)]
    let L : ℝ≥0 →+ ℝ := {
      toFun := fun t => -Real.log (q t)
      map_zero' := by rw [unit,Real.log_one,neg_zero]
      map_add' := fun t r => by rw [add,Real.log_mul (pos t).ne' (pos r).ne',neg_add] }
    have positive (t : ℝ≥0) : 0 ≤ L t := neg_nonneg.mpr (Real.log_nonpos (pos t).le (bound _ (inside t)))
    have power : hasExponent A (L 1) := by
      intro x hx
      let t : ℝ≥0 := ⟨-Real.log x,neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)⟩
      have hit : q t=ReferenceDuration.weight A x := by
        change ReferenceDuration.weight A (Real.exp (- -Real.log x))=_
        rw [neg_neg,Real.exp_log hx.1]
      have lin := SurvivalClock.linear_attenuation L positive t
      change -Real.log (q t)=(-Real.log x)*(L 1) at lin
      rw [hit] at lin
      rw [Real.rpow_def_of_pos hx.1,←Real.exp_log (weight_positive seq half hx)]
      congr 1
      linarith only [lin]
    refine ⟨L 1,⟨positive 1,power⟩,?_⟩
    intro a ha
    have hhalf : (1/2:ℝ)∈Shares := ⟨by norm_num,by norm_num⟩
    exact (Real.strictAnti_rpow_of_base_lt_one (by norm_num : 0 < (1/2:ℝ)) (by norm_num)).injective
      ((ha.2 _ hhalf).symm.trans (power _ hhalf))
  · rintro ⟨a,⟨nonneg,power⟩,_⟩ x hx
    rw [power x hx]
    exact Real.rpow_le_one hx.1.le hx.2 nonneg

#print axioms contractive_iff_exponent

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
