import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Monotonicity
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Power

/-! # Uniform half-step error strictly below one half forces a nonnegative power law -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open Filter UniversalResponse ReferenceDuration
open scoped Topology

/-- Repeating any amplified share would give a true survival fraction tending to one
and a measured population tending to zero. -/
theorem contractive_of_uniform {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (test : uniformError A) :
    contractive A := by
  obtain ⟨ε,nonneg,small,errors⟩ := test
  intro y hy
  rcases hy.2.lt_or_eq with inside|unit
  · by_contra! amplified
    let b := ReferenceDuration.weight A y
    let v (n : ℕ) := 1/(1+y^n)
    let q (n : ℕ) := 1/(1+b^n)
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ylim := tendsto_pow_atTop_nhds_zero_of_lt_one hy.1.le inside
    have vlim : Tendsto v atTop (𝓝 1) := by
      simpa only [v,Pi.div_def,Pi.add_def,add_zero,div_one] using
        one.div (one.add ylim) (by norm_num : (1:ℝ)+0≠0)
    have big := (tendsto_pow_atTop_atTop_of_one_lt amplified).atTop_add one
    have qlim : Tendsto q atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => 1/(1+(ReferenceDuration.weight A y)^n)) atTop (𝓝 0)
      simpa only [Function.comp_def,one_div,add_comm (1:ℝ)] using tendsto_inv_atTop_zero.comp big
    have defect (n : ℕ) : v n-q n ≤ 2*ε := by
      have read : population A (v n)=q n := (odds_reading seq half (pow_share hy n)).trans
        (congrArg (fun z : ℝ => 1/(1+z)) (weight_pow seq half hy n))
      have bound := population_stability seq half nonneg errors (v n) (split_interior (pow_pos hy.1 n))
      rw [read] at bound
      linarith only [(abs_le.mp bound).1]
    have limit := le_of_tendsto' (vlim.sub qlim) defect
    linarith only [limit,small]
  · rw [unit,weight_one seq half]

theorem uniform_iff_contractive {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) :
    uniformError A ↔ contractive A :=
  ⟨contractive_of_uniform seq half,uniform_of_contractive seq half⟩

theorem uniform_iff_exponent {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) :
    uniformError A ↔ ∃! a : ℝ, 0 ≤ a ∧ hasExponent A a :=
  (uniform_iff_contractive seq half).trans (contractive_iff_exponent seq half)

#print axioms uniform_iff_contractive
#print axioms uniform_iff_exponent

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
