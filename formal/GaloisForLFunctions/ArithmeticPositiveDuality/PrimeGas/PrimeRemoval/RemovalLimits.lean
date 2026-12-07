import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CriticalEnergy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.OccupationMass

/-! # Limiting probability of removing a prime at a finite energy cutoff -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology _root_.RHTower.PrimeCoShift

/-- At and below the critical real part the limiting divisibility probabilities are the
ordinary integer densities. Above it they are the Gibbs probabilities. -/
theorem removal_limit (s : ℂ) (d : ℕ+) :
    Tendsto (fun N => ‖primeCoShift d (packet s N)‖^2) atTop
      (𝓝 (min (((d:ℕ):ℝ))⁻¹ (‖heat s d‖^2))) := by
  let t := -2*s.re
  have dp : 0 < ((d:ℕ):ℝ) := by exact_mod_cast d.pos
  have d1 : 1 ≤ ((d:ℕ):ℝ) := by exact_mod_cast d.pos
  have hpow : 0 < ((d:ℕ):ℝ)^t := Real.rpow_pos_of_pos dp _
  have repr : (fun N => ‖primeCoShift d (packet s N)‖^2) =ᶠ[atTop]
      fun N => ((d:ℕ):ℝ)^t * (mass t N / mass t (N/(d:ℕ)))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [removed_sq s d hN,heat_factor_sq,inv_div]
  rw [heat_factor_sq]
  by_cases ht : t < -1
  · have bound := Real.rpow_le_rpow_of_exponent_le d1 ht.le
    rw [Real.rpow_neg_one] at bound
    rw [min_eq_right bound]
    have lim := ((cutoff_ratio_summable ht d.pos).inv₀ one_ne_zero).const_mul (((d:ℕ):ℝ)^t)
    simp only [inv_one,mul_one] at lim
    exact lim.congr' repr.symm
  · have bound := Real.rpow_le_rpow_of_exponent_le d1 (le_of_not_gt ht)
    rw [Real.rpow_neg_one] at bound
    rw [min_eq_left bound]
    have lim := ((cutoff_ratio (le_of_not_gt ht) d.pos).inv₀ (mul_pos dp hpow).ne').const_mul (((d:ℕ):ℝ)^t)
    rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hpow.ne',one_mul] at lim
    exact lim.congr' repr.symm

/-- The residual probability for the predicted eigenvalue has a sharp turn at one half. -/
theorem error_limit (s : ℂ) (d : ℕ+) :
    Tendsto (fun N => ‖errorWave s d N‖^2) atTop
      (𝓝 (max (‖heat s d‖^2 - ((d:ℕ):ℝ)⁻¹) 0)) := by
  have lim := (removal_limit s d).const_sub (‖heat s d‖^2)
  have eqn (a b : ℝ) : a - min b a = max (a-b) 0 := by
    rcases le_total b a with h | h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h,sub_self,max_eq_right (sub_nonpos.mpr h)]
  rw [eqn] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  linarith only [removed_add_error s d hN]

private theorem vacuum_limit_iff (s : ℂ) :
    Tendsto (fun N => ‖packet s N 1‖^2) atTop (𝓝 0) ↔ s.re ≤ 1/2 := by
  have eqn : (fun N => ‖packet s N 1‖^2) =ᶠ[atTop] fun N => (mass (-2*s.re) N)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with N hN using vacuum_sq s hN
  constructor
  · intro h
    by_contra! above
    have hs := (summable_power_iff (-2*s.re)).mpr (by linarith only [above])
    have pos := (power_pos (-2*s.re) 0).trans_le (hs.le_tsum 0 fun i _ => (power_pos _ i).le)
    have m : Tendsto (mass (-2*s.re)) atTop (𝓝 (∑' n, power (-2*s.re) n)) := hs.hasSum.tendsto_sum_nat
    exact (inv_ne_zero pos.ne') (tendsto_nhds_unique (m.inv₀ pos.ne') (h.congr' eqn))
  · intro low
    exact (mass_diverges (by linarith only [low] : -1 ≤ -2*s.re)).inv_tendsto_atTop.congr' eqn.symm

/-- One co-shift has vanishing error on heat cutoffs with vanishing vacuum probability
exactly on the isometry line. Any single prime, or composite above one, suffices. -/
theorem vacuum_and_removal_iff (s : ℂ) {d : ℕ+} (hd : 1 < d) :
    (Tendsto (fun N => ‖packet s N 1‖^2) atTop (𝓝 0) ∧
      Tendsto (fun N => ‖errorWave s d N‖^2) atTop (𝓝 0)) ↔ s.re=1/2 := by
  have dp : 1 < ((d:ℕ):ℝ) := by exact_mod_cast (show 1 < (d:ℕ) from hd)
  rw [vacuum_limit_iff]
  constructor
  · rintro ⟨low,h⟩
    apply low.antisymm
    by_contra! strict
    have ex : -1 < -2*s.re := by linarith only [strict]
    have lt := Real.rpow_lt_rpow_of_exponent_lt dp ex
    rw [Real.rpow_neg_one,←heat_factor_sq] at lt
    have lim := error_limit s d
    rw [max_eq_left (sub_nonneg.mpr lt.le)] at lim
    exact (sub_pos.mpr lt).ne' (tendsto_nhds_unique lim h)
  · intro line
    refine ⟨line.le,?_⟩
    have lim := error_limit s d
    simpa only [heat_factor_sq,line,show -2*(1/2:ℝ) = -1 by norm_num,
      Real.rpow_neg_one,sub_self,max_self] using lim

#print axioms removal_limit
#print axioms error_limit
#print axioms vacuum_and_removal_iff
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
