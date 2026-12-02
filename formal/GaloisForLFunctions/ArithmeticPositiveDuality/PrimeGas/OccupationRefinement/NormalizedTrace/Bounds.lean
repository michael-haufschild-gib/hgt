import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Population
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights

/-! # Bounds on complete survival for every input and for individual primes -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open Finset ModeCapacities NormalizedTime BoundedDuality

/-- Below exponent one, raising all branch weights to that exponent gives total mass at least one. -/
theorem population_le_power {a : ℝ} (ha : a ≤ 1) (t : TraceTime) (n : ℕ+) :
    population a t n ≤ boltzmann (t.val*a) n := by
  let s : ℂ := ((a/2:ℝ):ℂ)
  have exponent : 2*s.re=a := by change 2*(a/2)=a; ring
  let u := emit t.val
  let v := survive t.val
  have hu : positive u := emit_pos (duration t).property
  have hv : positive v := survive_pos t.val
  have total := atom_sum hu hv n
  have large : 1 ≤ LossChannel.mass (raw s t.val) n := by
    rw [raw,column_moment s hu hv,exponent,←total]
    apply sum_le_sum
    intro i _
    have bounded : atom u v n i ≤ 1 := total ▸ single_le_sum
      (fun j _ => (atom_pos hu hv n j).le) (mem_univ i)
    exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge (atom_pos hu hv n i) bounded ha)
  have numerator : ‖raw s t.val 1 n‖^2 = boltzmann (t.val*a) n := by
    calc
      _ = (branch u v (1:ℕ+).val n.val)^(2*s.re) := kernel_norm s hu hv 1 n
      _ = (boltzmann t.val n)^a := by
        rw [exponent]
        exact congrArg (fun x : ℝ => x^a) (vacuum_probability t.val n)
      _ = _ := boltzmann_power _ _ _
  rw [←exponent,←calibrated_population,calibrated,gained_probability (calibrated_isometric s (duration t)),one_mul]
  change ‖raw s t.val 1 n‖^2 / LossChannel.mass (raw s t.val) n ≤ _
  rw [numerator,exponent]
  exact div_le_self (boltzmann_pos _ n).le large

/-- On a prime input, no binomial multiplicities can hide its contribution to the trace. -/
theorem prime_lower (a : ℝ) (t : TraceTime) (p : Nat.Primes) :
    boltzmann (t.val*max a 0) (singlePrime p) / 2 ≤ population a t (singlePrime p) := by
  let s : ℂ := ((a/2:ℝ):ℂ)
  have exponent : 2*s.re=a := by change 2*(a/2)=a; ring
  have read : population a t (singlePrime p) = 1/(1+(odds p t.val)^a) := by
    rw [←exponent,←calibrated_population]
    exact survival_eq s p (duration t) (calibrated_isometric s (duration t))
  let v := survive t.val p.val
  have pos : 0<v := survive_pos t.val p
  have small : v ≤ 1 := (sub_pos.mp (show 0 < 1-v from emit_pos (duration t).property p)).le
  have ratio : odds p t.val ≤ v⁻¹ := by
    change (1-v)/v ≤ v⁻¹
    rw [←one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ pos.le) pos.le
  let m := max a 0
  have hm : 0 ≤ m := le_max_right _ _
  have positive := Real.rpow_pos_of_pos pos m
  have oddsBound : (odds p t.val)^a ≤ (v^m)⁻¹ := calc
    _ ≤ (odds p t.val)^m := Real.rpow_le_rpow_of_exponent_le (odds_gt_one t p).le (le_max_left _ _)
    _ ≤ (v⁻¹)^m := Real.rpow_le_rpow (odds_pos p (duration t)).le ratio hm
    _ = _ := Real.inv_rpow pos.le _
  have smallPower := Real.rpow_le_one pos.le small hm
  have denom : 0 < 1+(odds p t.val)^a :=
    add_pos zero_lt_one (Real.rpow_pos_of_pos (odds_pos p (duration t)) a)
  rw [←boltzmann_power,read]
  change v^m/2 ≤ 1/(1+(odds p t.val)^a)
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) denom).mpr
  have product := mul_le_mul_of_nonneg_left oddsBound positive.le
  rw [mul_inv_cancel₀ positive.ne'] at product
  rw [mul_add,mul_one,one_mul]
  exact (add_le_add smallPower product).trans_eq (by norm_num)

#print axioms population_le_power
#print axioms prime_lower

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
