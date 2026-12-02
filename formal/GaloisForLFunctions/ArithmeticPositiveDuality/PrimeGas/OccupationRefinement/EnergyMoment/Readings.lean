import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment.Operator
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations.Readings

/-! # Removing state two from the energy and weight readings at one temperature -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment

open Filter ModeCapacities PacketReadout PacketCalibration NormalizedTrace MovingTime ScheduledOdds
open TwoPreparations
open scoped Topology

/-- Difference between the measured surviving energy and the ordinary energy. -/
def bias (A : Response) (t : Duration) (b : TraceTemperature) :=
  (ContinuousLinearMap.opTrace (energyOperator A t b)).re + (deriv riemannZeta ((later b t).val : ℂ)).re

/-- Agreement of the real energy readings is equivalent to equality of the full operator trace. -/
theorem bias_zero_iff (A : Response) (t : Duration) (b : TraceTemperature) :
    bias A t b = 0 ↔ ContinuousLinearMap.opTrace (energyOperator A t b) =
      -deriv riemannZeta ((b.val+t.val : ℝ) : ℂ) := by
  unfold bias
  change _ + (deriv riemannZeta ((later b t).val : ℂ)).re = 0 ↔
    _ = -deriv riemannZeta ((later b t).val : ℂ)
  rw [(energy_trace A t b).2.2,(zeta_derivative (later b t)).deriv,neg_neg,
    Complex.neg_re,Complex.ofReal_re,Complex.ofReal_re,←sub_eq_add_neg,sub_eq_zero]
  exact Complex.ofReal_inj.symm

def spacing := energy 3 - energy 2

theorem spacing_pos : 0 < spacing := by
  apply sub_pos.mpr
  apply Real.log_lt_log <;> norm_num

private theorem energy_later (b : TraceTemperature) (t : Duration) (n : ℕ+) :
    energyWeight (later b t) n = energyWeight b n * boltzmann t.val n := by
  change energy n * boltzmann (b.val+t.val) n = _
  rw [boltzmann_add,energyWeight,mul_assoc]

/-- Both measured differences are absolutely convergent sums of the same population errors. -/
private theorem moments (A : Response) (t : Duration) (b : TraceTemperature) :
    HasSum (fun n => energyWeight b n * error A t n) (bias A t b) ∧
    HasSum (fun n => boltzmann b.val n * error A t n) (discrepancy A t b) := by
  have ordinary := (summable_energyWeight (later b t)).hasSum
  have energySum := (summable_selected A t b).hasSum.sub ordinary
  have ordinaryMass : Summable (fun n => boltzmann b.val n * boltzmann t.val n) := by
    simpa only [←boltzmann_add] using (summable_boltzmann_iff (b.val+t.val)).mpr
      (b.property.trans (lt_add_of_pos_right _ t.property))
  have massSum := (prepared_summable A t b).hasSum.sub ordinaryMass.hasSum
  constructor
  · rw [bias,(energy_trace A t b).2.2,(zeta_derivative (later b t)).deriv,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_re,←sub_eq_add_neg]
    exact energySum.congr_fun fun n => by
      change energyWeight b n * error A t n = energyWeight b n * population A t n - energyWeight (later b t) n
      rw [energy_later,error,mul_sub]
  · rw [(discrepancy_series A t b).2]
    exact massSum.congr_fun fun n => mul_sub _ _ _

/-- Centered energy in units of the Gibbs weight of state three. -/
def centered (A : Response) (t : Duration) (b : TraceTemperature) :=
  (bias A t b - energy 2 * discrepancy A t b) / boltzmann b.val 3

private def contribution (A : Response) (t : Duration) (b : TraceTemperature) (n : ℕ+) :=
  (energy n-energy 2) * (boltzmann b.val n/boltzmann b.val 3) * error A t n

private theorem centered_series (A : Response) (t : Duration) (b : TraceTemperature) :
    centered A t b = spacing * error A t 3 +
      ∑' k, contribution A t b (TwoPreparations.label k) := by
  obtain ⟨hm,hd⟩ := moments A t b
  have sum := (hm.sub (hd.mul_left (energy 2))).div_const (boltzmann b.val 3)
  have coefficient : HasSum (contribution A t b) (centered A t b) := sum.congr_fun fun n => by
    change contribution A t b n = (energyWeight b n * error A t n - energy 2 * (boltzmann b.val n * error A t n)) /
      boltzmann b.val 3
    unfold energyWeight contribution
    ring
  let e := Equiv.pnatEquivNat.symm
  have natSum := e.hasSum_iff.mpr coefficient
  rw [←natSum.tsum_eq,←natSum.summable.sum_add_tsum_nat_add 3,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change (contribution A t b 1 + contribution A t b 2 + contribution A t b 3) + _ = _
  have vacuum : error A t 1 = 0 := sub_eq_zero.mpr (vacuum_one A t)
  simp only [contribution,vacuum,mul_zero,sub_self,zero_mul,zero_add,div_self (boltzmann_pos b.val 3).ne',
    mul_one,spacing]
  rfl

private theorem log_bound (k : ℕ) :
    ‖energy (TwoPreparations.label k)-energy 2‖ ≤ (TwoPreparations.label k).val := by
  let n := TwoPreparations.label k
  have low : energy 2 ≤ energy n := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 2 ≤ (k+3)+1 by omega)
  have upper := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr n.pos : (0:ℝ)<n.val)
  have pos : 0 ≤ energy 2 := Real.log_nonneg (by norm_num)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr low)]
  change energy n - energy 2 ≤ (n.val:ℝ)
  change energy n ≤ (n.val:ℝ)-1 at upper
  linarith only [upper,pos]

/-- Uniform energy error for every instrument and every observation time. -/
theorem centered_bound (A : Response) (t : Duration) (b : TraceTemperature) (hb : 3≤b.val) :
    |centered A t b - spacing * error A t 3| ≤ envelope b := by
  let f := fun k => contribution A t b (TwoPreparations.label k)
  have bound (k : ℕ) : ‖f k‖ ≤ major b k := by
    let n := TwoPreparations.label k
    have positive := Real.rpow_pos_of_pos (base_pos 3 (by norm_num) k) b.val
    have ratio : boltzmann b.val n / boltzmann b.val 3 = (fraction 3 k)^b.val :=
      weight_ratio b.val 3 n
    change ‖(energy n-energy 2) * (boltzmann b.val n / boltzmann b.val 3) * error A t n‖ ≤ _
    rw [ratio,norm_mul,norm_mul,Real.norm_of_nonneg positive.le]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) positive.le) (error_norm _ _ _)).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (log_bound k) positive.le
  have majorSum := summable_major b hb
  have sum := majorSum.of_norm_bounded bound
  rw [centered_series,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm sum.norm).trans (sum.norm.tsum_le_tsum bound majorSum)

/-- On the line the measured energy equals the negative zeta derivative at every temperature and time. -/
theorem critical_bias (s : ℂ) (line : s.re = 1/2) (t : Duration) (b : TraceTemperature) :
    bias (homogeneous s) t b = 0 := by
  have pop := born_population _ ((homogeneous_born_iff s).mpr line) t
  rw [←(moments _ t b).1.tsum_eq]
  simp only [error,pop,sub_self,mul_zero,tsum_zero]

#print axioms bias_zero_iff
#print axioms centered_bound
#print axioms critical_bias

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyMoment
