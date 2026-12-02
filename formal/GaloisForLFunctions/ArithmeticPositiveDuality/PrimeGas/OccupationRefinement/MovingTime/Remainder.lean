import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Continuity

/-! # A uniform bound on all thermal contributions after states two and three -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime

open ModeCapacities PacketReadout PacketCalibration NormalizedTrace ScheduledOdds Filter
open scoped Topology

def error (A : Response) (t : Duration) (n : ℕ+) :=
  PacketCalibration.population A t n - boltzmann t.val n

private theorem error_bound (A : Response) (t : Duration) (n : ℕ+) : |error A t n| ≤ 1 := by
  have pos : 0 ≤ PacketCalibration.population A t n := sq_nonneg _
  have bounded := ScheduledOdds.population_le_one A t n
  have ordinary := ordinary_le_one t n
  have nonneg := (boltzmann_pos t.val n).le
  unfold error
  exact abs_le.mpr ⟨by linarith only [pos,ordinary], by linarith only [bounded,nonneg]⟩

private abbrev label := Equiv.pnatEquivNat.symm

private def term (A : Response) (t : Duration) (b : TraceTemperature) (k : ℕ) :=
  boltzmann b.val (label k) * error A t (label k)

private theorem term_sum (A : Response) (t : Duration) (b : TraceTemperature) :
    Summable (term A t b) ∧ discrepancy A t b = ∑' k, term A t b k := by
  have second : Summable fun n => boltzmann b.val n * boltzmann t.val n := by
    simpa only [← boltzmann_add] using (summable_boltzmann_iff _).mpr
      (b.property.trans (lt_add_of_pos_right _ t.property))
  have first := prepared_summable A t b
  have total := first.sub second
  constructor
  · change Summable (fun k => boltzmann b.val (label k) *
      (PacketCalibration.population A t (label k) - boltzmann t.val (label k)))
    simp only [mul_sub]
    exact label.summable_iff.mpr total
  · rw [(discrepancy_series A t b).2, ← first.tsum_sub second]
    exact (label.tsum_eq (fun n => boltzmann b.val n * PacketCalibration.population A t n -
      boltzmann b.val n * boltzmann t.val n)).symm.trans (tsum_congr fun _ => (mul_sub _ _ _).symm)

/-- Gibbs weight of the state immediately above the balanced prime, relative to state two. -/
def scale (b : TraceTemperature) := boltzmann b.val 3 / boltzmann b.val 2

theorem scale_pos (b : TraceTemperature) : 0 < scale b := div_pos (boltzmann_pos _ _) (boltzmann_pos _ _)

private theorem gap23 : 0 < energy 3 - energy 2 := by
  apply sub_pos.mpr
  apply Real.log_lt_log <;> norm_num

private theorem gap34 : 0 < energy 4 - energy 3 := by
  apply sub_pos.mpr
  apply Real.log_lt_log <;> norm_num

theorem cold : Tendsto (fun b : TraceTemperature => b.val) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  let b : TraceTemperature := ⟨max 2 x, lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)⟩
  exact eventually_atTop.mpr ⟨b,fun _ h => (le_max_right 2 x).trans h⟩

private theorem exp_decay {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (grows : Tendsto f l atTop) {d : ℝ} (pos : 0 < d) :
    Tendsto (fun x => Real.exp (-(f x)*d)) l (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (grows.atTop_mul_const pos)
  simpa only [Function.comp_def,neg_mul] using h

theorem scale_formula (b : TraceTemperature) : scale b = Real.exp (-b.val*(energy 3-energy 2)) := by
  rw [scale,boltzmann,boltzmann,← Real.exp_sub,mul_sub]

theorem scale_rpow (b : TraceTemperature) : scale b = (2/3 : ℝ)^b.val := by
  rw [scale_formula, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2/3),
    Real.log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
  have e₂ : energy 2 = Real.log 2 := by norm_num [energy]
  have e₃ : energy 3 = Real.log 3 := by norm_num [energy]
  rw [e₂,e₃]
  congr 1
  ring

theorem scale_vanishes : Tendsto scale atTop (𝓝 0) := by
  rw [funext scale_formula]
  exact exp_decay cold gap23

/-- Contribution of the integer states from four upwards, in units of the Gibbs weight of three. -/
def remainder (A : Response) (t : Duration) (b : TraceTemperature) :=
  (∑' k : ℕ, term A t b (k+3)) / boltzmann b.val 3

theorem scaled_discrepancy (A : Response) (t : Duration) (b : TraceTemperature) :
    discrepancy A t b / boltzmann b.val 3 =
      error A t 2 / scale b + error A t 3 + remainder A t b := by
  obtain ⟨sum,eqn⟩ := term_sum A t b
  rw [eqn, ← sum.sum_add_tsum_nat_add 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have vacuum : error A t 1 = 0 := sub_eq_zero.mpr (vacuum_one A t)
  change ((boltzmann b.val 1 * error A t 1 + boltzmann b.val 2 * error A t 2 +
    boltzmann b.val 3 * error A t 3) + _) / _ = _
  rw [vacuum,mul_zero,zero_add,scale,remainder]
  field_simp [(boltzmann_pos b.val 2).ne', (boltzmann_pos b.val 3).ne']

private def tailWeight (k : ℕ) := boltzmann 2 (label (k+3))

private theorem tail_summable : Summable tailWeight := by
  have s := label.summable_iff.mpr ((summable_boltzmann_iff 2).mpr (by norm_num))
  exact (summable_nat_add_iff 3).mpr s

private theorem coefficient_bound (b : TraceTemperature) (hb : 2 ≤ b.val) (k : ℕ) :
    boltzmann b.val (label (k+3)) / boltzmann b.val 3 ≤
      (Real.exp (-(b.val-2)*(energy 4-energy 3)) / boltzmann 2 3) * tailWeight k := by
  let n := label (k+3)
  have energy_le : energy 4 ≤ energy n := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show (4:ℕ) ≤ (k+3)+1 by omega)
  have exponents : -(b.val-2)*(energy n-energy 3) ≤ -(b.val-2)*(energy 4-energy 3) :=
    mul_le_mul_of_nonpos_left (sub_le_sub_right energy_le _) (neg_nonpos.mpr (sub_nonneg.mpr hb))
  change Real.exp (-b.val*energy n) / Real.exp (-b.val*energy 3) ≤
    Real.exp (_)/Real.exp (-2*energy 3)*Real.exp (-2*energy n)
  rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [exponents]

/-- Uniformity over time also allows the observation time to vary arbitrarily with temperature. -/
theorem remainder_along {ι : Type*} {l : Filter ι} (A : Response) (β : ι → TraceTemperature)
    (grows : Tendsto β l atTop) (t : ι → Duration) :
    Tendsto (fun x => remainder A (t x) (β x)) l (𝓝 0) := by
  let C := (∑' k, tailWeight k) / boltzmann 2 3
  let u (b : TraceTemperature) := Real.exp (-(b.val-2)*(energy 4-energy 3))
  have decay : Tendsto u atTop (𝓝 0) := by
    apply exp_decay _ gap34
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2:ℝ) cold
  have uniform (b : TraceTemperature) (t : Duration) (hb : 2 ≤ b.val) :
      ‖remainder A t b‖ ≤ u b * C := by
    let v (k : ℕ) := term A t b (k+3) / boltzmann b.val 3
    have sv : Summable v := ((summable_nat_add_iff 3).mpr (term_sum A t b).1).div_const _
    have each (k : ℕ) : ‖v k‖ ≤ (u b / boltzmann 2 3) * tailWeight k := by
      change ‖(boltzmann b.val _ * error A t _) / boltzmann b.val 3‖ ≤ _
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (boltzmann_pos _ _),abs_of_pos (boltzmann_pos _ _)]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (boltzmann_pos _ _).le (error_bound _ _ _))
        (boltzmann_pos _ _).le).trans (coefficient_bound b hb k)
    have eqn : remainder A t b = ∑' k, v k := (tsum_div_const).symm
    rw [eqn]
    calc
      _ ≤ ∑' k, ‖v k‖ := norm_tsum_le_tsum_norm sv.norm
      _ ≤ ∑' k, (u b / boltzmann 2 3) * tailWeight k :=
        sv.norm.tsum_le_tsum each (tail_summable.mul_left _)
      _ = _ := by rw [tsum_mul_left]; dsimp only [C]; ring
  have bound := ((cold.comp grows).eventually_ge_atTop (2:ℝ)).mono
    (fun j hj => uniform (β j) (t j) hj)
  exact squeeze_zero_norm' bound (by simpa only [zero_mul,Function.comp_def] using (decay.comp grows).mul_const C)

#print axioms scaled_discrepancy
#print axioms remainder_along

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime
