import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings.Packet
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Extraction of the composite shell from the thermal remainder -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings

open MovingTime ScheduledOdds ModeCapacities PacketCalibration NormalizedTrace Filter
open scoped Topology

def relative (b : TraceTemperature) := boltzmann b.val 4 / boltzmann b.val 3

theorem relative_pos (b : TraceTemperature) : 0 < relative b := div_pos (boltzmann_pos _ _) (boltzmann_pos _ _)

theorem relative_power (b : TraceTemperature) : relative b = (3/4:ℝ)^b.val := by
  rw [relative,boltzmann,boltzmann,←Real.exp_sub,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/4),Real.log_div (by norm_num) (by norm_num)]
  have e₃ : energy 3 = Real.log 3 := by norm_num [energy]
  have e₄ : energy 4 = Real.log 4 := by norm_num [energy]
  rw [e₃,e₄]
  congr 1
  ring

theorem joined_scale (b : TraceTemperature) : scale b * relative b = (1/2 : ℝ)^b.val := by
  rw [scale_rpow,relative_power,←Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

theorem relative_decay : Tendsto (fun b => scale b / relative b) atTop (𝓝 0) := by
  have ratio (b : TraceTemperature) : scale b / relative b = (8/9:ℝ)^b.val := by
    rw [scale_rpow,relative_power,←Real.div_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [funext ratio]
  exact (tendsto_rpow_atTop_of_base_lt_one (8/9:ℝ) (by norm_num) (by norm_num)).comp cold

private abbrev label (k : ℕ) := (k+3).succPNat

private theorem error_bound (A : PacketReadout.Response) (t : Duration) (n : ℕ+) :
    |error A t n| ≤ 1 := by
  have nonneg : 0 ≤ PacketCalibration.population A t n := sq_nonneg _
  have high := ScheduledOdds.population_le_one A t n
  have pos := (boltzmann_pos t.val n).le
  have top := ordinary_le_one t n
  unfold error
  exact abs_le.mpr ⟨by linarith only [top,nonneg],by linarith only [pos,high]⟩

private def ratio (r : ℝ) (k : ℕ) := boltzmann r (label k) / boltzmann r 4

private theorem ratio_exp (r : ℝ) (k : ℕ) : ratio r k = Real.exp (-r*(energy (label k)-energy 4)) := by
  rw [ratio,boltzmann,boltzmann,←Real.exp_sub,mul_sub]

private theorem ratio_bound {r : ℝ} (hr : 2 ≤ r) (k : ℕ) : ratio r k ≤ ratio 2 k := by
  have up : energy 4 ≤ energy (label k) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 4 ≤ (k+3)+1 by omega)
  rw [ratio_exp,ratio_exp,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (sub_nonneg.mpr up)

private theorem ratio_decay {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun b : TraceTemperature => ratio b.val k) atTop (𝓝 0) := by
  have up : energy 4 < energy (label k) := by
    apply Real.log_lt_log (by norm_num)
    exact_mod_cast (show 4 < (k+3)+1 by omega)
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (cold.atTop_mul_const (sub_pos.mpr up))
  simpa only [ratio_exp,Function.comp_def,neg_mul] using h

private theorem summable_ratio : Summable (ratio 2) := by
  have s := Equiv.pnatEquivNat.symm.summable_iff.mpr ((summable_boltzmann_iff 2).mpr (by norm_num))
  exact ((summable_nat_add_iff 3).mpr s).div_const _

/-- Dividing the previous tail by the relative weight of four leaves exactly its
two-particle error. All heavier states disappear even with time-dependent populations. -/
theorem pair_from_tail {ι : Type*} {l : Filter ι} (s : ℂ) (b : ι → TraceTemperature)
    (coldPrep : Tendsto b l atTop) (t : ι → Duration) (near : Tendsto (fun i => (t i).val) l (𝓝 1)) :
    Tendsto (fun i => remainder (homogeneous s) (t i) (b i) / relative (b i)) l
      (𝓝 (errorFour (2*s.re))) := by
  classical
  let A := homogeneous s
  let f (i : ι) (k : ℕ) := ratio (b i).val k * error A (t i) (label k)
  let g (k : ℕ) := if k=0 then errorFour (2*s.re) else 0
  have bound (i : ι) (k : ℕ) : ‖f i k‖ ≤ ratio (b i).val k := by
    have positive : 0 < ratio (b i).val k := div_pos (boltzmann_pos _ _) (boltzmann_pos _ _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos positive]
    exact mul_le_of_le_one_right positive.le (error_bound _ _ _)
  have each (k : ℕ) : Tendsto (fun i => f i k) l (𝓝 (g k)) := by
    by_cases zero : k=0
    · subst k
      have same (i : ι) : f i 0 = error A (t i) 4 := by
        change (boltzmann (b i).val 4 / boltzmann (b i).val 4) * error A (t i) 4 = error A (t i) 4
        rw [div_self (boltzmann_pos _ _).ne',one_mul]
      simpa only [same,g,if_pos rfl] using pair_limit s t near
    · rw [show g k=0 from if_neg zero]
      exact squeeze_zero_norm (fun i => bound i k) ((ratio_decay zero).comp coldPrep)
  have dominated := ((cold.comp coldPrep).eventually_ge_atTop (2:ℝ)).mono
    (fun i hi k => (bound i k).trans (ratio_bound hi k))
  have result := tendsto_tsum_of_dominated_convergence summable_ratio each dominated
  have total : (∑' k, g k) = errorFour (2*s.re) := by simp [g]
  rw [total] at result
  apply result.congr
  intro i
  change (∑' k, (boltzmann (b i).val (label k)/boltzmann (b i).val 4) * error A (t i) (label k)) =
    ((∑' k, boltzmann (b i).val (label k) * error A (t i) (label k)) / boltzmann (b i).val 3) /
      (boltzmann (b i).val 4 / boltzmann (b i).val 3)
  rw [div_div_div_cancel_right₀ (boltzmann_pos (b i).val 3).ne',←tsum_div_const]
  exact tsum_congr (fun _ => by ring)

#print axioms pair_from_tail
#print axioms relative_decay

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings
