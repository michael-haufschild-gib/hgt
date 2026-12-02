import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations.Weights

/-! # A uniform summable bound on the contribution of every state above three -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations

open Filter ModeCapacities PacketReadout PacketCalibration NormalizedTrace MovingTime
open scoped Topology

theorem error_norm (A : Response) (t : Duration) (n : ℕ+) : ‖error A t n‖ ≤ 1 := by
  have nonneg : 0 ≤ PacketCalibration.population A t n := sq_nonneg _
  have high := ScheduledOdds.population_le_one A t n
  have pos := (boltzmann_pos t.val n).le
  have top := ordinary_le_one t n
  rw [Real.norm_eq_abs,error]
  exact abs_le.mpr ⟨by linarith only [top,nonneg],by linarith only [pos,high]⟩

def major (b : TraceTemperature) (k : ℕ) := (fraction 3 k)^b.val * (label k).val

def envelope (b : TraceTemperature) := ∑' k, major b k

private theorem summable_ref : Summable (fun k => 27*boltzmann 2 (label k)) := by
  have s := Equiv.pnatEquivNat.symm.summable_iff.mpr ((summable_boltzmann_iff 2).mpr (by norm_num))
  exact ((summable_nat_add_iff 3).mpr s).mul_left _

private theorem major_bound (b : TraceTemperature) (hb : 3≤b.val) (k : ℕ) :
    major b k ≤ 27*boltzmann 2 (label k) := by
  let n := (label k).val
  have hn : (0:ℝ)<n := Nat.cast_pos.mpr (label k).pos
  have le := Real.rpow_le_rpow_of_exponent_ge (base_pos 3 (by norm_num) k) (below_one (p := 3) (by norm_num) k).le hb
  calc
    _ ≤ (fraction 3 k)^(3:ℝ) * (n:ℝ) := mul_le_mul_of_nonneg_right le hn.le
    _ = _ := by
      rw [show (2:ℝ)=1+1 by norm_num,boltzmann_add,boltzmann_at_one]
      change (3/(n:ℝ))^(3:ℝ)*n=27*((1/(n:ℝ))*(1/(n:ℝ)))
      rw [Real.rpow_ofNat]
      field_simp [hn.ne']
      ring

theorem major_nonneg (b : TraceTemperature) (k : ℕ) : 0 ≤ major b k :=
  mul_nonneg (Real.rpow_nonneg (base_pos 3 (by norm_num) k).le _) (Nat.cast_nonneg _)

theorem summable_major (b : TraceTemperature) (hb : 3≤b.val) : Summable (major b) :=
  Summable.of_nonneg_of_le (major_nonneg b) (major_bound b hb) summable_ref

theorem envelope_nonneg (b : TraceTemperature) : 0 ≤ envelope b := tsum_nonneg (major_nonneg b)

/-- All time-dependent terms above three are bounded by a single function that
vanishes as the inverse temperature grows. -/
theorem envelope_vanishes : Tendsto envelope atTop (𝓝 0) := by
  have each (k : ℕ) : Tendsto (fun b : TraceTemperature => major b k) atTop (𝓝 (0:ℝ)) := by
    have positive := base_pos 3 (by norm_num) k
    have h := (tendsto_rpow_atTop_of_base_lt_one (fraction 3 k) (by linarith only [positive])
      (below_one (by norm_num) k)).comp cold
    simpa only [major,Function.comp_def,zero_mul] using h.mul_const ((label k).val:ℝ)
  have bound := (cold.eventually_ge_atTop (3:ℝ)).mono (fun b h k =>
    (Real.norm_of_nonneg (major_nonneg b k)).trans_le (major_bound b h k))
  change Tendsto (fun b => ∑' k, major b k) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence summable_ref each bound

/-- Terms before and after differencing share the same summable bound. -/
theorem term_norm (A : Response) (t : Duration) (b : TraceTemperature) (k : ℕ) :
    ‖(fraction 3 k)^b.val * error A t (label k)‖ ≤ major b k := by
  have pos := Real.rpow_pos_of_pos (base_pos 3 (by norm_num) k) b.val
  rw [norm_mul,Real.norm_of_nonneg pos.le]
  exact mul_le_mul_of_nonneg_left ((error_norm _ _ _).trans (by exact_mod_cast (label k).property)) pos.le

theorem difference_norm (A : Response) (t : Duration) (b : TraceTemperature) (h : Duration) (k : ℕ) :
    ‖(fraction 3 k)^b.val * multiplier h k * error A t (label k)‖ ≤ major b k := by
  have pos := Real.rpow_pos_of_pos (base_pos 3 (by norm_num) k) b.val
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg pos.le (multiplier_nonneg h k))]
  exact (mul_le_of_le_one_right (mul_nonneg pos.le (multiplier_nonneg h k)) (error_norm A t _)).trans
    (mul_le_mul_of_nonneg_left (multiplier_le h k) pos.le)

#print axioms envelope_vanishes

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations
