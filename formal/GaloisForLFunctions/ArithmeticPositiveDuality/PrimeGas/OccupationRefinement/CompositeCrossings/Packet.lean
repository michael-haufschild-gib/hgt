import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Crossings

/-! # The pair of identical prime-two particles at the balanced observation time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings

open ModeCapacities PacketCalibration PacketReadout ScheduledOdds NormalizedTrace MovingTime Filter
open scoped Topology

def unitTime : Duration := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩

def errorFour (c : ℝ) := 1/(2+(2:ℝ)^c)-1/4

/-- At time one the middle branch of the two-particle packet has multiplicity two. -/
theorem pair_reading (s : ℂ) :
    PacketCalibration.population (homogeneous s) unitTime 4 = 1/(2+(2:ℝ)^(2*s.re)) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let A := homogeneous s
  have ray := packet_reading A (emit_pos unitTime.property) (survive_pos unitTime.val) p 2
  have stay_half : survive unitTime.val p.val=1/2 := by simpa only [unitTime,p,Nat.cast_ofNat] using one_time p
  have odds : emit unitTime.val p.val/survive unitTime.val p.val=1 := by
    change (1-survive unitTime.val p.val)/survive unitTime.val p.val=1
    rw [stay_half]
    norm_num
  have tilt : W A 2 = (2:ℝ)^(2*s.re) := by
    rw [weight_from_action A (by norm_num : (0:ℝ)<2), power_action,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm]
  change stay A (emit unitTime.val) (survive unitTime.val) (SquareTest.rayState p 2) = _
  rw [ray,odds,W_one,row,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.choose_self,Nat.cast_one,Nat.cast_ofNat,
    W_one,one_pow,mul_one,tilt]
  congr 1
  ring

theorem pair_error (s : ℂ) : error (homogeneous s) unitTime 4 = errorFour (2*s.re) := by
  rw [error,pair_reading]
  have w := boltzmann_at_one (4 : ℕ+)
  change _ - boltzmann 1 4 = _
  rw [w]
  norm_num [errorFour]

theorem pair_limit {ι : Type*} {l : Filter ι} (s : ℂ) (t : ι → Duration)
    (near : Tendsto (fun j => (t j).val) l (𝓝 1)) :
    Tendsto (fun j => error (homogeneous s) (t j) 4) l (𝓝 (errorFour (2*s.re))) := by
  have inTime : Tendsto t l (𝓝 unitTime) := tendsto_subtype_rng.mpr near
  have ordinary : Continuous (fun u : Duration => boltzmann u.val 4) := by unfold boltzmann; fun_prop
  rw [← pair_error]
  exact ((population_continuous s 4).sub ordinary).continuousAt.tendsto.comp inTime

/-- Changing only the imaginary exponent leaves every normalized branch weight,
and hence every prepared no-emission reading, unchanged. -/
theorem reading_congr {s z : ℂ} (same : s.re=z.re) (t : Duration) (b : TraceTemperature) :
    ScheduledOdds.thermalReading (homogeneous s) t b ↔ ScheduledOdds.thermalReading (homogeneous z) t b := by
  have weight (x : ℝ) : ReferenceDuration.weight (homogeneous s).val x = ReferenceDuration.weight (homogeneous z).val x := by
    change ‖Complex.exp (s*(Real.log x : ℂ))‖^2 = ‖Complex.exp (z*(Real.log x : ℂ))‖^2
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,same]
  have odds (x : ℝ) : W (homogeneous s) x = W (homogeneous z) x := by simp only [W,weight]
  have pop (n : ℕ+) : PacketCalibration.population (homogeneous s) t n =
      PacketCalibration.population (homogeneous z) t n := by
    simp only [PacketCalibration.population,stay,device_probability _ (emit_pos t.property) (survive_pos t.val),
      mass_sum _ (emit_pos t.property) (survive_pos t.val),odds]
  rw [reading_iff_zero, reading_iff_zero, (discrepancy_series (homogeneous s) t b).2,
    (discrepancy_series (homogeneous z) t b).2]
  simp only [pop]

#print axioms pair_reading
#print axioms pair_limit
#print axioms reading_congr

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CompositeCrossings
