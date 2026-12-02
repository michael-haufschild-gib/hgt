import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.ColdDiscrepancy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.Gauge
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.ZetaInterval

/-! # The first cold trace discrepancy selects the critical line at any observation time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open ModeCapacities PacketReadout PacketCalibration NormalizedTrace Filter
open scoped Topology

private theorem power_atom (s : ℂ) (x : ℝ) :
    ReferenceDuration.weight (homogeneous s).val x = Real.exp ((2*s.re)*Real.log x) := by
  change ‖Complex.exp (s * (Real.log x : ℂ))‖^2 = _
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    sq, ← Real.exp_add]
  congr 1
  ring

/-- A complex power multiplies every log odds by twice its real exponent. -/
theorem power_action (s : ℂ) (e : ℝ) : logAction (homogeneous s) e = (2*s.re)*e := by
  have weight (x : ℝ) (hx : 0 < x) : W (homogeneous s) x = Real.exp ((2*s.re)*Real.log x) := by
    have den := add_pos zero_lt_one hx
    change ReferenceDuration.weight (homogeneous s).val (x/(1+x)) /
      ReferenceDuration.weight (homogeneous s).val (1/(1+x)) = _
    rw [power_atom,power_atom,← Real.exp_sub,← mul_sub,← Real.log_div (div_pos hx den).ne' (one_div_pos.mpr den).ne',
      div_div_div_cancel_right₀ den.ne', div_one]
  rw [action_apply, weight _ (Real.exp_pos _), Real.log_exp, Real.log_exp]

/-- The balanced single-particle split is the only one blind to a noncritical homogeneous exponent. -/
theorem prime_matches_iff (s : ℂ) (p : Nat.Primes) (t : Duration) :
    reading (homogeneous s) p t = survive t.val p.val ↔ s.re = 1/2 ∨ logOdds p t = 0 := by
  rw [reading_iff_fixed, power_action]
  constructor
  · intro eqn
    by_cases zero : logOdds p t = 0
    · exact Or.inr zero
    · have slope : 2*s.re = 1 := mul_right_cancel₀ zero (eqn.trans (one_mul _).symm)
      exact Or.inl (by linarith only [slope])
  · rintro (half | zero)
    · rw [half, show (2 : ℝ)*(1/2) = 1 by norm_num, one_mul]
    · rw [zero, mul_zero]

private def two : Nat.Primes := ⟨2, Nat.prime_two⟩
private def three : Nat.Primes := ⟨3, Nat.prime_three⟩
private def unitTime : Duration := ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩

private theorem neutral_iff (p : Nat.Primes) (t : Duration) :
    logOdds p t = 0 ↔ survive t.val p.val = 1/2 := by
  have half : PacketCalibration.probability 0 = 1/2 := by norm_num [PacketCalibration.probability]
  rw [← ordinary_reading, ← half, probability_anti.injective.eq_iff]

private theorem balanced_two : logOdds two unitTime = 0 := by
  apply (neutral_iff _ _).mpr
  simpa [unitTime, two] using one_time two

/-- At time one state two is balanced for every exponent; state three is the next input. -/
def firstPrime (t : Duration) : Nat.Primes := if t.val = 1 then three else two

theorem first_unbalanced (t : Duration) : logOdds (firstPrime t) t ≠ 0 := by
  by_cases h : t.val = 1
  · rw [firstPrime, if_pos h]
    intro zero
    have half := (neutral_iff three t).mp zero
    rw [h, one_time] at half
    norm_num [three] at half
  · rw [firstPrime, if_neg h]
    exact fun eqn => h (congrArg Subtype.val ((clock_strict two).injective (eqn.trans balanced_two.symm)))

private theorem prime_limit (A : Response) (t : Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) (k : ℕ) (p : Nat.Primes)
    (ident : k.succPNat = SquareTest.rayState p 1)
    (earlier : ∀ i < k, population A t i.succPNat = boltzmann t.val i.succPNat) :
    Tendsto (fun j => discrepancy A t (b j) / survive (b j).val p.val)
      atTop (𝓝 (reading A p t - survive t.val p.val)) := by
  have h := state_limit A t b cold k earlier
  rw [ident] at h
  simpa only [prime_weight, PacketCalibration.population, reading] using h

/-- The scaled trace difference converges to the one-prime survival error. Its
normalizing denominator is p to the power minus the inverse temperature. -/
theorem first_prime_limit (s : ℂ) (t : Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) :
    Tendsto (fun j => discrepancy (homogeneous s) t (b j) / survive (b j).val (firstPrime t).val)
      atTop (𝓝 (reading (homogeneous s) (firstPrime t) t - survive t.val (firstPrime t).val)) := by
  by_cases eqn : t.val = 1
  · rw [firstPrime, if_pos eqn]
    apply prime_limit _ _ _ cold 2 three rfl
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact vacuum_one _ _
    · have zero : logOdds two t = 0 := (Subtype.ext eqn : t = unitTime) ▸ balanced_two
      exact ((prime_matches_iff s two t).mpr (Or.inr zero)).trans (prime_weight two t.val).symm
  · rw [firstPrime, if_neg eqn]
    apply prime_limit _ _ _ cold 1 two rfl
    intro i hi
    obtain rfl : i = 0 := by omega
    exact vacuum_one _ _

/-- The thermal error decays faster than the first unbalanced prime's Boltzmann weight
if and only if the complex exponent lies on the critical line. -/
theorem first_prime_critical_iff (s : ℂ) (t : Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) :
    Tendsto (fun j => discrepancy (homogeneous s) t (b j) / survive (b j).val (firstPrime t).val)
      atTop (𝓝 0) ↔ s.re = 1/2 := by
  have h := first_prime_limit s t b cold
  constructor
  · intro zero
    have equal := sub_eq_zero.mp (tendsto_nhds_unique h zero)
    exact ((prime_matches_iff s _ t).mp equal).resolve_right (first_unbalanced t)
  · intro line
    have equal := (prime_matches_iff s (firstPrime t) t).mpr (Or.inl line)
    simpa only [equal, sub_self] using h

#print axioms prime_matches_iff
#print axioms first_unbalanced
#print axioms first_prime_limit
#print axioms first_prime_critical_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
