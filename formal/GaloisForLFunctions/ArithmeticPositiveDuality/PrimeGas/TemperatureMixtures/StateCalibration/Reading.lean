import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Isometry
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Lower

/-! # Real exponent conserving one excited state -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open PairComposition

abbrev Excited := {n : ℕ+ // 2 ≤ n}

theorem power_ge_one (n : Excited) : 1 ≤ exponent n.val :=
  exponent_two ▸ exponent_mono.monotone n.property

theorem energy_pos (n : Excited) : 0 < energy n.val := by
  apply Real.log_pos
  have two : 2 ≤ n.val.val := n.property
  exact_mod_cast (show 1 < n.val.val by omega)

theorem positive_moment (μ : Law) (hm : 0 < average μ) {a : ℝ} (ha : 1 ≤ a) : 0 < moment μ a :=
  (Real.rpow_pos_of_pos hm a).trans_le (jensen_lower μ ha)

/-- Real part at which the specified input retains unit total probability, for a transmitting law. -/
def line (μ : Law) (n : Excited) := 1/2+Real.log (weight μ n.val)/energy n.val

theorem mass_exp (μ : Law) (hm : 0 < average μ) (s : ℂ) (n : Excited) :
    outputMass μ s n.val = Real.exp (2*(line μ n-s.re)*energy n.val) := by
  have hw : 0 < weight μ n.val := positive_moment μ hm (power_ge_one n)
  rw [outputMass_eq]
  change (weight μ n.val * Real.exp ((1/2-s.re)*energy n.val))^2 = _
  conv_lhs => rw [← Real.exp_log hw, ← Real.exp_add, sq, ← Real.exp_add]
  congr 1
  rw [line]
  field_simp [(energy_pos n).ne']
  ring

theorem unit_iff_line (μ : Law) (hm : 0 < average μ) (s : ℂ) (n : Excited) :
    outputMass μ s n.val = 1 ↔ s.re = line μ n := by
  rw [mass_exp μ hm, Real.exp_eq_one_iff, mul_eq_zero, or_iff_left (energy_pos n).ne',
    mul_eq_zero, or_iff_right (by norm_num : (2:ℝ)≠0), sub_eq_zero, eq_comm]

theorem single_line (r : Level) (hr : 0 < r.val) (n : Excited) :
    line (single r) n = 1/2-temperature r := by
  rw [line, single_weight r hr, OccupationRefinement.NormalizedTrace.boltzmann, Real.log_exp,
    mul_div_cancel_right₀ _ (energy_pos n).ne']
  ring

theorem no_signal (μ : Law) (hm : average μ = 0) (s : ℂ) (n : Excited) :
    outputMass μ s n.val = 0 := by
  have h : weight μ n.val = 0 := le_antisymm
    ((weight_antitone μ n.property).trans_eq ((weight_two μ).trans hm)) (weight_mem μ _).1
  rw [outputMass_eq, gain, h, zero_mul, zero_pow (by decide : 2≠0)]

/-- Exact logarithmic gain at the second input when the first input is conserved. -/
theorem transfer (μ : Law) (hm : 0 < average μ) (s : ℂ) (i j : Excited)
    (hi : outputMass μ s i.val = 1) :
    outputMass μ s j.val = Real.exp (2*(Real.log (weight μ j.val) -
      (exponent j.val/exponent i.val)*Real.log (weight μ i.val))) := by
  rw [mass_exp μ hm, (unit_iff_line μ hm s i).mp hi, line, line]
  congr 1
  unfold exponent
  field_simp [(energy_pos i).ne', (energy_pos j).ne', log_two_pos.ne']
  ring

#print axioms unit_iff_line
#print axioms transfer

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
