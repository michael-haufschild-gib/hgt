import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Two middle-thirds Cantor points can realize every sum between zero and two -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open MeasureTheory Set
open scoped ENNReal

private def leftDigit (d : Fin 3) : Fin 3 := if d.val = 0 then 0 else 2
private def rightDigit (d : Fin 3) : Fin 3 := if d.val = 2 then 2 else 0

/-- Doubling a ternary digit splits it into two digits belonging to the Cantor alphabet. -/
private theorem digit_pair (d : Fin 3) :
    leftDigit d ≠ 1 ∧ rightDigit d ≠ 1 ∧
      ((leftDigit d).val : ℝ) + (rightDigit d).val = 2 * d.val := by
  fin_cases d <;> norm_num [leftDigit, rightDigit, Fin.ext_iff, Fin.val_ofNat]

theorem cantor_pair {z : ℝ} (hz : z ∈ Ioo 0 2) :
    ∃ u ∈ cantorSet, ∃ v ∈ cantorSet, u + v = z := by
  let d := Real.digits (z / 2) 3
  let l := leftDigit ∘ d
  let r := rightDigit ∘ d
  have half : Real.ofDigits d = z / 2 :=
    Real.ofDigits_digits (by norm_num) ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have pair (n : ℕ) : Real.ofDigitsTerm l n + Real.ofDigitsTerm r n = 2 * Real.ofDigitsTerm d n := by
    simp only [Real.ofDigitsTerm, ← add_mul, ← mul_assoc]
    exact congrArg (· * _) (digit_pair (d n)).2.2
  refine ⟨Real.ofDigits l, ofDigits_zero_two_sequence_mem_cantorSet (fun n => (digit_pair (d n)).1),
    Real.ofDigits r, ofDigits_zero_two_sequence_mem_cantorSet (fun n => (digit_pair (d n)).2.1), ?_⟩
  calc
    _ = ∑' n, (Real.ofDigitsTerm l n + Real.ofDigitsTerm r n) :=
      (Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm).symm
    _ = 2 * Real.ofDigits d := by simp_rw [pair]; exact tsum_mul_left
    _ = z := by rw [half]; ring

/-- Each affine piece of the Cantor construction divides Lebesgue measure by three. -/
private theorem third_measure (a : ℝ) :
    volume ((fun x : ℝ => (a + x) / 3) '' cantorSet) =
      ENNReal.ofReal (1 / 3) * volume cantorSet := by
  let f (x : ℝ) := (a + x) / 3
  have deriv (x : ℝ) : HasDerivAt f (1 / 3) x := ((hasDerivAt_id x).const_add a).div_const 3
  have inj : Function.Injective f := by intro x y h; dsimp [f] at h; linarith only [h]
  have eqn := lintegral_image_eq_lintegral_abs_deriv_mul isClosed_cantorSet.measurableSet
    (fun x _ => (deriv x).hasDerivWithinAt) inj.injOn (fun _ => 1)
  simpa only [f, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), mul_one, lintegral_const,
    Measure.restrict_apply_univ, one_mul] using eqn

theorem cantor_null : volume cantorSet = 0 := by
  let m := volume cantorSet
  have fin : m ≠ ∞ := isCompact_cantorSet.measure_lt_top.ne
  have h : m ≤ ENNReal.ofReal (1 / 3) * m + ENNReal.ofReal (1 / 3) * m := by
    calc
      m = volume (((· / 3) '' cantorSet) ∪ ((fun x : ℝ => (2 + x) / 3) '' cantorSet)) :=
        congrArg volume cantorSet_eq_union_halves
      _ ≤ _ := (measure_union_le _ _).trans_eq (congrArg₂ (· + ·)
        (by simpa only [zero_add] using third_measure 0) (third_measure 2))
  have cf : ENNReal.ofReal (1 / 3) * m ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin
  have bound := (ENNReal.toReal_le_toReal fin (ENNReal.add_ne_top.mpr ⟨cf,cf⟩)).mpr h
  rw [ENNReal.toReal_add cf cf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at bound
  exact ((ENNReal.toReal_eq_zero_iff m).mp (le_antisymm (by linarith only [bound]) ENNReal.toReal_nonneg)).resolve_right fin

#print axioms cantor_pair
#print axioms cantor_null

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
