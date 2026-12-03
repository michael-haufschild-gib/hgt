import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.SmallPowers
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange.Certification

/-! # Certification of critical-line composition by arbitrary excited inputs -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open PairComposition

private theorem gap_pos (μ : Law) (hm : 0 < average μ) (hv : 0 < defect μ)
    (i j : Excited) (hij : i < j) : 0 < gap μ (exponent i.val) (exponent j.val) := by
  by_cases four : (4 : ℕ+) ≤ j.val
  · have ik := power_ge_one i
    have jk := exponent_mono (show i.val < j.val from hij)
    have q : 1 < exponent j.val/exponent i.val := (one_lt_div (zero_lt_one.trans_le ik)).mpr jk
    exact (mul_pos (sub_pos.mpr q) (spread_pos μ hm hv)).trans_le
      (relative_bound μ hm ik jk (exponent_four ▸ exponent_mono.monotone four))
  · have jlt : j.val.val < 4 := lt_of_not_ge four
    have ii : 2 ≤ i.val.val := i.property
    have ij : i.val.val < j.val.val := hij
    have hi : i.val = 2 := Subtype.ext (by change i.val.val = 2; omega)
    have hj : j.val = 3 := Subtype.ext (by change j.val.val = 3; omega)
    rw [hi,hj,exponent_two]
    exact small_gap_pos μ hm hv exponent_three.1 exponent_three.2.le

/-- Every genuinely mixed gas orders its calibration lines strictly by the integer energy level. -/
theorem strict_lines (μ : Law) (mixed : μ ≠ single (center μ)) : StrictMono (line μ) := by
  have hv := lt_of_le_of_ne (defect_nonneg μ) (fun h => mixed ((defect_zero_iff μ).mp h.symm))
  have hm := lt_of_le_of_ne (average_mem μ).1 (fun h => hv.ne' (mean_zero_variance μ h.symm))
  intro i j hij
  have t := transfer μ hm ((line μ i : ℝ):ℂ) i j ((unit_iff_line μ hm _ i).mpr rfl)
  rw [mass_exp μ hm] at t
  have positive := gap_pos μ hm hv i j hij
  have ex := Real.exp_injective t
  change 2*(line μ j-line μ i)*energy j.val = 2*gap μ (exponent i.val) (exponent j.val) at ex
  by_contra! le
  have z := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2) (sub_nonpos.mpr le)) (energy_pos j).le
  linarith only [z,positive,ex]

theorem crossing (μ : Law) (mixed : μ ≠ single (center μ)) (s : ℂ) (i j : Excited)
    (hi : outputMass μ s i.val = 1) :
    (outputMass μ s j.val < 1 ↔ j < i) ∧ (1 < outputMass μ s j.val ↔ i < j) := by
  have hm := lt_of_le_of_ne (average_mem μ).1 (fun h => mixed ((defect_zero_iff μ).mp
    (mean_zero_variance μ h.symm)))
  let c := 2*energy j.val
  have hc : 0 < c := mul_pos (by norm_num) (energy_pos j)
  have sign (x : ℝ) : c*x < 0 ↔ x < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hc : c*x<c*0 ↔ x<0)
  rw [mass_exp μ hm,(unit_iff_line μ hm s i).mp hi,Real.exp_lt_one_iff,Real.one_lt_exp_iff,
    show 2*(line μ j-line μ i)*energy j.val=c*(line μ j-line μ i) by dsimp only [c]; ring,
    sign,mul_pos_iff_of_pos_left hc,
    sub_neg,sub_pos,(strict_lines μ mixed).lt_iff_lt,(strict_lines μ mixed).lt_iff_lt]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem two_iff_pure (μ : Law) (s : ℂ) (i j : Excited) (hij : i < j) :
    (outputMass μ s i.val=1 ∧ outputMass μ s j.val=1) ↔
      ∃ r : Level, 0 < r.val ∧ μ=single r ∧ s.re=1/2-temperature r := by
  constructor
  · rintro ⟨hi,hj⟩
    have hm := lt_of_le_of_ne (average_mem μ).1 (fun hz =>
      zero_ne_one ((no_signal μ hz.symm s i).symm.trans hi))
    have li := (unit_iff_line μ hm s i).mp hi
    have lj := (unit_iff_line μ hm s j).mp hj
    have pure : μ = single (center μ) := by
      by_contra h
      exact ((strict_lines μ h hij).ne (li.symm.trans lj))
    refine ⟨center μ,hm,pure,li.trans ?_⟩
    exact (congrArg (fun ν => line ν i) pure).trans (single_line _ hm i)
  · rintro ⟨r,hr,rfl,hs⟩
    have hm : 0 < average (single r) := (single_average r).symm ▸ hr
    exact ⟨(unit_iff_line _ hm s i).mpr (hs.trans (single_line r hr i).symm),
      (unit_iff_line _ hm s j).mpr (hs.trans (single_line r hr j).symm)⟩

/-- Two distinct excited inputs certify conservation of the entire quantum split. -/
theorem certifies (μ : Law) (s : ℂ) (i j : Excited) (hij : i < j) :
    (outputMass μ s i.val=1 ∧ outputMass μ s j.val=1) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = wave μ s f x := by
  rw [← two_shells_iff, two_iff_pure μ s i j hij]
  exact (two_iff_pure μ s ⟨2,le_rfl⟩ ⟨4,by decide⟩ (by decide)).symm

/-- One ordinary zeta reading and one excited norm reading identify the undamped critical line. -/
theorem zeta_and_one_state (β : PartitionRange.Temperature) (μ : Law) (s : ℂ) (n : Excited) :
    (ContinuousLinearMap.opTrace (gibbs μ (β.val : ℂ) (base_domain _ _ β.property)) = riemannZeta (β.val : ℂ) ∧
      outputMass μ s n.val = 1) ↔ μ=single 1 ∧ s.re=1/2 := by
  rw [PartitionRange.zeta_reading_iff]
  have hp : 0 < (1:Level).val := zero_lt_one
  have hm : 0 < average (single 1) := (single_average _).symm ▸ hp
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,by simpa [single_line _ hp,temperature] using (unit_iff_line _ hm s n).mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,(unit_iff_line _ hm s n).mpr (by simpa [single_line _ hp,temperature] using h)⟩

#print axioms strict_lines
#print axioms crossing
#print axioms certifies
#print axioms zeta_and_one_state

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
