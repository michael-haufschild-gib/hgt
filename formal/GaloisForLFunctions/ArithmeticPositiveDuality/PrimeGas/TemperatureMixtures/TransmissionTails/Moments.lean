import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.LayerBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Which transmission laws have summable moments? -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private theorem finite_series {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    Summable f ↔ (∑' k, ENNReal.ofReal (f k)) < ⊤ := by
  constructor
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h]
    exact ENNReal.ofReal_lt_top
  · intro h
    simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal h.ne

private theorem measurable_dyadic {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun w => dyadicCost (g w)) := by
  apply Measurable.tsum
  intro j
  exact Measurable.ite (measurableSet_le (measurable_const.mul hg) measurable_const)
    measurable_const measurable_const

private theorem layers_integral {g : Ω → ℝ} (hg : Measurable g) :
    (∑' j, ENNReal.ofReal (layer μ g j)) = ∫⁻ w, dyadicCost (g w) ∂μ := by
  let A := fun j : ℕ => {w : Ω | (2:ℝ)^j*g w ≤ 1}
  have hm (j : ℕ) : MeasurableSet (A j) := measurableSet_le (measurable_const.mul hg) measurable_const
  let f := fun (j : ℕ) => (A j).indicator (fun _ : Ω => (2:ℝ≥0∞)^j)
  have point (w : Ω) : dyadicCost (g w) = ∑' j, f j w := rfl
  simp_rw [point]
  rw [lintegral_tsum (fun j => (measurable_const.indicator (hm j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [layer,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
  change ENNReal.ofReal 2 ^ j * ENNReal.ofReal ((μ (A j)).toReal) = ∫⁻ w, f j w ∂μ
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),lintegral_indicator (hm j),setLIntegral_const]
  norm_num

private theorem moments_integral {x : Ω → ℝ} (hx : Measurable x)
    (bounds : ∀ w, x w ∈ Icc (0:ℝ) 1) :
    (∑' k : ℕ, ENNReal.ofReal (∫ w, x w^k ∂μ)) = ∫⁻ w, cost (1-x w) ∂μ := by
  let f := fun (k : ℕ) (w : Ω) => ENNReal.ofReal (x w^k)
  have point (w : Ω) : cost (1-x w) = ∑' k, f k w := by
    simp only [f,ENNReal.ofReal_pow (bounds w).1,ENNReal.tsum_geometric,cost,
      ENNReal.ofReal_sub 1 (bounds w).1,ENNReal.ofReal_one]
  simp_rw [point]
  rw [lintegral_tsum (fun k => ((hx.pow_const k).ennreal_ofReal).aemeasurable)]
  apply tsum_congr
  intro k
  have integrable : Integrable (fun w => x w^k) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (hx.pow_const k).aestronglyMeasurable
    exact .of_forall fun w => by
      rw [Real.norm_of_nonneg (pow_nonneg (bounds w).1 k)]
      exact pow_le_one₀ (bounds w).1 (bounds w).2
  exact ofReal_integral_eq_lintegral_ofReal integrable (.of_forall fun w => pow_nonneg (bounds w).1 k)

/-- All moments of a transmission in [0,1] are summable exactly when its dyadic tail
probabilities, multiplied by the reciprocal widths, have finite sum. -/
theorem moments_iff_layers {x : Ω → ℝ} (hx : Measurable x) (bounds : ∀ w, x w ∈ Icc (0:ℝ) 1) :
    (Summable fun k : ℕ => ∫ w, x w^k ∂μ) ↔ Summable (layer μ (fun w => 1-x w)) := by
  let g := fun w => 1-x w
  have hg : Measurable g := measurable_const.sub hx
  have bg (w : Ω) : g w ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (bounds w).2,sub_le_self _ (bounds w).1⟩
  rw [finite_series (fun k => integral_nonneg fun w => pow_nonneg (bounds w).1 k),
    finite_series (layer_nonneg _ _),moments_integral μ hx bounds,layers_integral μ hg]
  have compare {f h : Ω → ℝ≥0∞} (hm : Measurable h) (le : ∀ w, f w ≤ 2*h w)
      (finite : (∫⁻ w, h w ∂μ)<⊤) : (∫⁻ w, f w ∂μ)<⊤ := by
    apply (lintegral_mono le).trans_lt
    rw [lintegral_const_mul _ hm]
    exact ENNReal.mul_lt_top (by norm_num) finite
  exact ⟨compare (hg.ennreal_ofReal.inv) (fun w => (cost_bounds (bg w)).1),
    compare (measurable_dyadic hg) (fun w => (cost_bounds (bg w)).2)⟩

#print axioms moments_iff_layers
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
