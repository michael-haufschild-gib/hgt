import GaloisForLFunctions.HTGeometry.Quantum.IntegerClockPhaseEquidistribution
import GaloisForLFunctions.HTGeometry.TorusCharacterMean
import GaloisForLFunctions.HTGeometry.UnitPowerSumOscillation

/-! # Fourier cancellation for varying clocks and arbitrary starting phases -/

open Filter Finset MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
noncomputable section

/-- A growing record resolves every frequency separated from one in the
limit. Its initial phase can change arbitrarily between records. -/
theorem moving_power_mean (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (a z : ℕ → ℂ)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hz : ∀ k, ‖z k‖ ≤ 1) {w : ℂ}
    (hw : Tendsto z atTop (𝓝 w)) (hne : w ≠ 1) :
    Tendsto (fun k => (N k : ℂ)⁻¹ * ∑ j ∈ range (N k), a k * z k ^ j) atTop (𝓝 0) := by
  let δ := ‖w-1‖/2
  have hp : 0 < ‖w-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hδ : 0 < δ := half_pos hp
  have hlim := (hw.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _
    ((tendsto_const_div_atTop_nhds_zero_nat (2/δ)).comp hN)
  have hsep : ∀ᶠ k in atTop, δ < ‖z k - 1‖ := hlim (Ioi_mem_nhds (half_lt_self hp))
  filter_upwards [hsep] with k hk
  have hzk : z k ≠ 1 := fun h => by
    have hh := hδ.trans hk
    rw [h,sub_self,norm_zero] at hh
    exact lt_irrefl _ hh
  rw [←mul_sum,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  have hg := (norm_geom_sum_le_of_norm_le_one (hz k) hzk (N k)).trans
    (div_le_div_of_nonneg_left (by norm_num) hδ hk.le)
  change _ ≤ (2/δ)/(N k : ℝ)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (ha k) hg (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity)

variable {I : Type} [Fintype I]

private theorem character_nsmul (m : I → ℤ) (y : UnitAddTorus I) (n : ℕ) :
    UnitAddTorus.mFourier m (n • y) = UnitAddTorus.mFourier m y ^ n := by
  induction n with
  | zero => simp only [zero_smul,pow_zero]; simp [UnitAddTorus.mFourier]
  | succ n ih => rw [succ_nsmul,mFourier_add_point,ih,pow_succ]

/-- Every weak limit of the empirical laws has zero coefficient at every
character nonresonant for the limiting step. The changing origins and the
rate of convergence of the steps do not enter the condition. -/
theorem limit_character_zero (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a z : ℕ → UnitAddTorus I) {w : UnitAddTorus I} (hz : Tendsto z atTop (𝓝 w))
    {μ : ProbabilityMeasure (UnitAddTorus I)}
    (hμ : Tendsto (fun k => integerClockPrefixLaw (fun j : ℕ => a k+j • z k) (N k))
      atTop (𝓝 μ)) (m : I → ℤ) (hm : UnitAddTorus.mFourier m w ≠ 1) :
    ∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure _) = 0 := by
  have h := moving_power_mean (fun k => N k+1) ((tendsto_add_atTop_nat 1).comp hN)
    (fun k => UnitAddTorus.mFourier m (a k)) (fun k => UnitAddTorus.mFourier m (z k))
    (fun k => (norm_mFourier_apply ..).le) (fun k => (norm_mFourier_apply ..).le)
    ((UnitAddTorus.mFourier m).continuous.continuousAt.tendsto.comp hz) hm
  have hc := (continuous_integral_complex_continuousMap (UnitAddTorus.mFourier m)).continuousAt.tendsto.comp hμ
  apply tendsto_nhds_unique hc
  change Tendsto (fun k => ∫ x, UnitAddTorus.mFourier m x ∂(integerClockPrefixLaw
    (fun j : ℕ => a k + j • z k) (N k) : Measure _)) atTop (𝓝 0)
  simpa only [Function.comp_apply,integral_integerClockPrefixLaw _ _ _
    (UnitAddTorus.mFourier m).continuous.measurable,mFourier_add_point,character_nsmul] using h

#print axioms limit_character_zero
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
