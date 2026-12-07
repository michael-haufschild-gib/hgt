import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow.TraceLimit
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros.DiskCounts

/-! # Finite zero counts after calibrating at a single factor -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
open Filter Set Metric Topology FiniteZeros GaloisForLFunctions.HTGeometry

/-- A limiting energy of exp(c) log(d) at one factor fixes the coordinate change
for all zeros. In the corrected coordinate, every disk recovers its zeta count. -/
theorem disk_count_from_one_factor {S : ℕ → ℂ} {d : ℕ+} (hd : 1 < d) {c : ℝ}
    (measurement : Tendsto (fun N => reading (S N) d N) atTop (𝓝 (Real.exp c * energy d)))
    {w : ℂ} {r : ℝ} (hr : 0 < r) (sub : closedBall w r ⊆ strip)
    (boundary : ∀ z ∈ sphere w r, riemannZeta z ≠ 0) :
    ∀ᶠ N in atTop,
      (∀ z ∈ sphere w r, signedPartition (S N) ((Real.exp (-c) : ℂ)*z) N ≠ 0) ∧
      zeroSumBall (fun z => signedPartition (S N) ((Real.exp (-c) : ℂ)*z) N) w r =
        zeroSumBall riemannZeta w r := by
  let g (z : ℂ) := (Real.exp (-c) : ℂ)*z
  have dg : Differentiable ℂ g := by dsimp only [g]; fun_prop
  have undo (z : ℂ) : (Real.exp c : ℂ) * g z = z := by
    dsimp only [g]
    rw [←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  have maps : MapsTo g strip halfPlane := by
    intro z hz
    change 0 < ((Real.exp (-c) : ℂ)*z).re
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      mul_pos (Real.exp_pos (-c)) hz.1
  have loc := (locally_uniform_scaled ((energy_iff_drift S hd c).mp measurement)).comp g maps dg.continuous.continuousOn
  simp only [Function.comp_def,undo] at loc
  rw [←eta_disk_eq hr sub boundary]
  apply disk_stability open_strip (fun N => ((holomorphic (S N) N).comp dg).differentiableOn)
    (RiemannGaussian.analyticOnNhd_pairedEtaCore.differentiableOn.mono (fun _ h => h.1)) loc hr sub
  exact fun z hz e => boundary z hz ((eta_zero (sub (sphere_subset_closedBall hz))).mp e)

/-- Every positive energy scale occurs under settings which approach the critical
line. Its distance is exactly |c|/(2 log N) for N greater than one. -/
def settings (c : ℝ) (N : ℕ) : ℂ := (((1-c/Real.log N)/2 : ℝ) : ℂ)

theorem settings_tendsto (c : ℝ) : Tendsto (settings c) atTop (𝓝 (1/2)) := by
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have decay : Tendsto (fun N : ℕ => c / Real.log N) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Pi.inv_apply,div_eq_mul_inv,mul_zero] using
      logs.inv_tendsto_atTop.const_mul c
  have realLim : Tendsto (fun N : ℕ => (1-c/Real.log N)/2) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [sub_zero] using (decay.const_sub 1).div_const 2
  rw [←show ((1/2:ℝ):ℂ) = (1/2:ℂ) by norm_num]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp realLim

theorem settings_drift (c : ℝ) : Tendsto (drift (settings c)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have p : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  simp only [drift,settings,Complex.ofReal_re]
  field_simp [p.ne']
  ring

theorem settings_energy (c : ℝ) {d : ℕ+} (hd : 1 < d) :
    Tendsto (fun N => reading (settings c N) d N) atTop (𝓝 (Real.exp c * energy d)) :=
  (energy_iff_drift (settings c) hd c).mpr (settings_drift c)

#print axioms disk_count_from_one_factor
#print axioms settings_energy
#print axioms settings_tendsto
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
