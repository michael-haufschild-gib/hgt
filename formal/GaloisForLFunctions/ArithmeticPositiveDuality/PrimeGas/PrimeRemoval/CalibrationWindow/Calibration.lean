import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow.EffectiveEnergy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CriticalEnergy

/-! # The precision in the measurement setting forced by a single factor -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
open Filter Topology Set

/-- Displacement of the real setting in units of the inverse logarithmic energy cutoff. -/
def drift (S : ℕ → ℂ) (N : ℕ) : ℝ := (1-2*(S N).re)*Real.log N

private theorem representation (S : ℕ → ℂ) {d : ℕ+} (hd : 1 < d) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 1) ∧ ∀ᶠ N in atTop,
      reading (S N) d N = window (-1) d N * Real.exp (drift S N * a N) := by
  choose u interval massEq using fun N => effective_energy (1-2*(S N).re) (show 1 < (d:ℕ) from hd) N
  let a (N : ℕ) := u N / Real.log N
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have dec : Tendsto (fun N : ℕ => Real.log (d:ℕ) / Real.log N) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Pi.inv_apply,div_eq_mul_inv,mul_zero] using
      inf.inv_tendsto_atTop.const_mul (Real.log (d:ℕ))
  have low : Tendsto (fun N : ℕ => 1 - Real.log (d:ℕ) / Real.log N) atTop (𝓝 1) := by
    simpa only [sub_zero] using dec.const_sub 1
  refine ⟨a,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have p : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
      change _ ≤ u N / Real.log N
      calc
        _ = (Real.log N - Real.log (d:ℕ)) / Real.log N := by rw [sub_div,div_self p.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (interval N).1 p.le
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have p : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
      exact (div_le_one p).mpr (interval N).2
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have p : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
    rw [reading_eq _ _ (by omega),←show 1-2*(S N).re-1 = -2*(S N).re by ring,massEq N]
    have rescale : drift S N * a N = (1-2*(S N).re)*u N := by
      dsimp only [drift,a]
      field_simp [p.ne']
    rw [rescale]

/-- A finite positive energy at one factor is equivalent to convergence of the scaled
setting, without any a priori bound on the settings. The same limit fixes all factors. -/
theorem energy_iff_drift (S : ℕ → ℂ) {d : ℕ+} (hd : 1 < d) (c : ℝ) :
    Tendsto (fun N => reading (S N) d N) atTop (𝓝 (Real.exp c * energy d)) ↔
      Tendsto (drift S) atTop (𝓝 c) := by
  obtain ⟨a,lim,eqn⟩ := representation S hd
  have H := harmonic_window d.pos
  have pos : 0 < energy d := Real.log_pos (by exact_mod_cast (show 1 < (d:ℕ) from hd))
  constructor
  · intro h
    have hratio := h.div H pos.ne'
    change Tendsto (fun N => reading (S N) d N / window (-1) d N) atTop
      (𝓝 (Real.exp c * energy d / energy d)) at hratio
    rw [mul_div_cancel_right₀ _ pos.ne'] at hratio
    have loglim := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hratio
    rw [Real.log_exp] at loglim
    have quotient := loglim.div lim one_ne_zero
    rw [div_one] at quotient
    apply quotient.congr'
    filter_upwards [eqn,H.eventually_ne pos.ne',lim.eventually_ne one_ne_zero] with N he hW ha
    change Real.log (reading (S N) d N / window (-1) d N) / a N = _
    rw [he,mul_div_cancel_left₀ _ hW,Real.log_exp,mul_div_cancel_right₀ _ ha]
  · intro h
    have limit := H.mul (Real.continuous_exp.continuousAt.tendsto.comp (h.mul lim))
    rw [mul_one,mul_comm (Real.log (d:ℕ))] at limit
    apply limit.congr'
    filter_upwards [eqn] with N hN using hN.symm

/-- Recovering the original Hamiltonian at one prime forces a setting error smaller
than the reciprocal energy cutoff. -/
theorem exact_energy_iff (S : ℕ → ℂ) {d : ℕ+} (hd : 1 < d) :
    Tendsto (fun N => reading (S N) d N) atTop (𝓝 (energy d)) ↔
      Tendsto (drift S) atTop (𝓝 0) := by
  simpa only [Real.exp_zero,one_mul] using energy_iff_drift S hd 0

#print axioms energy_iff_drift
#print axioms exact_energy_iff
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
