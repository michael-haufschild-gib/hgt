import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Complexifying an analytic clock on a real coupling line -/

open Filter Topology FormalMultilinearSeries
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- The real Taylor coefficients define a holomorphic extension with
at least the same convergence radius. -/
theorem holomorphic_clock {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun t : ℝ => g t) =ᶠ[𝓝 0] (fun t => (f t:ℂ)) := by
  obtain ⟨p,hp⟩ := hf
  let c (n : ℕ) := (p.coeff n : ℂ)
  let q := ofScalars ℂ c
  have hr : p.radius≤q.radius := radius_le_of_le fun n => by
    rw [ofScalars_norm,norm_apply_eq_norm_coef]
    exact (Complex.norm_real _).le
  have hq := (q.hasFPowerSeriesOnBall (hp.radius_pos.trans_le hr)).hasFPowerSeriesAt
  refine ⟨q.sum,hq.analyticAt,?_⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [hp.eventually_hasSum,ht hq.eventually_hasSum] with t ha hb
  simp only [zero_add,apply_eq_pow_smul_coeff,smul_eq_mul] at ha
  simp only [q,zero_add,ofScalars_apply_eq,smul_eq_mul] at hb
  apply hb.unique
  simpa only [c,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm] using Complex.hasSum_ofReal.mpr ha

#print axioms holomorphic_clock
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
