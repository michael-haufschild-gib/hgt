import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Isometry
import GaloisForLFunctions.HTGeometry.PowerMeanEssSupLimit

/-! # The upper attenuation and the size of high-energy inputs -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge

open Filter Topology MeasureTheory GaloisForLFunctions.HTGeometry

/-- Largest prime-two attenuation after discarding sets of probability zero. -/
def edge (μ : Law) := essSup (fun r : Level => r.val) (μ : Measure Level)

theorem edge_mem (μ : Law) : edge μ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨essSup_nonneg_of_nonneg _ (fun r : Level => r.property.1) (fun r => r.property.2),
   essSup_le_one_of_le_one _ (fun r : Level => r.property.1) (fun r => r.property.2)⟩

theorem ae_le_edge (μ : Law) : ∀ᵐ r ∂(μ : Measure Level), r.val ≤ edge μ :=
  ae_le_essSup_of_le_one _ (fun r : Level => r.property.2)

def tailMass (μ : Law) (u : ℝ) := (μ : Measure Level).real {r | u ≤ r.val}

theorem tailMass_pos (μ : Law) {u : ℝ} (hu : u < edge μ) : 0 < tailMass μ u :=
  measure_le_pos_of_lt_essSup _ (fun r : Level => r.property.1) hu

/-- A positive-mass tail supplies a lower comparison for every real moment. -/
theorem lower_moment (μ : Law) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    tailMass μ u * u ^ a ≤ moment μ a := by
  classical
  let S : Set Level := {r | u ≤ r.val}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  have hi : Integrable (S.indicator (1 : Level → ℝ)) (μ : Measure Level) :=
    (integrable_const 1).indicator hS
  have h := integral_mono (hi.mul_const (u^a)) (integrable_cont μ (continuous_power ha))
    (g := fun r : Level => r.val^a) (fun r => by
      by_cases hr : r ∈ S
      · rw [Set.indicator_of_mem hr,Pi.one_apply,one_mul]
        exact Real.rpow_le_rpow hu hr ha
      · rw [Set.indicator_of_notMem hr,zero_mul]
        exact Real.rpow_nonneg r.property.1 _)
  rwa [integral_mul_const,integral_indicator_one hS] at h

theorem upper_moment (μ : Law) {a : ℝ} (ha : 0 ≤ a) : moment μ a ≤ edge μ ^ a := by
  have h := integral_mono_ae (integrable_cont μ (continuous_power ha))
    (integrable_const (μ := (μ : Measure Level)) (edge μ ^ a)) (by
      filter_upwards [ae_le_edge μ] with r hr
      exact Real.rpow_le_rpow r.property.1 hr ha)
  simpa only [moment,integral_const,probReal_univ,one_smul] using h

/-- A shift of one unit of log energy acts exponentially on the prime-two amplitude. -/
def scale (a : ℝ) := Real.exp (a * energy 2)

theorem scale_pos (a : ℝ) : 0 < scale a := Real.exp_pos _

theorem scale_power (a : ℝ) (n : ℕ+) :
    scale a ^ exponent n = Real.exp (a * energy n) := by
  rw [Real.rpow_def_of_pos (scale_pos _),scale,Real.log_exp,exponent]
  congr 1
  field_simp [log_two_pos.ne']

theorem exponent_atTop : Tendsto exponent atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (a * energy 2))
  let N : ℕ+ := ⟨k+1,Nat.succ_pos _⟩
  have h : Real.exp (a * energy 2) < (N.val : ℝ) := by
    exact hk.trans_le (by exact_mod_cast Nat.le_succ k)
  have hlog := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at hlog
  have hN : a ≤ exponent N := (le_div_iff₀ log_two_pos).mpr hlog.le
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans (exponent_mono.monotone hn)

theorem growing_power {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ+ => b ^ exponent n) atTop atTop := by
  simp only [Real.rpow_def_of_pos (zero_lt_one.trans hb)]
  exact Real.tendsto_exp_atTop.comp (exponent_atTop.const_mul_atTop (Real.log_pos hb))

theorem gain_eq (μ : Law) (s : ℂ) (n : ℕ+) :
    gain μ s n = weight μ n * scale (1/2-s.re) ^ exponent n := by
  rw [scale_power]; rfl

theorem gain_nonnegative (μ : Law) (s : ℂ) (n : ℕ+) : 0 ≤ gain μ s n := by
  rw [gain_eq]
  exact mul_nonneg (weight_mem μ n).1 (Real.rpow_nonneg (scale_pos _).le _)

theorem gain_upper (μ : Law) (s : ℂ) (n : ℕ+) :
    gain μ s n ≤ (edge μ * scale (1/2-s.re)) ^ exponent n := by
  rw [gain_eq,Real.mul_rpow (edge_mem μ).1 (scale_pos _).le]
  exact mul_le_mul_of_nonneg_right (upper_moment μ (exponent_nonneg n))
    (Real.rpow_nonneg (scale_pos _).le _)

theorem gain_lower (μ : Law) (s : ℂ) {u : ℝ} (hu : 0 ≤ u) (n : ℕ+) :
    tailMass μ u * (u * scale (1/2-s.re)) ^ exponent n ≤ gain μ s n := by
  rw [gain_eq,Real.mul_rpow hu (scale_pos _).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lower_moment μ (exponent_nonneg n) hu)
    (Real.rpow_nonneg (scale_pos _).le _)

/-- Below the boundedness threshold every sufficiently high unit input has arbitrarily large gain. -/
theorem gain_diverges (μ : Law) (s : ℂ) (h : 1 < edge μ * scale (1/2-s.re)) :
    Tendsto (gain μ s) atTop atTop := by
  let b := scale (1/2-s.re)
  have hb : 0 < b := scale_pos _
  obtain ⟨u,hlo,hhi⟩ := exists_between ((div_lt_iff₀ hb).mpr h)
  have hu := (one_div_pos.mpr hb).trans hlo
  have hg := growing_power ((div_lt_iff₀ hb).mp hlo)
  exact tendsto_atTop_mono (gain_lower μ s hu.le) (hg.const_mul_atTop (tailMass_pos μ hhi))

#print axioms gain_diverges
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
