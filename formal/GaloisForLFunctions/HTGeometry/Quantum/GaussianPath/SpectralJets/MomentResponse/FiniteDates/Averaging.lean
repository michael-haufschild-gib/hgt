import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.DilationAverage

/-! # Gaussian probabilities from uniform short radial averages -/

open Set Filter MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open PrescribedTimes PrescribedTimes.ResonantDraws
noncomputable section

/-- If a ray meets the event, it suffices to bound its occupied fraction
from a single point of intersection. No directions need be selected. -/
theorem ray_price {ι : Type*} [Fintype ι] {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) {b p : ℝ} (hb : 1 < b) (hp : 0 ≤ p)
    (h : ∀ x, ∀ a ∈ Icc 1 b, a • x ∈ E → rayMass b E x ≤ (b-1)*p) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real E ≤ b^Fintype.card ι*p := by
  let μ := Measure.pi fun _ : ι => gaussianReal 0 1
  let ν := volume.restrict (Icc 1 b)
  let q (a : ℝ) := μ.real ((fun x : ι → ℝ => a • x) ⁻¹' E)
  let S := (fun p : (ι → ℝ) × ℝ => p.2 • p.1) ⁻¹' E
  have hS : MeasurableSet S := hE.preimage (measurable_snd.smul measurable_fst)
  have hq : Integrable q ν := Integrable.of_bound
    (measurable_measure_prodMk_right (μ:=μ) hS).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤q a from measureReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hh : ∀ᵐ a ∂ν, μ.real E ≤ b^Fintype.card ι*q a := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(1:ℝ)) (b:=b))] with a ha
    exact (gaussian_dilation_comparison ha.1 E hE).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans ha.1) ha.2 _) measureReal_nonneg)
  have hi := integral_mono_ae (integrable_const (μ.real E)) (hq.const_mul _) hh
  have hm : ν.real univ=b-1 := (measureReal_restrict_apply_univ _).trans (Real.volume_real_Icc_of_le hb.le)
  rw [integral_const,hm,smul_eq_mul,integral_const_mul] at hi
  have hr (x : ι → ℝ) : rayMass b E x ≤ (b-1)*p := by
    by_cases he : ∃ a ∈ Icc 1 b, a • x ∈ E
    · obtain ⟨a,ha,he⟩ := he
      exact h x a ha he
    have hz : (fun a : ℝ => a • x) ⁻¹' E ∩ Icc 1 b = ∅ := by
      exact Set.eq_empty_of_forall_notMem (fun a ha => he ⟨a,ha.2,ha.1⟩)
    rw [rayMass,measureReal_restrict_apply' measurableSet_Icc,hz,measureReal_empty]
    exact mul_nonneg (sub_nonneg.mpr hb.le) hp
  have hir : Integrable (rayMass b E) μ := Integrable.of_bound
    (measurable_rayMass b hE).aestronglyMeasurable ((b-1)*p)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rayMass b E x from measureReal_nonneg)]
      exact hr x)
  have hu := integral_mono hir (integrable_const _) hr
  rw [integral_const,probReal_univ,one_smul,integral_rayMass b E hE] at hu
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
  apply hi.trans
  rw [mul_left_comm (b-1)]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg (zero_le_one.trans hb.le) _)

/-- A fixed dilation interval whose Jacobian consumes at most one
binary digit per 64 spins, up to rounding. -/
def edge : ℝ := 1+1/2048

theorem one_lt_edge : 1 < edge := by norm_num [edge]

theorem jacobian_price {m K : ℕ} (hm : (m:ℝ) ≤ 12*(K:ℝ)) :
    edge^m ≤ (2:ℝ)^(1+K/64) := by
  have h : edge^1024 ≤ 2 := by
    have hx : edge ≤ Real.exp (1/2048) := by
      rw [edge,add_comm]
      exact Real.add_one_le_exp _
    apply le_trans (pow_le_pow_left₀ (zero_le_one.trans one_lt_edge.le) hx 1024)
    rw [←Real.exp_nat_mul,show ((1024:ℕ):ℝ)*(1/2048)=1/2 by norm_num]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  have hn : m ≤ 12*K := by exact_mod_cast hm
  apply le_trans (pow_le_pow_right₀ one_lt_edge.le
    (show m ≤ 1024*(1+K/64) by omega))
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one_lt_edge.le) _) h _

#print axioms ray_price
#print axioms jacobian_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
