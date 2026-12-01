import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ActionGerms

/-! # Testing a relation of complex energy germs at both physical endpoints -/

open Set Filter Topology Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open AlgebraicCurves
noncomputable section
variable {I : Type*} [Fintype I]

/-- A linear identity of the initial complex germs holds on the whole
real segment on which the spectral branches continue analytically. -/
theorem segment_relation (f : I → ℂ → ℂ) (F : I → ℝ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1))
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t=F i t) (c : I → ℂ)
    (hz : (∑ i, algebraMap ℂ MeroGerm (c i)*ofMero (f i) (hf i).meromorphicAt)=0) :
    ∀ t∈Icc (0:ℝ) 1, (∑ i, c i*F i t)=0 := by
  let u (i : I) (z : ℂ) := c i*f i z
  have hu (i : I) : AnalyticAt ℂ (u i) 0 := analyticAt_const.mul (hf i)
  have hs : AnalyticAt ℂ (fun z => ∑ i, u i z) 0 := analyticAt_fun_sum _ fun i _ => hu i
  have hcoeff (i : I) : algebraMap ℂ MeroGerm (c i)*ofMero (f i) (hf i).meromorphicAt=
      ofMero (u i) (hu i).meromorphicAt := by rw [algebraMap_complex_meroGerm,ofMero_mul]; rfl
  simp_rw [hcoeff] at hz
  rw [sum_germs u _ hs.meromorphicAt,ofMero_eq_zero_iff] at hz
  have hzero := (hs.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hz
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hreal : (fun t => ∑ i, c i*F i t) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hzero.comp_tendsto ht,hr] with t h h'
    simpa only [Function.comp_apply,u,h'] using h
  have hsum : AnalyticOnNhd ℝ (fun t => ∑ i, c i*F i t) (Icc 0 1) :=
    fun _ ht' => analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hF i _ ht')
  exact fun _ ht' => hsum.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) hreal ht'

/-- A nonzero initial charge gives a nonzero integral combination of germs. -/
theorem nonzero_charge_germ (f : I → ℂ → ℂ) (F : I → ℝ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1))
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t=F i t) (m : I → ℤ)
    (h0 : (∑ i, (m i:ℂ)*F i 0)≠0) : (∑ i, m i • ofMero (f i) (hf i).meromorphicAt)≠0 := by
  intro h
  exact h0 (segment_relation f F hf hF hr (fun i => (m i:ℂ))
    (by simpa only [map_intCast,zsmul_eq_mul] using h) 0 (left_mem_Icc.mpr zero_le_one))

/-- Two endpoint tests rule out each constant proportionality between
integer energy sums, including a complex constant of proportionality. -/
theorem no_proportional_germs (f : I → ℂ → ℂ) (F : I → ℝ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hF : ∀ i, AnalyticOnNhd ℝ (F i) (Icc 0 1))
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i t=F i t) (m l : I → ℤ)
    (hd : (∑ i, (m i:ℂ)*F i 0)*(∑ i, (l i:ℂ)*F i 1)≠
      (∑ i, (l i:ℂ)*F i 0)*(∑ i, (m i:ℂ)*F i 1)) (c : ℂ) :
    (∑ i, l i • ofMero (f i) (hf i).meromorphicAt)≠
      algebraMap ℂ MeroGerm c*(∑ i, m i • ofMero (f i) (hf i).meromorphicAt) := by
  intro he
  let a (i : I) := (l i:ℂ)-c*(m i:ℂ)
  have hz : (∑ i, algebraMap ℂ MeroGerm (a i)*ofMero (f i) (hf i).meromorphicAt)=0 := by
    simp only [a,map_sub,map_mul,map_intCast,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    exact sub_eq_zero.mpr (by simpa only [zsmul_eq_mul] using he)
  have H := segment_relation f F hf hF hr a hz
  have h0 := H 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := H 1 (right_mem_Icc.mpr zero_le_one)
  simp only [a,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,sub_eq_zero] at h0 h1
  exact hd (by rw [h0,h1]; ring)

#print axioms no_proportional_germs
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
