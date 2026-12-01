import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ActionLevels
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.LineActions

/-! # Algebraic continuation of a candidate excursion clock along a coupling line -/

open Set Filter Topology Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

/-- An integer spectral reading has an algebraic germ whenever each energy does. -/
private theorem row_germ {I : Type*} [Fintype I] (m : I → ℤ) (g : I → ℂ → ℂ)
    (hg : ∀ j, AnalyticAt ℂ (g j) 0) (ha : ∀ j, ofMero (g j) (hg j).meromorphicAt∈curveField) :
    let A (z : ℂ) := ∑ i, (m i:ℂ)*g i z
    ∃ hA : AnalyticAt ℂ A 0, ofMero A hA.meromorphicAt∈curveField := by
  intro A
  let f (i : I) (z : ℂ) := (m i:ℂ)*g i z
  have hf (i : I) : AnalyticAt ℂ (f i) 0 := analyticAt_const.mul (hg i)
  have hA : AnalyticAt ℂ A 0 := analyticAt_fun_sum _ fun i _ => hf i
  refine ⟨hA,?_⟩
  rw [←sum_germs f (fun i => (hf i).meromorphicAt) hA.meromorphicAt]
  apply curveField.sum_mem
  intro i _
  have h := curveField.mul_mem (curveField.algebraMap_mem (m i:ℂ)) (ha i)
  rwa [algebraMap_complex_meroGerm,ofMero_mul] at h

/-- The two reciprocals defining the excursion clock extend algebraically
on a line where their denominators are nonzero at its first endpoint. -/
theorem line_clock {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (x v : Couplings k)
    (hx : x∈regularRows a b) :
    ∃ G : ℂ → ℂ, ∃ hG : AnalyticAt ℂ G 0, ofMero G hG.meromorphicAt∈curveField ∧
      ∀ᶠ t : ℝ in 𝓝 0, G t=(mixedClock a b q l (x+t • v):ℂ) := by
  let P := chainPauliFin_isHermitian (k+3)
  let E := sortedEnsembleSpectrum P
  choose g hg ha hr using line_energy_germ P x v hx.1
  let A (m : Levels k → ℤ) (z : ℂ) := ∑ j, (m j:ℂ)*g j z
  have hA (m) := row_germ m g hg (fun j => mem_algebraicClosure_iff.mpr (ha j))
  have hval (m) : ∀ᶠ t : ℝ in 𝓝 0, A m t=(rowValue m (x+t • v):ℂ) := by
    filter_upwards [Filter.eventually_all.mpr hr] with t ht
    simp only [A,rowValue,reading,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,ht]
    rfl
  have h0 (m) : A m 0=(rowValue m x:ℂ) := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using (hval m).self_of_nhds
  obtain ⟨ha',hga⟩ := hA a
  obtain ⟨hb',hgb⟩ := hA b
  have hna : A a 0≠0 := (h0 a).trans_ne (Complex.ofReal_ne_zero.mpr hx.2.1)
  have hnb : A b 0≠0 := (h0 b).trans_ne (Complex.ofReal_ne_zero.mpr hx.2.2)
  let c : ℂ := ((q:ℝ)+SharpOccupation.physicalArc (1/10):ℝ)
  let d : ℂ := l
  let G (z : ℂ) := c*(A a z)⁻¹-d*(A b z)⁻¹
  have hG : AnalyticAt ℂ G 0 := (analyticAt_const.mul (ha'.inv hna)).sub (analyticAt_const.mul (hb'.inv hnb))
  refine ⟨G,hG,?_,?_⟩
  · have H := curveField.sub_mem (curveField.mul_mem (curveField.algebraMap_mem c) (curveField.inv_mem hga))
        (curveField.mul_mem (curveField.algebraMap_mem d) (curveField.inv_mem hgb))
    rw [algebraMap_complex_meroGerm,algebraMap_complex_meroGerm,ofMero_inv,ofMero_inv,
      ofMero_mul,ofMero_mul,ofMero_sub] at H
    exact H
  · filter_upwards [hval a,hval b] with t ha₀ hb₀
    simp only [G,c,d,ha₀,hb₀,mixedClock,div_eq_mul_inv,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_inv,Complex.ofReal_intCast]

#print axioms line_clock
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
