import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.RootGerms
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.LineClock

/-! # Algebraic continuation of the crossing clock at an algebraic lag -/

open Set Filter Topology Finset Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes
open private row_germ from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.LineClock
noncomputable section

/-- A closing winding fixes the return at κ/A. Subtracting a simple
algebraic lag preserves algebraicity along any coupling line. -/
theorem lag_clock_germ {k : ℕ} (a : Levels k → ℤ) (κ : ℝ) (x y : Couplings k)
    (q : (Parameters (Fintype.card (ChainLabel (k+3))))[X]) (f : Couplings k → ℝ)
    (hs : x∈simpleEnsembleLocus (chainPauliFin_isHermitian (k+3))) (hd : rowValue a x≠0)
    (hf : AnalyticAt ℝ f x) (hz : ∀ᶠ v in 𝓝 x, timeValue q (v,f v)=0)
    (hq : timeValue q.derivative (x,f x)≠0) :
    ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, ofMero g hg.meromorphicAt ∈ curveField ∧
      ∀ᶠ t : ℝ in 𝓝 0, g t=((κ/rowValue a (x+t • (y-x))-f (x+t • (y-x)):ℝ):ℂ) := by
  choose g hg ha hr using line_energy_germ (chainPauliFin_isHermitian (k+3)) x (y-x) hs
  let A (z : ℂ) := ∑ j, (a j:ℂ)*g j z
  obtain ⟨hA,hAm⟩ := row_germ a g hg (fun j => mem_algebraicClosure_iff.mpr (ha j))
  have he : ∀ᶠ t : ℝ in 𝓝 0, A t=(rowValue a (x+t • (y-x)):ℂ) := by
    filter_upwards [Filter.eventually_all.mpr hr] with t ht
    simp only [A,rowValue,reading,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,ht]
    rfl
  have h0 : A 0=(rowValue a x:ℂ) := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using he.self_of_nhds
  obtain ⟨F,hF,hFm,hFr⟩ := root_line_germ x y q f hf hz hq
  let G (z : ℂ) := (κ:ℂ)*(A z)⁻¹-F z
  have hg' : AnalyticAt ℂ G 0 := (analyticAt_const.mul (hA.inv (h0.trans_ne (Complex.ofReal_ne_zero.mpr hd)))).sub hF
  refine ⟨G,hg',?_,?_⟩
  · have h := curveField.sub_mem (curveField.mul_mem (curveField.algebraMap_mem (κ:ℂ)) (curveField.inv_mem hAm)) hFm
    rwa [algebraMap_complex_meroGerm,ofMero_inv,ofMero_mul,ofMero_sub] at h
  · filter_upwards [he,hFr] with t he' hf'
    simp only [G,he',hf',Complex.ofReal_sub,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]

#print axioms lag_clock_germ
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
