import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.IndependentActions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.SeparatingEnds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.LineBranches

/-! # Relative phases on an algebraic spectral clock along a separating line -/

open Set Matrix Filter Finset Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

/-- Algebraicity of the clock and separation of its integral actions at
the two endpoints suffice for full independence of the phase germs. -/
theorem clock_line_phases {k : ℕ} (clock : Couplings k → ℝ) (x y : Couplings k)
    (i : Levels k) (j₀ : {j // j≠i}) (χ : ℂ) (hχ : χ≠0)
    (hseg : ∀ t∈Icc (0:ℝ) 1, x+t • (y-x)∈simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)))
    (haClock : ∀ t∈Icc (0:ℝ) 1, AnalyticAt ℝ clock (x+t • (y-x)))
    (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) (hGa : ofMero G hG.meromorphicAt∈curveField)
    (hGr : ∀ᶠ t : ℝ in 𝓝 0, G t=(clock (x+t • (y-x)):ℂ))
    (hd : ∀ m : {j // j≠i} → ℤ, m≠0 →
      clock x*rowValue (extendRow i m) x≠clock y*rowValue (extendRow i m) y) :
    let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3))
    let line (t : ℝ) := x+t • (y-x)
    ∃ f : {j // j≠i} → ℂ → ℂ, ∃ hf : ∀ j, AnalyticAt ℂ (f j) 0,
      AlgebraicIndependent curveField (fun j => ofMero (f j) (hf j).meromorphicAt) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ j, f j t=Complex.exp (χ*(clock (line t):ℂ)*
        ((E (line t) j.val:ℂ)-(E (line t) i:ℂ))) := by
  intro E line
  let P := chainPauliFin_isHermitian (k+3)
  have h0 : line 0=x := by simp [line]
  have h1 : line 1=y := by simp [line]
  have hx : x∈simpleEnsembleLocus P := h0 ▸ hseg 0 (left_mem_Icc.mpr zero_le_one)
  choose g hg ha hr using line_energy_germ P x (y-x) hx
  let f (j : {j // j≠i}) (z : ℂ) := χ*G z*(g j.val z-g i z)
  let F (j : {j // j≠i}) (t : ℝ) := χ*(clock (line t):ℂ)*
    ((E (line t) j.val:ℂ)-(E (line t) i:ℂ))
  have hf (j) : AnalyticAt ℂ (f j) 0 := (analyticAt_const.mul hG).mul ((hg j.val).sub (hg i))
  have hp (j) : ofMero (f j) (hf j).meromorphicAt∈curveField := by
    have h := curveField.mul_mem (curveField.mul_mem (curveField.algebraMap_mem χ) hGa)
      (curveField.sub_mem (mem_algebraicClosure_iff.mpr (ha j.val)) (mem_algebraicClosure_iff.mpr (ha i)))
    rwa [algebraMap_complex_meroGerm,ofMero_mul,ofMero_sub,ofMero_mul] at h
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, f j t=F j t := by
    filter_upwards [Filter.eventually_all.mpr hr,hGr] with t he hc j
    simp only [f,F,hc,he,line,E]
    rfl
  have hL (t : ℝ) : AnalyticAt ℝ line t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hF (j) : AnalyticOnNhd ℝ (F j) (Icc 0 1) := by
    intro t ht
    have hE (s : Levels k) : AnalyticAt ℝ (fun u => (E (line u) s:ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_sortedEnsembleSpectrum P (hseg t ht) s).comp
        (f:=line) (hL t))
    have hclock := (Complex.ofRealCLM.analyticAt _).comp
      ((haClock t ht).comp (f:=line) (hL t))
    exact (analyticAt_const.mul hclock).mul ((hE j.val).sub (hE i))
  have heq (m : {j // j≠i} → ℤ) (t : ℝ) :
      (∑ j, (m j:ℂ)*F j t)=χ*((clock (line t)*rowValue (extendRow i m) (line t):ℝ):ℂ) := by
    rw [rowValue,extendRow_value,Complex.ofReal_mul,Complex.ofReal_sum,←mul_assoc,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [F,E,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_sub]
    ring
  have hind := full_line_phases_on j₀ f F hf hF hreal hp (fun m hm => by
    rw [heq,heq,h0,h1]
    exact fun h => hd m hm (Complex.ofReal_injective (mul_left_cancel₀ hχ h)))
  exact ⟨fun j z => Complex.exp (f j z),fun j => (hf j).cexp,hind,
    hreal.mono fun _ ht j => congrArg Complex.exp (ht j)⟩

#print axioms clock_line_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
