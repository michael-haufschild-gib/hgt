import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.LineClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.LinePhases

/-! # Independent relative phases on a line at a mixed candidate date -/

open Set Matrix Filter Finset Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

/-- On a line separating the mixed-clock actions, every anchored phase
is independent over the algebraic functions of the coordinate. -/
theorem mixed_line_phases {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (x y : Couplings k)
    (i : Levels k) (j₀ : {j // j≠i}) (χ : ℂ) (hχ : χ≠0)
    (hseg : ∀ t∈Icc (0:ℝ) 1, x+t • (y-x)∈regularRows a b)
    (hd : ∀ m : {j // j≠i} → ℤ, m≠0 →
      mixedClock a b q l x*rowValue (extendRow i m) x≠mixedClock a b q l y*rowValue (extendRow i m) y) :
    let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3))
    let line (t : ℝ) := x+t • (y-x)
    ∃ f : {j // j≠i} → ℂ → ℂ, ∃ hf : ∀ j, AnalyticAt ℂ (f j) 0,
      AlgebraicIndependent curveField (fun j => ofMero (f j) (hf j).meromorphicAt) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ j, f j t=Complex.exp (χ*(mixedClock a b q l (line t):ℂ)*
        ((E (line t) j.val:ℂ)-(E (line t) i:ℂ))) := by
  have hx : x∈regularRows a b := by simpa only [zero_smul,add_zero] using hseg 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨G,hG,hGa,hGr⟩ := line_clock a b q l x (y-x) hx
  exact clock_line_phases (mixedClock a b q l) x y i j₀ χ hχ
    (fun t ht => (hseg t ht).1) (fun t ht => mixedClock_analytic a b q l (hseg t ht)) G hG hGa hGr hd

#print axioms mixed_line_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
