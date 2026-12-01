import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.PhysicalLine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.JointTests

/-! # Polynomial phase tests on a candidate resonant first-excursion clock -/

open MeasureTheory Metric Set Filter Finset Topology Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases.AnalyticDates
noncomputable section

private abbrev Coord (k : ℕ) := Fin (Fintype.card (ChainLabel (k+3)))

/-- The anchored physical phase at the candidate clock, with the overall
scale χ kept explicit for the conversion between turns and radians. -/
def clockPhase {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (i : Levels k) (χ : ℂ)
    (x : Couplings k) (j : {u // u≠i}) : ℂ :=
  let E := sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) x
  Complex.exp (χ*(mixedClock a b q l x:ℂ)*((E j.val:ℂ)-(E i:ℂ)))

open private analytic_coupling from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.JointTests

/-- At any specified nonparallel mixed clock a coupling-dependent phase
polynomial vanishes on a null set wherever it specializes nontrivially. -/
theorem mixed_test_null {k : ℕ} (a b : Levels k → ℤ) (q l : ℤ) (hl : l≠0)
    (ha : ∑ i, a i=0) (hb : ∑ i, b i=0) (hd : ¬∃ c : ℝ, ∀ i, (a i:ℝ)=c*(b i:ℝ))
    (i : Levels k) (j₀ : {j // j≠i}) (χ : ℂ) (hχ : χ≠0)
    (p : MvPolynomial {j // j≠i} (MvPolynomial (Coord k) ℂ)) :
    volume {x∈regularRows a b | p.map (couplingEval x)≠0 ∧
      p.eval₂ (couplingEval x) (clockPhase a b q l i χ x)=0}=0 := by
  classical
  let U := {x∈regularRows a b | p.map (couplingEval x)≠0}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r,hneq⟩ : ∃ r, (p.map (couplingEval x)).coeff r≠0 := by
      by_contra! h
      exact hx.2 (MvPolynomial.ext _ _ fun j => (h j).trans (MvPolynomial.coeff_zero _).symm)
    rw [MvPolynomial.coeff_map] at hneq
    filter_upwards [(isOpen_regularRows a b).mem_nhds hx.1,(analytic_coupling (p.coeff r) x).continuousAt.eventually_ne hneq]
      with y hy hval
    exact ⟨hy,fun hz => hval (by rw [←MvPolynomial.coeff_map,hz,MvPolynomial.coeff_zero])⟩
  let F (x : Couplings k) := p.eval₂ (couplingEval x) (clockPhase a b q l i χ x)
  apply measure_mono_null (t:={x∈U | F x=0}) (fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)
  apply analytic_zero_null ho
  · intro x hx
    have hP (j : {j // j≠i}) : AnalyticAt ℝ (fun y => clockPhase a b q l i χ y j) x := by
      have E (v : Levels k) := (Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_sortedEnsembleSpectrum (chainPauliFin_isHermitian (k+3)) hx.1.1 v)
      exact analyticAt_cexp.restrictScalars.comp ((analyticAt_const.mul
        ((Complex.ofRealCLM.analyticAt _).comp (mixedClock_analytic a b q l hx.1))).mul ((E j.val).sub (E i)))
    have hall (s : MvPolynomial {j // j≠i} (MvPolynomial (Coord k) ℂ)) :
        AnalyticAt ℝ (fun y => s.eval₂ (couplingEval y) (clockPhase a b q l i χ y)) x := by
      induction s using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.eval₂_C]; exact analytic_coupling c x
      | add p s hp hs => simp only [MvPolynomial.eval₂_add]; exact hp.add hs
      | mul_X p j hp => simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]; exact hp.mul (hP j)
    exact hall p
  intro z hz r hr hball
  obtain ⟨y,hy,hm⟩ := separating_mixed_endpoint a b q l hl ha hb hd i z isOpen_ball
    (nonempty_ball.mpr hr) (fun x hx => (hball hx).1)
  have hseg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :=
    (hball ((convex_ball z r).add_smul_sub_mem (mem_ball_self hr) hy ht)).1
  obtain ⟨f,hf,hind,hreal⟩ := mixed_line_phases a b q l z y i j₀ χ hχ hseg hm
  have hit := coupling_test_frequently z y f hf hind p hz.2
  have hL : AnalyticAt ℝ (fun u : ℝ => z+u • (y-z)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hin : ∀ᶠ u : ℝ in 𝓝 0, z+u • (y-z)∈ball z r :=
    hL.continuousAt (isOpen_ball.mem_nhds (by simpa only [zero_smul,add_zero] using mem_ball_self hr))
  obtain ⟨t,ht,hball',hg⟩ := (hit.and_eventually (hin.and hreal)).exists
  exact ⟨_,hball',by simpa only [F,show (fun j => f j t)=clockPhase a b q l i χ (z+t • (y-z)) from funext hg] using ht⟩

#print axioms mixed_test_null
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
