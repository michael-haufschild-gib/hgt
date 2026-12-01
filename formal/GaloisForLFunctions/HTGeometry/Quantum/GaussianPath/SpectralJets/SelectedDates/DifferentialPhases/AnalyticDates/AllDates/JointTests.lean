import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.OpenGraphs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.VerticalSlices

/-! # Joint phase-polynomial incidence at all nonzero dates -/

open Topology Set Metric Filter Matrix MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
variable {n d : ℕ} {P : Fin n → Matrix (Fin (d+2)) (Fin (d+2)) ℂ}

private theorem analytic_coupling (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℝ) :
    AnalyticAt ℝ (fun y => couplingEval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [couplingEval,MvPolynomial.eval_C] using (analyticAt_const (v:=a) (x:=x) (𝕜:=ℝ))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have h : AnalyticAt ℝ (fun y : Fin n → ℝ => (y j:ℂ)) x :=
      (Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj (R:=ℝ) j).analyticAt x)
    simp only [map_mul,couplingEval,MvPolynomial.eval_X]
    exact hp.mul h

private theorem analytic_reading (hP : ∀ i, (P i).IsHermitian) {v : (Fin n → ℝ) × ℝ}
    (hv : v.1∈simpleEnsembleLocus hP) (i : Fin (d+1)) :
    AnalyticAt ℝ (fun p : (Fin n → ℝ) × ℝ => relativeReading hP p.1 p.2 i) v := by
  have he (j : Fin (d+2)) : AnalyticAt ℝ
      (fun w : (Fin n → ℝ) × ℝ => (sortedEnsembleSpectrum hP w.1 j:ℂ)) v :=
    (Complex.ofRealCLM.analyticAt _).comp ((analyticAt_sortedEnsembleSpectrum hP hv j).comp analyticAt_fst)
  exact analyticAt_cexp.restrictScalars.comp
    ((analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd)).mul ((he i.succ).sub (he 0)))

/-- Evaluate a polynomial on the chosen relative phases of the physical evolution. -/
def readingTest (hP : ∀ i, (P i).IsHermitian) (σ : Fin d → Fin (d+1))
    (a : MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ)) (v : (Fin n → ℝ) × ℝ) :=
  a.eval₂ (couplingEval v.1) (relativeReading hP v.1 v.2 ∘ σ)

private theorem analytic_test (hP : ∀ i, (P i).IsHermitian) {v : (Fin n → ℝ) × ℝ}
    (hv : v.1∈simpleEnsembleLocus hP) (σ : Fin d → Fin (d+1))
    (a : MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ)) : AnalyticAt ℝ (readingTest hP σ a) v := by
  unfold readingTest
  induction a using MvPolynomial.induction_on with
  | C p =>
    simp only [MvPolynomial.eval₂_C]
    exact (analytic_coupling p v.1).comp analyticAt_fst
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Function.comp_apply]
    exact hp.mul (analytic_reading hP hv (σ j))

private def regular (a : MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ)) :=
  {x : Fin n → ℝ | a.map (couplingEval x)≠0}

private theorem isOpen_regular (a : MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ)) : IsOpen (regular a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨m,hm⟩ : ∃ m, (a.map (couplingEval x)).coeff m≠0 := by
    by_contra! hh
    exact hx (MvPolynomial.ext _ _ fun i => (hh i).trans (MvPolynomial.coeff_zero _).symm)
  rw [MvPolynomial.coeff_map] at hm
  filter_upwards [(analytic_coupling (a.coeff m) x).continuousAt.eventually_ne hm] with y hy
  intro hz
  exact hy (by rw [←MvPolynomial.coeff_map,hz,MvPolynomial.coeff_zero])

/-- Fix one test for each choice of all but one relative phase.
Almost every coupling avoids their common zero at *every* nonzero
date where the coefficient polynomials specialize nontrivially. -/
theorem ae_avoid_joint_tests (hd : 0<d) (hP : ∀ i, (P i).IsHermitian)
    (hs : SpectrumEscapesRealRelations (range (spectralEnsembleMatrix P)))
    (a : (Fin d → Fin (d+1)) → MvPolynomial (Fin d) (MvPolynomial (Fin n) ℂ)) :
    ∀ᵐ x ∂volume, x∈simpleEnsembleLocus hP → (∀ σ, (a σ).map (couplingEval x)≠0) →
      ∀ t : ℝ, t≠0 → ∃ σ, readingTest hP σ (a σ) (x,t)≠0 := by
  classical
  let V := simpleEnsembleLocus hP ∩ ⋂ σ, regular (a σ)
  let U := V ×ˢ ({0}ᶜ : Set ℝ)
  have hVo : IsOpen V := (isOpen_simpleEnsembleLocus hP).inter (isOpen_iInter_of_finite fun σ => isOpen_regular _)
  have hU : IsOpen U := hVo.prod isClosed_singleton.isOpen_compl
  let F (v : (Fin n → ℝ) × ℝ) := ∑ σ, Complex.normSq (readingTest hP σ (a σ) v)
  have vanish (v) : F v=0 ↔ ∀ σ, readingTest hP σ (a σ) v=0 := by
    simp only [F,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),Finset.mem_univ,true_implies,
      Complex.normSq_eq_zero]
  have hF : AnalyticOnNhd ℝ F U := by
    intro v hv
    apply Finset.analyticAt_fun_sum
    intro σ _
    have ht := analytic_test hP hv.1.1 σ (a σ)
    have hr := (Complex.reCLM.analyticAt _).comp ht
    have hi := (Complex.imCLM.analyticAt _).comp ht
    exact (hr.mul hr).add (hi.mul hi)
  have h := ae_no_analytic_contact hU F hF (fun g z r hr hg hu => by
    obtain ⟨x,hx,σ,hh⟩ := phase_test_on_graph hd hP hs a g z hr hg (fun _ hx => (hu _ hx).1.1)
      (fun _ hx => (hu _ hx).2) (fun _ hx => mem_iInter.mp (hu _ hx).1.2)
    exact ⟨x,hx,fun hzero => hh ((vanish _).mp hzero σ)⟩)
  filter_upwards [h] with x hx hsimple hreg t ht
  by_contra! hall
  exact hx t ⟨⟨hsimple,mem_iInter.mpr hreg⟩,ht⟩ ((vanish _).mpr hall)

#print axioms ae_avoid_joint_tests
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
