import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PolynomialTime
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.LineCoefficients
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.ClockExtension
import GaloisForLFunctions.HTGeometry.ComplexExponentialAlgebraicClosure

/-! # Coupling-polynomial roots give algebraic clock germs on every line -/

open Set Filter Topology Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes DifferentialPhases.AnalyticDates
noncomputable section

/-- A simple polynomial equation for a lag survives restriction to an
arbitrary line through its base. A transcendental extension of the lag
would violate that very polynomial on the real line. -/
theorem root_line_germ {n : ℕ} (x y : Fin n → ℝ) (q : (Parameters n)[X]) (f : (Fin n → ℝ) → ℝ)
    (hf : AnalyticAt ℝ f x) (hz : ∀ᶠ v in 𝓝 x, timeValue q (v,f v)=0)
    (hd : timeValue q.derivative (x,f x)≠0) :
    ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, ofMero g hg.meromorphicAt∈curveField ∧
      ∀ᶠ t : ℝ in 𝓝 0, g t=(f (x+t • (y-x)):ℂ) := by
  let L (t : ℝ) := x+t • (y-x)
  have hL : AnalyticAt ℝ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h0 : L 0=x := by simp [L]
  obtain ⟨g,hg,hr⟩ := holomorphic_clock ((h0.symm ▸ hf).comp (f:=L) hL)
  refine ⟨g,hg,?_,hr⟩
  by_contra hn
  have ht : Transcendental (RatFunc ℂ) (ofMero g hg.meromorphicAt) := fun h => hn (mem_algebraicClosure_iff.mpr h)
  have hi : AlgebraicIndependent curveField (fun _ : Unit => ofMero g hg.meromorphicAt) :=
    algebraicIndependent_unique_type_iff.mpr (ht.extendScalars (algebraicClosure (RatFunc ℂ) MeroGerm))
  let lift := MvPolynomial.map (Rat.castHom ℂ) (σ:=Fin n)
  let p := (Polynomial.toMvPolynomial () q).map lift
  have spec (v : Fin n → ℝ) : (couplingEval v).comp lift=Complex.ofRealHom.comp (parameterEval v) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [lift,couplingEval,parameterEval]
    · intro i; simp [lift,couplingEval,parameterEval]
  have val (v : Fin n → ℝ) (t : ℝ) :
      p.eval₂ (couplingEval v) (fun _ : Unit => (t:ℂ))=(timeValue q (v,t):ℂ) := by
    rw [show p=(Polynomial.toMvPolynomial () q).map lift from rfl,MvPolynomial.eval₂_map,spec,eval₂_toMvPolynomial]
    exact (Polynomial.hom_eval₂ ..).symm
  have hp : p.map (couplingEval x)≠0 := by
    intro h
    have he (t : ℝ) : (q.map (parameterEval x)).eval t=0 := by
      rw [Polynomial.eval_map]
      apply Complex.ofReal_injective
      change (timeValue q (x,t):ℂ)=(↑(0:ℝ):ℂ)
      rw [←val,←MvPolynomial.eval_map,h,map_zero,Complex.ofReal_zero]
    have hq := Polynomial.zero_of_eval_zero _ he
    apply hd
    change q.derivative.eval₂ (parameterEval x) (f x)=0
    rw [←Polynomial.eval_map,←Polynomial.derivative_map,hq,Polynomial.derivative_zero,Polynomial.eval_zero]
  have hit := coupling_test_frequently x y (fun _ : Unit => g) (fun _ => hg) hi p hp
  have hl : Tendsto L (𝓝 0) (𝓝 x) := h0 ▸ hL.continuousAt.tendsto
  obtain ⟨t,ht',hg',hz'⟩ := (hit.and_eventually (hr.and (hl hz))).exists
  apply ht'
  change p.eval₂ (couplingEval (L t)) (fun _ : Unit => g t)=0
  change g (t:ℂ)=(f (L t):ℂ) at hg'
  change timeValue q (L t,f (L t))=0 at hz'
  rw [hg',val,hz',Complex.ofReal_zero]

#print axioms root_line_germ
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
