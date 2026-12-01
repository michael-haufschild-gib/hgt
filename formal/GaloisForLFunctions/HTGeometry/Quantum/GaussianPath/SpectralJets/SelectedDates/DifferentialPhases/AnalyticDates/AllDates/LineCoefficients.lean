import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.PolynomialSlice

/-! # Restriction of coupling-dependent phase tests to a spectral line -/

open Polynomial Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open AlgebraicCurves
noncomputable section
variable {n : ℕ} {J : Type*}

/-- Evaluate the coupling variables before evaluating the phase variables. -/
def couplingEval (x : Fin n → ℝ) := MvPolynomial.eval (fun i => (x i:ℂ))

private def along (x y : Fin n → ℝ) : MvPolynomial (Fin n) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i:ℂ)+X*Polynomial.C ((y i-x i:ℝ):ℂ))

private theorem slice_hom (x y : Fin n → ℝ) (u : ℝ) :
    (Polynomial.evalRingHom (u:ℂ)).comp (along x y)=couplingEval (x+u • (y-x)) := by
  ext a <;> simp [along,couplingEval,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]

/-- A polynomial which is nonzero at the base in the phase variables
cannot vanish along an algebraically independent family of phase germs. -/
theorem coupling_test_frequently (x y : Fin n → ℝ) (f : J → ℂ → ℂ) (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (hi : AlgebraicIndependent curveField (fun j => ofMero (f j) (hf j).meromorphicAt))
    (p : MvPolynomial J (MvPolynomial (Fin n) ℂ)) (hp : p.map (couplingEval x)≠0) :
    ∃ᶠ u : ℝ in 𝓝 0, p.eval₂ (couplingEval (x+u • (y-x))) (fun j => f j u)≠0 := by
  have hn : p.map (along x y)≠0 := by
    intro hz
    have h := congrArg (MvPolynomial.map (σ:=J) (Polynomial.evalRingHom ((0:ℝ):ℂ))) hz
    rw [MvPolynomial.map_map,slice_hom,zero_smul,add_zero,map_zero] at h
    exact hp h
  exact (polynomial_nonvanishing_on_real_line f hf hi hn).mono fun u hu => by
    rwa [MvPolynomial.eval₂_map,slice_hom] at hu

#print axioms coupling_test_frequently
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
