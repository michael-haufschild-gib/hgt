import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ActionGerms
import GaloisForLFunctions.HTGeometry.RittMeromorphicGermFrame

/-! # Polynomial tests with coefficients varying along the physical line -/

open Filter Topology Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open AlgebraicCurves
noncomputable section
variable {J : Type*}

private def linePoly : ℂ[X] →+* curveField :=
  (algebraMap (RatFunc ℂ) (algebraicClosure (RatFunc ℂ) MeroGerm)).comp
    (algebraMap ℂ[X] (RatFunc ℂ))

private theorem linePoly_value (p : ℂ[X]) :
    (linePoly p:MeroGerm)=Polynomial.aeval zGerm p := algebraMap_polynomial_meroGerm p

private theorem linePoly_inj : Function.Injective linePoly := by
  intro p q he
  apply sub_eq_zero.mp
  by_contra hn
  apply aeval_zGerm_ne_zero hn
  rw [←linePoly_value,map_sub,he,sub_self]
  rfl

private def test (f : J → ℂ → ℂ) (p : MvPolynomial J ℂ[X]) (z : ℂ) :=
  p.eval₂ (Polynomial.evalRingHom z) (fun j => f j z)

private theorem test_analytic (f : J → ℂ → ℂ) (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (p : MvPolynomial J ℂ[X]) : AnalyticAt ℂ (test f p) 0 := by
  change AnalyticAt ℂ (fun z => p.eval₂ (Polynomial.evalRingHom z) (fun j => f j z)) 0
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C,Polynomial.coe_evalRingHom]
    exact Differentiable.analyticAt (fun _ => a.differentiableAt) (0:ℂ)
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X]
    exact hp.mul (hf j)

private theorem test_germ (f : J → ℂ → ℂ) (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (p : MvPolynomial J ℂ[X]) :
    MvPolynomial.aeval (R:=curveField) (fun j => ofMero (f j) (hf j).meromorphicAt) (p.map linePoly)=
      ofMero (test f p) (test_analytic f hf p).meromorphicAt := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.aeval_C]
    change (linePoly a:MeroGerm)=_
    rw [linePoly_value,aeval_zGerm,ofMero_eq_iff]
    exact .of_forall fun z => by simp [test]
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,ofMero_add,ofMero_eq_iff]
    exact .of_forall fun z => by simp [test]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,MvPolynomial.map_X,MvPolynomial.aeval_X,ofMero_mul,ofMero_eq_iff]
    exact .of_forall fun z => by simp [test]

/-- Independence over the algebraic line field prevents a nonzero
polynomial in the phases with polynomial time-coordinate coefficients
from vanishing on any surrounding real interval. -/
theorem polynomial_nonvanishing_on_real_line (f : J → ℂ → ℂ) (hf : ∀ j, AnalyticAt ℂ (f j) 0)
    (hi : AlgebraicIndependent curveField (fun j => ofMero (f j) (hf j).meromorphicAt))
    {p : MvPolynomial J ℂ[X]} (hp : p≠0) :
    ∃ᶠ t : ℝ in 𝓝 0, p.eval₂ (Polynomial.evalRingHom (t:ℂ)) (fun j => f j t)≠0 := by
  intro h
  have hz : ∀ᶠ t : ℝ in 𝓝 0, test f p t=0 := h.mono fun _ hh => not_not.mp hh
  have he := AnalyticAt.eventuallyEq_zero_of_eventually_ofReal_eq_zero (test_analytic f hf p) hz
  have hg := (ofMero_eq_zero_iff (test_analytic f hf p).meromorphicAt).mpr (he.filter_mono nhdsWithin_le_nhds)
  rw [←test_germ f hf p] at hg
  exact hp ((MvPolynomial.map_injective linePoly linePoly_inj) ((algebraicIndependent_iff.mp hi _ hg).trans
    (map_zero _).symm))

#print axioms polynomial_nonvanishing_on_real_line
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
