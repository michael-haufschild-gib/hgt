import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.IntegralReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.EntryWindows.Pencil
import Mathlib.Algebra.Polynomial.Bivariate

/-! # The gap polynomial and monic equations for every spectral action -/

open Polynomial Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two-copy gap matrix over the polynomial ring of the field parameter. -/
private def gapMatrix (A Z : Matrix I I ℂ) : Matrix (I×I) (I×I) ℂ[X] :=
  fun i j => C (gapOperator A i j)+X*C (gapOperator Z i j)

omit [Fintype I] in
private theorem eval_gapMatrix (A Z : Matrix I I ℂ) (y : ℂ) :
    (gapMatrix A Z).map (evalRingHom y)=gapOperator (A+y • Z) := by
  rw [gapOperator_affine]
  ext i j
  simp only [Matrix.map_apply,gapMatrix,coe_evalRingHom,eval_add,eval_C,eval_mul,eval_X,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

/-- In the outer variable this polynomial records dependence on the field.
Its leading coefficient is a polynomial in the proposed gap. -/
def gapCurve (A Z : Matrix I I ℂ) : ℂ[X][X] := Bivariate.swap (gapMatrix A Z).charpoly

theorem gapCurve_ne_zero (A Z : Matrix I I ℂ) : gapCurve A Z≠0 := by
  intro h
  apply (gapMatrix A Z).charpoly_monic.ne_zero
  exact Bivariate.swap.injective (h.trans (map_zero _).symm)

private theorem swapped_coeff (P : ℂ[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial m b =>
    induction b using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
    | monomial n c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : n=i <;> by_cases h' : m=j <;> simp [coeff_monomial,h,h']

/-- The number of candidate pole gaps is controlled by the dimension of
the two-copy generator, even when the pencil has repeated gaps. -/
theorem gapCurve_leading_degree (A Z : Matrix I I ℂ) :
    (gapCurve A Z).leadingCoeff.natDegree≤Fintype.card I^2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hdeg : (gapMatrix A Z).charpoly.natDegree<j := by
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,pow_two] using hj
  rw [←coeff_natDegree,gapCurve,swapped_coeff,coeff_eq_zero_of_natDegree_lt hdeg,coeff_zero]

private theorem gap_reading (A Z : Matrix I I ℂ) (y : ℝ)
    (h : (A+(y:ℂ) • Z).IsHermitian) (i j : I) :
    (gapMatrix A Z).charpoly.eval₂ (evalRingHom (y:ℂ)) ((h.eigenvalues i-h.eigenvalues j:ℝ):ℂ)=0 := by
  rw [eval₂_eq_eval_map,←Matrix.charpoly_map,eval_gapMatrix,Matrix.eval_charpoly,gap_determinant _ h]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  rw [Complex.ofReal_sub,sub_self]

/-- At a proposed gap and field setting the curve evaluates to the
characteristic determinant of the two-copy generator. -/
theorem eval_gapCurve (A Z : Matrix I I ℂ) (x y : ℂ) :
    (gapCurve A Z).eval₂ (evalRingHom x) y=(Matrix.scalar (I×I) x-gapOperator (A+y • Z)).det := by
  rw [gapCurve,eval₂_evalRingHom,←coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap,
    coe_aevalAeval_eq_evalEval,←eval₂_evalRingHom,eval₂_eq_eval_map,←Matrix.charpoly_map,
    eval_gapMatrix,Matrix.eval_charpoly]

theorem root_gapCurve (A Z : Matrix I I ℂ) (y : ℝ)
    (h : (A+(y:ℂ) • Z).IsHermitian) (i j : I) :
    (gapCurve A Z).eval₂ (evalRingHom ((h.eigenvalues i-h.eigenvalues j:ℝ):ℂ)) (y:ℂ)=0 := by
  rw [eval_gapCurve,gap_determinant _ h]
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  rw [Complex.ofReal_sub,sub_self]

/-- Every weighted set of energy gaps obeys a monic equation in its
value with coefficients polynomial in the field, uniformly over all
real field settings. Eigenvalues may be relabeled at each setting. -/
theorem monic_gap_action {J : Type*} [Fintype J] (A Z : Matrix I I ℂ)
    (h : ∀ y : ℝ, (A+(y:ℂ) • Z).IsHermitian) (i j : J→ℝ→I) (c : J→ℂ) :
    ∃ Q : ℂ[X][X], Q.Monic ∧ ∀ y : ℝ, Q.eval₂ (evalRingHom (y:ℂ))
      (∑ l, c l*((((h y).eigenvalues (i l y)-(h y).eigenvalues (j l y)):ℝ):ℂ))=0 :=
  weighted_reading_monic (fun y : ℝ => (y:ℂ)) _ c _ (gapMatrix A Z).charpoly_monic
    (fun l y => gap_reading A Z y (h y) (i l y) (j l y))

#print axioms root_gapCurve
#print axioms monic_gap_action
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
