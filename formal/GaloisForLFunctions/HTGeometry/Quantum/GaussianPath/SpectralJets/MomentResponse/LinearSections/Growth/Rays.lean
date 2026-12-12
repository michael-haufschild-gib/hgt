import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Restricting a polynomial to lines and quadratic curves -/

open Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
noncomputable section
variable {I : Type} {k d : ℕ}

def along (p : MvPolynomial I ℂ) (f : I → ℂ[X]) : ℂ[X] :=
  MvPolynomial.eval₂Hom C f p

theorem eval_along (p : MvPolynomial I ℂ) (f : I → ℂ[X]) (z : ℂ) :
    (along p f).eval z = MvPolynomial.eval (fun i => (f i).eval z) p := by
  change evalRingHom z (MvPolynomial.eval₂Hom C f p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have he : (evalRingHom z).comp C = RingHom.id ℂ := by
    exact RingHom.ext fun x => eval_C
  rw [he]
  rfl

theorem along_degree {p : MvPolynomial I ℂ} (hp : p.totalDegree ≤ d)
    {f : I → ℂ[X]} (hf : ∀ i, (f i).natDegree ≤ k) :
    (along p f).natDegree ≤ d*k := by
  unfold along
  rw [MvPolynomial.as_sum p,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  apply (natDegree_C_mul_le _ _).trans
  unfold Finsupp.prod
  apply (natDegree_prod_le ..).trans
  apply le_trans _ (Nat.mul_le_mul_right k ((MvPolynomial.le_totalDegree hs).trans hp))
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))

def line (x y : I → ℝ) (i : I) : ℂ[X] := C (x i:ℂ) + C ((y i:ℂ)-x i)*X

theorem line_degree (x y : I → ℝ) (i : I) : (line x y i).natDegree ≤ 1 := by
  apply (natDegree_add_le ..).trans
  exact max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le ..).trans_eq natDegree_X)

theorem line_value (x y : I → ℝ) (i : I) (z : ℂ) :
    (line x y i).eval z = x i + ((y i:ℂ)-x i)*z := by
  rw [line,eval_add,eval_C,eval_mul,eval_C,eval_X]

#print axioms eval_along
#print axioms along_degree

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
