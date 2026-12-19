import GaloisForLFunctions.HTGeometry.ConstraintRelativity.AdjacentEndpoints

/-!
# Dual polynomials for both parities of moment data

With moments through degree 2n one can pair a polynomial of degree n
with a second polynomial of the same degree. An additional moment
allows degree n+1 in the first slot. Use it to impose vanishing at one
without losing reproduction at zero.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment
variable {p q : ℕ → ℝ} {n r : ℕ}

def polynomial (n : ℕ) (p : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (n+1), p i • X^i

theorem polynomial_zero (n : ℕ) (p : ℕ → ℝ) : (polynomial n p).eval 0 = p 0 := by
  rw [polynomial,eval_finsetSum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro i _ hi
  simp [zero_pow hi]

theorem polynomial_one (n : ℕ) (p : ℕ → ℝ) : (polynomial n p).eval 1 = total (n+1) p := by
  simp [polynomial,eval_finsetSum,total]

theorem polynomial_degree (n : ℕ) (p : ℕ → ℝ) : (polynomial n p).natDegree ≤ n := by
  apply natDegree_le_iff_degree_le.mpr
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degree_smul_le _ _).trans ?_
  rw [degree_X_pow]
  exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem polynomial_row (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) (j : ℕ) :
    momentFunctional (M a b) (polynomial n p * X^j) = row a b (n+1) p j := by
  rw [polynomial,Finset.sum_mul,momentFunctional_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,← pow_add,momentFunctional_smul,momentFunctional_X_pow]

theorem reproduce (e : OrthogonalAt a b n p) {P : ℝ[X]} (hp : P.natDegree ≤ n) :
    momentFunctional (M a b) (polynomial n p * P) = price a b n * P.eval 0 := by
  conv_lhs => rhs; rw [P.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum,momentFunctional_sum,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [← Polynomial.smul_eq_C_mul,mul_smul_comm,momentFunctional_smul,polynomial_row,e.2.1,
      coeff_zero_eq_eval_zero,mul_comm]
  intro j hj h
  rw [← Polynomial.smul_eq_C_mul,mul_smul_comm,momentFunctional_smul,polynomial_row,
    e.2.2 j (Nat.pos_of_ne_zero h) ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hp),
    mul_zero]

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

def evenPrice (a b : ℝ) (n : ℕ) := a*factor a b (n+1) 0 * price a b n

def DualAt (a b : ℝ) (n : ℕ) (v : ℝ) (D : ℝ[X]) :=
  D.eval 0 = 1 ∧ ∀ P : ℝ[X], P.natDegree ≤ n →
    momentFunctional (M a b) (D*P) = v * P.eval 0

include ha hu hb hv

theorem next_price (n : ℕ) :
    price a b (n+1) + crossing a b (n+1) * price a b n =
      (1+crossing a b (n+1))*evenPrice a b n := by
  have e : factor a b (n+1) 0 * (1-a*b^(n+1)) = 1-b^(n+1) := by
    rw [factor,pow_zero,zero_add]
    exact div_mul_cancel₀ _ (geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le _).ne'
  rw [price,crossing,evenPrice]
  linear_combination a * factor a b (n+1) 0 * price a b n * e

theorem duals (n : ℕ) :
    (∃ D : ℝ[X], D.natDegree ≤ n ∧ DualAt a b n (price a b n) D) ∧
      ∃ D : ℝ[X], D.natDegree ≤ n+1 ∧ D.eval 1 = 0 ∧ DualAt a b n (evenPrice a b n) D := by
  obtain ⟨p,q,hp,hq,h⟩ := adjacent ha hu hb hv n
  refine ⟨⟨polynomial n p,polynomial_degree _ _,(polynomial_zero _ _).trans hp.1,
    fun _ => reproduce hp⟩,?_⟩
  let k := crossing a b (n+1)
  have hk : 0 < k := mul_pos (mul_pos ha (pow_pos hb _)) (factor_pos ha hu hb hv (Nat.succ_pos n))
  have hn := (add_pos one_pos hk).ne'
  refine ⟨(1+k)⁻¹ • (polynomial (n+1) q + k • polynomial n p),
    (natDegree_smul_le _ _).trans ((natDegree_add_le _ _).trans (max_le (polynomial_degree _ _)
      ((natDegree_smul_le _ _).trans ((polynomial_degree _ _).trans (Nat.le_succ _))))),
    ?_,?_,?_⟩
  · rw [eval_smul,eval_add,eval_smul,polynomial_one,polynomial_one,h]
    change (1+k)⁻¹ • (-k*total (n+1) p + k • total (n+1) p) = 0
    rw [smul_eq_mul,smul_eq_mul,neg_mul,neg_add_cancel,mul_zero]
  · rw [eval_smul,eval_add,eval_smul,polynomial_zero,polynomial_zero,hp.1,hq.1,
      smul_eq_mul,smul_eq_mul,mul_one,inv_mul_cancel₀ hn]
  intro P hP
  rw [smul_mul_assoc,add_mul,smul_mul_assoc,momentFunctional_smul,momentFunctional_add,
    momentFunctional_smul,reproduce hq (hP.trans (Nat.le_succ _)),reproduce hp hP,
    ← mul_assoc k,← add_mul,show price a b (n+1) + k * price a b n =
      (1+k)*evenPrice a b n from next_price ha hu hb hv n,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ hn,one_mul]

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
