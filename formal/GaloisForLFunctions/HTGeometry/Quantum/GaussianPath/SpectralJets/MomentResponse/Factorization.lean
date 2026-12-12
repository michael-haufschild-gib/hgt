import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.SpinSum
import Mathlib.LinearAlgebra.Vandermonde

/-! # The longitudinal odd moment determinant at a diagonal field -/

open Real Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
variable {K : ℕ}

def oddBlock (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => moment z (2*i.val+1) j

private def coeff (z : Fin K → ℝ) (n k : ℕ) : ℝ :=
  (n.choose k:ℝ) * iteratedDeriv k tanh 0 * iteratedDeriv (n-k) (partition z) 0

private def triangular (z : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => coeff z (2*i.val+1) (2*j.val+1)

private theorem odd_sum (f : ℕ → ℝ) (h : ∀ i, f (2*i) = 0) (m : ℕ) :
    ∑ a ∈ range (2*m), f a = ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,h,add_zero,
      sum_range_succ (fun i => f (2*i+1))]

private theorem row (z : Fin K → ℝ) (i j : Fin K) :
    oddBlock z i j = ∑ l, triangular z i l * z j ^ (2*l.val+1) := by
  let n := 2*i.val+1
  let f (k : ℕ) := coeff z n k * z j ^ k
  have hf (a) : f (2*a) = 0 := by
    simp only [f,coeff,even_zero (show Even (2*a) from ⟨a,two_mul a⟩),mul_zero,zero_mul]
  calc
    _ = ∑ k ∈ range (n+1), f k := by
      rw [oddBlock,Matrix.of_apply,moment_expansion]
      exact sum_congr rfl fun k _ => by dsimp [f,n,coeff]; ring
    _ = ∑ l ∈ range (i.val+1), f (2*l+1) := by
      rw [show n+1 = 2*(i.val+1) by unfold n; omega,odd_sum f hf]
    _ = ∑ l ∈ range K, f (2*l+1) := by
      apply sum_subset (range_mono i.isLt)
      intro l _ hl
      rw [mem_range] at hl
      have hn : n < 2*l+1 := by unfold n; omega
      simp only [f,coeff,Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,zero_mul]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun l => f (2*l+1)) K).symm

private theorem factorization (z : Fin K → ℝ) :
    oddBlock z = triangular z * ((vandermonde (fun j => z j ^ 2))ᵀ * diagonal z) := by
  ext i j
  rw [row,Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,vandermonde_apply,←pow_mul,pow_succ]

/-- The common partition function contributes only its value at zero.
All other mixed terms lie below the diagonal. -/
theorem odd_det (z : Fin K → ℝ) :
    (oddBlock z).det =
      (∏ i : Fin K, iteratedDeriv (2*i.val+1) tanh 0 * partition z 0) *
      ((vandermonde (fun j => z j ^ 2)).det * ∏ j, z j) := by
  have ht : (triangular z).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    simp only [triangular,Matrix.of_apply,coeff,Nat.choose_eq_zero_of_lt
      (show 2*i.val+1 < 2*j.val+1 by omega),Nat.cast_zero,zero_mul]
  rw [factorization,det_mul,det_mul,det_transpose,det_diagonal,det_of_lowerTriangular _ ht]
  simp only [triangular,Matrix.of_apply,coeff,Nat.choose_self,Nat.cast_one,one_mul,
    Nat.sub_self,iteratedDeriv_zero]

theorem odd_regular (z : Fin K → ℝ) (hz : ∀ j, z j ≠ 0)
    (h : Function.Injective (fun j => z j ^ 2)) : (oddBlock z).det ≠ 0 := by
  rw [odd_det]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (odd_ne _) (partition_ne z))
    (mul_ne_zero (det_vandermonde_ne_zero_iff.mpr h) (prod_ne_zero_iff.mpr fun j _ => hz j))

theorem odd_witness (K : ℕ) : ∃ z : Fin K → ℝ, (oddBlock z).det ≠ 0 := by
  refine ⟨fun i => (i.val:ℝ)+1,odd_regular _ (fun i => by positivity) ?_⟩
  intro i j hij
  have h := (sq_eq_sq₀ (show 0 ≤ (i.val:ℝ)+1 by positivity)
    (show 0 ≤ (j.val:ℝ)+1 by positivity)).mp hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))

#print axioms odd_det
#print axioms odd_witness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
