import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.HankelDirection
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Degree of a pencil on a chosen set of masses -/

open Matrix Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {r K : ℕ}

private theorem column_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ[X]) (w : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ w j) :
    M.det.natDegree ≤ ∑ j, w j := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  exact (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans
    (sum_le_sum fun j _ => h _ j))

def affineMatrix (A B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ[X] :=
  A.map C + (X : ℝ[X]) • B.map C

theorem det_affine_coeff (A B : Matrix (Fin r) (Fin r) ℝ) :
    (affineMatrix A B).det.coeff r = B.det := by
  have hd (i j) : (affineMatrix A B i j).natDegree ≤ 1 := by
    simp only [affineMatrix,Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
    exact natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp))
  have h := coeff_det_of_column_natDegree_le (M := affineMatrix A B) (d := fun _ => 1) hd
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  rw [h]
  apply congrArg Matrix.det
  ext i j
  simp [affineMatrix]

theorem det_affine_eval (A B : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) :
    eval t (affineMatrix A B).det = (A + t • B).det := by
  change (evalRingHom t) (affineMatrix A B).det = _
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  change eval t (affineMatrix A B i j) = _
  simp [affineMatrix]
  exact mul_comm _ _

/-- Moving q rank-one terms costs at most q degrees, even if the
matrix is much larger. Only q columns of the Schur pencil vary. -/
theorem det_affine_degree {q : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin q) ℝ) (F : Matrix (Fin q) (Fin r) ℝ) :
    (affineMatrix A (B * F)).det.natDegree ≤ q := by
  let M := Matrix.fromBlocks (A.map C) ((X : ℝ[X]) • B.map C) (-(F.map C)) 1
  let w : Fin r ⊕ Fin q → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have he : M.det = (affineMatrix A (B * F)).det := by
    unfold M
    rw [det_fromBlocks_one₂₂,Matrix.mul_neg,sub_neg_eq_add,
      Matrix.smul_mul,affineMatrix,Matrix.map_mul]
  have h (i j) : (M i j).natDegree ≤ w j := by
    rcases i with i|i <;> rcases j with j|j
    · simp [M,w]
    · simp only [M,w,fromBlocks_apply₁₂,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul,map_apply]
      exact natDegree_mul_le.trans (by simp)
    · simp [M,w]
    · by_cases hi : i=j <;> simp [M,w,hi]
  rw [← he]
  simpa [Fintype.sum_sum_type,w] using column_degree M w h

/-- Select the rank-one factors corresponding to a set of nodes. -/
theorem moments_factor (r : ℕ) (d : Fin K → ℝ) (S : Finset (Fin K)) (x : Fin K → Bool) :
    ∃ (B : Matrix (Fin r) (Fin S.card) ℝ) (F : Matrix (Fin S.card) (Fin r) ℝ),
      moments r d (mask S) x = B * F := by
  let e := fun i => (S.equivFin.symm i).val
  refine ⟨.of (fun i l => (d (e l) ^ 2)^i.val),
    .of (fun l j => (d (e l) ^ 2)^j.val * d (e l) * spin x (e l)),?_⟩
  ext i j
  simp only [moments,of_apply,mask,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,
    Matrix.mul_apply]
  let f (k : Fin K) := (d k ^ 2)^i.val * ((d k ^ 2)^j.val * d k * spin x k)
  have h := Equiv.sum_comp S.equivFin.symm (fun k : S => f k.val)
  refine Eq.trans ?_ (h.trans (S.sum_attach f)).symm
  exact sum_congr rfl fun k _ => by unfold f; ring

#print axioms det_affine_coeff
#print axioms det_affine_degree
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
