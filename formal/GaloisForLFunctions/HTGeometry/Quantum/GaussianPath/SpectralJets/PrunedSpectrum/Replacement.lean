import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic

/-! # Deleting coordinates to improve an integer response bound -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
variable {D : ℕ} {M a : ℝ}

private theorem cleared_cap (A : Matrix (Fin D) (Fin D) ℂ) (s : Fin D → ℂ)
    (hb : ∀ i j, ‖A i j * s j‖ ≤ M) :
    ‖A.det * ∏ j, s j‖ ≤ D.factorial * M^D := by
  rw [← Matrix.det_diagonal,← Matrix.det_mul,Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hterm (σ : Equiv.Perm (Fin D)) :
      ‖(((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ j, (A * diagonal s) (σ j) j‖ ≤ M^D := by
    have hs : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [norm_mul,hs,one_mul,norm_prod]
    simp only [Matrix.mul_diagonal]
    simpa using (Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
      (fun j _ => hb (σ j) j))
  simpa [Fintype.card_perm] using Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hterm σ)

/-- Rescale a small integral image to unit size. Cramer's rule gives
a factor of at least 1/a on any pivot in the support. -/
private theorem pivot (B : Matrix (Fin D) (Fin D) ℂ) (m : Fin D → ℤ)
    (j : Fin D) (hj : m j ≠ 0) (ha : 0 < a)
    (h : ∀ i, ‖∑ l, B i l * (m l : ℂ)‖ < a) :
    ∃ v : Fin D → ℂ, (∀ i, ‖v i‖ ≤ 1) ∧ ‖B.det‖ ≤ ‖(B.updateCol j v).det‖ * a := by
  let z (l : Fin D) := (m l : ℂ)
  have he : (B.updateCol j (B *ᵥ z)).det = B.det * z j := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hz : 1 ≤ ‖z j‖ := by
    rw [show z j = _ from rfl,Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hj
  refine ⟨(a:ℂ)⁻¹ • (B *ᵥ z),fun i => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact (inv_mul_le_iff₀ ha).mpr (by rw [mul_one]; exact (h i).le)
  rw [Matrix.det_updateCol_smul,he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,
    norm_mul,mul_comm _ a,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) hz

/-- If r successive pivots would violate the determinant floor, removing
fewer than r columns leaves a uniform lower bound on every nonzero
integer combination. Only upper bounds on the clearing factors enter. -/
theorem delete_columns (A : Matrix (Fin D) (Fin D) ℂ) (s : Fin D → ℂ)
    (hs : ∀ j, ‖s j‖ ≤ M) (hb : ∀ i j, ‖A i j * s j‖ ≤ M)
    (r : ℕ) (ha : 0 < a)
    (hdet : D.factorial * M^D * a^r < ‖A.det * ∏ j, s j‖) :
    ∃ S : Finset (Fin D), S.card < r ∧ ∀ m : Fin D → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) →
      ∃ i, a ≤ ‖∑ j, A i j * (m j : ℂ)‖ := by
  classical
  by_contra! h
  have aux (l : ℕ) (hl : l ≤ r) : ∃ (S : Finset (Fin D)) (B : Matrix (Fin D) (Fin D) ℂ),
      S.card = l ∧ (∀ i j, j ∉ S → B i j = A i j) ∧
      (∀ i j, ‖B i j * s j‖ ≤ M) ∧ ‖A.det‖ ≤ ‖B.det‖ * a^l := by
    induction l with
    | zero => exact ⟨∅,A,rfl,fun _ _ _ => rfl,hb,by simp⟩
    | succ l ih =>
      obtain ⟨S,B,hS,hBA,hB,hd⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨m,hm,hzero,hsmall⟩ := h S (by omega)
      obtain ⟨j,hj⟩ : ∃ j, m j ≠ 0 := Function.ne_iff.mp hm
      have hjS : j ∉ S := fun hjS => hj (hzero _ hjS)
      have he (i) : ∑ b, B i b * (m b : ℂ) = ∑ b, A i b * (m b : ℂ) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hmem : b ∈ S
        · simp [hzero b hmem]
        · rw [hBA i b hmem]
      obtain ⟨v,hv,hgrow⟩ := pivot B m j hj ha fun i => (he i).symm ▸ hsmall i
      refine ⟨insert j S,B.updateCol j v,by rw [Finset.card_insert_of_notMem hjS,hS],?_,?_,?_⟩
      · intro i b hmem
        rw [Finset.mem_insert,not_or] at hmem
        rw [Matrix.updateCol_ne hmem.1,hBA i b hmem.2]
      · intro i b
        by_cases hjb : b = j
        · subst b
          rw [Matrix.updateCol_self,norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hs j)
        · rw [Matrix.updateCol_ne hjb]
          exact hB i b
      · rw [pow_succ',←mul_assoc]
        exact hd.trans (mul_le_mul_of_nonneg_right hgrow (pow_nonneg ha.le _))
  obtain ⟨_,B,_,_,hB,hd⟩ := aux r le_rfl
  apply hdet.not_ge
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
  rw [mul_right_comm,←norm_mul]
  exact mul_le_mul_of_nonneg_right (cleared_cap B s hB) (pow_nonneg ha.le _)

#print axioms delete_columns
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
