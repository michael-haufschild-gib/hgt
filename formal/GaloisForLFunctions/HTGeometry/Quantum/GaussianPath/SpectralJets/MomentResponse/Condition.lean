import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Replacement

/-! # Removing ill-conditioned coordinates of a first derivative matrix

Here coefficients can be arbitrary complex numbers. A prescribed pivot
bounds the scaling cost of replacing its column by a unit-size vector. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open private cleared_cap from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Replacement
variable {K : ℕ} {c : ℝ}
abbrev Square (K : ℕ) := Matrix (Fin K) (Fin K) ℂ

/-- Outside the deleted columns S, the sup norm of the response
dominates every individual coefficient. -/
def Controls (A : Square K) (S : Finset (Fin K)) (c : ℝ) : Prop :=
  ∀ v : Fin K → ℂ, (∀ j ∈ S, v j = 0) → ∀ j, ∃ i, c * ‖v j‖ ≤ ‖(A *ᵥ v) i‖

private theorem replace_one (A : Square K) (v : Fin K → ℂ)
    (j : Fin K) (h : ∀ i, ‖(A *ᵥ v) i‖ < c * ‖v j‖) :
    ∃ w : Fin K → ℂ, (∀ i, ‖w i‖ ≤ 1) ∧ ‖A.det‖ ≤ ‖(A.updateCol j w).det‖ * c := by
  have he : (A.updateCol j (A *ᵥ v)).det = A.det * v j := by
    rw [←Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  have hp := (norm_nonneg _).trans_lt (h j)
  refine ⟨((c * ‖v j‖ : ℝ):ℂ)⁻¹ • (A *ᵥ v),fun i => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact (h i).le)
  rw [Matrix.det_updateCol_smul,he,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hp.le,norm_mul,mul_assoc,le_inv_mul_iff₀ hp]
  exact le_of_eq (by ring)

/-- A volume lower bound gives a coordinate subspace with a
uniform inverse estimate on its entire span. -/
theorem condition (A : Square K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (r : ℕ) (hc : 0 < c) (hd : (K.factorial:ℝ)*c^r < ‖A.det‖) :
    ∃ S : Finset (Fin K), S.card < r ∧ Controls A S c := by
  classical
  by_contra! h
  have aux (l : ℕ) (hl : l ≤ r) : ∃ (S : Finset (Fin K)) (B : Square K),
      S.card = l ∧ (∀ i j, j ∉ S → B i j = A i j) ∧
      (∀ i j, ‖B i j‖ ≤ 1) ∧ ‖A.det‖ ≤ ‖B.det‖*c^l := by
    induction l with
    | zero => exact ⟨∅,A,rfl,fun _ _ _ => rfl,hA,by simp⟩
    | succ l ih =>
      obtain ⟨S,B,hS,hBA,hB,hd'⟩ := ih (Nat.le_of_succ_le hl)
      have hfail := h S (by omega)
      unfold Controls at hfail
      push Not at hfail
      obtain ⟨v,hv,j,hsmall⟩ := hfail
      have hj : j ∉ S := by
        intro hm
        have hs := hsmall j
        rw [hv j hm,norm_zero,mul_zero] at hs
        exact (norm_nonneg _).not_gt hs
      have he : B *ᵥ v = A *ᵥ v := by
        funext i
        simp only [Matrix.mulVec,dotProduct]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b ∈ S
        · simp only [hv b hb,mul_zero]
        · rw [hBA i b hb]
      obtain ⟨w,hw,hgrow⟩ := replace_one B v j (by rw [he]; exact hsmall)
      refine ⟨insert j S,B.updateCol j w,by rw [card_insert_of_notMem hj,hS],?_,?_,?_⟩
      · intro i b hm
        rw [mem_insert,not_or] at hm
        rw [Matrix.updateCol_ne hm.1,hBA i b hm.2]
      · intro i b
        by_cases hb : b = j
        · subst b
          rw [Matrix.updateCol_self]
          exact hw i
        · rw [Matrix.updateCol_ne hb]
          exact hB i b
      · rw [pow_succ',←mul_assoc]
        exact hd'.trans (mul_le_mul_of_nonneg_right hgrow (pow_nonneg hc.le _))
  obtain ⟨_,B,_,_,hb,he⟩ := aux r le_rfl
  have hcap : ‖B.det‖ ≤ (K.factorial:ℝ) := by
    simpa using cleared_cap B (fun _ => 1) (M:=1) (by simpa using hb)
  exact hd.not_ge (he.trans (mul_le_mul_of_nonneg_right hcap (pow_nonneg hc.le _)))

#print axioms condition
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
