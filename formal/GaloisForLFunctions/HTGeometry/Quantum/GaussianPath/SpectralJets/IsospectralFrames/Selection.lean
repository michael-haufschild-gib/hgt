import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Real.Basic

/-! # Selecting one projective basis from separating measurements -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {I : Type*}

/-- A pivot for the first column is found by testing the vector of cofactors
of the independent rows already selected on the remaining columns. -/
theorem select_rows {d : ℕ} (f : I → Fin d → ℝ)
    (h : ∀ c : Fin d → ℝ, c ≠ 0 → ∃ i, ∑ j, c j * f i j ≠ 0) :
    ∃ a : Fin d → I, (Matrix.of fun i j => f (a i) j).det ≠ 0 := by
  induction d with
  | zero => exact ⟨Fin.elim0,by rw [det_fin_zero]; exact one_ne_zero⟩
  | succ d ih =>
    have ht (c : Fin d → ℝ) (hc : c ≠ 0) : ∃ i, ∑ j, c j * f i j.succ ≠ 0 := by
      have hn : (Fin.cons 0 c : Fin (d+1) → ℝ) ≠ 0 :=
        fun h₀ => hc (funext fun j => congrFun h₀ j.succ)
      simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add] using h _ hn
    obtain ⟨a,ha⟩ := ih (fun i j => f i j.succ) ht
    let M := Matrix.of fun i j => f (a i) j
    let c (j : Fin (d+1)) := (-1:ℝ)^j.val * (M.submatrix id j.succAbove).det
    have hc : c ≠ 0 := by
      intro hz
      apply ha
      simpa only [c,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,Pi.zero_apply,M,
        Matrix.submatrix,id_eq,Matrix.of_apply] using congrFun hz 0
    obtain ⟨i,hi⟩ := h c hc
    let b : Fin (d+1) → I := Fin.cons i a
    refine ⟨b,?_⟩
    rw [det_succ_row_zero]
    apply ne_of_eq_of_ne _ hi
    refine sum_congr rfl fun j _ => ?_
    have he : (Matrix.of fun k l => f (b k) l).submatrix Fin.succ j.succAbove =
        M.submatrix id j.succAbove := by
      ext k l
      simp only [b,M,submatrix_apply,of_apply,Fin.cons_succ,id_eq]
    rw [he]
    exact mul_right_comm _ _ _

/-- The constant row and d tests suffice whenever the tests separate every
nonzero charge of total mass zero on d+1 levels. -/
theorem select_projective {d : ℕ} (f : I → Fin (d+1) → ℝ)
    (h : ∀ c : Fin (d+1) → ℝ, c ≠ 0 → ∑ j, c j = 0 → ∃ i, ∑ j, c j * f i j ≠ 0) :
    ∃ a : Fin d → I, (Matrix.of (Fin.cons (fun _ => (1:ℝ)) (fun i j => f (a i) j))).det ≠ 0 := by
  let g (i : I) (j : Fin d) := f i j.succ - f i 0
  have hs (c : Fin d → ℝ) (hc : c ≠ 0) : ∃ i, ∑ j, c j * g i j ≠ 0 := by
    let b : Fin (d+1) → ℝ := Fin.cons (-∑ j, c j) c
    have hn : b ≠ 0 := fun hz => hc (funext fun j => congrFun hz j.succ)
    obtain ⟨i,hi⟩ := h b hn (by simp [b,Fin.sum_univ_succ])
    refine ⟨i,?_⟩
    simp only [g,mul_sub,sum_sub_distrib,←Finset.sum_mul]
    simpa only [b,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_mul,neg_add_eq_sub] using hi
  obtain ⟨a,ha⟩ := select_rows g hs
  refine ⟨a,fun hz => ?_⟩
  obtain ⟨b,hb,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have ht : b 0 + ∑ j : Fin d, b j.succ = 0 := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun he 0
  have hv : (fun j : Fin d => b j.succ) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero ha
    funext i
    change ∑ j : Fin d, (f (a i) j.succ - f (a i) 0) * b j.succ = 0
    simp only [sub_mul,sum_sub_distrib,←Finset.mul_sum]
    have hr : f (a i) 0 * b 0 + ∑ j : Fin d, f (a i) j.succ * b j.succ = 0 := by
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun he i.succ
    rw [eq_neg_of_add_eq_zero_left ht, mul_neg,neg_add_eq_sub] at hr
    exact hr
  have h₀ : b 0 = 0 := by
    simpa only [show ∀ j : Fin d, b j.succ = 0 from congrFun hv,sum_const_zero,add_zero] using ht
  exact hb (funext fun j => Fin.cases h₀ (congrFun hv) j)

#print axioms select_projective
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
