import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # One column per block suffices for a mean-square approximation -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B J : Type*} [Fintype B] [Nonempty B]

/-- Some column of a block costs at most the average squared error,
even in the presence of the error already incurred by other blocks. -/
private theorem one_column (v : B → E) (R : E) :
    let q : ℝ := Fintype.card B
    ∃ j, ‖R + (q • v j - ∑ b, v b)‖^2 ≤ ‖R‖^2 + q * ∑ b, ‖v b‖^2 := by
  classical
  intro q
  let M := ∑ b, v b
  let y := R-M
  have hq : 0≤q := Nat.cast_nonneg _
  have he (b : B) : ‖R+(q • v b-M)‖^2 =
      ‖y‖^2+(2*q)*inner ℝ y (v b)+q^2*‖v b‖^2 := by
    rw [show R+(q • v b-M)=y+q • v b by dsimp only [y]; abel,
      norm_add_sq_real,inner_smul_right,norm_smul,Real.norm_of_nonneg hq,mul_pow]
    ring
  have hlin : ∑ b, inner ℝ y (v b)=inner ℝ y M := (inner_sum univ v y).symm
  have hsum : (∑ b, ‖R+(q • v b-M)‖^2) ≤ ∑ _b : B, (‖R‖^2+q*∑ b, ‖v b‖^2) := by
    conv_lhs => simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,hlin]
    rw [sum_const,card_univ,nsmul_eq_mul]
    change q*‖y‖^2+2*q*inner ℝ y M+q^2*(∑ b, ‖v b‖^2) ≤ q*(‖R‖^2+q*∑ b, ‖v b‖^2)
    rw [show ‖y‖^2=‖R‖^2-2*inner ℝ R M+‖M‖^2 from norm_sub_sq_real R M,
      show inner ℝ y M=inner ℝ R M-‖M‖^2 by simp only [y,inner_sub_left,real_inner_self_eq_norm_sq]]
    linarith only [mul_nonneg hq (sq_nonneg ‖M‖)]
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨j,hj⟩

/-- Selecting one column in each block of size q and rescaling by q
approximates the sum of all columns. The squared error is at most q
times their total squared norm. -/
theorem select_columns [Fintype J] (v : J → B → E) :
    ∃ f : J → B,
      ‖(∑ j, (Fintype.card B:ℝ) • v j (f j)) - ∑ j, ∑ b, v j b‖^2 ≤
        (Fintype.card B:ℝ) * ∑ j, ∑ b, ‖v j b‖^2 := by
  classical
  let q : ℝ := Fintype.card B
  let err (j : J) (b : B) := q • v j b - ∑ k, v j k
  have h (S : Finset J) : ∃ f : J → B, ‖∑ j∈S, err j (f j)‖^2 ≤ q*∑ j∈S, ∑ b, ‖v j b‖^2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary B,by simp⟩
    | @insert j S hj ih =>
      obtain ⟨f,hf⟩ := ih
      let R := ∑ i∈S, err i (f i)
      obtain ⟨b,hb⟩ := one_column (v j) R
      let g := Function.update f j b
      have hrest : ∑ i∈S, err i (g i)=R := by
        apply sum_congr rfl
        intro i hi
        have hne : i≠j := fun he => hj (he ▸ hi)
        rw [show g i=f i from Function.update_of_ne hne b f]
      refine ⟨g,?_⟩
      rw [sum_insert hj,sum_insert hj,hrest,show g j=b from Function.update_self ..,add_comm (err j b),mul_add]
      change ‖R+err j b‖^2 ≤ _
      apply hb.trans
      rw [add_comm (q*∑ b, ‖v j b‖^2)]
      exact add_le_add hf le_rfl
  obtain ⟨f,hf⟩ := h univ
  refine ⟨f,?_⟩
  simpa only [err,sum_sub_distrib,q] using hf

#print axioms select_columns
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
