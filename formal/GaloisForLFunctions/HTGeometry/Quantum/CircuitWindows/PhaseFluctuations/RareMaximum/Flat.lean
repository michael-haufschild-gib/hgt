import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Frames

/-! # The isometry of block-constant vectors

Compression of a diagonal operator is diagonal with entries equal
to the arithmetic means of the original entries on the blocks. -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {B : ℕ} (e : I ≃ J × Fin B)

def flat : Matrix I J ℂ :=
  Matrix.of fun i j => if (e i).1=j then ((Real.sqrt B:ℂ)⁻¹) else 0

private theorem coefficient (B : ℕ) :
    star ((Real.sqrt B:ℂ)⁻¹)*(Real.sqrt B:ℂ)⁻¹ = (B:ℂ)⁻¹ := by
  rw [Complex.star_def,map_inv₀,Complex.conj_ofReal,←mul_inv,←Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

omit [DecidableEq I] in
private theorem compress_entry (v : I → ℂ) (j k : J) :
    ∑ i, star (flat e i j)*v i*flat e i k =
      if j=k then (B:ℂ)⁻¹ * ∑ b, v (e.symm (j,b)) else 0 := by
  rw [←Equiv.sum_comp e.symm (fun i => star (flat e i j)*v i*flat e i k),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [flat,Matrix.of_apply,Equiv.apply_symm_apply,if_true]
    by_cases h : j=k
    · simp only [if_pos h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_right_comm,coefficient]
    · simp only [if_neg h,mul_zero,Finset.sum_const_zero]
  · intro l _ hl
    simp only [flat,Matrix.of_apply,Equiv.apply_symm_apply,if_neg hl,star_zero,zero_mul,
      Finset.sum_const_zero]

omit [DecidableEq I] in
theorem flat_gram (hb : 0 < B) : (flat e)ᴴ*flat e=1 := by
  ext j k
  have h := compress_entry e (fun _ => 1) j k
  simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast hb.ne' : (B:ℂ) ≠ 0)] at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact h

theorem flat_diagonal (v : I → ℂ) :
    (flat e)ᴴ * diagonal v * flat e =
      diagonal (fun j => (B:ℂ)⁻¹ * ∑ b, v (e.symm (j,b))) := by
  ext j k
  rw [Matrix.mul_apply,diagonal_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  exact compress_entry e v j k

variable (q : I ≃ (Bool × J) × Fin B)

def signEntry (i : I) : ℂ := if (q i).1.1 then -1 else 1

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem sign_norm (i : I) : ‖signEntry q i‖ = 1 := by
  unfold signEntry
  split <;> simp only [norm_neg,norm_one]

omit [Fintype J] in
theorem sign_left :
    (wing (flat q) false)ᴴ*diagonal (signEntry q) = (wing (flat q) false)ᴴ := by
  ext j i
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  by_cases h : (q i).1=(false,j)
  · simp only [signEntry,h,Bool.false_eq_true,if_false,mul_one]
  · simp only [wing,submatrix_apply,id_eq,flat,Matrix.of_apply,if_neg h,star_zero,zero_mul]

omit [Fintype J] in
theorem sign_right :
    diagonal (signEntry q)*wing (flat q) true = -wing (flat q) true := by
  ext i j
  rw [Matrix.diagonal_mul,Matrix.neg_apply]
  by_cases h : (q i).1=(true,j)
  · simp only [signEntry,h,if_true,neg_one_mul]
  · simp only [wing,submatrix_apply,id_eq,flat,Matrix.of_apply,if_neg h,mul_zero,neg_zero]

#print axioms flat_gram
#print axioms flat_diagonal
#print axioms sign_left
#print axioms sign_right
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
