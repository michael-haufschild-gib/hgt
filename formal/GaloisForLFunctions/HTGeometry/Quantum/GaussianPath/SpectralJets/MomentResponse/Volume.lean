import GaloisForLFunctions.HTGeometry.CauchyBinet
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Detector

/-! # From the odd determinant to a set of individual energy rows -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
variable {K D : ℕ}

/-- Cauchy–Binet with the weight kept as a product, avoiding
a second factorial. -/
theorem select_rows [Nonempty (Fin D)] (E : Fin D → ℝ) (A : Matrix (Fin D) (Fin K) ℂ)
    {M : ℝ} (he : ∀ j, |E j| ≤ M) :
    let W := Matrix.of fun (i : Fin K) j => (E j:ℂ)^(2*i.val+1)
    ∃ f : Fin K → Fin D,
      ‖(W*A).det‖ ≤ (D:ℝ)^K * M^(K^2) * ‖(A.submatrix f id).det‖ := by
  intro W
  obtain ⟨f,_,hf⟩ := exists_max_image univ
    (fun f : Fin K → Fin D => ‖(A.submatrix f id).det‖) univ_nonempty
  refine ⟨f,?_⟩
  rw [det_mul_eq_sum_fun]
  apply (norm_sum_le ..).trans
  have hw (g : Fin K → Fin D) : ‖∏ a, W a (g a)‖ ≤ M^(K^2) := by
    rw [norm_prod,←odd_degree K,←prod_pow_eq_pow_sum]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [show W i (g i) = (E (g i):ℂ)^(2*i.val+1) from rfl,
      norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he _) _
  calc
    _ ≤ ∑ _ : Fin K → Fin D, M^(K^2) * ‖(A.submatrix f id).det‖ := by
      refine sum_le_sum fun g hg => ?_
      rw [norm_mul]
      exact mul_le_mul (hw g) (hf g hg) (norm_nonneg _) ((norm_nonneg _).trans (hw g))
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,mul_assoc]

theorem row_injective {f : Fin K → Fin D} (A : Matrix (Fin D) (Fin K) ℂ)
    (hn : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro i j he
  by_contra hij
  exact hn (Matrix.det_zero_of_row_eq hij (by funext l; rw [submatrix_apply,submatrix_apply,he]))

/-- Losing K/q rows costs K raised to 8qK in slope resolution. -/
def resolution (K q : ℕ) : ℝ := 1/(K:ℝ)^(8*q*K)

theorem volume_price (K q : ℕ) (hK : 2 ≤ K) (hq : 0 < q) {v : ℝ}
    (h : (1/(K:ℝ)^4)^(K^2) ≤ ((2^K:ℕ):ℝ)^K * ((K:ℝ)^2)^(K^2) * v) :
    (K.factorial:ℝ)*resolution K q^(K/q+1) < v := by
  let r := K/q+1
  have hk : 1 < (K:ℝ) := by exact_mod_cast (show 1 < K from hK)
  have hd : ((2^K:ℕ):ℝ)^K ≤ (K:ℝ)^(K^2) := by
    rw [pow_two, pow_mul (K:ℝ)]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.pow_le_pow_left hK K) K)
  have ht : K < q*r := by
    rw [show q*r = q*(K/q+1) from rfl,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hv : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  have hval : 1/(K:ℝ)^(7*K^2) ≤ v := by
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) hv.le)
    rw [div_pow,one_pow,←pow_mul,←pow_mul,←pow_add,div_le_iff₀ (by positivity),
      mul_right_comm,←pow_add] at h'
    rw [div_le_iff₀ (by positivity),mul_comm,show 7*K^2 = K^2+2*K^2+4*K^2 by ring]
    exact h'
  apply lt_of_lt_of_le _ hval
  have hf : (K.factorial:ℝ) ≤ (K:ℝ)^K := by exact_mod_cast Nat.factorial_le_pow K
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf (pow_nonneg (by unfold resolution; positivity) _))
  rw [resolution,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  apply pow_lt_pow_right₀ hk
  have h₁ : K ≤ K^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_left ht (show 0 < 8*K by omega)
  change K+7*K^2 < 8*q*K*r
  linarith only [h₁,h₂]

#print axioms select_rows
#print axioms volume_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
