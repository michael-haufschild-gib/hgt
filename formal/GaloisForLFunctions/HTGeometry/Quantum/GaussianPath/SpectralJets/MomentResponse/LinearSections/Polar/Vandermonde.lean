import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Longitudinal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Variations

/-! # The central value of the polarization polynomial

Real parts control the single, difference and sum factors of the
complex Vandermonde. The independent imaginary field is arbitrary. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
variable {K n : ℕ}

private theorem triangles (x : Fin K → ℂ) :
    (∏ ij, |side 1 (fun j => (x j).re) ij|) *
      (∏ ij, |side (-1) (fun j => (x j).re) ij|) ≤
      ‖∏ i, ∏ j ∈ Finset.Ioi i, (x j^2-x i^2)‖ := by
  rw [←prod_mul_distrib,Fintype.prod_prod_type,norm_prod]
  refine prod_le_prod (fun i _ => prod_nonneg fun j _ => by positivity) fun i _ => ?_
  rw [norm_prod]
  have he : Finset.Ioi i = univ.filter (fun j => i < j) := by ext; simp
  rw [he,prod_filter]
  refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
  simp only [side]
  by_cases hij : i < j
  · rw [if_pos hij,if_pos hij,if_pos hij,one_mul,neg_one_mul,sub_neg_eq_add,
      sq_sub_sq,norm_mul]
    rw [mul_comm ‖x j + x i‖]
    exact mul_le_mul (Complex.abs_re_le_norm (x j-x i)) (Complex.abs_re_le_norm (x j+x i))
      (abs_nonneg _) (norm_nonneg _)
  · simp only [if_neg hij,abs_one,one_mul,le_refl]

theorem vand_price (x : Fin K → ℂ) (h : factors (fun i => (x i).re)) :
    payment K^3 ≤ ‖vand x‖ := by
  have h₀ : 0 ≤ payment K := by unfold payment; positivity
  have h₁ : payment K ≤ ‖∏ i, x i‖ := by
    rw [norm_prod]
    exact h.1.trans (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => Complex.abs_re_le_norm _))
  have h₂ := (mul_le_mul h.2.1 h.2.2 h₀ (prod_nonneg fun _ _ => abs_nonneg _)).trans (triangles x)
  rw [vand,norm_mul,show payment K ^ 3 = payment K*payment K*payment K by ring]
  exact mul_le_mul h₂ h₁ h₀ (norm_nonneg _)

def target : ℝ := (1/9 : ℝ) * ((1/2:ℝ)^24)^3

theorem target_pos : 0 < target := by unfold target; positivity

theorem centre (x y : Coordinates (n+2) → ℝ) (h : factors (x ∘ axis n)) :
    (target*(n+2:ℕ))^((n+2)^2) ≤
      ‖MvPolynomial.eval (restrict n (fun i => (x i:ℂ)+Complex.I*y i)) (test n)‖ := by
  let z (j) := (x (axis n j):ℂ)+Complex.I*y (axis n j)
  have he : (fun i => (z i).re) = x ∘ axis n := by
    funext i
    simp [z]
  have hv := vand_price z (he.symm ▸ h)
  rw [complex_det,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul (multiplier_lower _) hv (by unfold payment; positivity)
    (abs_nonneg _))
  let K := n+2
  have hh : (target*(K:ℝ))^(K^2) = ((K:ℝ)/9)^(K^2)*payment K^3 := by
    rw [show target*(K:ℝ) = (K:ℝ)/9 * ((1/2:ℝ)^24)^3 by unfold target; ring,
      mul_pow,payment,pow_mul (1/2:ℝ) 24,←pow_mul ((1/2:ℝ)^24),←pow_mul ((1/2:ℝ)^24),
      Nat.mul_comm 3]
  exact hh.le

#print axioms centre

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
