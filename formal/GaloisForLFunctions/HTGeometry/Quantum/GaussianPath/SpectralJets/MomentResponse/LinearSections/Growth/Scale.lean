import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The radius for the Gaussian extrapolation argument

Taking the eighth root makes the cost of the Hamming tail
exponentially small in the square of the radius. -/

open Filter Real
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
noncomputable section

def radius (K : ℕ) : ℝ := (K:ℝ) ^ (1/8:ℝ)

theorem radius_nonneg (K : ℕ) : 0 ≤ radius K := by unfold radius; positivity

theorem radius_pow (K : ℕ) : radius K ^ 8 = K := by
  rw [radius,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem radius_large : Tendsto radius atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop

theorem mesh_power {K : ℕ} (h : 2 ≤ radius K) : 2*(K:ℝ)^26 ≤ radius K ^ 209 := by
  rw [←radius_pow K,←pow_mul,pow_succ' (radius K) 208]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg (radius_nonneg K) _)

theorem price_tail :
    ∀ᶠ K : ℕ in atTop, 8*(K:ℝ)^4 * Real.exp (-(radius K^2)) ≤ 1 := by
  filter_upwards [radius_large.eventually (eventually_ge_atTop (8*(Nat.factorial 17:ℝ))),
    radius_large.eventually (eventually_ge_atTop 1)] with K h₁ h₂
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  apply le_trans _ (Real.pow_div_factorial_le_exp _ (sq_nonneg (radius K)) 17)
  rw [le_div_iff₀ (by positivity),←radius_pow K,←pow_mul,pow_succ (radius K^2) 16,
    ←pow_mul,mul_comm (8:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₁.trans (by rw [sq]; exact le_mul_of_one_le_right (radius_nonneg K) h₂))
    (pow_nonneg (radius_nonneg K) _)

#print axioms radius_pow
#print axioms price_tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Growth
