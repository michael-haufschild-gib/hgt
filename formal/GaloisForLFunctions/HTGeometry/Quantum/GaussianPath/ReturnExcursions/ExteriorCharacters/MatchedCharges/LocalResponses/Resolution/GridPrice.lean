import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Exponential price of resolving every local response -/

open Filter
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
noncomputable section

/-- The joint grid for all local Pauli readings costs less than the square root
 of the margin left by inverse-window energy resolution. -/
theorem fine_grid_price : ∀ᶠ K : ℕ in atTop, ∀ r≤12*K, ∀ q≤2^K,
    (((2*2^(2^K/(4096*K))*q+1)^r:ℕ):ℝ)≤(451/450:ℝ)^(2^K) := by
  have hlim : Tendsto (fun K : ℕ => (K:ℝ)^2/(2:ℝ)^K) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  filter_upwards [eventually_ge_atTop 2,
    hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/153600)] with K hK hsmall
  intro r hr q hq
  let b := 2^K/(4096*K)
  have hpoly : 153600*K^2≤2^K := by
    change (K:ℝ)^2/(2:ℝ)^K<1/153600 at hsmall
    rw [div_lt_iff₀ (by positivity)] at hsmall
    exact_mod_cast (show 153600*(K:ℝ)^2≤2^K by linarith only [hsmall])
  have hdiv : b*(4096*K)≤2^K := Nat.div_mul_le_self ..
  have hpow : 320*((b+K+2)*(12*K))≤2^K := by
    nlinarith only [hpoly,hdiv,Nat.mul_le_mul_right K hK]
  have hbase : 2*2^b*q+1≤2^(b+K+2) := by
    rw [pow_add,pow_add]
    nlinarith only [Nat.mul_le_mul_left (2*2^b) hq,
      (show 1≤2^b*2^K from Nat.succ_le_of_lt (by positivity))]
  have hn : (2*2^b*q+1)^r≤2^((b+K+2)*(12*K)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hbase r).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hc : (2:ℝ)≤(451/450:ℝ)^320 := by
    rw [show (320:ℕ)=20*16 by norm_num,pow_mul]
    exact (show (2:ℝ)≤(47/45:ℝ)^16 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (47/45:ℝ)≤(451/450:ℝ)^20) 16)
  calc
    _ ≤ (2:ℝ)^((b+K+2)*(12*K)) := by exact_mod_cast hn
    _ ≤ ((451/450:ℝ)^320)^((b+K+2)*(12*K)) := pow_le_pow_left₀ (by norm_num) hc _
    _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) hpow

#print axioms fine_grid_price
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses
