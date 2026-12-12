import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! # Sizes of the flat blocks and the cost of a circuit net

There are two families of r blocks of size B. The parameter ball
has real dimension 2r², sufficient for a net of circuits of cost
at most r²/(4096K), including the scalar phase. -/

namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section

def width (K : ℕ) := 2^(16+Nat.log 2 K)
def copies (K : ℕ) := 2^(K-(17+Nat.log 2 K))
def price (K : ℕ) := copies K ^ 2 / (4096*K)

theorem width_lower (K : ℕ) : 32768*K ≤ width K := by
  unfold width
  rw [pow_add]
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
  rw [pow_succ'] at h
  change _ ≤ 65536*2^Nat.log 2 K
  omega

theorem width_upper {K : ℕ} (hk : 0 < K) : width K ≤ 65536*K := by
  unfold width
  rw [pow_add]
  exact Nat.mul_le_mul_left 65536 (Nat.pow_log_le_self 2 hk.ne')

private theorem short_log {K : ℕ} (hk : 128 ≤ K) : Nat.log 2 K < 4+K/16 := by
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [pow_add]
  have h := Nat.lt_two_pow_self (n:=K/16)
  change K < 16*2^(K/16)
  omega

theorem flat_dimension {K : ℕ} (hK : 128 ≤ K) :
    2*copies K * width K = 2^K := by
  unfold copies width
  rw [←pow_succ',←pow_add]
  have h := short_log hK
  exact congrArg (fun n : ℕ => 2^n) (by omega)

theorem many_copies {K : ℕ} (hK : 128 ≤ K) : 16*K ≤ copies K^2 := by
  have hl := short_log hK
  unfold copies
  rw [←pow_mul]
  apply (Nat.mul_le_mul_left 16 (Nat.lt_two_pow_self (n:=K)).le).trans
  change 2^4 * 2^K ≤ _
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Mesh 1/400 for circuits, 4096 choices for global phase. -/
def entropy (K s : ℕ) : ℝ :=
  4096*(((s:ℝ)+1)*(((K+1:ℝ)^2)*(1+4*(s:ℝ)/(1/400))^32)^s)

private theorem net_size {K s : ℕ} (hK : 128 ≤ K) (hs : s ≤ 2^(2*K)) :
    entropy K s ≤ (2:ℝ)^(K+(2*K+1)+(2*K+3*K*32)*s) := by
  have hk : 1 ≤ (2:ℝ)^(2*K) := one_le_pow₀ (by norm_num)
  have h₀ : (4096:ℝ) ≤ 2^K := by
    rw [show (4096:ℝ)=2^12 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : (s:ℝ) ≤ 2^(2*K) := by exact_mod_cast hs
  have h₁ : (s:ℝ)+1 ≤ 2^(2*K+1) := by rw [pow_succ]; linarith only [ht,hk]
  have h₂ : (K+1:ℝ)^2 ≤ 2^(2*K) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self (n:=K)) 2
  have h₃ : (1+4*(s:ℝ)/(1/400))^32 ≤ 2^(3*K*32) := by
    rw [pow_mul _ (3*K)]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 3*K=K+2*K by omega,pow_add]
    have h := mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (2:ℝ)^(2*K))
    linarith only [h,hk,ht]
  rw [entropy,pow_add _ (K+(2*K+1)),pow_add _ K,mul_assoc _ ((2:ℝ)^(2*K+1)),pow_mul _
    (2*K+3*K*32),pow_add _ (2*K) (3*K*32)]
  gcongr

theorem net_price {K : ℕ} (hK : 128 ≤ K) :
    entropy K (price K)*(3/4)^(copies K*copies K*2) < 1 := by
  let s := price K
  let r := copies K
  have hp : 0 < r := by unfold r copies; positivity
  have hs : 4096*K*s ≤ r^2 := Nat.mul_div_le _ _
  have hr : 16*K ≤ r^2 := many_copies hK
  have hs' : s ≤ 2^(2*K) := by
    apply (Nat.div_le_self (r^2) (4096*K)).trans
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ..)) 2
  have h₁ : entropy K s ^ 2 ≤ (2:ℝ)^(r*r) := by
    apply (pow_le_pow_left₀ (by unfold entropy; positivity) (net_size hK hs') 2).trans
    rw [←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    linarith only [hs,hr,hK]
  change entropy K s * (3/4)^(r*r*2) < 1
  have h₂ : (entropy K s * (3/4)^(r*r*2))^2 < 1 := by
    rw [mul_pow,←pow_mul,show r*r*2*2=4*(r*r) by ring,pow_mul (3/4:ℝ) 4]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (by positivity))
    rw [←mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  nlinarith only [h₂]

#print axioms flat_dimension
#print axioms many_copies
#print axioms net_price
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
