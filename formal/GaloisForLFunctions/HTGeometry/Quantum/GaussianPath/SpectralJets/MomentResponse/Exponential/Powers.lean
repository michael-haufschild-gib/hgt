import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Parameters
import Mathlib.Data.Nat.Factorial.Basic

/-! # Dimension and determinant costs at truncated moment order -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
noncomputable section
variable {K d : ℕ}

theorem radius_pos (hK : 0 < K) (d : ℕ) : 0 < radius K d := by
  unfold radius
  positivity

theorem radius_le (hK : 1 ≤ K) (d : ℕ) : radius K d ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hK))

theorem volume_cost (hK : 2 ≤ K) (hd : d ≤ K) (hD : 2^K ≤ K^d)
    {v : ℝ} (h : (1/(K:ℝ)^4)^(d^2) ≤ ((2^K:ℕ):ℝ)^d * ((K:ℝ)^2)^(d^2) * v) :
    (d.factorial:ℝ) * (radius K d^8)^(d/8+1) < v := by
  have hk : 1 < (K:ℝ) := by exact_mod_cast (show 1 < K from hK)
  have hp : 0 < d := by
    by_contra! hn
    rw [show d = 0 by omega,pow_zero] at hD
    exact (Nat.lt_two_pow_self (n:=K)).not_ge (by omega)
  have hdim : ((2^K:ℕ):ℝ)^d ≤ (K:ℝ)^(d^2) := by
    rw [pow_two,pow_mul (K:ℝ)]
    exact_mod_cast Nat.pow_le_pow_left hD d
  have hv : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by positivity)
  have hval : 1/(K:ℝ)^(7*d^2) ≤ v := by
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdim (by positivity)) hv.le)
    rw [div_pow,one_pow,←pow_mul,←pow_mul,←pow_add,div_le_iff₀ (by positivity),
      mul_right_comm,←pow_add] at h'
    rw [div_le_iff₀ (by positivity),mul_comm,show 7*d^2 = d^2+2*d^2+4*d^2 by ring]
    exact h'
  have hf : (d.factorial:ℝ) ≤ (K:ℝ)^d := by
    exact_mod_cast (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd d)
  apply lt_of_lt_of_le _ hval
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf (pow_nonneg (by unfold radius; positivity) _))
  rw [radius,div_pow,one_pow,div_pow,one_pow,←pow_mul,←pow_mul,←mul_div_assoc,mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  apply pow_lt_pow_right₀ hk
  have h₁ : d ≤ d^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hp
  have h₂ := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ d (by norm_num : 0 < 8))
    (show 0 < 8*d by omega)
  linarith only [h₁,h₂]

theorem charge_cost (hK : 3 ≤ K) (hd : 1 ≤ d) (he : d ≤ K) :
    (2*(d:ℝ)+1)^d * (2*radius K d) ≤ 1/(K:ℝ)^2 := by
  have hk : 3 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 1 ≤ (K:ℝ) := by linarith only [hk]
  have hd' : (d:ℝ) ≤ K := by exact_mod_cast he
  have hb : 2*(d:ℝ)+1 ≤ (K:ℝ)^2 := by
    nlinarith only [hk,hd',mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α:=ℝ) K)]
  rw [radius,←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ ((K:ℝ)^2)^d * K * (K:ℝ)^2 := by gcongr; linarith only [hk]
    _ = (K:ℝ)^(2*d+1+2) := by rw [pow_add _ (2*d+1) 2,pow_succ _ (2*d),pow_mul]
    _ ≤ _ := pow_le_pow_right₀ hp (by omega)

theorem rotation_cost (hK : 3 ≤ K) (hd : 3 ≤ d) (hD : 2^K ≤ K^d)
    {m : ℝ} (hm : m ≤ 12*K) :
    4*(radius K d^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(radius K d^19/(K:ℝ)^2) ≤ 1/(K:ℝ)^2 := by
  have hk : 3 ≤ (K:ℝ) := by exact_mod_cast hK
  have hx : 1 ≤ (K:ℝ) := by linarith only [hk]
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hx
  have hs : Real.sqrt m ≤ (K:ℝ)^2 := by
    apply (Real.sqrt_le_iff).mpr
    rw [←pow_mul]
    have h3 := pow_le_pow_left₀ (by norm_num) hk 3
    constructor
    · positivity
    · rw [show 2*2 = 3+1 by rfl,pow_succ]
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith only [h3]) hp.le)
  have hr := radius_pos (by omega : 0 < K) d
  have he : 4*(radius K d^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(radius K d^19/(K:ℝ)^2) =
      4*((2:ℝ)^K)^2*Real.sqrt m*(K:ℝ)^2 * radius K d := by field_simp
  rw [he,radius,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (K:ℝ)^2*((K:ℝ)^d)^2*(K:ℝ)^2*(K:ℝ)^2*(K:ℝ)^2 := by
      have h₄ : 4 ≤ (K:ℝ)^2 := by nlinarith only [hk]
      have h₂ : (2:ℝ)^K ≤ (K:ℝ)^d := by exact_mod_cast hD
      gcongr
    _ = (K:ℝ)^(2+d*2+2+2+2) := by rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    _ ≤ _ := pow_le_pow_right₀ hx (by omega)

#print axioms volume_cost
#print axioms charge_cost
#print axioms rotation_cost
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
