import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Scale
import Mathlib.Data.Nat.Factorial.Basic

/-! # Exponential resolution at the full moment order

The spectral dimension, the determinant price and the fixed
charge alphabet all cost a constant number of bits per site. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
noncomputable section
open FiniteDates
variable {K : ℕ}

def rate : ℕ := 20480

def r (K : ℕ) : ℝ := 1/(2:ℝ)^(rate*K)

def horizon (K : ℕ) : ℝ := (2:ℝ)^(390000*K)

theorem r_pos (K : ℕ) : 0 < r K := by unfold r; positivity

theorem r_le (K : ℕ) : r K ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))

theorem horizon_pos (K : ℕ) : 0 < horizon K := by unfold horizon; positivity

theorem horizon_price (hK : 1 ≤ K) {T : ℝ} (ht : horizon K ≤ T) :
    2*((4:ℝ)^K)^2 ≤ T*r K^19 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (pow_pos (r_pos K) 19).le)
  rw [horizon,r,div_pow,one_pow,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_mul,←pow_succ',←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold rate; omega)

theorem forms_price (hK : 1 ≤ K) : (7:ℝ)^K*(2*r K) ≤ 1/(K:ℝ)^2 := by
  have hx : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  have hk : 0 < K := hK
  rw [r,←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₁ : (7:ℝ)^K ≤ (2^3)^K := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by norm_num : (0:ℝ) ≤ 2))
    (pow_le_pow_left₀ (Nat.cast_nonneg K) hx 2) (by positivity) (by positivity)).trans
  rw [←pow_mul,←pow_succ,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold rate; omega)

theorem error_price (hK : 3 ≤ K) {m : ℝ} (hm : m ≤ 12*K) :
    4*(r K^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(r K^19/(K:ℝ)^2) ≤ 1/(K:ℝ)^2 := by
  have hk : 3 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by positivity
  have hx : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  have hs : Real.sqrt m ≤ (K:ℝ)^2 := by
    apply (Real.sqrt_le_iff).mpr
    rw [←pow_mul]
    have h₃ := pow_le_pow_left₀ (by norm_num) hk 3
    refine ⟨sq_nonneg _,?_⟩
    rw [show 2*2 = 3+1 by rfl,pow_succ]
    exact hm.trans (mul_le_mul_of_nonneg_right (by linarith only [h₃]) hp.le)
  have hr := r_pos K
  have he : 4*(r K^10)^2*((2:ℝ)^K)^2*Real.sqrt m/(r K^19/(K:ℝ)^2) =
      4*((2:ℝ)^K)^2*Real.sqrt m*(K:ℝ)^2*r K := by field_simp
  rw [he,r,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hb : (K:ℝ)^2 ≤ ((2:ℝ)^K)^2 := pow_le_pow_left₀ (by positivity) hx _
  have hd : (4:ℝ) ≤ ((2:ℝ)^K)^2 := (by nlinarith only [hk] : (4:ℝ) ≤ (K:ℝ)^2).trans hb
  calc
    _ ≤ ((2:ℝ)^K)^2 * ((2:ℝ)^K)^2 * ((2:ℝ)^K)^2 * ((2:ℝ)^K)^2 * ((2:ℝ)^K)^2 := by
      have hh := hs.trans hb
      gcongr
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by unfold rate; omega)

private theorem cost (hK : 2 ≤ K) :
    (K.factorial:ℝ)*(r K^8)^(K/8+1) < (1/(2:ℝ)^20200)^(K^2) := by
  have hf : (K.factorial:ℝ) ≤ (2:ℝ)^(K^2) := by
    rw [sq,pow_mul]
    exact_mod_cast (Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le K)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf (by unfold r; positivity))
  rw [r,div_pow,one_pow,div_pow,one_pow,div_pow,one_pow,←pow_mul,←pow_mul,←pow_mul,
    ←mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ K (by norm_num : 0 < 8))
    (by unfold rate; positivity : 0 < rate*K)
  unfold rate at h ⊢
  linarith only [h,sq_nonneg K]

theorem determinant_price (hK : 2 ≤ K) {A v : ℝ} (ha : 1/(2:ℝ)^20160 ≤ A)
    (h : (A*K)^(K^2) ≤ ((2^K:ℕ):ℝ)^K * (128*(K:ℝ))^(K^2) * v) :
    (K.factorial:ℝ)*(r K^8)^(K/8+1) < v := by
  have hk : 0 < (K:ℝ) := by positivity
  have h₁ : 1/(2:ℝ)^20200 * (2*128) ≤ A := by
    apply le_trans _ ha
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (2:ℝ)*128 = 2^8 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : ((2^K:ℕ):ℝ)^K = (2:ℝ)^(K^2) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,sq]
  rw [h₂,←mul_pow,←mul_assoc] at h
  apply (cost hK).trans_le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*128*(K:ℝ))^(K^2))
  rw [←mul_pow,mul_comm (2*128*(K:ℝ)),←mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₁ hk.le) _).trans h

#print axioms determinant_price
#print axioms forms_price
#print axioms horizon_price
#print axioms error_price

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Orbit
