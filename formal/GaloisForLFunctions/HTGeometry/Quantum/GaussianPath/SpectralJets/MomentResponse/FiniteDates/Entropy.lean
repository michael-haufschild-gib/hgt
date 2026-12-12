import GaloisForLFunctions.HTGeometry.UniformFixedErrorSpectralTorusCircuitHardnessLaw

/-! # Cost of a quarter-error circuit net at a sublinear budget -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
noncomputable section

def allowance (K r : ℕ) := r/(4096*(Nat.log 2 K+1))

def budget (K : ℕ) := allowance K K

theorem binary_envelope (K : ℕ) : K+1 ≤ 2^(6+K/64) := by
  rw [pow_add]
  have h := Nat.lt_two_pow_self (n:=K/64)
  change K+1 ≤ 64*2^(K/64)
  omega

private theorem term_bound {K R r : ℕ} (hK : 17 ≤ K) (hrK : r ≤ K)
    (hR : R ≤ allowance K r) :
    ((K*K:ℕ):ℝ)^R * (1+16*(R:ℝ))^(32*R) ≤ (2:ℝ)^(r/32) := by
  let L := Nat.log 2 K+1
  have hcost : 4096*L*R ≤ r :=
    (Nat.mul_le_mul_left _ hR).trans (Nat.mul_div_le _ _)
  have hr : R ≤ K := (Nat.le_mul_of_pos_left R (show 0 < 4096*L by unfold L; positivity)).trans (hcost.trans hrK)
  have h : 17 ≤ (K:ℝ) := by exact_mod_cast hK
  have hb : 1+16*(R:ℝ) ≤ (K:ℝ)^2 := by
    have hr' : (R:ℝ) ≤ K := by exact_mod_cast hr
    nlinarith only [hr',h,mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α:=ℝ) K)]
  have hx : (K:ℝ) ≤ (2:ℝ)^L := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1<2) K).le
  have he : L*(2*R+2*(32*R)) ≤ r/32 := by
    rw [show 4096*L*R=4096*(L*R) by ring] at hcost
    rw [show L*(2*R+2*(32*R)) = 66*(L*R) by ring]
    omega
  rw [Nat.cast_mul,←pow_two]
  calc
    _ ≤ ((K:ℝ)^2)^R * ((K:ℝ)^2)^(32*R) := by gcongr
    _ = (K:ℝ)^(2*R+2*(32*R)) := by rw [pow_add,pow_mul _ 2 R,pow_mul _ 2 (32*R)]
    _ ≤ ((2:ℝ)^L)^(2*R+2*(32*R)) := by gcongr
    _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) he

theorem net_size {K s r : ℕ} (hK : 17 ≤ K) (hrK : r ≤ K) (hs : s ≤ allowance K r) :
    atMostQuarterCircuitEntropyBound K s ≤ (2:ℝ)^(6+r/64+(1+r/32)) := by
  have hcost : 4096*(Nat.log 2 K+1)*s ≤ r :=
    (Nat.mul_le_mul_left _ hs).trans (Nat.mul_div_le _ _)
  have hsk : s ≤ r := (Nat.le_mul_of_pos_left s (show 0 < 4096*(Nat.log 2 K+1) by positivity)).trans hcost
  have hn : ((s+1:ℕ):ℝ) ≤ (2:ℝ)^(6+r/64) := by
    exact_mod_cast (Nat.succ_le_succ hsk).trans (binary_envelope r)
  unfold atMostQuarterCircuitEntropyBound
  calc
    _ ≤ ∑ _ ∈ range (s+1), (2:ℝ)^(1+r/32) := by
      refine sum_le_sum fun R hR => ?_
      have ha := term_bound hK hrK ((Nat.le_of_lt_succ (mem_range.mp hR)).trans hs)
      rw [pow_add,pow_one,two_mul]
      exact add_le_add (one_le_pow₀ (by norm_num)) ha
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,pow_add _ (6+r/64)]
      exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- Three to the retained dimension pays for the net with more than
one binary digit per spin left over. -/
theorem entropy_bound {K s C r : ℕ} (hK : 128*(C+1) ≤ r) (hrK : r ≤ K)
    (hs : s ≤ allowance K r) :
    (C:ℝ)*atMostQuarterCircuitEntropyBound K s * (3/(3:ℝ)^(r-r/8)) ≤
      1/(2:ℝ)^(r+r/8) := by
  let d := r-r/8
  have hd : (2:ℝ)^(3*(d/2)) ≤ (3:ℝ)^d := by
    rw [pow_mul]
    have h : (2:ℝ)^3 ≤ 3^2 := by norm_num
    exact (pow_le_pow_left₀ (by positivity) h (d/2)).trans
      (by rw [←pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hc : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast Nat.lt_two_pow_self.le
  have he : (C:ℝ)*atMostQuarterCircuitEntropyBound K s ≤ (2:ℝ)^C*2^(6+r/64+(1+r/32)) :=
    (mul_le_mul_of_nonneg_left (net_size (by omega) hrK hs) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ hd
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul he
    (by norm_num : (3:ℝ) ≤ 2^2) (by norm_num) (by positivity)) (by positivity))
  rw [←pow_add,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold d; omega)

theorem entropy_price {K s C : ℕ} (hK : 128*(C+1) ≤ K) (hs : s ≤ budget K) :
    (C:ℝ)*atMostQuarterCircuitEntropyBound K s * (3/(3:ℝ)^(K-K/8)) ≤
      1/(2:ℝ)^(K+K/8) := entropy_bound hK le_rfl hs

#print axioms entropy_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
