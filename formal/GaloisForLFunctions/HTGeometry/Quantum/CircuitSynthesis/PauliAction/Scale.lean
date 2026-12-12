import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balancing the support cutoff and the penalty

For L just above the square root of K over its bit length J, put
R=JL. Then RL>K while every constant multiple of R is eventually
at most K. -/

open Filter
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section

def bits (K : ℕ) := Nat.log 2 K+1

def cutoff (K : ℕ) := Nat.sqrt (K/bits K)+1

def scale (K : ℕ) := bits K * cutoff K

def penalty (K : ℕ) := (2:ℝ)^(8*scale K)

def rounds (K : ℕ) := 8*scale K*cutoff K

def overhead (K : ℕ) := (2:ℝ)^(36*scale K)

theorem scale_pos (K : ℕ) : 0 < scale K := by unfold scale cutoff bits; positivity

theorem rounds_large (K : ℕ) : 8*K < rounds K := by
  have hj : 0 < bits K := Nat.succ_pos _
  have hl : K < bits K*(cutoff K*cutoff K) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_sqrt (K/bits K))
  rw [rounds,scale,mul_assoc 8,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hl (by norm_num)

theorem tail_scale (K : ℕ) : penalty K ^ cutoff K = 2^rounds K := by
  rw [penalty,←pow_mul,rounds]

theorem bit_price (K : ℕ) : K+1 ≤ 2^bits K :=
  Nat.lt_pow_succ_log_self (by norm_num : 1<2) K

theorem bits_le (K : ℕ) : bits K ≤ scale K :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem cutoff_le (K : ℕ) : cutoff K ≤ scale K :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem bits_large : Tendsto bits atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2^n)] with K hk
  exact (Nat.le_log_of_pow_le (by norm_num) hk).trans (Nat.le_succ _)

private theorem bit_ratio (q : ℕ) : ∀ᶠ K : ℕ in atTop, q*bits K ≤ K := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 1
    (by norm_num : 1 < (2:ℝ))).bound (show 0 < 1/(2*((q:ℝ)+1)) by positivity)
  filter_upwards [bits_large.eventually h,eventually_ge_atTop 1] with K hk hK
  have hb : (bits K:ℝ) ≤ 1/(2*((q:ℝ)+1))*2^bits K := by
    simpa only [Real.norm_eq_abs,pow_one,abs_pow,Nat.abs_cast,abs_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] using hk
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hb
  have he : bits K * (2*(q+1)) ≤ 2^bits K := by exact_mod_cast hb
  rw [bits,pow_succ] at he
  have he' := Nat.pow_log_le_self 2 (by omega : K ≠ 0)
  unfold bits
  rw [show (Nat.log 2 K+1)*(2*(q+1))=2*(q*(Nat.log 2 K+1)) + 2*(Nat.log 2 K+1) by ring] at he
  omega

theorem scale_sublinear (q : ℕ) : ∀ᶠ K : ℕ in atTop, q*scale K ≤ K := by
  filter_upwards [bit_ratio ((q+2)*(q+2))] with K h
  let n := Nat.sqrt (K/bits K)
  have h₀ : 0 < bits K := Nat.succ_pos _
  have hn : q+2 ≤ n := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le h₀).mpr h)
  have hb : q*(n+1) ≤ n*n := by
    nlinarith only [hn,Nat.mul_le_mul_right n hn]
  rw [scale,cutoff,←mul_assoc,mul_comm q,mul_assoc]
  exact (Nat.mul_le_mul_left _ hb).trans
    ((Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans (Nat.mul_div_le _ _))

#print axioms rounds_large
#print axioms scale_sublinear

end
end GaloisForLFunctions.HTGeometry.PauliAction
