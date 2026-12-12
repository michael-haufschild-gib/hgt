import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Factorization
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Detector

/-! # Factorial growth of the longitudinal response

The signs of odd tanh derivatives align in the recurrence.
Keeping every odd split pays for the factorial at each order. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open Real
open private recurrence equation from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Alternation
open private odd_sum from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Factorization

def signed (n : ℕ) := (-1:ℝ)^n * iteratedDeriv (2*n+1) tanh 0

private theorem signed_succ (n : ℕ) :
    signed (n+1) = ∑ i ∈ range (n+1),
      (Nat.choose (2*(n+1)) (2*i+1):ℝ) * signed i * signed (n-i) := by
  let m := 2*(n+1)
  let f (k : ℕ) := (Nat.choose m k:ℝ) * iteratedDeriv k tanh 0 *
    iteratedDeriv (m-k) tanh 0
  have h (k) : f (2*k) = 0 := by
    dsimp only [f]
    rw [even_zero (show Even (2*k) from ⟨k,two_mul k⟩),mul_zero,zero_mul]
  rw [signed,recurrence _ (by omega),pow_succ,mul_neg_one,neg_mul_neg]
  change (-1:ℝ)^n * (∑ i ∈ range (m+1), f i) = _
  rw [sum_range_succ,h (n+1),add_zero,odd_sum f h (n+1),Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold f m signed
  rw [show 2*(n+1)-(2*i+1)=2*(n-i)+1 by omega,
    show (-1:ℝ)^n = (-1:ℝ)^i * (-1:ℝ)^(n-i) by rw [←pow_add,Nat.add_sub_of_le he]]
  ring

theorem factorial_lower (n : ℕ) : ((2*n+1).factorial:ℝ) ≤ 3^n * signed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [signed,iteratedDeriv_succ',equation]
    | succ n =>
      let m := 2*(n+1)
      have h (i) (hi : i ∈ range (n+1)) :
          (m.factorial:ℝ) ≤ 3^n * ((m.choose (2*i+1):ℝ)*signed i*signed (n-i)) := by
        have h₁ := ih i (mem_range.mp hi)
        have h₂ := ih (n-i) (by omega)
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have he : (m.choose (2*i+1):ℝ) * ((2*i+1).factorial:ℝ) * ((2*(n-i)+1).factorial:ℝ)
            = (m.factorial:ℝ) := by
          rw [show 2*(n-i)+1=m-(2*i+1) by dsimp only [m]; omega]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by dsimp only [m]; omega : 2*i+1 ≤ m)
        rw [←he]
        apply (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) h₁))).trans_eq
        rw [show (3:ℝ)^n=3^i*3^(n-i) by rw [←pow_add,Nat.add_sub_of_le hi']]
        ring
      have hh := sum_le_sum h
      rw [sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum] at hh
      rw [signed_succ,pow_succ',mul_assoc]
      change ((m+1).factorial:ℝ) ≤ _
      rw [Nat.factorial_succ,Nat.cast_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3))
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m+1 ≤ 3*(n+1) by
        dsimp only [m]; omega)) (Nat.cast_nonneg _)

def rowConstant (K i : ℕ) := iteratedDeriv (2*i+1) tanh 0 * (2:ℝ)^K

def multiplier (K : ℕ) : ℝ := ∏ i : Fin K, rowConstant K i.val

private theorem row_lower (K i : ℕ) :
    (K:ℝ)^(2*i+1) ≤ 3^K * (3^(2*i+1) * |rowConstant K i|) := by
  have he : Real.exp (K:ℝ) ≤ 3^K := by
    rw [←mul_one (K:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have h := (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg K) (2*i+1)).trans he
  rw [div_le_iff₀ (by positivity)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (factorial_lower i).trans
  have hs : signed i ≤ |rowConstant K i| := by
    apply (le_abs_self (signed i)).trans
    simp only [signed,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,rowConstant,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hs (odd_positive i).le (by positivity)

theorem multiplier_lower (K : ℕ) :
    ((K:ℝ)/9)^(K^2) ≤ |multiplier K| := by
  have hh := prod_le_prod (s:=(univ : Finset (Fin K))) (fun i _ => by positivity : ∀ i ∈ (univ : Finset (Fin K)), 0 ≤ (K:ℝ)^(2*i.val+1))
    (fun i _ => row_lower K (i : Fin K).val)
  rw [prod_pow_eq_pow_sum,odd_degree,prod_mul_distrib,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,←pow_mul,←sq,prod_pow_eq_pow_sum,odd_degree,←abs_prod,←mul_assoc,
    ←mul_pow,show (3:ℝ)*3=9 by norm_num] at hh
  rw [div_pow,div_le_iff₀' (by positivity)]
  exact hh

#print axioms factorial_lower
#print axioms multiplier_lower

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
