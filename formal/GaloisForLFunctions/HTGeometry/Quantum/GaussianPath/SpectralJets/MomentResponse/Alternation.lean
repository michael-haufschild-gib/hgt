import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Odd coefficients of the one-spin response

The differential equation of tanh makes every contribution to its
odd derivative at zero have the same sign. -/

open Real Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section

theorem tanh_smooth {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh (fun t => (cosh_pos t).ne')

private theorem equation : deriv tanh = (fun _ => 1) - tanh * tanh := by
  funext t
  have h := ((hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne').deriv
  rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh,h]
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.div_apply]
  have hc := (cosh_pos t).ne'
  field_simp

theorem even_zero {k : ℕ} (hk : Even k) : iteratedDeriv k tanh 0 = 0 := by
  have h := iteratedDeriv_comp_neg k tanh 0
  rw [show (fun x => tanh (-x)) = -tanh from funext tanh_neg,
    iteratedDeriv_neg,hk.neg_one_pow,one_smul,neg_zero] at h
  linarith only [h]

private theorem recurrence (n : ℕ) (hn : n ≠ 0) :
    iteratedDeriv (n+1) tanh 0 =
      -∑ k ∈ range (n+1), (n.choose k:ℝ)*iteratedDeriv k tanh 0*iteratedDeriv (n-k) tanh 0 := by
  rw [iteratedDeriv_succ',equation,iteratedDeriv_sub (g := tanh*tanh) contDiffAt_const
    (tanh_smooth.mul tanh_smooth).contDiffAt,iteratedDeriv_const,if_neg hn,zero_sub,
    iteratedDeriv_mul tanh_smooth.contDiffAt tanh_smooth.contDiffAt]

theorem odd_positive (n : ℕ) : 0 < (-1:ℝ)^n * iteratedDeriv (2*n+1) tanh 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      norm_num [iteratedDeriv_succ',equation]
    | succ n =>
      rw [recurrence _ (by omega),pow_succ,mul_neg_one,neg_mul_neg,Finset.mul_sum]
      have hp (a : ℕ) (ha : a ≤ n) :
          0 < (-1:ℝ)^n * ((Nat.choose (2*(n+1)) (2*a+1):ℝ) *
            iteratedDeriv (2*a+1) tanh 0 * iteratedDeriv (2*(n+1)-(2*a+1)) tanh 0) := by
        have h₁ := ih a (by omega)
        have h₂ := ih (n-a) (by omega)
        have hc : 0 < (Nat.choose (2*(n+1)) (2*a+1):ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [show 2*(n+1)-(2*a+1) = 2*(n-a)+1 by omega]
        apply (mul_pos hc (mul_pos h₁ h₂)).trans_eq
        rw [show (-1:ℝ)^n = (-1:ℝ)^a * (-1:ℝ)^(n-a) by rw [←pow_add,Nat.add_sub_of_le ha]]
        ring
      refine sum_pos' ?_ ⟨1,mem_range.mpr (by omega),hp 0 (Nat.zero_le _)⟩
      intro k hk
      rw [mem_range] at hk
      rcases Nat.even_or_odd k with he|⟨a,rfl⟩
      · rw [even_zero he,mul_zero,zero_mul,mul_zero]
      · exact (hp a (by omega)).le

theorem odd_ne (n : ℕ) : iteratedDeriv (2*n+1) tanh 0 ≠ 0 :=
  (right_ne_zero_of_mul (odd_positive n).ne')

#print axioms odd_positive
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
