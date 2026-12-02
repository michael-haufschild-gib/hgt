import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ExponentialBound

/-! # Positive gate density at a prescribed exponential occupation bound -/

open Filter
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section

/-- The gap between two arc bases pays for a fixed positive multiple of
dimension divided by qubit count, in addition to the polynomial frame cost. -/
theorem gate_entropy {C y b : ℝ} (hC : 0 < C) (hy : 0 < y) (hyb : y < b) :
    ∃ g > (0:ℝ), ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, ((K:ℝ)+1)*s ≤ g*(2:ℝ)^K →
      s+K^4 ≤ 2^K ∧ Real.exp (C*((K:ℝ)+1)*(((s+K^4:ℕ):ℝ)+1))*
        ((2:ℝ)^K*y^(2^K-1:ℕ)) < b^(2^K:ℕ) := by
  obtain ⟨u,hyu,hub⟩ := exists_between hyb
  have hu := hy.trans hyu
  let v := b/u
  have hv : 1 < v := (one_lt_div hu).mpr hub
  let g := min (1/2:ℝ) (Real.log v/C)
  refine ⟨g,lt_min (by norm_num) (div_pos (Real.log_pos hv) hC),?_⟩
  filter_upwards [enlarged_arc_eventually_lt (polynomial_subcritical 4) C y u hy hyu,
    budget_le_dimension_eventually (polynomial_subcritical 5),eventually_ge_atTop 2] with K hpoly hdim hK s hs
  have hD : 0 ≤ (2:ℝ)^K := by positivity
  have hs' : (s:ℝ) ≤ ((K:ℝ)+1)*s := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) s)]
  have hhalf : 2*s ≤ 2^K := by
    have hh := (hs'.trans hs).trans (mul_le_mul_of_nonneg_right (min_le_left ..) hD)
    exact_mod_cast (show 2*(s:ℝ) ≤ (2:ℝ)^K by linarith only [hh])
  have hhalf' : 2*K^4 ≤ 2^K := calc
    2*K^4 ≤ K*K^4 := Nat.mul_le_mul_right _ hK
    _ = K^5 := by rw [pow_succ K 4,mul_comm]
    _ ≤ _ := hdim
  refine ⟨by omega,?_⟩
  have hprice : C*(((K:ℝ)+1)*s) ≤ Real.log v*(2:ℝ)^K := by
    have hh := hs.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hD)
    calc
      _ ≤ C*(Real.log v/C*(2:ℝ)^K) := mul_le_mul_of_nonneg_left hh hC.le
      _ = _ := by field_simp
  have he : Real.exp (C*(((K:ℝ)+1)*s)) ≤ v^(2^K:ℕ) := by
    apply (Real.exp_le_exp.mpr hprice).trans_eq
    rw [show Real.log v*(2:ℝ)^K=(((2^K:ℕ):ℝ))*Real.log v by push_cast; ring,
      Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hv)]
  have heq : C*((K:ℝ)+1)*(((s+K^4:ℕ):ℝ)+1) =
      C*(((K:ℝ)+1)*s)+C*((K:ℝ)+1)*(((K^4:ℕ):ℝ)+1) := by push_cast; ring
  rw [heq,Real.exp_add,mul_assoc]
  calc
    _ < Real.exp (C*(((K:ℝ)+1)*s))*u^(2^K:ℕ) := mul_lt_mul_of_pos_left hpoly (Real.exp_pos _)
    _ ≤ v^(2^K:ℕ)*u^(2^K:ℕ) := mul_le_mul_of_nonneg_right he (pow_nonneg hu.le _)
    _ = _ := by rw [←mul_pow,show v*u=b by exact div_mul_cancel₀ _ hu.ne']

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
