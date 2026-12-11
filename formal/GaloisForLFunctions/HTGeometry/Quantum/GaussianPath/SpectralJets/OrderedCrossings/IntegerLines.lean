import Mathlib.Tactic

/-! # Uniform separation on both sides of a rational level crossing -/

namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings

/-- At a rational time with denominator at most K, integer affine energies
are either equal or differ by at least 1/K. Moving half an inverse K² to
either side resolves every pair of distinct lines by at least that much. -/
theorem line_separation {K q : ℕ} (hq : 0<q) (hqK : q≤K) (p A B : ℤ)
    (hline : A≠0 ∨ B≠0) (hB : |(B:ℝ)|≤K) (δ : ℝ) (hδ : |δ|=1/(2*(K:ℝ)^2)) :
    |δ| ≤ |(A:ℝ)+(B:ℝ)*((p:ℝ)/q+δ)| := by
  have hK : 0<(K:ℝ) := Nat.cast_pos.mpr (hq.trans_le hqK)
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hK₁ : 1≤(K:ℝ) := by exact_mod_cast hq.trans_le hqK
  let X := (A:ℝ)+(B:ℝ)*((p:ℝ)/q)
  let N : ℤ := A*q+B*p
  have hN : (N:ℝ)=X*q := by dsimp only [N,X]; push_cast; field_simp
  have hex : (A:ℝ)+(B:ℝ)*((p:ℝ)/q+δ)=X+(B:ℝ)*δ := by dsimp only [X]; ring
  rw [hex]
  by_cases hn : N=0
  · have hx : X=0 := (mul_eq_zero.mp (hN.symm.trans (by simp [hn]))).resolve_right hq'.ne'
    have hb : B≠0 := by
      intro hb
      have hA : A=0 := by exact_mod_cast (show (A:ℝ)=0 by simpa only [X,hb,Int.cast_zero,zero_mul,add_zero] using hx)
      exact hline.elim (fun h => h hA) (fun h => h hb)
    rw [hx,zero_add,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hb)
  · have hNp : (1:ℝ)≤|(N:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [hN,abs_mul,abs_of_pos hq'] at hNp
    have hx : 1/(K:ℝ) ≤ |X| := (one_div_le_one_div_of_le hq' (Nat.cast_le.mpr hqK)).trans
      ((div_le_iff₀ hq').mpr hNp)
    have herr : |(B:ℝ)*δ| ≤ 1/(2*(K:ℝ)) := by
      rw [abs_mul,hδ]
      calc _ ≤ (K:ℝ)*(1/(2*(K:ℝ)^2)) := mul_le_mul_of_nonneg_right hB (by positivity)
           _ = _ := by field_simp
    have hδ' : |δ| ≤ 1/(2*(K:ℝ)) := by
      rw [hδ]; apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hK₁ hK.le]
    have ht := abs_add_le (X+(B:ℝ)*δ) (-((B:ℝ)*δ))
    rw [add_neg_cancel_right,abs_neg] at ht
    have hh : (1:ℝ)/K=1/(2*(K:ℝ))+1/(2*(K:ℝ)) := by field_simp; ring
    linarith only [hx,herr,hδ',ht,hh]

#print axioms line_separation
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
