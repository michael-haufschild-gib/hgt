import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Lower

/-! # Equality in the upper bound for a pair of powers -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

open MeasureTheory Set

/-- Secant slopes at distinct attenuations sample the derivative strictly below full transmission. -/
private theorem secant {a : ℝ} (ha : 1 ≤ a) (x y : Level) (hxy : x.val < y.val) :
    ∃ c ∈ Ioo (0:ℝ) 1, y.val^a-x.val^a = (a*c^(a-1))*(y.val-x.val) := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ => v^a) (fun v => a*v^(a-1))
    hxy (Real.continuous_rpow_const (zero_le_one.trans ha)).continuousOn
    (fun v _ => Real.hasDerivAt_rpow_const (Or.inr ha))
  exact ⟨c, ⟨x.property.1.trans_lt hc.1, hc.2.trans_le y.property.2⟩,
    ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hs).symm⟩

private theorem strict_pair {a b : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (x y : Level) (hxy : x.val < y.val) :
    (y.val^a-x.val^a)*(y.val^b-x.val^b) < a*b*(y.val-x.val)^2 := by
  obtain ⟨c, hc, sc⟩ := secant ha.le x y hxy
  obtain ⟨d, hd, sd⟩ := secant hb x y hxy
  have h1 := Real.rpow_lt_one hc.1.le hc.2 (sub_pos.mpr ha)
  have h2 := Real.rpow_le_one hd.1.le hd.2.le (sub_nonneg.mpr hb)
  have h3 := (mul_le_of_le_one_right (Real.rpow_nonneg hc.1.le (a-1)) h2).trans_lt h1
  have pos := mul_pos (mul_pos (zero_lt_one.trans ha) (zero_lt_one.trans_le hb)) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr hxy.ne'))
  have hh := mul_lt_of_lt_one_right pos h3
  rw [sc,sd]
  linarith only [hh]

private theorem strict_upper_left (μ : Law) {a b : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (hv : 0 < defect μ) :
    excess μ a b < a*b*defect μ := by
  let P := (μ : Measure Level).prod (μ : Measure Level)
  let inc := fun (t : ℝ) (z : Level × Level) => z.2.val^t-z.1.val^t
  let D := fun z : Level × Level => (z.2.val-z.1.val)^2
  let G := fun z : Level × Level => a*b*D z-inc a z*inc b z
  have pos (z : Level × Level) (h : z.1 ≠ z.2) : 0 < G z := by
    rcases lt_or_gt_of_ne (show z.1.val ≠ z.2.val from fun e => h (Subtype.ext e)) with lt | gt
    · exact sub_pos.mpr (strict_pair ha hb _ _ lt)
    · have rev := strict_pair ha hb _ _ gt
      dsimp only [G,D,inc]
      linarith only [rev]
  have nonneg (z : Level × Level) : 0 ≤ G z := by
    by_cases h : z.1=z.2
    · simp [G,D,inc,h]
    · exact (pos z h).le
  have ci (t : ℝ) (ht : 0 ≤ t) : Continuous (inc t) :=
    ((continuous_power ht).comp continuous_snd).sub ((continuous_power ht).comp continuous_fst)
  have cd : Continuous D := by dsimp only [D]; fun_prop
  have cp := (ci a (zero_le_one.trans ha.le)).mul (ci b (zero_le_one.trans hb))
  have cg : Continuous G := (continuous_const.mul cd).sub cp
  have integrable {f : Level × Level → ℝ} (hf : Continuous f) : Integrable f P :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have norm : ∫ z, D z ∂P = 2*defect μ := by
    have h := mean_kernel μ zero_le_one zero_le_one
    change (∫ z : Level × Level, inc 1 z*inc 1 z ∂P) = 2*excess μ 1 1 at h
    simpa only [D,inc,Real.rpow_one,excess,first_eq,variance_eq,show (1:ℝ)+1=2 by norm_num,second,sq] using h
  have iden : ∫ z, G z ∂P = 2*(a*b*defect μ-excess μ a b) := by
    rw [show (∫ z, G z ∂P) = (∫ z, a*b*D z ∂P)-(∫ z, inc a z*inc b z ∂P) from
      integral_sub (integrable (continuous_const.mul cd)) (integrable cp), integral_const_mul, norm]
    have h : ∫ z, inc a z*inc b z ∂P = 2*excess μ a b := mean_kernel μ (zero_le_one.trans ha.le) (zero_le_one.trans hb)
    rw [h]; ring
  have supp : Function.support D ⊆ Function.support G := by
    intro z hz
    apply ne_of_gt
    apply pos z
    intro eqn
    exact hz (by simp [D,eqn])
  have mass := (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg (z.2.val-z.1.val))
    (integrable cd)).mp (norm.symm ▸ mul_pos (by norm_num : (0:ℝ)<2) hv)
  have h := (integral_pos_iff_support_of_nonneg nonneg (integrable cg)).mpr
    (mass.trans_le (measure_mono supp))
  rw [iden] at h
  linarith only [h]

/-- Positive dispersion attains the upper coefficient only for the repeated prime two. -/
theorem upper_equality (μ : Law) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    excess μ a b = a*b*defect μ ↔ defect μ = 0 ∨ (a=1 ∧ b=1) := by
  by_cases v : defect μ = 0
  · have h := (zero_iff μ ha hb).mpr ((defect_zero_iff μ).mp v)
    simp [v,h]
  have pos := lt_of_le_of_ne (defect_nonneg μ) (Ne.symm v)
  rcases ha.eq_or_lt with rfl | lt
  · rcases hb.eq_or_lt with rfl | lt
    · norm_num [excess,variance_eq,first_eq,second,sq]
    · have h := strict_upper_left μ lt le_rfl pos
      have flip : excess μ 1 b = excess μ b 1 := by simp only [excess,add_comm (1:ℝ) b,mul_comm (moment μ 1)]
      rw [flip]
      simp only [one_mul,mul_one] at h ⊢
      simp [v,lt.ne',h.ne]
  · simp [v,lt.ne',(strict_upper_left μ lt hb pos).ne]

#print axioms upper_equality

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
