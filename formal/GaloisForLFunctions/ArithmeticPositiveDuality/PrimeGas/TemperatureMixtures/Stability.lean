import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Law
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Deriv

/-! # Sharp variance scales for thermal occupation weights -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open Set MeasureTheory Filter

/-- At every excited shell the mixture has at least the weight of the matching single temperature. -/
theorem jensen_lower (μ : Law) {a : ℝ} (ha : 1 ≤ a) : (average μ)^a ≤ moment μ a := by
  have pos : 0 ≤ a := zero_le_one.trans ha
  apply (convexOn_rpow ha).map_integral_le (Real.continuous_rpow_const pos).continuousOn isClosed_Ici
    (Eventually.of_forall fun r : Level => r.property.1) (integrable_cont μ continuous_subtype_val)
  exact integrable_cont μ (continuous_power pos)

private theorem second_moment (μ : Law) : (∫ r : Level, r.val^2 ∂(μ : Measure Level)) =
    (average μ)^2 + defect μ := by rw [defect,weight_four,weight_two]; ring

/-- Below exponent two, concavity in squared attenuation gives the fractional variance bound. -/
theorem low_exponent (μ : Law) {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    moment μ a - (average μ)^a ≤ (defect μ)^(a/2) := by
  have pos : 0 ≤ a/2 := by linarith only [ha]
  have sub : a/2 ≤ 1 := by linarith only [hb]
  have identity (x : ℝ) (hx : 0 ≤ x) : (x^2)^(a/2) = x^a := by
    rw [←Real.rpow_two,←Real.rpow_mul hx,show 2*(a/2)=a by ring]
  have conc := (Real.concaveOn_rpow pos sub).le_map_integral (μ := (μ : Measure Level))
    (f := fun r : Level => r.val^2) (Real.continuous_rpow_const pos).continuousOn isClosed_Ici
    (Eventually.of_forall fun r => sq_nonneg r.val) (integrable_cont μ (by fun_prop))
    (integrable_cont μ ((Real.continuous_rpow_const pos).comp (by fun_prop)))
  have eval (r : Level) : (r.val^2)^(a/2)=r.val^a := identity r.val r.property.1
  simp only [eval] at conc
  rw [second_moment] at conc
  have bound := Real.rpow_add_le_add_rpow (sq_nonneg (average μ)) (defect_nonneg μ) pos sub
  rw [identity _ (average_mem μ).1] at bound
  exact sub_le_iff_le_add'.mpr (conc.trans bound)

/-- The quadratic majorant has nonnegative curvature throughout the closed unit interval. -/
private theorem quadratic_convex {a : ℝ} (ha : 2 ≤ a) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun x : ℝ => (a*(a-1)/2)*x^2-x^a) := by
  let K := a*(a-1)/2
  let f := fun x : ℝ => K*x^2-x^a
  let g := fun x : ℝ => K*(2*x)-a*x^(a-1)
  have first (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul K).sub
      (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inr (by linarith only [ha])))
    simpa only [f,g,Pi.sub_def,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one] using h
  have eqg : deriv f = g := funext fun x => (first x).deriv
  have second (x : ℝ) : HasDerivAt g (2*K-a*((a-1)*x^(a-1-1))) x := by
    have h := (((hasDerivAt_id x).const_mul 2).const_mul K).sub
      ((Real.hasDerivAt_rpow_const (x := x) (p := a-1) (Or.inr (by linarith only [ha]))).const_mul a)
    simpa only [g,Pi.sub_def,id_eq,mul_one,mul_comm K 2] using h
  change ConvexOn ℝ _ f
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (fun x _ => (first x).continuousAt.continuousWithinAt)
    (fun x _ => (first x).differentiableAt.differentiableWithinAt)
  · rw [eqg]; exact fun x _ => (second x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    change 0 ≤ deriv (deriv f) x
    rw [eqg,(second x).deriv]
    have coeff : 0 ≤ a*(a-1) := mul_nonneg (by linarith only [ha]) (by linarith only [ha])
    have bound := mul_le_of_le_one_right coeff
      (Real.rpow_le_one hx.1.le hx.2.le (by linarith only [ha] : 0 ≤ a-1-1))
    dsimp only [K]; linarith only [bound]

/-- From exponent two onward the error is at most half the maximal curvature times the variance. -/
theorem high_exponent (μ : Law) {a : ℝ} (ha : 2 ≤ a) :
    moment μ a-(average μ)^a ≤ a*(a-1)/2 * defect μ := by
  let K := a*(a-1)/2
  have pos : 0 ≤ a := by linarith only [ha]
  have cont : Continuous (fun x : ℝ => K*x^2-x^a) :=
    (continuous_const.mul (continuous_id.pow 2)).sub (Real.continuous_rpow_const pos)
  have h := (quadratic_convex ha).map_integral_le (μ := (μ : Measure Level))
    (f := fun r : Level => r.val) cont.continuousOn isClosed_Icc
    (Eventually.of_forall fun r => r.property) (integrable_cont μ continuous_subtype_val)
    (integrable_cont μ (cont.comp continuous_subtype_val))
  change K*(average μ)^2-(average μ)^a ≤ ∫ r : Level, K*r.val^2-r.val^a ∂(μ : Measure Level) at h
  rw [integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (continuous_power pos)),
    integral_const_mul,second_moment] at h
  change _ ≤ K*((average μ)^2+defect μ)-moment μ a at h
  change _ ≤ K*defect μ
  linarith only [h]

theorem exponent_three : 1 < exponent 3 ∧ exponent 3 < 2 := by
  rw [←exponent_two,←exponent_four]
  exact ⟨exponent_mono (by norm_num : (2:ℕ+)<3),exponent_mono (by norm_num : (3:ℕ+)<4)⟩

theorem three_stability (μ : Law) : 0 ≤ weight μ 3-(average μ)^(exponent 3) ∧
    weight μ 3-(average μ)^(exponent 3) ≤ (defect μ)^(exponent 3/2) :=
  ⟨sub_nonneg.mpr (jensen_lower μ exponent_three.1.le),
    low_exponent μ exponent_three.1.le exponent_three.2.le⟩

theorem shell_stability (μ : Law) (n : ℕ+) (hn : 4 ≤ n) :
    0 ≤ weight μ n-(average μ)^(exponent n) ∧
    weight μ n-(average μ)^(exponent n) ≤ exponent n*(exponent n-1)/2*defect μ := by
  have h : 2 ≤ exponent n := exponent_four ▸ exponent_mono.monotone hn
  exact ⟨sub_nonneg.mpr (jensen_lower μ ((by norm_num : (1:ℝ)≤2).trans h)),high_exponent μ h⟩

#print axioms three_stability
#print axioms shell_stability

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
