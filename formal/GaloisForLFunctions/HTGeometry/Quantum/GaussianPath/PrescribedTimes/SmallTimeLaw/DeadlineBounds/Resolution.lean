import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.GaussianTilt

/-! # Radial concentration controls the width of the probability bounds -/

open MeasureTheory Real Set
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
open private bounded_power from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.BinomialBounds
noncomputable section

/-- The costs of the unresolved and recovered parts admit opposite
fractional-moment estimates. -/
private theorem kernel_bounds {v u : ℝ} (hv : v∈Ioc 0 1) (hu : u∈Ioc 0 1) {r : ℕ} (hr : 0<r) :
    1-(1-v)^r ≤ (r:ℝ)^u*v^u ∧ (1-v)^r ≤ (r:ℝ)^(-u)*v^(-u) := by
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr
  let z := (r:ℝ)*v
  have hz : 0<z := mul_pos hr' hv.1
  have hn : 0≤(1-v)^r := pow_nonneg (sub_nonneg.mpr hv.2) _
  have h1 : (1-v)^r≤1 := pow_le_one₀ (sub_nonneg.mpr hv.2) (sub_le_self _ hv.1.le)
  have hz1 : 1-(1-v)^r≤z := by
    have hb := one_add_mul_le_pow (a := -v) (by linarith only [hv.2]) r
    rw [←sub_eq_add_neg] at hb
    dsimp only [z]
    linarith only [hb]
  have hmul : (1-v)^r*(1+z)≤1 := by
    have hb := one_add_mul_le_pow (a:=v) (by linarith only [hv.1]) r
    apply (mul_le_mul_of_nonneg_left hb hn).trans
    rw [←mul_pow]
    apply pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hv.2) (by linarith only [hv.1]))
    nlinarith only [sq_nonneg v]
  rw [←mul_rpow hr'.le hv.1.le,←mul_rpow hr'.le hv.1.le,rpow_neg hz.le]
  change 1-(1-v)^r ≤ z^u ∧ (1-v)^r ≤ (z^u)⁻¹
  have hp := rpow_pos_of_pos hz u
  rw [←one_div,le_div_iff₀ hp]
  rcases le_total z 1 with h|h
  · have hzu : z≤z^u := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hz h hu.2
    exact ⟨hz1.trans hzu,mul_le_one₀ h1 (rpow_nonneg hz.le _) (rpow_le_one hz.le h hu.1.le)⟩
  · have hzu : z^u≤z := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h hu.2
    exact ⟨(sub_le_self 1 hn).trans (one_le_rpow h hu.1.le),
      (mul_le_mul_of_nonneg_left (hzu.trans (le_add_of_nonneg_left zero_le_one)) hn).trans hmul⟩

private theorem tilt_power_mean (m : ℕ) (T u : ℝ) (h : 0<1+u*(T^2-1)) :
    (∫ x : Fin m → ℝ, (tilt T x)^u ∂law (Fin m)) = 1/(sqrt (1+u*(T^2-1)))^m := by
  let q := sqrt (1+u*(T^2-1))
  have he (x : Fin m → ℝ) : (tilt T x)^u=exp (-(q^2-1)*energy x/2) := by
    rw [tilt,←exp_mul,show q^2=1+u*(T^2-1) from sq_sqrt h.le]
    congr 1
    ring
  simp only [he]
  simpa only [setIntegral_univ,preimage_univ,probReal_univ,Fintype.card_fin] using
    tilted_mass (Set.univ : Set (Fin m → ℝ)) MeasurableSet.univ (q:=q) (sqrt_pos.mpr h)

/-- The same Gaussian width bounds all passages. Its two tails are
controlled by positive and negative fractional moments of the radial
likelihood, with explicit dependence on dimension and deadline. -/
theorem width_estimates (m : ℕ) {T u : ℝ} (hT : 1≤T) (hu : u∈Ioc 0 1)
    (hc : 0<1-u*(T^2-1)) {r : ℕ} (hr : 0<r) :
    1-(r:ℝ)^u/(sqrt (1+u*(T^2-1)))^m ≤ width m T r ∧
    width m T r ≤ (r:ℝ)^(-u)/(sqrt (1-u*(T^2-1)))^m := by
  let μ := law (Fin m)
  let v := tilt (ι:=Fin m) T
  let f (x : Fin m → ℝ) := 1-v x
  have hv (x) : v x∈Ioc 0 1 := tilt_range hT x
  have hf (x) : f x∈Icc 0 1 := ⟨sub_nonneg.mpr (hv x).2,sub_le_self 1 (hv x).1.le⟩
  have hi : Integrable (fun x => (f x)^r) μ := bounded_power (measurable_const.sub (measurable_tilt T)) hf r
  have hw : width m T r=∫ x, (f x)^r ∂μ := by
    simpa only [Fintype.card_fin] using width_integral (ι:=Fin m) hT r
  have hplus : 0<1+u*(T^2-1) := by
    have ht : 0≤T^2-1 := sub_nonneg.mpr (one_le_pow₀ hT)
    exact zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hu.1.le ht))
  have hminus : 0<1+(-u)*(T^2-1) := by simpa only [neg_mul,←sub_eq_add_neg] using hc
  have hmoment (b : ℝ) (h : 0<1+b*(T^2-1)) :
      (∫ x, (r:ℝ)^b*(v x)^b ∂μ)=(r:ℝ)^b/(sqrt (1+b*(T^2-1)))^m := by
    rw [integral_const_mul,tilt_power_mean m T b h,mul_one_div]
  have hint (b : ℝ) (h : 0<1+b*(T^2-1)) : Integrable (fun x => (r:ℝ)^b*(v x)^b) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hmoment b h]
    exact (div_pos (rpow_pos_of_pos (Nat.cast_pos.mpr hr) _) (pow_pos (sqrt_pos.mpr h) _)).ne'
  have hl := integral_mono ((integrable_const (1:ℝ)).sub hi) (hint u hplus)
    (fun x => (kernel_bounds (hv x) hu hr).1)
  change (∫ x, 1-(f x)^r ∂μ)≤_ at hl
  rw [integral_sub (integrable_const (1:ℝ)) hi,integral_const,probReal_univ,one_smul,hmoment u hplus] at hl
  refine ⟨by linarith only [hl,hw],?_⟩
  have hh := integral_mono hi (hint (-u) hminus) (fun x => (kernel_bounds (hv x) hu hr).2)
  rw [hmoment (-u) hminus,neg_mul,←sub_eq_add_neg] at hh
  exact hw.trans_le hh

#print axioms width_estimates
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
