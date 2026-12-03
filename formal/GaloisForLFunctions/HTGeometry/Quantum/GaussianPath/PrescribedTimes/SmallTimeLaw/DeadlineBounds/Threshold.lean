import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.Resolution

/-! # The number of early deadlines needed to resolve a late passage -/

open Real Set
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
noncomputable section

private theorem log_lower {x : ℝ} (hx : 0<x) : (x-1)/x≤log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  have he : (x-1)/x=1-x⁻¹ := by field_simp
  rw [he]
  linarith only [h]

private theorem choose_exponent {b c : ℝ} (hb : b∈Ioo 0 1) (hc : 1<c) :
    ∃ θ∈Ioo (0:ℝ) 1, b*θ<log (1+θ) ∧ -(c*θ)<log (1-θ) := by
  let θ := min ((1-b)/2) ((c-1)/(2*c))
  have hc' := zero_lt_one.trans hc
  have ht : 0<θ := lt_min (by linarith only [hb.2]) (div_pos (sub_pos.mpr hc) (by positivity))
  have hθb : θ≤(1-b)/2 := min_le_left ..
  have hθc : θ≤(c-1)/(2*c) := min_le_right ..
  have ht1 : θ<1 := by linarith only [hθb,hb.1]
  refine ⟨θ,⟨ht,ht1⟩,?_,?_⟩
  · have hlt : b*(1+θ)<1 := by nlinarith only [hθb,hb.2,mul_pos (sub_pos.mpr hb.2) ht]
    have h := mul_lt_mul_of_pos_right hlt ht
    apply lt_of_lt_of_le _ (log_lower (show 0<1+θ by positivity))
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [h]
  · have hθ := (le_div_iff₀ (show 0<2*c by positivity)).mp hθc
    have hlt : 1<c*(1-θ) := by linarith only [hθ,hc]
    have h := mul_lt_mul_of_pos_right hlt ht
    apply lt_of_lt_of_le _ (log_lower (sub_pos.mpr ht1))
    apply (lt_div_iff₀ (sub_pos.mpr ht1)).mpr
    linarith only [h]

/-- Uniformly over deadline ratios at least two, the logarithm of the
number of readings has a threshold at half the dimension times (T^2-1).
Below any fixed smaller multiple the interval retains almost its full
width. Above any fixed larger multiple its width decays exponentially. -/
theorem resolution_threshold {b c : ℝ} (hb : b∈Ioo 0 1) (hc : 1<c) :
    ∃ p∈Ioo (0:ℝ) 1, ∃ q∈Ioo (0:ℝ) 1, ∀ (m : ℕ) (T : ℝ), 2≤T → ∀ r : ℕ, 0<r →
      ((r:ℝ)≤exp (b*m*(T^2-1)/2) → 1-p^m≤width m T r) ∧
      (exp (c*m*(T^2-1)/2)≤(r:ℝ) → width m T r≤q^m) := by
  obtain ⟨θ,hθ,hbθ,hcθ⟩ := choose_exponent hb hc
  let p := exp (b*θ/2)/sqrt (1+θ)
  let q := exp (-(c*θ)/2)/sqrt (1-θ)
  have hplus : 0<1+θ := by linarith only [hθ.1]
  have hminus := sub_pos.mpr hθ.2
  have small {v z : ℝ} (hz : 0<z) (h : v<log z) : exp (v/2)/sqrt z<1 := by
    rw [div_lt_one (sqrt_pos.mpr hz),←log_lt_log_iff (exp_pos _) (sqrt_pos.mpr hz),log_exp,log_sqrt hz.le]
    linarith only [h]
  refine ⟨p,⟨div_pos (exp_pos _) (sqrt_pos.mpr hplus),small hplus hbθ⟩,
    q,⟨div_pos (exp_pos _) (sqrt_pos.mpr hminus),small hminus hcθ⟩,?_⟩
  intro m T hT r hr
  let g := T^2-1
  have hg : 1≤g := by dsimp only [g]; nlinarith only [sq_nonneg (T-2),hT]
  have hg' := zero_lt_one.trans_le hg
  let u := θ/g
  have hu : u∈Ioc 0 1 := ⟨div_pos hθ.1 hg',(div_le_one hg').mpr (hθ.2.le.trans hg)⟩
  have hprod : u*(T^2-1)=θ := div_mul_cancel₀ _ hg'.ne'
  obtain ⟨hl,hh⟩ := width_estimates m (by linarith only [hT] : 1≤T) hu (by rwa [hprod]) hr
  rw [hprod] at hl hh
  have hpow (d : ℝ) : exp (d*m*g/2)^u = exp (d*θ/2)^m := by
    rw [←exp_mul,←exp_nat_mul]
    congr 1
    dsimp only [u]
    field_simp
  constructor
  · intro h
    have hz := rpow_le_rpow (Nat.cast_nonneg r) h hu.1.le
    change (r:ℝ)^u ≤ exp (b*m*g/2)^u at hz
    rw [hpow] at hz
    apply le_trans _ hl
    apply sub_le_sub_left
    simpa only [p,div_pow] using div_le_div_of_nonneg_right hz (pow_nonneg (sqrt_nonneg _) m)
  · intro h
    have hz := rpow_le_rpow (exp_pos _).le h hu.1.le
    change exp (c*m*g/2)^u ≤ (r:ℝ)^u at hz
    rw [hpow] at hz
    have hi := inv_anti₀ (pow_pos (exp_pos _) m) hz
    have hn : exp (-(c*θ)/2)=(exp (c*θ/2))⁻¹ := by rw [neg_div,exp_neg]
    apply hh.trans
    rw [rpow_neg (Nat.cast_nonneg _) u]
    simpa only [q,div_pow,hn,inv_pow] using div_le_div_of_nonneg_right hi (pow_nonneg (sqrt_nonneg _) m)

#print axioms resolution_threshold
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
