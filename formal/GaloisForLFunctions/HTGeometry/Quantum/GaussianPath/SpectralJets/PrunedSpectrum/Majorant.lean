import GaloisForLFunctions.HTGeometry.TrigonometricSumWindowMean

/-! # A positive Fourier majorant with a small band of slow frequencies -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section

def tone (c : ℂ) (b t : ℝ) : ℝ := (c * Complex.exp (Complex.I * ((b:ℂ) * t))).re

private theorem tone_integral {c : ℂ} {b T μ : ℝ} (u : ℝ) (hc : ‖c‖ ≤ μ)
    (ht : 0 < T) : (∫ t in u..u+T, tone c b t) ≤ μ*T := by
  have hu : u ≤ u+T := le_add_of_nonneg_right ht.le
  have hm (t : ℝ) (_ : t ∈ Icc u (u+T)) : tone c b t ≤ μ := by
    apply (Complex.re_le_norm _).trans
    simpa only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.mul_im,Complex.ofReal_im,mul_zero,zero_mul,zero_add,sub_zero,Real.exp_zero,mul_one] using hc
  have hi := intervalIntegral.integral_mono_on (μ := volume) hu
    ((TrigSum.continuous_re_mul_exp c b).intervalIntegrable _ _) intervalIntegrable_const hm
  simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,mul_comm,tone] using hi

private theorem tone_far {c : ℂ} {b δ μ : ℝ} (u T : ℝ) (hc : ‖c‖ ≤ μ)
    (hδ : 0 < δ) (h : δ ≤ |b|) : (∫ t in u..u+T, tone c b t) ≤ μ*(2/δ) := by
  have hn := abs_pos.mp (hδ.trans_le h)
  rw [show (∫ t in u..u+T, tone c b t) = _ from TrigSum.integral_re_mul_exp c b u T]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul hc ((TrigSum.norm_integral_exp_I_mul_le b hn u T).trans
    (div_le_div_of_nonneg_left (by norm_num) hδ h)) (norm_nonneg _) ((norm_nonneg _).trans hc)

/-- Charge each slow harmonic its full coefficient. All other harmonics
together cost at most one further copy of the constant coefficient. -/
theorem duration {I : Type} (A : Finset I) (c : I → ℂ) (b : I → ℝ)
    {U : Set ℝ} (hU : MeasurableSet U) {μ δ T : ℝ} (hμ : 0 ≤ μ)
    (hc : ∀ i ∈ A, ‖c i‖ ≤ μ)
    (hdom : ∀ t, U.indicator (fun _ => (1:ℝ)) t ≤ μ + ∑ i ∈ A, tone (c i) (b i) t)
    (hδ : 0 < δ) (ht : 0 < T) (hpay : 2 * (A.card:ℝ) ≤ T * δ)
    (u : ℝ) :
    volume.real (U ∩ Icc u (u+T)) ≤
      (((A.filter fun i => |b i| < δ).card:ℝ)+2)*μ*T := by
  let p := fun i => |b i| < δ
  let X := Icc u (u+T)
  let f := fun i => tone (c i) (b i)
  have hf (i) : Continuous (f i) := TrigSum.continuous_re_mul_exp _ _
  have hg : Continuous (fun t => ∑ i ∈ A, f i t) := continuous_finsetSum _ fun i _ => hf i
  have h₁ : IntegrableOn (U.indicator (fun _ => (1:ℝ))) X volume :=
    (integrableOn_const (by dsimp [X]; rw [Real.volume_Icc]; finiteness)).indicator hU
  have h₂ : IntegrableOn (fun t => μ + ∑ i ∈ A, f i t) X volume :=
    (continuous_const.add hg).integrableOn_Icc
  have huv : u ≤ u+T := le_add_of_nonneg_right ht.le
  have hsum : volume.real (U ∩ X) ≤ T*μ + ∑ i ∈ A, ∫ t in u..u+T, f i t := by
    have hh := setIntegral_mono_on h₁ h₂ measurableSet_Icc (fun t _ => hdom t)
    rw [setIntegral_indicator hU,inter_comm X,setIntegral_const,smul_eq_mul,mul_one] at hh
    dsimp only [X] at hh
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le huv,
      intervalIntegral.integral_add intervalIntegrable_const (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,
      intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _)] at hh
    exact hh
  have hslow : (∑ i ∈ A.filter p, ∫ t in u..u+T, f i t) ≤ (A.filter p).card*(μ*T) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := A.filter p) fun i hi =>
        tone_integral (b := b i) u (hc i (Finset.mem_filter.mp hi).1) ht)
  have hfast : (∑ i ∈ A.filter (fun i => ¬p i), ∫ t in u..u+T, f i t) ≤ μ*T := by
    apply (Finset.sum_le_sum (fun i hi => tone_far (b := b i) u T
      (hc i (Finset.mem_filter.mp hi).1) hδ (le_of_not_gt (Finset.mem_filter.mp hi).2))).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm,←mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hμ
    apply (div_le_iff₀ hδ).mpr
    rw [mul_comm _ (2:ℝ)]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le ..))
      zero_le_two).trans hpay
  rw [←Finset.sum_filter_add_sum_filter_not A p] at hsum
  change volume.real (U ∩ X) ≤ ((A.filter p).card+2:ℝ)*μ*T
  linarith only [hsum,hslow,hfast]

#print axioms duration
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
