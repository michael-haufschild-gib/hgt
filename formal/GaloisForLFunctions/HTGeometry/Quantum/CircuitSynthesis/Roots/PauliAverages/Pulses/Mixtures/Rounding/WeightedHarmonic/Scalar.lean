import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Scalar estimates for a weighted trace harmonic -/

open Finset Complex
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
noncomputable section

private theorem parts_sq (z : ℂ) : z.re^2+z.im^2=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem parts_sum (z : ℂ) : |z.re|+|z.im|≤3/2*‖z‖ := by
  have hs := parts_sq z
  have h : (|z.re|+|z.im|)^2≤2*‖z‖^2 := by
    nlinarith only [hs,sq_abs z.re,sq_abs z.im,sq_nonneg (|z.re|-|z.im|)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [h,sq_nonneg ‖z‖]

/-- A normalized trace in the disk of radius two thirds about one admits
a positive pulse weight and a signed correction of modulus at most one. -/
theorem trace_disk_weights (z : ℂ) (hz : ‖z-1‖≤2/3) :
    1/3≤z.re ∧ |z.im/z.re|≤1 ∧ 0≤1/(4*z.re) ∧ 1/(4*z.re)≤1 := by
  have hr := (neg_abs_le (z-1).re).trans' (neg_le_neg ((Complex.abs_re_le_norm _).trans hz))
  simp only [Complex.sub_re,Complex.one_re] at hr
  have ha : 1/3≤z.re := by linarith only [hr]
  have hpos : 0<z.re := lt_of_lt_of_le (by norm_num) ha
  have hs := parts_sq (z-1)
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hb : |z.im|≤z.re := by
    by_contra! h
    have hh := pow_le_pow_left₀ hpos.le h.le 2
    rw [sq_abs] at hh
    nlinarith only [hs,hsq,hh,sq_nonneg (z.re-1/2)]
  rw [abs_div,abs_of_pos hpos,div_le_one hpos]
  exact ⟨ha,hb,by positivity,(div_le_one (by positivity)).mpr (by linarith only [ha])⟩

/-- Each numerical-range reading of the generator has a linear error
in the complex mean defect. Positivity of the real-part deficit lets
the two components of that defect share one Euclidean norm. -/
theorem weighted_reading {X : Type*} [Fintype X] (w a : X → ℝ) (z : X → ℂ) (u : ℂ)
    (hw : ∀ x, 0≤w x) (hw1 : ∑ x, w x=1) (ha : ∀ x, |a x|≤1) (hz : ∀ x, (z x).re≤1) :
    let m := ∑ x, (w x:ℂ)*z x
    |(∑ x, w x*((z x).im+a x*(1-(z x).re)))-u.im|≤1-u.re+3/2*‖m-u‖ := by
  intro m
  let r := ∑ x, w x*(a x*(1-(z x).re))
  have hr : |r|≤1-m.re := by
    have h (x : X) : |w x*(a x*(1-(z x).re))|≤w x*(1-(z x).re) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hw x),abs_of_nonneg (sub_nonneg.mpr (hz x))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr (hz x)) (ha x)) (hw x)
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => h x)).trans_eq ?_)
    simp only [m,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_sub,mul_one,sum_sub_distrib,hw1]
  have he : (∑ x, w x*((z x).im+a x*(1-(z x).re)))-u.im=r+(m-u).im := by
    simp only [r,m,Complex.sub_im,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,mul_add,sum_add_distrib]
    abel
  rw [he]
  have hh := parts_sum (m-u)
  simp only [Complex.sub_re] at hh
  linarith only [abs_add_le r (m-u).im,hr,hh,neg_abs_le (m.re-u.re)]

#print axioms weighted_reading
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
