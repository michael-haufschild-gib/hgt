import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Four consecutive harmonics on an admissible phase arc -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
noncomputable section

theorem abs_sq (v : ℂ) : ‖v‖^2 = v.re^2+v.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two v.re,pow_two v.im]

/-- Normalizing the circuit diagonal loses no more than the half-angle
of the tangent from the origin to the error disk. -/
def ray (z : ℂ) := Complex.exp (↑(Complex.arg z) * Complex.I)

theorem ray_norm (z : ℂ) : ‖ray z‖ = 1 := by simp [ray,Complex.norm_exp]

theorem ray_repr (z : ℂ) : (‖z‖:ℂ) * ray z = z := Complex.norm_mul_exp_arg_mul_I z

theorem alignment {u z : ℂ} (hu : ‖u‖ = 1) (h : ‖u-z‖ ≤ 2/5) :
    9/10 ≤ (u * (ray z)⁻¹).re := by
  let v := u * (ray z)⁻¹
  have hv : ‖v‖ = 1 := by simp only [v,norm_mul,norm_inv,hu,ray_norm,inv_one,mul_one]
  have hz := norm_ne_zero_iff.mp (show ‖ray z‖ ≠ 0 by rw [ray_norm]; norm_num)
  have hh : ‖v - (‖z‖:ℂ)‖ ≤ 2/5 := by
    rw [←mul_one ‖v - (‖z‖:ℂ)‖,←ray_norm z,←norm_mul,sub_mul,ray_repr]
    rw [show v*ray z = u from inv_mul_cancel_right₀ hz u]
    exact h
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have he : v.re^2 + v.im^2 = 1 := by
    rw [←abs_sq,hv,one_pow]
  rw [abs_sq,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hs
  change 9/10 ≤ v.re
  by_contra! hlt
  nlinarith only [he,hs,sq_nonneg (‖z‖-9/10),
    mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)]

def shortSum (v : ℂ) : ℂ := ∑ a : Fin 4, v ^ a.val

theorem short_lower {v : ℂ} (hu : ‖v‖ = 1) (hr : 9/10 ≤ v.re) : 12 ≤ ‖shortSum v‖^2 := by
  have he : v.re^2 + v.im^2 = 1 := by rw [←abs_sq,hu,one_pow]
  have he' : (v^2).re^2 + (v^2).im^2 = 1 := by
    rw [←abs_sq,norm_pow,hu,one_pow,one_pow]
  have hf : shortSum v = (1+v)*(1+v^2) := by
    simp only [shortSum,Fin.sum_univ_four]
    norm_num
    <;> ring
  have ha : 19/5 ≤ ‖1+v‖^2 := by
    rw [abs_sq,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    nlinarith only [he,hr]
  have hb : 81/25 ≤ ‖1+v^2‖^2 := by
    have hsq : (v^2).re = v.re^2-v.im^2 := by rw [pow_two,Complex.mul_re,pow_two,pow_two]
    rw [abs_sq,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    nlinarith only [he,he',hsq,pow_le_pow_left₀ (by norm_num) hr 2]
  rw [hf,norm_mul,mul_pow]
  exact le_trans (by norm_num : (12:ℝ) ≤ 19/5*(81/25))
    (mul_le_mul ha hb (by norm_num) (by positivity))

/-- A single net for the common scalar, independent of the register size. -/
theorem scalar_net : ∃ F : Finset ℂ, (∀ z ∈ F, ‖z‖ = 1) ∧
    ∀ u : ℂ, ‖u‖ = 1 → ∃ z ∈ F, ‖u-z‖ ≤ 1/80 := by
  classical
  obtain ⟨s,hs,hf,hc⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0:ℂ) 1).totallyBounded (1/80) (by norm_num)
  refine ⟨hf.toFinset,fun z hz => ?_,fun u hu => ?_⟩
  · simpa only [Metric.mem_sphere,dist_zero_right] using hs (hf.mem_toFinset.mp hz)
  · have h := hc (show u ∈ Metric.sphere (0:ℂ) 1 by rw [Metric.mem_sphere,dist_zero_right,hu])
    obtain ⟨z,hz,huz⟩ := Set.mem_iUnion₂.mp h
    exact ⟨z,hf.mem_toFinset.mpr hz,(dist_eq_norm u z ▸ Metric.mem_ball.mp huz : ‖u-z‖ < 1/80).le⟩

#print axioms short_lower
#print axioms alignment
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
