import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseResponse

/-!
# Phase covariance selects the degree and the adjoint

On each complex line the constant and second harmonics are the only
possible terms. Analytic continuation makes this true on the whole
line. The constant term is the response at zero. The remainder is
quadratic in the input and conjugate linear in the probe.
-/

open Complex
open scoped ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase.Response

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {q : V → V → V} (h : Response q)

include h

theorem expand (c : ℂ) (x y : V) :
    q x (c • y) = (c.re : ℂ) • q x y + (c.im : ℂ) • q x (I • y) := by
  have e : c • y = (c.re : ℂ) • y + (c.im : ℂ) • I • y := by
    rw [smul_smul,← add_smul,re_add_im]
  rw [e,h.probe,h.real_scale,h.real_scale]

theorem at_zero (c : ℂ) (y : V) : q 0 (c • y) = c • q 0 y := by
  have t := h.rotate I norm_I 0 y
  rw [smul_zero] at t
  rw [h.expand,t,smul_smul,← add_smul,re_add_im]

theorem circle {u : ℂ} (p : ‖u‖ = 1) (x y : V) :
    q (u • x) y = ((u^2+1)/2) • q x y + ((1-u^2)/(2*I)) • q x (I • y) := by
  have t := h.rotate u p x (conj u • y)
  rw [smul_smul,unit_mul p,one_smul,h.expand,smul_add,smul_smul,smul_smul,
    re_eq_add_conj,im_eq_sub_conj,conj_conj,← mul_div_assoc,← mul_div_assoc,
    mul_add,mul_sub,unit_mul p,add_comm (1 : ℂ),← pow_two] at t
  exact t

/-- The identity on a unit circle extends with no degree assumption. -/
theorem on_line (x y : V) (c : ℂ) :
    q (c • x) y = ((c^2+1)/2) • q x y + ((1-c^2)/(2*I)) • q x (I • y) := by
  have a : AnalyticOnNhd ℂ (fun u : ℂ => q (u • x) y) Set.univ :=
    (h.input y).comp (analyticOnNhd_id.smul analyticOnNhd_const) (Set.mapsTo_univ _ _)
  have s : AnalyticOnNhd ℂ (fun u : ℂ => u^2) Set.univ := analyticOnNhd_id.pow 2
  have b : AnalyticOnNhd ℂ (fun u : ℂ =>
      ((u^2+1)/2) • q x y + ((1-u^2)/(2*I)) • q x (I • y)) Set.univ :=
    (((s.add (analyticOnNhd_const (v := (1 : ℂ)))).div_const (c := 2)).smul
      (analyticOnNhd_const (v := q x y))).add
      ((((analyticOnNhd_const (v := (1 : ℂ))).sub s).div_const (c := 2*I)).smul
        (analyticOnNhd_const (v := q x (I • y))))
  exact congrFun (unit_ext a b fun _ p => h.circle p x y) c

/-- Even without silence, subtracting the background leaves a homogeneous
response. No regularity in the probe was assumed. -/
theorem difference (c : ℂ) (x y : V) :
    q (c • x) y - q 0 y = c^2 • (q x y - q 0 y) := by
  have b := h.on_line x y 0
  rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero] at b
  rw [h.on_line x y c,b]
  simp only [div_eq_mul_inv]
  module

theorem scales (a : ∀ y, q 0 y = 0) (c : ℂ) (x y : V) :
    q (c • x) y = c^2 • q x y := by
  simpa only [a,sub_zero] using h.difference c x y

theorem conjugates (a : ∀ y, q 0 y = 0) (c : ℂ) (x y : V) :
    q x (c • y) = conj c • q x y := by
  have e := h.rotate I norm_I x y
  rw [h.scales a,I_sq,neg_one_smul,neg_eq_iff_eq_neg,← neg_smul] at e
  rw [h.expand,e,smul_smul,← add_smul]
  have v := congrArg (conj : ℂ → ℂ) (re_add_im c)
  rw [map_add,map_mul,conj_ofReal,conj_ofReal,conj_I] at v
  rw [v]

#print axioms at_zero
#print axioms on_line
#print axioms difference
#print axioms scales
#print axioms conjugates

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase.Response
