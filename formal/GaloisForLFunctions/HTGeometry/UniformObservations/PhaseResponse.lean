import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

/-!
# Additive probes in a common phase

An input and its probe may be rotated together. Covariance and
continuity in the input make each additive probe real linear. Indeed,
small real scalars are sums of two conjugate unit phases. No continuity
in the probe, complex convention or degree is prescribed.
-/

open Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The input is analytic. The probe enters additively. A common phase
on input and probe produces that phase on the output. -/
structure Response (q : V → V → V) : Prop where
  input : ∀ y, AnalyticOnNhd ℂ (fun x => q x y) Set.univ
  probe : ∀ x y z, q x (y+z) = q x y + q x z
  rotate : ∀ (u : ℂ), ‖u‖ = 1 → ∀ x y, q (u • x) (u • y) = u • q x y

private def arc (t : ℝ) : ℂ := (↑(t/2) : ℂ) + ↑(Real.sqrt (1-(t/2)^2)) * I

private theorem sum_arc (t : ℝ) : arc t + conj (arc t) = (t : ℂ) := by
  rw [← mul_div_cancel₀ (arc t + conj (arc t)) (two_ne_zero : (2 : ℂ) ≠ 0),
    ← Complex.re_eq_add_conj]
  simp [arc]
  ring

private theorem continuous_arc : Continuous arc := by
  unfold arc
  fun_prop

private theorem arc_unit : ∀ᶠ t in 𝓝 (0 : ℝ), ‖arc t‖ = 1 := by
  filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1),
    lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t h k
  have b : 0 ≤ 1 - (t/2)^2 := by nlinarith only [h,k]
  have e : ‖arc t‖^2 = 1 := by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [arc,← pow_two,Real.sq_sqrt b]
  nlinarith only [e,norm_nonneg (arc t)]

/-- The unit phases determine an entire function. -/
theorem unit_ext {f g : ℂ → V} (a : AnalyticOnNhd ℂ f Set.univ)
    (b : AnalyticOnNhd ℂ g Set.univ) (eq : ∀ u, ‖u‖ = 1 → f u = g u) : f = g := by
  have ht : Tendsto arc (𝓝[≠] (0 : ℝ)) (𝓝[≠] (arc 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds (continuous_arc.tendsto _),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t n
    intro e
    have u := sum_arc t
    rw [e,sum_arc] at u
    exact n (Complex.ofReal_injective u.symm)
  exact a.eq_of_frequently_eq b (ht.frequently
    (((arc_unit.filter_mono nhdsWithin_le_nhds).mono fun _ h => eq _ h).frequently))

theorem unit_mul {u : ℂ} (h : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,normSq_eq_norm_sq,h,one_pow,ofReal_one]

namespace Response

variable {q : V → V → V} (h : Response q)
include h

theorem probe_zero (x : V) : q x 0 = 0 := by
  have t := h.probe x 0 0
  rw [add_zero] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem probe_phase {u : ℂ} (p : ‖u‖ = 1) (x y : V) :
    q x (u • y) = u • q (conj u • x) y := by
  rw [← h.rotate u p,smul_smul,unit_mul p,one_smul]

theorem real_scale (c : ℝ) (x y : V) : q x ((c : ℂ) • y) = (c : ℂ) • q x y := by
  let f : ℝ →+ V :=
    { toFun t := q x ((t : ℂ) • y)
      map_zero' := by rw [ofReal_zero,zero_smul,h.probe_zero]
      map_add' a b := by rw [ofReal_add,add_smul,h.probe] }
  let g (u : ℂ) := u • q (conj u • x) y
  have cg : Continuous g := by
    have a := continuousOn_univ.mp (h.input y).continuousOn
    exact continuous_id.smul (a.comp (Complex.continuous_conj.smul continuous_const))
  have cf : Continuous f := by
    apply continuous_of_continuousAt_zero
    refine ((cg.comp continuous_arc).add
      (cg.comp (Complex.continuous_conj.comp continuous_arc))).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [arc_unit] with t p
    change q x ((t : ℂ) • y) = g (arc t) + g (conj (arc t))
    rw [← sum_arc t,add_smul,h.probe,h.probe_phase p,
      h.probe_phase ((Complex.norm_conj _).trans p)]
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  have a := map_real_smul f cf c 1
  rw [smul_eq_mul,mul_one] at a
  change q x ((c : ℂ) • y) = (c : ℂ) • q x (((1 : ℝ) : ℂ) • y) at a
  rwa [ofReal_one,one_smul] at a

end Response

#print axioms unit_ext
#print axioms Response.real_scale

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase
