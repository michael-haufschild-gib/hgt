import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Independent
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Detection

/-! # Which independent pairs retain the critical-line test? -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open MeasureTheory Set SpectralEdge SpectralEdge.BoundarySeries

private def near (j : ℕ) : Set Level := {r | (2:ℝ)^j*(1-r.val) ≤ 1}

private theorem near_measurable (j : ℕ) : MeasurableSet (near j) :=
  measurableSet_le (measurable_const.mul (measurable_const.sub measurable_subtype_coe)) measurable_const

theorem tail_nonneg (μ : Law) (j : ℕ) : 0 ≤ tail μ j := ENNReal.toReal_nonneg

/-- For a product to transmit within one dyadic width both factors must do so; half
the width on each factor suffices. Independence gives the products of probabilities. -/
theorem compose_tail_bounds (μ ν : Law) (j : ℕ) :
    tail μ (j+1)*tail ν (j+1) ≤ tail (compose μ ν) j ∧
    tail (compose μ ν) j ≤ tail μ j*tail ν j := by
  let ρ := (μ : Measure Level).prod (ν : Measure Level)
  have rect (k : ℕ) : ρ.real (near k ×ˢ near k) = tail μ k*tail ν k :=
    measureReal_prod_prod _ _
  have observed : tail (compose μ ν) j = ρ.real (multiply ⁻¹' near j) := by
    change ((ρ.map multiply) (near j)).toReal = _
    rw [Measure.map_apply continuous_multiply.measurable (near_measurable j)]
    rfl
  rw [observed,← rect,← rect]
  have pos : 0 ≤ (2:ℝ)^j := by positivity
  constructor
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    obtain ⟨hx,hy⟩ := hw
    change (2:ℝ)^(j+1)*(1-w.1.val) ≤ 1 at hx
    change (2:ℝ)^(j+1)*(1-w.2.val) ≤ 1 at hy
    change (2:ℝ)^j*(1-w.1.val*w.2.val) ≤ 1
    have slack := mul_nonneg pos (mul_nonneg (sub_nonneg.mpr w.1.property.2) (sub_nonneg.mpr w.2.property.2))
    rw [pow_succ] at hx hy
    linarith only [hx,hy,slack]
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    change (2:ℝ)^j*(1-w.1.val*w.2.val) ≤ 1 at hw
    exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_of_le_one_right w.1.property.1 w.2.property.2) 1) pos).trans hw,
      (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_of_le_one_left w.2.property.1 w.1.property.2) 1) pos).trans hw⟩

private theorem mixed_sums (μ ν : Law) (m : ℕ) :
    (Summable fun j : ℕ => (2:ℝ)^j*(tail (compose μ ν) j)^m) ↔
      Summable (fun j : ℕ => (2:ℝ)^j*(tail μ j*tail ν j)^m) := by
  constructor
  · intro h
    apply (summable_nat_add_iff 1).mp
    apply (h.mul_left 2).of_nonneg_of_le (fun j =>
      mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (tail_nonneg _ _) (tail_nonneg _ _)) _))
    intro j
    rw [pow_succ,← mul_assoc,mul_comm (2:ℝ) ((2:ℝ)^j)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (mul_nonneg (tail_nonneg _ _) (tail_nonneg _ _)) (compose_tail_bounds μ ν j).1 m
  · intro h
    apply h.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (pow_nonneg (tail_nonneg _ _) m))
    intro j
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tail_nonneg _ _) (compose_tail_bounds μ ν j).2 m) (by positivity)

/-- Complete criterion for a pair of different independent measurements. -/
theorem mixed_criterion (μ ν : Law) (p : ℕ+) (hp : 2≤p) :
    (∀ s : ℂ, detects (compose μ ν) s p ↔ ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x=split s f x) ↔
      ((Summable fun j : ℕ => (2:ℝ)^j*(tail μ j*tail ν j)^2) ∧
       ¬Summable (fun j : ℕ => (2:ℝ)^j*(tail μ j*tail ν j))) := by
  have one := mixed_sums μ ν 1
  simp only [pow_one] at one
  rw [detects_isometry_iff _ _ hp,tailTest,mixed_sums μ ν 2,one]

/-- Two individually successful measurements in series lose the separation between
sums of norms and squared norms, everywhere in the plane. -/
theorem pair_loses_test {μ ν : Law} (hμ : tailTest μ) (hν : tailTest ν)
    (s : ℂ) (p : ℕ+) (hp : 2≤p) : ¬ detects (compose μ ν) s p := by
  intro h
  have b := different_orders_force_boundary (compose μ ν) s p hp (u:=1) (v:=1/2) zero_lt_one
    (by norm_num) (by simpa only [Real.rpow_one] using h.1) (by simpa only [← Real.sqrt_eq_rpow] using h.2)
  rw [compose_edge,full_edge_of_tailTest hμ,full_edge_of_tailTest hν,one_mul,one_mul,
    scale,Real.exp_eq_one_iff,mul_eq_zero] at b
  have line := (sub_eq_zero.mp (b.resolve_right log_two_pos.ne')).symm
  have failed := ((detects_on_line _ _ line p hp).mp h).2
  have one := mixed_sums μ ν 1
  simp only [pow_one] at one
  apply failed (one.mpr ?_)
  apply (hμ.1.add hν.1).of_nonneg_of_le (fun j =>
    mul_nonneg (by positivity) (mul_nonneg (tail_nonneg _ _) (tail_nonneg _ _)))
  intro j
  change (2:ℝ)^j*(tail μ j*tail ν j) ≤ (2:ℝ)^j*(tail μ j)^2+(2:ℝ)^j*(tail ν j)^2
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (tail μ j-tail ν j),sq_nonneg (tail μ j+tail ν j)]

#print axioms mixed_criterion
#print axioms pair_loses_test
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
