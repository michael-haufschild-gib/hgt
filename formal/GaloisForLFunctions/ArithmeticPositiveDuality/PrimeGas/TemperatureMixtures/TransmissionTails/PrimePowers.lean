import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Moments
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.CompositionThreshold
import Mathlib.MeasureTheory.Integral.Prod

/-! # Norms and squared norms on repetitions of one input -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open MeasureTheory Set SpectralEdge SpectralEdge.BoundarySeries

/-- Probability of transmission within 2⁻ʲ of one. -/
def tail (μ : Law) (j : ℕ) := (μ : Measure Level).real {r | (2:ℝ)^j*(1-r.val) ≤ 1}

private theorem gap_pow {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    1-x^n ≤ (n:ℝ)*(1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1 hx.2 (n:=n)) (sub_nonneg.mpr hx.2)
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,h]

/-- Replacing prime two by any excited input raises the transmission to a positive power
at least one. Its gap remains between fixed multiples of the original gap. -/
private theorem prime_gap (p : ℕ+) (hp : 2≤p) :
    ∃ B : ℕ, ∀ x : ℝ, x ∈ Icc (0:ℝ) 1 →
      1-x ≤ 1-x^(exponent p) ∧ 1-x^(exponent p) ≤ (2:ℝ)^B*(1-x) := by
  have ha : 1 ≤ exponent p := exponent_two ▸ exponent_mono.monotone hp
  obtain ⟨m,_,hm⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ)<2)
  let B := m+1
  have hB : exponent p < (2:ℝ)^B := hm
  refine ⟨B,fun x hx => ⟨?_,?_⟩⟩
  · apply sub_le_sub_left
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ha
  · have high : exponent p ≤ ((2^B:ℕ):ℝ) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hB.le
    have h := Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 (exponent_nonneg p) high
    rw [Real.rpow_natCast] at h
    exact (sub_le_sub_left h 1).trans (by simpa using gap_pow hx (2^B))

private def transmission (p : ℕ+) (r : Level) := r.val ^ exponent p

private theorem transmission_mem (p : ℕ+) (r : Level) : transmission p r ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg r.property.1 _,Real.rpow_le_one r.property.1 r.property.2 (exponent_nonneg p)⟩

private theorem line_gain (μ : Law) (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (k : ℕ) :
    gain μ s (p^k) = ∫ r : Level, (transmission p r)^k ∂(μ : Measure Level) := by
  change weight μ (p^k)*Real.exp ((1/2-s.re)*energy (p^k)) = _
  rw [hs,sub_self,zero_mul,Real.exp_zero,mul_one,weight,moment,exponent_power]
  apply integral_congr_ae
  exact .of_forall fun r => by
    change r.val^((k:ℝ)*exponent p) = (r.val^exponent p)^k
    rw [mul_comm,Real.rpow_mul r.property.1,Real.rpow_natCast]

/-- Summable outgoing norms require exactly a finite first weighted tail sum. -/
theorem norm_criterion (μ : Law) (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (hp : 2≤p) :
    (Summable fun k : ℕ => Real.sqrt (outputMass μ s (p^k))) ↔
      Summable (fun j : ℕ => (2:ℝ)^j*tail μ j) := by
  simp only [outputMass_eq,Real.sqrt_sq (gain_nonnegative _ _ _)]
  simp_rw [line_gain μ s hs]
  rw [moments_iff_layers (μ : Measure Level) (x:=transmission p)
    (continuous_power (exponent_nonneg p)).measurable (transmission_mem p)]
  obtain ⟨B,hB⟩ := prime_gap p hp
  exact (layers_comparable (μ : Measure Level) B (fun r => (hB r.val r.property).1)
    (fun r => (hB r.val r.property).2)).symm

private def pairGap (w : Level × Level) := max (1-w.1.val) (1-w.2.val)

private theorem product_gap (w : Level × Level) :
    pairGap w ≤ 1-w.1.val*w.2.val ∧ 1-w.1.val*w.2.val ≤ 2*pairGap w := by
  let x := w.1.val
  let y := w.2.val
  have hx : x ∈ Icc (0:ℝ) 1 := w.1.property
  have hy : y ∈ Icc (0:ℝ) 1 := w.2.property
  constructor
  · apply max_le
    · exact sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2) _
    · exact sub_le_sub_left (mul_le_of_le_one_left hy.1 hx.2) _
  · change 1-x*y ≤ 2*max (1-x) (1-y)
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
    linarith only [h,le_max_left (1-x) (1-y),le_max_right (1-x) (1-y)]

private def jointTransmission (p : ℕ+) (w : Level × Level) :=
  transmission p w.1 * transmission p w.2

private theorem pair_layers (μ : Law) (j : ℕ) :
    layer ((μ : Measure Level).prod (μ : Measure Level)) pairGap j = (2:ℝ)^j*(tail μ j)^2 := by
  let A := {r : Level | (2:ℝ)^j*(1-r.val)≤1}
  have rect : {w : Level × Level | (2:ℝ)^j*pairGap w≤1} = A ×ˢ A := by
    ext w
    change (2:ℝ)^j*max (1-w.1.val) (1-w.2.val) ≤ 1 ↔ _ ∧ _
    rw [mul_max_of_nonneg _ _ (by positivity : 0≤(2:ℝ)^j),max_le_iff]
    rfl
  rw [layer,rect,measureReal_prod_prod,sq]
  rfl

/-- Squared outgoing norms test the square of the tail probability. The two copies in the
product integral are independent, even if the attenuation law has atoms. -/
theorem squared_criterion (μ : Law) (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (hp : 2≤p) :
    (Summable fun k : ℕ => outputMass μ s (p^k)) ↔
      Summable (fun j : ℕ => (2:ℝ)^j*(tail μ j)^2) := by
  let ν := (μ : Measure Level).prod (μ : Measure Level)
  have mass (k : ℕ) : outputMass μ s (p^k) = ∫ w, (jointTransmission p w)^k ∂ν := by
    rw [outputMass_eq,line_gain μ s hs,sq]
    simp only [jointTransmission,mul_pow,ν]
    exact (integral_prod_mul (μ:=(μ : Measure Level)) (ν:=(μ : Measure Level))
      (fun r => transmission p r ^ k) (fun r => transmission p r ^ k)).symm
  have hm : Measurable (jointTransmission p) :=
    ((continuous_power (exponent_nonneg p)).measurable.comp measurable_fst).mul
      ((continuous_power (exponent_nonneg p)).measurable.comp measurable_snd)
  have bm (w : Level × Level) : jointTransmission p w ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (transmission_mem p w.1).1 (transmission_mem p w.2).1,
      mul_le_one₀ (transmission_mem p w.1).2 (transmission_mem p w.2).1 (transmission_mem p w.2).2⟩
  obtain ⟨B,hB⟩ := prime_gap p hp
  have compare (w : Level × Level) :
      pairGap w ≤ 1-jointTransmission p w ∧ 1-jointTransmission p w ≤ (2:ℝ)^(B+1)*pairGap w := by
    have hp' := hB (w.1.val*w.2.val) ⟨mul_nonneg w.1.property.1 w.2.property.1,
      mul_le_one₀ w.1.property.2 w.2.property.1 w.2.property.2⟩
    rw [Real.mul_rpow w.1.property.1 w.2.property.1] at hp'
    refine ⟨(product_gap w).1.trans hp'.1,hp'.2.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (product_gap w).2 (by positivity)
  simp_rw [mass]
  rw [moments_iff_layers ν hm bm,← layers_comparable ν (B+1) (fun w => (compare w).1)
    (fun w => (compare w).2)]
  exact summable_congr (pair_layers μ)

#print axioms norm_criterion
#print axioms squared_criterion
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
