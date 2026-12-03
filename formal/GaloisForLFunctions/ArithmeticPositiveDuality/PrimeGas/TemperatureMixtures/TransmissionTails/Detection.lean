import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.PrimePowers

/-! # All attenuation laws for which one repeated input detects the isometric split -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open SpectralEdge SpectralEdge.BoundarySeries

/-- Summable squared norms together with nonsummable norms on powers of one input. -/
def detects (μ : Law) (s : ℂ) (p : ℕ+) : Prop :=
  (Summable fun k : ℕ => outputMass μ s (p^k)) ∧
    ¬Summable (fun k : ℕ => Real.sqrt (outputMass μ s (p^k)))

/-- The tail conditions include full-transmission atoms and laws supported away from one. -/
def tailTest (μ : Law) : Prop :=
  (Summable fun j : ℕ => (2:ℝ)^j*(tail μ j)^2) ∧
    ¬Summable (fun j : ℕ => (2:ℝ)^j*tail μ j)

theorem detects_on_line (μ : Law) (s : ℂ) (hs : s.re=1/2) (p : ℕ+) (hp : 2≤p) :
    detects μ s p ↔ tailTest μ := by
  rw [detects,tailTest,squared_criterion μ s hs p hp,norm_criterion μ s hs p hp]

private theorem boundary_of_detection {μ : Law} {s : ℂ} {p : ℕ+} (hp : 2≤p)
    (h : detects μ s p) : edge μ * scale (1/2-s.re) = 1 := by
  apply different_orders_force_boundary μ s p hp (u:=1) (v:=1/2) zero_lt_one (by norm_num)
  · simpa only [Real.rpow_one] using h.1
  · simpa only [← Real.sqrt_eq_rpow] using h.2

/-- A law with the two required tails has readings arbitrarily close to full transmission. -/
theorem full_edge_of_tailTest {μ : Law} (h : tailTest μ) : edge μ=1 := by
  let s : ℂ := ((1/2:ℝ):ℂ)
  have line : s.re=1/2 := rfl
  have detected := (detects_on_line μ s line 2 le_rfl).mpr h
  have b := boundary_of_detection le_rfl detected
  simpa only [line,sub_self,scale,zero_mul,Real.exp_zero,mul_one] using b

/-- A single prime detects isometry throughout the complex plane exactly for laws whose
weighted squared tails have a finite sum and whose weighted tails have an infinite sum. -/
theorem detects_isometry_iff (μ : Law) (p : ℕ+) (hp : 2≤p) :
    (∀ s : ℂ, detects μ s p ↔ ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x = split s f x) ↔
      tailTest μ := by
  constructor
  · intro h
    let s : ℂ := ((1/2:ℝ):ℂ)
    exact (detects_on_line μ s rfl p hp).mp ((h s).mpr ((split_isometric_iff s).mpr rfl))
  · intro tails s
    rw [split_isometric_iff]
    constructor
    · intro h
      have b := boundary_of_detection hp h
      rw [full_edge_of_tailTest tails,one_mul,scale,Real.exp_eq_one_iff,mul_eq_zero] at b
      exact (sub_eq_zero.mp (b.resolve_right log_two_pos.ne')).symm
    · intro line
      exact (detects_on_line μ s line p hp).mpr tails

/-- Once one excited input detects conservation everywhere, every excited input does. -/
theorem prime_independence (μ : Law) (p q : ℕ+) (hp : 2≤p) (hq : 2≤q) :
    (∀ s : ℂ, detects μ s p ↔ s.re=1/2) ↔ (∀ s : ℂ, detects μ s q ↔ s.re=1/2) := by
  simpa only [split_isometric_iff] using
    (detects_isometry_iff μ p hp).trans (detects_isometry_iff μ q hq).symm

#print axioms detects_isometry_iff
#print axioms prime_independence
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
