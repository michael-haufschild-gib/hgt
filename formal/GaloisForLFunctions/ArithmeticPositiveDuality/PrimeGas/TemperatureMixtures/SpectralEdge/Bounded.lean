import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Moments
import GaloisForLFunctions.HTGeometry.BoundedDiagonalOperatorLp

/-! # Exact half-plane of bounded factor splitting -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
open Filter Topology GaloisForLFunctions.HTGeometry LpDiagonal

def criticalPhase (s : ℂ) := s + ((1/2-s.re : ℝ) : ℂ)

theorem criticalPhase_re (s : ℂ) : (criticalPhase s).re=1/2 := by
  rw [criticalPhase,Complex.add_re,Complex.ofReal_re]; ring

private theorem heat_factor (s : ℂ) (n : ℕ+) :
    heat (criticalPhase s) n * (Real.exp ((1/2-s.re)*energy n) : ℂ) = heat s n := by
  rw [heat,heat,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_mul]
  congr 1
  unfold criticalPhase
  ring

/-- Factoring out the positive gains leaves the ordinary isometry with the original phase. -/
theorem factor_wave (μ : Law) (s : ℂ) (f : Gas) (x : ℕ+ × ℕ+) :
    split (criticalPhase s) (fun n => (gain μ s n : ℂ)*f n) x = wave μ s f x := by
  rw [split,wave,joint,channel,channel,gain_eq,scale_power,Complex.ofReal_mul,
    ← heat_factor s (x.1*x.2)]
  ring

theorem unit_cap (μ : Law) (s : ℂ) (h : edge μ * scale (1/2-s.re) ≤ 1) (n : ℕ+) :
    ‖(gain μ s n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (gain_nonnegative _ _ _)]
  exact (gain_upper μ s n).trans (Real.rpow_le_one (mul_nonneg (edge_mem μ).1 (scale_pos _).le)
    h (exponent_nonneg _))

theorem gain_le_opNorm (μ : Law) (s : ℂ) (T : Gas →L[ℂ] PairGas)
    (hT : ∀ f x, T f x = wave μ s f x) (n : ℕ+) : gain μ s n ≤ ‖T‖ := by
  let f : Gas := lp.single 2 n 1
  have hf : ‖f‖=1 := by
    change ‖(lp.single 2 n 1 : Gas)‖=1
    rw [lp.norm_single (by norm_num),norm_one]
  have mass := outputMass_eq μ s n
  change (∑' x, ‖wave μ s f x‖^2) = _ at mass
  simp_rw [← hT] at mass
  rw [← lp_norm_sq_eq_tsum] at mass
  have eqnorm : gain μ s n = ‖T f‖ := by
    nlinarith only [mass,gain_nonnegative μ s n,norm_nonneg (T f),sq_nonneg (gain μ s n - ‖T f‖)]
  rw [eqnorm]
  simpa only [hf,mul_one] using T.le_opNorm f

/-- Boundedness is equivalent to an almost-sure upper bound on the prime-two gain.
The product form also covers pure vacuum. -/
theorem bounded_iff (μ : Law) (s : ℂ) :
    (∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x = wave μ s f x) ↔
      edge μ * scale (1/2-s.re) ≤ 1 := by
  constructor
  · rintro ⟨T,hT⟩
    by_contra! large
    have h := (gain_diverges μ s large).eventually (eventually_gt_atTop ‖T‖)
    obtain ⟨n,hn⟩ := h.exists
    exact hn.not_ge (gain_le_opNorm μ s T hT n)
  · intro h
    obtain ⟨V,hV⟩ := (split_isometric_iff _).mpr (criticalPhase_re s)
    let D := lpDiag (fun n => (gain μ s n : ℂ)) 1 zero_le_one (unit_cap μ s h)
    refine ⟨V.toContinuousLinearMap.comp D,fun f x => ?_⟩
    change V (D f) x = _
    rw [hV,← factor_wave]
    rfl

theorem edge_condition (μ : Law) (hr : 0 < edge μ) (a : ℝ) :
    edge μ * scale a ≤ 1 ↔ Real.log (edge μ)/energy 2 ≤ -a := by
  rw [← Real.log_le_log_iff (mul_pos hr (scale_pos _)) zero_lt_one,
    Real.log_mul hr.ne' (scale_pos _).ne',scale,Real.log_exp,Real.log_one,
    div_le_iff₀ log_two_pos]
  rw [neg_mul]
  constructor <;> intro h <;> linarith only [h]

def splitBoundary (μ : Law) := 1/2 + Real.log (edge μ)/energy 2

theorem bounded_half_plane (μ : Law) (hr : 0 < edge μ) (s : ℂ) :
    (∃ T : Gas →L[ℂ] PairGas, ∀ f x, T f x = wave μ s f x) ↔ splitBoundary μ ≤ s.re := by
  rw [bounded_iff,edge_condition μ hr,splitBoundary]
  constructor <;> intro h <;> linarith only [h]

#print axioms bounded_iff
#print axioms bounded_half_plane
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
