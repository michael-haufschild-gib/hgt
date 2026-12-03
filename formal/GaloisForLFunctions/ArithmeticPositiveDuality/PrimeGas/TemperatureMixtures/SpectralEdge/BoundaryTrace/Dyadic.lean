import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Residue
import Mathlib.Analysis.PSeries

/-! # Summability of the boundary partition from repeated copies of prime two -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries

open MeasureTheory OccupationRefinement.NormalizedTrace

/-- Attenuation relative to the largest level seen by the gas. -/
def ratio (μ : Law) (r : Level) : ℝ := r.val / edge μ

theorem ratio_nonneg (μ : Law) (r : Level) : 0 ≤ ratio μ r :=
  div_nonneg r.property.1 (edge_mem μ).1

theorem ratio_continuous (μ : Law) : Continuous (ratio μ) :=
  continuous_subtype_val.div_const _

theorem ratio_le_one (μ : Law) (hr : 0 < edge μ) : ∀ᵐ r ∂(μ : Measure Level), ratio μ r ≤ 1 := by
  filter_upwards [ae_le_edge μ] with r h
  exact (div_le_one₀ hr).mpr h

/-- Outgoing norm at the splitting boundary. -/
def reading (μ : Law) (n : ℕ+) : ℝ := gain μ (splitBoundary μ : ℂ) n

theorem reading_nonneg (μ : Law) (n : ℕ+) : 0 ≤ reading μ n := gain_nonnegative _ _ _

theorem reading_integral (μ : Law) (hr : 0 < edge μ) (n : ℕ+) :
    reading μ n = ∫ r : Level, (ratio μ r) ^ exponent n ∂(μ : Measure Level) := by
  have inv : scale (1/2-splitBoundary μ) = (edge μ)⁻¹ := by
    apply (mul_right_inj' hr.ne').mp
    rw [edge_product μ hr,mul_inv_cancel₀ hr.ne']
  rw [reading,gain_integral,Complex.ofReal_re,inv]
  simp only [ratio,div_eq_mul_inv]

theorem reading_antitone (μ : Law) (hr : 0 < edge μ) : Antitone (reading μ) := by
  intro i j hij
  have cont (n : ℕ+) : Continuous (fun r : Level => ratio μ r ^ exponent n) :=
    (Real.continuous_rpow_const (exponent_nonneg n)).comp (ratio_continuous μ)
  rw [reading_integral μ hr,reading_integral μ hr]
  apply integral_mono_ae (integrable_cont μ (cont _)) (integrable_cont μ (cont _))
  filter_upwards [ratio_le_one μ hr] with r h
  exact Real.rpow_le_rpow_of_exponent_ge' (ratio_nonneg μ r) h (exponent_nonneg i)
    (exponent_mono.monotone hij)

theorem exponent_dyadic (k : ℕ) : exponent ((2:ℕ+)^k) = k := by
  induction k with
  | zero => simp only [pow_zero,exponent_one,Nat.cast_zero]
  | succ k ih => rw [pow_succ,exponent_mul,ih,exponent_two,Nat.cast_succ]

theorem dyadic_moment (μ : Law) (hr : 0 < edge μ) (k : ℕ) :
    reading μ (2^k) = ∫ r : Level, ratio μ r ^ k ∂(μ : Measure Level) := by
  rw [reading_integral μ hr,exponent_dyadic]
  simp only [Real.rpow_natCast]

theorem boundary_term (μ : Law) (s : ℂ) (hs : s.re = traceBoundary μ) (n : ℕ+) :
    ‖dampedHeat μ s n‖ = reading μ n / (n.val:ℝ) := by
  rw [norm_weight,hs,reading,gain_eq,Complex.ofReal_re,scale_power]
  have bol := boltzmann_at_one n
  calc
    weight μ n * boltzmann (traceBoundary μ) n =
        weight μ n * (Real.exp ((1/2-splitBoundary μ)*energy n) * boltzmann 1 n) := by
      rw [boltzmann,boltzmann,← Real.exp_add,traceBoundary]
      congr 2
      ring
    _ = _ := by rw [bol]; ring

private def term (μ : Law) (n : ℕ) := if h : 0 < n then reading μ ⟨n,h⟩ / (n:ℝ) else 0

private theorem term_pos_index (μ : Law) (n : ℕ+) : term μ n.val = reading μ n / (n.val:ℝ) :=
  dif_pos n.pos

/-- Absolute convergence anywhere on the partition boundary is decided by powers of two alone. -/
theorem dyadic_iff (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ) :
    traceDomain μ s ↔ Summable (fun k : ℕ => reading μ (2^k)) := by
  have nonneg (n : ℕ) : 0 ≤ term μ n := by
    unfold term; split
    · exact div_nonneg (reading_nonneg _ _) (Nat.cast_nonneg _)
    · exact le_rfl
  have mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : term μ n ≤ term μ m := by
    rw [term,dif_pos (hm.trans_le hmn),term,dif_pos hm]
    exact div_le_div₀ (reading_nonneg μ _) (reading_antitone μ hr (show
      (⟨m,hm⟩ : ℕ+) ≤ ⟨n,hm.trans_le hmn⟩ from hmn)) (by exact_mod_cast hm)
      (by exact_mod_cast hmn)
  have cond := summable_condensed_iff_of_nonneg nonneg (@mono)
  have atpow (k : ℕ) : (2:ℝ)^k * term μ (2^k) = reading μ (2^k) := by
    have t := term_pos_index μ ((2:ℕ+)^k)
    rw [PNat.pow_coe] at t
    change term μ (2^k) = reading μ (2^k) / ((2^k : ℕ) : ℝ) at t
    rw [t,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hseries : traceDomain μ s ↔ Summable (term μ) := by
    rw [← summable_nat_add_iff (f := term μ) 1]
    unfold traceDomain
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    apply summable_congr
    intro n
    exact (boundary_term μ s hs (Equiv.pnatEquivNat.symm n)).trans
      (term_pos_index μ (Equiv.pnatEquivNat.symm n)).symm
  exact hseries.trans (cond.symm.trans (summable_congr atpow))

/-- The measured squared norms on prime powers decide the absolute trace of the full gas. -/
theorem probability_test (μ : Law) (hr : 0 < edge μ) (s : ℂ) (hs : s.re=traceBoundary μ) :
    traceDomain μ s ↔ Summable (fun k : ℕ => Real.sqrt (outputMass μ (splitBoundary μ : ℂ) (2^k))) := by
  rw [dyadic_iff μ hr s hs]
  apply summable_congr
  intro k
  rw [outputMass_eq]
  exact (Real.sqrt_sq (gain_nonnegative _ _ _)).symm

#print axioms probability_test
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundarySeries
