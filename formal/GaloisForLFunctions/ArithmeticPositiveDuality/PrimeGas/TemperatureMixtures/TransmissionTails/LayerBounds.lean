import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Dyadic tail weights for the reciprocal transmission gap -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open MeasureTheory Set Finset
open scoped ENNReal

/-- Reciprocal gap, infinite at full transmission. -/
def cost (g : ℝ) : ℝ≥0∞ := (ENNReal.ofReal g)⁻¹

/-- Each scale that contains the gap contributes its reciprocal width. -/
def dyadicCost (g : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if (2:ℝ)^j*g ≤ 1 then (2:ℝ≥0∞)^j else 0

private theorem sum_two (n : ℕ) : ∑ j ∈ range (n+1), (2:ℝ)^j = 2^(n+1)-1 := by
  simpa only [show (2:ℝ)-1=1 by norm_num,mul_one] using geom_sum_mul (2:ℝ) (n+1)

/-- On each dyadic band the sum is exactly the next power of two minus one. -/
private theorem cost_on_band {g : ℝ} (hg : 0<g) (n : ℕ)
    (lo : (2:ℝ)^n ≤ 1/g) (hi : 1/g < 2^(n+1)) :
    dyadicCost g = ENNReal.ofReal (2^(n+1)-1) := by
  have cut (j : ℕ) : (2:ℝ)^j*g ≤ 1 ↔ j ≤ n := by
    rw [← le_div_iff₀ hg]
    constructor
    · intro h
      by_contra! bigger
      exact (hi.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) bigger)).not_ge h
    · exact fun h => (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h).trans lo
  rw [dyadicCost,tsum_eq_sum (s:=range (n+1)) (fun j hj => if_neg (fun h =>
    hj (mem_range.mpr (Nat.lt_succ_of_le ((cut j).mp h))))),← sum_two]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply sum_congr rfl
  intro j hj
  rw [if_pos ((cut j).mpr (Nat.le_of_lt_succ (mem_range.mp hj))),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
  norm_num

/-- Dyadic tail cost and reciprocal gap agree up to a factor of two, including a zero gap. -/
theorem cost_bounds {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    dyadicCost g ≤ 2*cost g ∧ cost g ≤ 2*dyadicCost g := by
  rcases hg.1.eq_or_lt with hz | hp
  · subst g
    norm_num [dyadicCost,cost,ENNReal.tsum_geometric,tsub_eq_zero_of_le (show (1:ℝ≥0∞)≤2 from one_le_two)]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near ((le_div_iff₀ hp).mpr (by simpa using hg.2))
    (by norm_num : (1:ℝ)<2)
  rw [cost_on_band hp n lo hi,cost,← ENNReal.ofReal_inv_of_pos hp]
  have cast (u : ℝ) : (2:ℝ≥0∞)*ENNReal.ofReal u = ENNReal.ofReal (2*u) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [cast,cast]
  rw [one_div] at lo hi
  have one : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hi ⊢
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> linarith only [lo,hi,one]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weighted probability of a gap lying within one dyadic width of full transmission. -/
def layer (μ : Measure Ω) (g : Ω → ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)^j * μ.real {w | (2:ℝ)^j * g w ≤ 1}

theorem layer_nonneg (μ : Measure Ω) (g : Ω → ℝ) (j : ℕ) : 0 ≤ layer μ g j :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- A fixed multiplicative distortion of a gap changes its tail scale by a bounded index shift. -/
theorem layers_comparable (μ : Measure Ω) [IsFiniteMeasure μ] {g h : Ω → ℝ} (B : ℕ)
    (lo : ∀ w, g w ≤ h w) (hi : ∀ w, h w ≤ (2:ℝ)^B*g w) :
    Summable (layer μ g) ↔ Summable (layer μ h) := by
  have nn (j : ℕ) : 0 ≤ (2:ℝ)^j := by positivity
  constructor
  · intro hg
    apply hg.of_nonneg_of_le (layer_nonneg _ _)
    intro j
    apply mul_le_mul_of_nonneg_left _ (nn j)
    exact measureReal_mono fun w hw => (mul_le_mul_of_nonneg_left (lo w) (nn j)).trans hw
  · intro hh
    apply (summable_nat_add_iff B).mp
    apply (hh.mul_left ((2:ℝ)^B)).of_nonneg_of_le (fun j => layer_nonneg _ _ _)
    intro j
    simp only [layer,pow_add]
    rw [← mul_assoc,mul_comm ((2:ℝ)^B) ((2:ℝ)^j)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nn j) (nn B))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro w hw
    refine (mul_le_mul_of_nonneg_left (hi w) (nn j)).trans ?_
    rwa [← mul_assoc]

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
