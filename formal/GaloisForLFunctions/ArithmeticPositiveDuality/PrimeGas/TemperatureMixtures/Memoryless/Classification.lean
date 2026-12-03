import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless.Survival
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # All memoryless attenuation laws, including immediate and infinite waiting -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
open Set MeasureTheory

abbrev Rate := Ioi (0:ℝ)

theorem rate_pos (a : Rate) : 0 < a.val := a.property

def full : Level := ⟨1,zero_le_one,le_rfl⟩

/-- The attenuation produced by a uniform draw with exponential waiting rate `a`. -/
def sample (a : Rate) (u : Level) : Level :=
  ⟨u.val^(energy 2/a.val),Real.rpow_nonneg u.property.1 _,
    Real.rpow_le_one u.property.1 u.property.2 (div_pos log_two_pos a.property).le⟩

theorem continuous_sample (a : Rate) : Continuous (sample a) :=
  (continuous_power (div_pos log_two_pos a.property).le).subtype_mk _

def exponential (a : Rate) : Law :=
  ProbabilityMeasure.map (⟨volume,inferInstance⟩ : Law) (continuous_sample a).aemeasurable

theorem exponential_survival (a : Rate) {t : ℝ} (ht : 0 ≤ t) :
    survival (exponential a) t = Real.exp (-a.val*t) := by
  let x : Level := ⟨Real.exp (-a.val*t),(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.property.le) ht)⟩
  have at_x : x.val^(energy 2/a.val) = cut t := by
    change Real.exp (-a.val*t)^(energy 2/a.val) = Real.exp (-t*energy 2)
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    field_simp [(rate_pos a).ne']
  have pre : sample a ⁻¹' event t = Iio x := by
    ext u
    change u.val^(energy 2/a.val) < cut t ↔ u.val < x.val
    rw [← at_x]
    exact Real.rpow_lt_rpow_iff u.property.1 x.property.1 (div_pos log_two_pos a.property)
  change ((volume.map (sample a)) (event t)).toReal = _
  rw [Measure.map_apply (continuous_sample a).measurable (measurable_event t),pre,
    unitInterval.volume_Iio,ENNReal.toReal_ofReal x.property.1]

theorem immediate_survival {t : ℝ} (ht : 0 ≤ t) : survival (single full) t = 0 := by
  have no : full ∉ event t := by
    change ¬ 1 < Real.exp (-t*energy 2)
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) log_two_pos.le)).not_gt
  change ((Measure.dirac full) (event t)).toReal = 0
  simp only [Measure.dirac_apply' _ (measurable_event t),indicator_of_notMem no,ENNReal.toReal_zero]

theorem infinite_survival (t : ℝ) : survival (single vacuum) t = 1 := by
  have yes : vacuum ∈ event t := Real.exp_pos _
  change ((Measure.dirac vacuum) (event t)).toReal = 1
  simp only [Measure.dirac_apply' _ (measurable_event t),indicator_of_mem yes,Pi.one_apply,ENNReal.toReal_one]

theorem immediate_memoryless : HasMemorylessLaw (single full) := by
  intro t u ht hu
  rw [immediate_survival (add_nonneg ht hu),immediate_survival ht,zero_mul]

theorem infinite_memoryless : HasMemorylessLaw (single vacuum) := by
  intro t u _ _
  simp only [infinite_survival,one_mul]

theorem exponential_memoryless (a : Rate) : HasMemorylessLaw (exponential a) := by
  intro t u ht hu
  rw [exponential_survival a (add_nonneg ht hu),exponential_survival a ht,
    exponential_survival a hu,mul_add,Real.exp_add]

/-- Rational subdivision alone recovers the endpoint laws and the rate at every interior reading. -/
theorem grid_classification (μ : Law) :
    GridLaw μ ↔ μ = single full ∨ μ = single vacuum ∨ ∃ a : Rate, μ = exponential a := by
  constructor
  · intro grid
    rcases (survival_mem μ 1).1.eq_or_lt with hz | positive
    · exact Or.inl (determined grid (grid_of_memoryless immediate_memoryless)
        (hz.symm.trans (immediate_survival zero_le_one).symm))
    rcases (survival_mem μ 1).2.eq_or_lt with ho | below
    · exact Or.inr (Or.inl (determined grid (grid_of_memoryless infinite_memoryless)
        (ho.trans (infinite_survival 1).symm)))
    let a : Rate := ⟨-Real.log (survival μ 1),neg_pos.mpr (Real.log_neg positive below)⟩
    refine Or.inr (Or.inr ⟨a,determined grid (grid_of_memoryless (exponential_memoryless a)) ?_⟩)
    rw [exponential_survival a zero_le_one,mul_one]
    change _ = Real.exp (- -Real.log _)
    rw [neg_neg,Real.exp_log positive]
  · rintro (rfl | rfl | ⟨a,rfl⟩)
    · exact grid_of_memoryless immediate_memoryless
    · exact grid_of_memoryless infinite_memoryless
    · exact grid_of_memoryless (exponential_memoryless a)

/-- Testing equal rational subdivisions is equivalent to testing all pairs of durations. -/
theorem memoryless_iff_grid (μ : Law) : HasMemorylessLaw μ ↔ GridLaw μ := by
  refine ⟨grid_of_memoryless,?_⟩
  intro g
  rcases (grid_classification μ).mp g with rfl | rfl | ⟨a,rfl⟩
  · exact immediate_memoryless
  · exact infinite_memoryless
  · exact exponential_memoryless a

theorem exponential_injective : Function.Injective exponential := by
  intro a b h
  have same := congrArg (fun μ => survival μ 1) h
  simp only [exponential_survival _ zero_le_one,mul_one] at same
  exact Subtype.ext (neg_injective (Real.exp_injective same))

#print axioms grid_classification
#print axioms memoryless_iff_grid
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
