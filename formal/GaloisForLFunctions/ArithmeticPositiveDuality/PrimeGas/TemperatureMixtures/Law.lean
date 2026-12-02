import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Thermal mixtures on the prime occupation spectrum -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open Set Filter MeasureTheory

/-- Prime-two attenuation, including zero for the vacuum limit. -/
abbrev Level := Icc (0:ℝ) 1
abbrev Law := ProbabilityMeasure Level

def exponent (n : ℕ+) : ℝ := energy n / energy 2

theorem log_two_pos : 0 < energy 2 := Real.log_pos (by norm_num)

theorem exponent_nonneg (n : ℕ+) : 0 ≤ exponent n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast n.property)) log_two_pos.le

theorem exponent_mono : StrictMono exponent := by
  intro i j h
  apply (div_lt_div_iff_of_pos_right log_two_pos).mpr
  exact Real.log_lt_log (by exact_mod_cast i.pos) (by exact_mod_cast h : (i.val:ℝ)<j.val)

theorem exponent_one : exponent 1 = 0 := by simp [exponent,energy]

theorem exponent_two : exponent 2 = 1 := div_self log_two_pos.ne'

theorem exponent_mul (i j : ℕ+) : exponent (i*j) = exponent i + exponent j := by
  rw [exponent,energy_mul,add_div]; rfl

theorem exponent_four : exponent 4 = 2 := by
  change exponent (2*2) = 2
  rw [exponent_mul,exponent_two]; norm_num

def moment (μ : Law) (a : ℝ) := ∫ r : Level, r.val^a ∂(μ : Measure Level)

def weight (μ : Law) (n : ℕ+) := moment μ (exponent n)

def average (μ : Law) := ∫ r : Level, r.val ∂(μ : Measure Level)

theorem integrable_cont (μ : Law) {f : Level → ℝ} (h : Continuous f) : Integrable f (μ : Measure Level) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_power {a : ℝ} (ha : 0 ≤ a) : Continuous (fun r : Level => r.val^a) :=
  (Real.continuous_rpow_const ha).comp continuous_subtype_val

theorem average_mem (μ : Law) : average μ ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun r => r.property.1,?_⟩
  have h := integral_mono (integrable_cont μ continuous_subtype_val)
    (integrable_const (μ := (μ : Measure Level)) (1:ℝ)) (fun r => r.property.2)
  simpa only [integral_const,probReal_univ,one_smul,average] using h

def center (μ : Law) : Level := ⟨average μ,average_mem μ⟩

def vacuum : Level := ⟨0,le_rfl,zero_le_one⟩

def single (r : Level) : Law := ⟨Measure.dirac r,inferInstance⟩

theorem single_moment (r : Level) (a : ℝ) : moment (single r) a = r.val^a :=
  integral_dirac _ _

theorem single_average (r : Level) : average (single r) = r.val := integral_dirac _ _

theorem weight_two (μ : Law) : weight μ 2 = average μ := by simp [weight,exponent_two,moment,average]

theorem weight_four (μ : Law) : weight μ 4 = ∫ r : Level, r.val^2 ∂(μ : Measure Level) := by
  simp only [weight,exponent_four,moment,Real.rpow_two]

/-- Difference between sharing a thermal draw for the two copies of prime two and drawing independently. -/
def defect (μ : Law) := weight μ 4 - weight μ 2 ^ 2

theorem defect_eq_variance (μ : Law) :
    defect μ = ∫ r : Level, (r.val-average μ)^2 ∂(μ : Measure Level) := by
  let m := average μ
  have sq (r : Level) : (r.val-m)^2 = (r.val^2 - (2*m)*r.val) + m^2 := by ring
  change defect μ = ∫ r : Level, (r.val-m)^2 ∂(μ : Measure Level)
  simp_rw [sq]
  rw [integral_add (integrable_cont μ (by fun_prop)) (integrable_const _),
    integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
    integral_const_mul,integral_const,probReal_univ,one_smul,defect,weight_four,weight_two]
  change _ = _ - (2*m)*m + m^2
  dsimp only [m]
  ring

theorem defect_nonneg (μ : Law) : 0 ≤ defect μ := by
  rw [defect_eq_variance]; exact integral_nonneg fun _ => sq_nonneg _

/-- No dispersion at a single repeated prime is equivalent to a point mass in thermal attenuation. -/
theorem defect_zero_iff (μ : Law) : defect μ = 0 ↔ μ = single (center μ) := by
  constructor
  · intro hz
    rw [defect_eq_variance] at hz
    have h := (integral_eq_zero_iff_of_nonneg (fun r : Level => sq_nonneg (r.val-average μ))
      (integrable_cont μ (by fun_prop))).mp hz
    have same : id =ᵐ[(μ : Measure Level)] fun _ => center μ := by
      filter_upwards [h] with r hr
      apply Subtype.ext
      change (r.val-average μ)^2 = 0 at hr
      exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2≠0) |>.mp hr)
    apply Subtype.ext
    have measures := Measure.map_congr (mβ := inferInstanceAs (MeasurableSpace Level)) same
    rwa [Measure.map_id,Measure.map_const,measure_univ,one_smul] at measures
  · intro collapse
    have fixed (a : ℝ) : moment μ a = (center μ).val^a :=
      (congrArg (fun v => moment v a) collapse).trans (single_moment _ _)
    rw [defect,weight,weight,exponent_four,exponent_two,fixed,fixed,Real.rpow_two,Real.rpow_one,sub_self]

theorem single_mul (r : Level) (i j : ℕ+) : weight (single r) (i*j) =
    weight (single r) i * weight (single r) j := by
  simp only [weight,exponent_mul,single_moment]
  exact Real.rpow_add_of_nonneg r.property.1 (exponent_nonneg _) (exponent_nonneg _)

/-- Independent composition at every shell is equivalent to its one test on two copies of prime two. -/
theorem multiplicative_iff (μ : Law) :
    (∀ i j : ℕ+, weight μ (i*j) = weight μ i * weight μ j) ↔ defect μ = 0 := by
  constructor
  · intro all
    change weight μ (2*2) - weight μ 2 ^ 2 = 0
    rw [all,sq,sub_self]
  · intro zero i j
    rw [(defect_zero_iff μ).mp zero]
    exact single_mul _ _ _

#print axioms defect_eq_variance
#print axioms defect_zero_iff
#print axioms multiplicative_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
