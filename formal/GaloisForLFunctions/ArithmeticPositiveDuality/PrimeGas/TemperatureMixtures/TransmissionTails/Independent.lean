import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! # Independent attenuation and the real part fixed by repetition -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open MeasureTheory Set Filter Topology SpectralEdge

/-- Attenuations in successive independent measurements multiply. -/
def multiply (w : Level × Level) : Level :=
  ⟨w.1.val*w.2.val,mul_nonneg w.1.property.1 w.2.property.1,
    mul_le_one₀ w.1.property.2 w.2.property.1 w.2.property.2⟩

theorem continuous_multiply : Continuous multiply :=
  ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def compose (μ ν : Law) : Law :=
  ProbabilityMeasure.map (⟨(μ : Measure Level).prod (ν : Measure Level),inferInstance⟩ :
    ProbabilityMeasure (Level × Level)) continuous_multiply.aemeasurable

theorem compose_moment (μ ν : Law) {a : ℝ} (ha : 0≤a) :
    moment (compose μ ν) a = moment μ a * moment ν a := by
  change (∫ r : Level, r.val^a ∂((μ : Measure Level).prod (ν : Measure Level)).map multiply) = _
  rw [integral_map continuous_multiply.aemeasurable (continuous_power ha).aestronglyMeasurable]
  change (∫ w : Level × Level, (w.1.val*w.2.val)^a ∂(μ : Measure Level).prod (ν : Measure Level)) = _
  have factor (w : Level × Level) : (w.1.val*w.2.val)^a = w.1.val^a*w.2.val^a :=
    Real.mul_rpow w.1.property.1 w.2.property.1
  simp_rw [factor]
  exact integral_prod_mul (fun r : Level => r.val^a) (fun r : Level => r.val^a)

/-- Independent series measurements multiply their essential upper transmissions. -/
theorem compose_edge (μ ν : Law) : edge (compose μ ν) = edge μ * edge ν := by
  let root := fun (L : Law) (k : ℕ) => (moment L (k:ℝ))^((k:ℝ)⁻¹)
  have limit (L : Law) : Tendsto (root L) atTop (𝓝 (edge L)) := by
    have h := GaloisForLFunctions.HTGeometry.tendsto_rpow_inv_integral_pow (L : Measure Level)
      (F := fun r : Level => r.val) measurable_subtype_coe (fun r => r.property.1) (fun r => r.property.2)
    simpa only [root,moment,Real.rpow_natCast,edge] using h
  have agree (k : ℕ) : root (compose μ ν) k = root μ k * root ν k := by
    dsimp only [root]
    rw [compose_moment μ ν (Nat.cast_nonneg k),Real.mul_rpow]
    · exact integral_nonneg (fun r : Level => Real.rpow_nonneg r.property.1 _)
    · exact integral_nonneg (fun r : Level => Real.rpow_nonneg r.property.1 _)
  exact tendsto_nhds_unique (limit _) (((limit μ).mul (limit ν)).congr (fun k => (agree k).symm))

/-- Zero repetitions transmit the full signal. -/
def repetitions (μ : Law) : ℕ → Law
  | 0 => single ⟨1,zero_le_one,le_rfl⟩
  | m+1 => compose (repetitions μ m) μ

theorem repeated_weight (μ : Law) (m : ℕ) (n : ℕ+) :
    weight (repetitions μ m) n = weight μ n^m := by
  induction m with
  | zero =>
    change moment (single _) (exponent n) = _
    rw [single_moment,pow_zero]
    exact Real.one_rpow _
  | succ m ih =>
    change moment (compose (repetitions μ m) μ) (exponent n) = _
    rw [compose_moment _ _ (exponent_nonneg n),pow_succ]
    exact congrArg (· * weight μ n) ih

/-- Change of parameter that compensates for independent copies of the attenuator. -/
def stretch (m : ℕ) (s : ℂ) : ℂ := ((1/2:ℝ):ℂ) + (m:ℂ)*(s-((1/2:ℝ):ℂ))

theorem stretch_re (m : ℕ) (s : ℂ) : (stretch m s).re = 1/2+(m:ℝ)*(s.re-1/2) := by
  simp [stretch,Complex.mul_re]

/-- For at least two copies, the critical line is the unique vertical line held fixed. -/
theorem fixed_real_iff (m : ℕ) (hm : 2 ≤ m) (s : ℂ) :
    (stretch m s).re=s.re ↔ s.re=1/2 := by
  rw [stretch_re]
  have greater : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  constructor
  · intro h
    have eqn : ((m:ℝ)-1)*(s.re-1/2)=0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (sub_pos.mpr greater).ne')
  · intro h
    rw [h,sub_self,mul_zero,add_zero]

theorem stretch_onto {m : ℕ} (hm : 0 < m) : Function.Surjective (stretch m) := by
  have nz : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  intro z
  refine ⟨((1/2:ℝ):ℂ)+(z-((1/2:ℝ):ℂ))/(m:ℂ),?_⟩
  rw [stretch,add_sub_cancel_left,mul_comm,div_mul_cancel₀ _ nz]
  ring

/-- At the compensating parameter every squared outgoing norm is raised to exactly the
number of independent repetitions, on every energy shell. -/
theorem repeated_mass (μ : Law) (m : ℕ) (s : ℂ) (n : ℕ+) :
    outputMass (repetitions μ m) (stretch m s) n = (outputMass μ s n)^m := by
  rw [outputMass_eq,outputMass_eq]
  have gain_power : gain (repetitions μ m) (stretch m s) n = (gain μ s n)^m := by
    change weight (repetitions μ m) n * Real.exp ((1/2-(stretch m s).re)*energy n) =
      (weight μ n * Real.exp ((1/2-s.re)*energy n))^m
    rw [repeated_weight,mul_pow,stretch_re]
    have eqn : (1/2-(1/2+(m:ℝ)*(s.re-1/2)))*energy n = (m:ℝ)*((1/2-s.re)*energy n) := by ring
    rw [eqn,Real.exp_nat_mul]
  rw [gain_power,← pow_mul,← pow_mul,Nat.mul_comm m 2]

#print axioms compose_edge
#print axioms fixed_real_iff
#print axioms repeated_mass
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
