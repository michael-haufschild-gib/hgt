import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Lower

/-! # Distributions attaining the smallest simultaneous composition excess -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

open MeasureTheory

/-- Choose attenuation x with probability t, and y otherwise. -/
def twoPoint (t x y : Level) := PartitionRange.blend t (single x) (single y)

theorem moment_twoPoint (t x y : Level) {a : ℝ} (ha : 0 ≤ a) :
    moment (twoPoint t x y) a = t.val*x.val^a + (1-t.val)*y.val^a := by
  have h := PartitionRange.integral_blend t (single x) (single y) (continuous_power ha)
  change moment (twoPoint t x y) a = t.val*moment (single x) a + (1-t.val)*moment (single y) a at h
  simpa only [single_moment] using h

theorem excess_twoPoint (t x y : Level) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    excess (twoPoint t x y) a b = t.val*(1-t.val)*(x.val^a-y.val^a)*(x.val^b-y.val^b) := by
  rw [excess, moment_twoPoint _ _ _ (add_nonneg ha hb), moment_twoPoint _ _ _ ha, moment_twoPoint _ _ _ hb,
    Real.rpow_add_of_nonneg x.property.1 ha hb, Real.rpow_add_of_nonneg y.property.1 ha hb]
  ring

theorem variance_twoPoint (t x y : Level) : defect (twoPoint t x y) = t.val*(1-t.val)*(x.val-y.val)^2 := by
  have h := excess_twoPoint t x y zero_le_one zero_le_one
  simpa only [variance_eq, excess, ← first_eq, show (1:ℝ)+1=2 by norm_num, Real.rpow_one, second, sq,
    mul_assoc] using h

private theorem zero_atom (t u : Level) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    excess (twoPoint t u vacuum) a b = defect (twoPoint t u vacuum) * u.val^(a+b-2) := by
  rw [excess_twoPoint _ _ _ (zero_le_one.trans ha) (zero_le_one.trans hb), variance_twoPoint]
  change _ * (_-(0:ℝ)^a) * (_-(0:ℝ)^b) = _ * (_-0)^2 * _
  rw [Real.zero_rpow (zero_lt_one.trans_le ha).ne', Real.zero_rpow (zero_lt_one.trans_le hb).ne',
    sub_zero, sub_zero, sub_zero, mul_assoc, ← Real.rpow_add_of_nonneg u.property.1
      (zero_le_one.trans ha) (zero_le_one.trans hb)]
  have e : 0 ≤ a+b-2 := by linarith only [ha,hb]
  have p := Real.rpow_add_of_nonneg u.property.1 (by norm_num : (0:ℝ) ≤ 2) e
  rw [show 2+(a+b-2)=a+b by ring, Real.rpow_two] at p
  rw [p]; ring

/-- One two-point preparation minimizes every pair at the prescribed first two moments. -/
theorem fixed_moments (μ : Law) :
    ∃ ν : Law, average ν = average μ ∧ defect ν = defect μ ∧
      ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → excess ν a b = defect μ * (pivot μ)^(a+b-2) := by
  rcases (average_mem μ).1.eq_or_lt with hz | hm
  · have hv := mean_zero_variance μ hz.symm
    refine ⟨μ, rfl, rfl, fun ha hb => ?_⟩
    rw [hv, zero_mul]
    exact (zero_iff μ ha hb).mpr ((defect_zero_iff μ).mp hv)
  · let u : Level := ⟨pivot μ, (average_mem μ).1.trans (pivot_bounds μ hm).1, (pivot_bounds μ hm).2⟩
    have hu : 0 < u.val := hm.trans_le (pivot_bounds μ hm).1
    let t : Level := ⟨average μ/u.val, div_nonneg hm.le hu.le, (div_le_one₀ hu).mpr (pivot_bounds μ hm).1⟩
    let ν := twoPoint t u vacuum
    have tm : t.val*u.val = average μ := div_mul_cancel₀ _ hu.ne'
    have av : average ν = average μ := by
      rw [← first_eq, moment_twoPoint t u vacuum zero_le_one]
      change _ * u.val^(1:ℝ) + _ * (0:ℝ)^(1:ℝ) = _
      simpa only [Real.rpow_one, mul_zero, add_zero] using tm
    have second_matches : second ν = second μ := by
      rw [second, moment_twoPoint t u vacuum (by norm_num : (0:ℝ) ≤ 2)]
      change _ * u.val^(2:ℝ) + _ * (0:ℝ)^(2:ℝ) = _
      rw [Real.rpow_two, Real.rpow_two, zero_pow (by decide : 2≠0), mul_zero, add_zero, sq,
        ← mul_assoc, tm, mul_comm]
      exact pivot_mul μ hm
    have hv : defect ν = defect μ := by rw [variance_eq, variance_eq μ, av, second_matches]
    refine ⟨ν, av, hv, fun ha hb => ?_⟩
    exact (zero_atom t u ha hb).trans (congrArg (fun v => v*u.val^_) hv)

def half : Level := ⟨1/2, by constructor <;> norm_num⟩

/-- At each feasible variance the same fair vacuum mixture attains the lower bound for all pairs. -/
theorem fixed_variance (v : Set.Icc (0:ℝ) (1/4)) :
    ∃ ν : Law, defect ν = v.val ∧ ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b →
      excess ν a b = v.val * (2*Real.sqrt v.val)^(a+b-2) := by
  have root := Real.sq_sqrt v.property.1
  have upper : Real.sqrt v.val ≤ 1/2 := (Real.sqrt_le_iff).mpr
    ⟨by norm_num, by linarith only [v.property.2]⟩
  let u : Level := ⟨2*Real.sqrt v.val, by positivity, by linarith only [upper]⟩
  let ν := twoPoint half u vacuum
  have equal : defect ν = v.val := by
    rw [variance_twoPoint]
    change 1/2*(1-1/2)*(2*Real.sqrt v.val-0)^2 = _
    nlinarith only [root]
  refine ⟨ν, equal, fun ha hb => ?_⟩
  exact (zero_atom half u ha hb).trans (congrArg (fun v => v*u.val^_) equal)

theorem variance_mem (μ : Law) : defect μ ∈ Set.Icc (0:ℝ) (1/4) :=
  ⟨defect_nonneg μ, by nlinarith only [second_le_mean μ, variance_eq μ, sq_nonneg (average μ-1/2)]⟩

#print axioms fixed_moments
#print axioms fixed_variance

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
