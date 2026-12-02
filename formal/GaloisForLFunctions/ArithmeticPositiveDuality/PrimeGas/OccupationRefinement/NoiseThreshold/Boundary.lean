import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Identification

/-! # A sequential response attaining composition error exactly one half -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration ModeCapacities

/-- Reciprocal square-root amplitudes reverse the normalized binary probabilities. -/
def reversed (x : ℝ) : ℂ := ((Real.sqrt x)⁻¹:ℝ)

theorem reversed_sequential : sequential reversed := by
  intro x hx y hy
  simp only [reversed,Real.sqrt_mul hx.1.le, mul_inv_rev,Complex.ofReal_mul,mul_comm]

theorem reversed_weight {x : ℝ} (hx : 0 < x) : ReferenceDuration.weight reversed x=x⁻¹ := by
  rw [ReferenceDuration.weight,reversed,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow,Real.sq_sqrt hx.le]

theorem reversed_population {x : ℝ} (hx : x∈interior) : population reversed x=1-x := by
  have pos := sub_pos.mpr hx.2
  rw [population,reversed_weight hx.1,reversed_weight pos]
  field_simp [hx.1.ne',pos.ne']
  exact (sub_add_cancel 1 x).symm

theorem reversed_half : reversed (1/2)≠0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 1/2)).ne')

theorem reversed_error {x : ℝ} (hx : x∈interior) : referenceError (population reversed) x=1/2 := by
  have hh : x/2∈interior := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [referenceError,reversed_population hh,reversed_population hx,
    show 1-x/2-(1-x)/2=(1/2:ℝ) by ring,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]

/-- The same device attains the threshold at every duration of every prime
and has no nonnegative modulus exponent. -/
theorem sharp_boundary : sequential reversed ∧ reversed (1/2)≠0 ∧
    (∀ (p : Nat.Primes) (t : Duration), timeError reversed p t=1/2) ∧
    ¬∃ a : ℝ, 0 ≤ a ∧ hasExponent reversed a := by
  refine ⟨reversed_sequential,reversed_half,?_,?_⟩
  · intro p t
    rw [time_error_eq reversed_half]
    exact reversed_error ⟨survive_pos t.val p,sub_pos.mp (show 0 < 1-survive t.val p.val from emit_pos t.property p)⟩
  · rintro ⟨a,ha,power⟩
    have h := power (1/2) ⟨by norm_num,by norm_num⟩
    rw [reversed_weight (by norm_num : 0 < (1/2:ℝ))] at h
    have le := Real.rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) ha
    linarith only [h,le]

/-- The largest uniform-error threshold diagnosing nonnegative power laws is exactly one half. -/
theorem threshold_iff (p : Nat.Primes) (δ : ℝ) :
    (∀ A : ℝ → ℂ, sequential A → A (1/2)≠0 →
      (∃ ε : ℝ, 0 ≤ ε ∧ ε < δ ∧ ∀ t, timeError A p t ≤ ε) →
        ∃! a : ℝ, 0 ≤ a ∧ hasExponent A a) ↔ δ ≤ 1/2 := by
  constructor
  · intro detects
    by_contra! above
    obtain ⟨a,valid,_⟩ := detects reversed reversed_sequential reversed_half
      ⟨1/2,by norm_num,above,fun t => (sharp_boundary.2.2.1 p t).le⟩
    exact sharp_boundary.2.2.2 ⟨a,valid⟩
  · rintro small A seq half ⟨ε,nonneg,lt,test⟩
    exact (timeBand_iff_exponent seq half p).mp ⟨ε,nonneg,lt.trans_le small,test⟩

#print axioms reversed_population
#print axioms sharp_boundary
#print axioms threshold_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
