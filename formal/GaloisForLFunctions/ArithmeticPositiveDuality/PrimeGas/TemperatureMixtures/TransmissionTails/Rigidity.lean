import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Independent
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Lower

/-! # Prime two forces the change of real parameter under independent repetition -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
open SpectralEdge

private theorem vacuum_of_zero {μ : Law} (h : average μ=0) : μ=single vacuum := by
  have collapse := (defect_zero_iff μ).mp (PairComposition.mean_zero_variance μ h)
  exact collapse.trans (congrArg single (Subtype.ext h : center μ=vacuum))

private theorem same_real (L : Law) {s z : ℂ} (h : z.re=s.re) (n : ℕ+) :
    outputMass L z n = outputMass L s n := by
  simp only [outputMass_eq,gain_eq,h]

/-- Matching just the prime-two probability determines the new real part, except for
the law that blocks every excited input. -/
theorem parameter_forced (μ : Law) (m : ℕ) (hm : 0 < m) (s z : ℂ) :
    outputMass (repetitions μ m) z 2 = (outputMass μ s 2)^m ↔
      μ=single vacuum ∨ z.re=(stretch m s).re := by
  rw [← repeated_mass]
  constructor
  · intro eqn
    by_cases zero : average μ=0
    · exact Or.inl (vacuum_of_zero zero)
    right
    rw [outputMass_eq,outputMass_eq] at eqn
    have g := (pow_left_inj₀ (gain_nonnegative _ _ _) (gain_nonnegative _ _ _)
      (by decide : 2≠0)).mp eqn
    change weight (repetitions μ m) 2 * Real.exp ((1/2-z.re)*energy 2) =
      weight (repetitions μ m) 2 * Real.exp ((1/2-(stretch m s).re)*energy 2) at g
    rw [repeated_weight,weight_two] at g
    have ex := Real.exp_injective (mul_left_cancel₀ (pow_ne_zero m zero) g)
    linarith only [mul_right_cancel₀ log_two_pos.ne' ex]
  · rintro (rfl | line)
    · simp only [outputMass_eq,gain_eq,repeated_weight,vacuum_weight,if_neg (by decide : (2:ℕ+)≠1),
        zero_pow hm.ne',zero_mul]
    · exact same_real _ line _

/-- The calibration on prime two propagates to all integer inputs, including the vacuum. -/
theorem all_inputs_iff_two (μ : Law) (m : ℕ) (hm : 0 < m) (s z : ℂ) :
    (∀ n, outputMass (repetitions μ m) z n = (outputMass μ s n)^m) ↔
      outputMass (repetitions μ m) z 2 = (outputMass μ s 2)^m := by
  refine ⟨fun h => h 2,?_⟩
  intro h n
  rw [← repeated_mass]
  rcases (parameter_forced μ m hm s z).mp h with rfl | line
  · by_cases one : n=1
    · subst n
      simp only [outputMass_eq,gain_eq,exponent_one,Real.rpow_zero,mul_one]
    · simp only [outputMass_eq,gain_eq,repeated_weight,vacuum_weight,if_neg one,
        zero_pow hm.ne',zero_mul]
  · exact same_real _ line _

/-- Without changing the propagation parameter, composing measurements agrees with
multiplying the probabilities exactly at isometry, apart from complete blocking. -/
theorem unchanged_iff_isometry (μ : Law) (m : ℕ) (hm : 2 ≤ m) (s : ℂ) :
    (∀ n, outputMass (repetitions μ m) s n = (outputMass μ s n)^m) ↔
      μ=single vacuum ∨ ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x=split s f x := by
  rw [all_inputs_iff_two μ m (by omega),parameter_forced μ m (by omega),split_isometric_iff,
    eq_comm (a:=s.re) (b:=(stretch m s).re),fixed_real_iff m hm]

#print axioms parameter_forced
#print axioms all_inputs_iff_two
#print axioms unchanged_iff_isometry
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails
