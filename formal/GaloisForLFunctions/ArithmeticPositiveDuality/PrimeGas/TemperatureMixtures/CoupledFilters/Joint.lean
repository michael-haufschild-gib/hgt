import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Independent
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.Dyadic
import GaloisForLFunctions.HTGeometry.CompactMomentWeakConvergence

/-! # What a two-filter composition measures -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
open MeasureTheory SpectralEdge TransmissionTails

abbrev Joint := ProbabilityMeasure (Level × Level)

def first (J : Joint) : Law := ProbabilityMeasure.map J measurable_fst.aemeasurable
def second (J : Joint) : Law := ProbabilityMeasure.map J measurable_snd.aemeasurable
def combined (J : Joint) : Law := ProbabilityMeasure.map J continuous_multiply.aemeasurable

def separate (J : Joint) : Joint :=
  ⟨(first J : Measure Level).prod (second J : Measure Level),inferInstance⟩

theorem separate_combined (J : Joint) : combined (separate J) = compose (first J) (second J) := rfl

/-- Taking the positive square root removes the Born square and leaves a strictly positive
shell multiplier times the attenuation weight. -/
theorem mass_eq_iff_weight (L M : Law) (s : ℂ) (n : ℕ+) :
    outputMass L s n=outputMass M s n ↔ weight L n=weight M n := by
  rw [outputMass_eq,outputMass_eq,pow_left_inj₀ (gain_nonnegative _ _ _) (gain_nonnegative _ _ _)
    (by decide : 2≠0)]
  change weight L n * Real.exp _ = weight M n * Real.exp _ ↔ _
  exact mul_left_inj' (Real.exp_ne_zero _)

/-- Powers of prime two recover the whole transmission law at any fixed parameter. -/
theorem law_eq_iff_dyadic (L M : Law) (s : ℂ) :
    L=M ↔ ∀ k : ℕ, outputMass L s (2^k)=outputMass M s (2^k) := by
  constructor
  · rintro rfl k
    rfl
  · intro equal
    apply GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq
    intro k
    have h := (mass_eq_iff_weight _ _ s (2^k)).mp (equal k)
    simpa only [weight,moment,SpectralEdge.BoundarySeries.exponent_dyadic,Real.rpow_natCast] using h

theorem combined_moment (J : Joint) {a : ℝ} (ha : 0≤a) :
    moment (combined J) a = ∫ w : Level × Level, w.1.val^a*w.2.val^a ∂(J : Measure _) := by
  change (∫ z : Level, z.val^a ∂(J : Measure _).map multiply) = _
  rw [integral_map continuous_multiply.aemeasurable (continuous_power ha).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun w => Real.mul_rpow w.1.property.1 w.2.property.1)

/-- Independence of the product law is precisely the information in all matched shell
readings. Equality on powers of two already suffices. -/
theorem independent_readings (J : Joint) (s : ℂ) :
    (∀ k : ℕ, outputMass (combined J) s (2^k)=outputMass (combined (separate J)) s (2^k)) ↔
      combined J = compose (first J) (second J) := (law_eq_iff_dyadic _ _ _).symm

private theorem mass_on_line (L : Law) (s : ℂ) (hs : s.re=1/2) (n : ℕ+) :
    outputMass L s n=(weight L n)^2 := by
  rw [outputMass_eq]
  change (weight L n * Real.exp ((1/2-s.re)*energy n))^2 = _
  rw [hs,sub_self,zero_mul,Real.exp_zero,mul_one]

/-- Even for a correlated pair, composition at isometry agrees with multiplying separate
probabilities exactly when the product has the same distribution as for independent draws. -/
theorem critical_factorization (J : Joint) (s : ℂ) (hs : s.re=1/2) :
    (∀ n, outputMass (combined J) s n = outputMass (first J) s n * outputMass (second J) s n) ↔
      combined J=compose (first J) (second J) := by
  have factor (n : ℕ+) : outputMass (compose (first J) (second J)) s n =
      outputMass (first J) s n * outputMass (second J) s n := by
    simp only [mass_on_line _ s hs,weight,compose_moment _ _ (exponent_nonneg n),mul_pow]
  constructor
  · intro h
    exact (law_eq_iff_dyadic _ _ s).mpr fun k => (h _).trans (factor _).symm
  · intro matchLaw n
    rw [matchLaw,factor]

#print axioms law_eq_iff_dyadic
#print axioms critical_factorization
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
