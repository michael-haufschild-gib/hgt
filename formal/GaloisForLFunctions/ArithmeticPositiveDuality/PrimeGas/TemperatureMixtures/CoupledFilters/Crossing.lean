import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Displacement

/-! # Exchange-symmetric filters from two independent copies of a joint measurement -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
open MeasureTheory TransmissionTails

theorem nat_moment (L : Law) (k : ℕ) : moment L (k:ℝ) = ∫ r : Level, r.val^k ∂(L : Measure _) := by
  simp only [moment,Real.rpow_natCast]

theorem first_nat (J : Joint) (k : ℕ) :
    moment (first J) (k:ℝ) = ∫ w : Level × Level, w.1.val^k ∂(J : Measure (Level × Level)) := by
  rw [nat_moment]
  exact integral_map measurable_fst.aemeasurable (measurable_subtype_coe.pow_const k).aestronglyMeasurable

theorem second_nat (J : Joint) (k : ℕ) :
    moment (second J) (k:ℝ) = ∫ w : Level × Level, w.2.val^k ∂(J : Measure (Level × Level)) := by
  rw [nat_moment]
  exact integral_map measurable_snd.aemeasurable (measurable_subtype_coe.pow_const k).aestronglyMeasurable

theorem combined_nat (J : Joint) (k : ℕ) :
    moment (combined J) (k:ℝ) = ∫ w : Level × Level, w.1.val^k*w.2.val^k ∂(J : Measure (Level × Level)) := by
  simpa only [Real.rpow_natCast] using combined_moment J (Nat.cast_nonneg k)

/-- With independent draws (X,U) and (Y,V), cross the two paths to obtain (XV,YU). -/
private def wires (w : (Level × Level) × (Level × Level)) : Level × Level :=
  (multiply (w.1.1,w.2.2),multiply (w.2.1,w.1.2))

private theorem wires_measurable : Measurable wires :=
  (continuous_multiply.measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd)).prodMk
  (continuous_multiply.measurable.comp (measurable_snd.fst.prodMk measurable_fst.snd))

def cross (J : Joint) : Joint :=
  ProbabilityMeasure.map (⟨(J : Measure (Level × Level)).prod (J : Measure (Level × Level)),inferInstance⟩ :
    ProbabilityMeasure ((Level × Level) × (Level × Level))) wires_measurable.aemeasurable

theorem cross_swap (J : Joint) : (cross J : Measure (Level × Level)).map Prod.swap = (cross J : Measure (Level × Level)) := by
  let ρ := (J : Measure (Level × Level)).prod (J : Measure (Level × Level))
  change (ρ.map wires).map Prod.swap = ρ.map wires
  rw [Measure.map_map measurable_swap wires_measurable]
  have commute : Prod.swap ∘ wires = wires ∘ Prod.swap := rfl
  rw [commute,← Measure.map_map wires_measurable measurable_swap]
  exact congrArg (Measure.map wires) (Measure.prod_swap (μ:=(J : Measure (Level × Level))) (ν:=(J : Measure (Level × Level))))

/-- Crossing makes both marginals equal to the independent product of the original
marginals, while the product retains both copies of the original correlation. -/
theorem cross_moments (J : Joint) (k : ℕ) :
    moment (first (cross J)) (k:ℝ)=moment (combined (separate J)) (k:ℝ) ∧
    moment (second (cross J)) (k:ℝ)=moment (combined (separate J)) (k:ℝ) ∧
    moment (combined (cross J)) (k:ℝ) = moment (combined J) (k:ℝ)^2 := by
  let ρ := (J : Measure (Level × Level)).prod (J : Measure (Level × Level))
  let f := fun w : Level × Level => w.1.val^k
  let g := fun w : Level × Level => w.2.val^k
  have integ (h : Level × Level → ℝ) (hh : Measurable h) :
      (∫ w, h w ∂(cross J : Measure (Level × Level))) = ∫ w, h (wires w) ∂ρ :=
    integral_map wires_measurable.aemeasurable hh.aestronglyMeasurable
  rw [separate_combined,compose_moment _ _ (Nat.cast_nonneg k),first_nat,second_nat,combined_nat,
    first_nat,second_nat,combined_nat]
  constructor
  · rw [integ _ (by fun_prop)]
    change (∫ w, (w.1.1.val*w.2.2.val)^k ∂ρ) = _
    simp only [mul_pow]
    exact integral_prod_mul f g
  constructor
  · rw [integ _ (by fun_prop)]
    change (∫ w, (w.2.1.val*w.1.2.val)^k ∂ρ) = _
    have rev (w : (Level × Level) × (Level × Level)) :
        (w.2.1.val*w.1.2.val)^k = g w.1*f w.2 := by rw [mul_comm,mul_pow]
    simp_rw [rev]
    exact (integral_prod_mul g f).trans (mul_comm _ _)
  · rw [integ _ (by fun_prop)]
    let h := fun w : Level × Level => f w*g w
    have regroup (w : (Level × Level) × (Level × Level)) :
        (wires w).1.val^k*(wires w).2.val^k = h w.1*h w.2 := by
      change (w.1.1.val*w.2.2.val)^k * (w.2.1.val*w.1.2.val)^k = (_*_)*(_*_)
      simp only [mul_pow]
      dsimp only [h,f,g]
      ring
    simp_rw [regroup]
    exact (integral_prod_mul h h).trans (sq _).symm

theorem cross_marginals (J : Joint) : first (cross J) = second (cross J) := by
  apply GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq
  intro k
  simpa only [nat_moment] using (cross_moments J k).1.trans (cross_moments J k).2.1.symm

#print axioms cross_swap
#print axioms cross_moments
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
