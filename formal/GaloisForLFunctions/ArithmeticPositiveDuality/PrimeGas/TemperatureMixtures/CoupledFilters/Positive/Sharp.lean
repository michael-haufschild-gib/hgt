import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive.Symmetric
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FiniteTemperature

/-! # Exact range of genuinely transmitting correlated imitations -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
open MeasureTheory Set TransmissionTails

/-- Strictly positive transmission on every arm almost surely still permits the entire
closed half-plane. On the open right half-plane both marginal mean losses must diverge. -/
theorem strictly_positive_locus (s : ℂ) :
    (∃ J : Joint, (J : Measure (Level × Level)).map Prod.swap=(J : Measure _) ∧
      first J=second J ∧ (∀ᵐ w ∂(J : Measure (Level × Level)), 0<w.1.val ∧ 0<w.2.val) ∧
      0<weight (combined J) 2 ∧ factorizes J s ∧
      (1/2 < s.re → ¬Integrable (fun r : Level => Real.log r.val) (first J : Measure Level))) ↔
      1/2 ≤ s.re := by
  constructor
  · rintro ⟨J,_,_,_,pass,h,_⟩
    exact right_of_isometry pass h
  · intro right
    let a : Level := ⟨dilation s,(dilation_pos s).le,(dilation_le_one s).mpr right⟩
    have ha : 0<a.val := dilation_pos s
    have hJ := pair_factorizes s a rfl
    have pos := transmitting a ha
    have equal := equal_marginals a
    refine ⟨pair a,exchange a,equal,pos,positive_weight a ha,hJ,?_⟩
    intro off finite
    have l : ∀ᵐ r ∂(first (pair a) : Measure Level), 0<r.val :=
      (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const measurable_subtype_coe)).mpr
        (pos.mono fun _ h => h.1)
    have temp : finiteTemperature (first (pair a)) := ⟨l,finite⟩
    have line := ((finite_temperature_iff (pair a) temp (equal ▸ temp) s).mp hJ).1
    exact off.ne' line

#print axioms strictly_positive_locus
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
