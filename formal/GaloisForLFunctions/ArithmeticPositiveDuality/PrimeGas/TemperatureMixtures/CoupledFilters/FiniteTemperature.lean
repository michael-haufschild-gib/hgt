import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Displacement

/-! # Correlation cannot displace the line at finite mean inverse temperature -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
open MeasureTheory Set SpectralEdge TransmissionTails

/-- Finite logarithmic loss excludes a completely blocked path of positive probability. -/
def finiteTemperature (L : Law) : Prop :=
  (∀ᵐ r ∂(L : Measure Level), 0<r.val) ∧ Integrable (fun r : Level => Real.log r.val) (L : Measure _)

def meanLog (L : Law) := ∫ r : Level, Real.log r.val ∂(L : Measure _)

private def logLevel (r : Level) := Real.log r.val

private theorem measurable_logLevel : Measurable logLevel := Real.measurable_log.comp measurable_subtype_coe

/-- The total mean logarithmic loss depends only on the two marginals. -/
theorem combined_log (J : Joint) (a : finiteTemperature (first J)) (b : finiteTemperature (second J)) :
    finiteTemperature (combined J) ∧ meanLog (combined J)=meanLog (first J)+meanLog (second J) := by
  let ρ := (J : Measure (Level × Level))
  have l : ∀ᵐ w ∂ρ, 0<w.1.val :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_lt measurable_const measurable_subtype_coe)).mp a.1
  have r : ∀ᵐ w ∂ρ, 0<w.2.val :=
    (ae_map_iff measurable_snd.aemeasurable (measurableSet_lt measurable_const measurable_subtype_coe)).mp b.1
  have il : Integrable (fun w : Level × Level => logLevel w.1) ρ :=
    (integrable_map_measure measurable_logLevel.aestronglyMeasurable measurable_fst.aemeasurable).mp a.2
  have ir : Integrable (fun w : Level × Level => logLevel w.2) ρ :=
    (integrable_map_measure measurable_logLevel.aestronglyMeasurable measurable_snd.aemeasurable).mp b.2
  have add : (fun w => logLevel (multiply w)) =ᵐ[ρ]
      fun w => logLevel w.1+logLevel w.2 := by
    filter_upwards [l,r] with w hl hr
    exact Real.log_mul hl.ne' hr.ne'
  constructor
  · constructor
    · apply (ae_map_iff continuous_multiply.aemeasurable (measurableSet_lt measurable_const measurable_subtype_coe)).mpr
      filter_upwards [l,r] with w hl hr
      exact mul_pos hl hr
    · exact (integrable_map_measure measurable_logLevel.aestronglyMeasurable continuous_multiply.aemeasurable).mpr
        ((il.add ir).congr add.symm)
  · change (∫ x, logLevel x ∂ρ.map multiply) =
      (∫ x, logLevel x ∂ρ.map Prod.fst) + ∫ x, logLevel x ∂ρ.map Prod.snd
    rw [integral_map continuous_multiply.aemeasurable measurable_logLevel.aestronglyMeasurable,
      integral_congr_ae add,integral_add il ir,
      integral_map measurable_fst.aemeasurable measurable_logLevel.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable measurable_logLevel.aestronglyMeasurable]

private def independentPair (L M : Law) : Joint := ⟨(L : Measure Level).prod (M : Measure Level),inferInstance⟩

private theorem independent_marginals (L M : Law) :
    first (independentPair L M)=L ∧ second (independentPair L M)=M := by
  constructor
  · apply Subtype.ext
    change ((L : Measure Level).prod (M : Measure Level)).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
    rfl
  · apply Subtype.ext
    change ((L : Measure Level).prod (M : Measure Level)).map Prod.snd = _
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    rfl

theorem independent_log (L M : Law) (a : finiteTemperature L) (b : finiteTemperature M) :
    finiteTemperature (compose L M) ∧ meanLog (compose L M)=meanLog L+meanLog M := by
  obtain ⟨l,r⟩ := independent_marginals L M
  have h := combined_log (independentPair L M) (l.symm ▸ a) (r.symm ▸ b)
  rwa [l,r] at h

private theorem scaled_log (r : Level) (hr : 0<r.val) (L : Law) (h : finiteTemperature L) :
    meanLog (scaled r L) = Real.log r.val+meanLog L := by
  have unit : finiteTemperature (single r) := by
    constructor
    · change ∀ᵐ u : Level ∂Measure.dirac r, 0<u.val
      simpa using hr
    · change Integrable (fun u : Level => Real.log u.val) (Measure.dirac r)
      exact integrable_dirac (by finiteness)
  have res := (independent_log (single r) L unit h).2
  have at_r : meanLog (single r)=Real.log r.val := integral_dirac _ _
  exact res.trans (congrArg (· + meanLog L) at_r)

/-- Under finite mean inverse temperatures, equality of the products of measured
probabilities pins the real part to one half. Correlations may remain invisible. -/
theorem finite_temperature_iff (J : Joint) (a : finiteTemperature (first J))
    (b : finiteTemperature (second J)) (s : ℂ) :
    factorizes J s ↔ s.re=1/2 ∧ combined J=combined (separate J) := by
  constructor
  · intro h
    have both := combined_log J a b
    have ind := independent_log _ _ a b
    have logs := congrArg meanLog ((factorizes_iff_scaled J s).mp h)
    have lp : 0<(leftScale s).val := inv_pos.mpr (by linarith only [dilation_pos s])
    have rp : 0<(rightScale s).val := (scales s).symm ▸ mul_pos lp (dilation_pos s)
    rw [separate_combined,scaled_log _ lp _ both.1,scaled_log _ rp _ ind.1,both.2,ind.2,
      add_left_inj,scales,Real.log_mul lp.ne' (dilation_pos s).ne'] at logs
    have ld : Real.log (dilation s)=0 := by linarith only [logs]
    rw [dilation,scale,Real.log_exp,mul_eq_zero] at ld
    have line := (sub_eq_zero.mp (ld.resolve_right log_two_pos.ne')).symm
    exact ⟨line,(critical_factorization J s line).mp h⟩
  · rintro ⟨line,law⟩
    exact (critical_factorization J s line).mpr law

#print axioms combined_log
#print axioms finite_temperature_iff
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
