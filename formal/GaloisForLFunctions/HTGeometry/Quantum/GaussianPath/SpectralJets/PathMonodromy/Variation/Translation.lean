import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A translation modulus uniform over all tests -/

open MeasureTheory Filter Set
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {E : Type*} [MeasureSpace E]

private theorem test_difference (f g : E →₁[volume] ℝ) (S : Set E) :
    |(∫ x in S, f x) - ∫ x in S, g x| ≤ ‖f - g‖ := by
  have h : (∫ x in S, f x) - ∫ x in S, g x = ∫ x in S, (f - g) x := by
    rw [←integral_sub (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub f g).symm)
  rw [h,←Real.norm_eq_abs,L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn _).norm
      (.of_forall fun _ => norm_nonneg _))

def density (μ : Measure E) [IsFiniteMeasure μ] : E →₁[volume] ℝ :=
  Integrable.toL1 (fun x => (μ.rnDeriv volume x).toReal) Measure.integrable_toReal_rnDeriv

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

def shift (h : E) (f : E →₁[volume] ℝ) :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h) f

theorem continuous_shift (f : E →₁[volume] ℝ) : Continuous (fun h => shift h f) := by
  let g (h : E) : C(E,E) := ⟨fun x => x + h,continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  exact (continuous_const (y := f)).compMeasurePreservingLp hg
    (fun h => measurePreserving_add_right volume h) ENNReal.one_ne_top

variable {μ : Measure E} [IsFiniteMeasure μ]

omit [BorelSpace E] in
theorem density_test (hμ : μ ≪ volume) (S : Set E) :
    ∫ x in S, density μ x = μ.real S := by
  rw [←Measure.setIntegral_toReal_rnDeriv hμ]
  exact integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _))

/-- Translating an arbitrary test costs at most the L¹ difference of
the two translated densities. -/
theorem shifted_test (hμ : μ ≪ volume) (h : E) (S : Set E) :
    |μ.real ((fun x => x + h) ⁻¹' S) - μ.real S| ≤ ‖density μ - shift h (density μ)‖ := by
  let T := (fun x => x + h) ⁻¹' S
  have he : ∫ x in T, shift h (density μ) x = μ.real S := by
    rw [←density_test hμ,←(measurePreserving_add_right volume h).setIntegral_preimage_emb
      (measurableEmbedding_addRight h) (density μ) S]
    exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving
      (density μ) (measurePreserving_add_right volume h)))
  rw [←he,←density_test hμ]
  exact test_difference _ _ T

theorem small_shifts (hμ : μ ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ → ∀ S : Set E,
      |μ.real ((fun x => x + h) ⁻¹' S) - μ.real S| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp ((continuous_shift (density μ)).continuousAt (x := 0)) ε hε
  have h0 : shift 0 (density μ) = density μ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (density μ)
      (measurePreserving_add_right volume 0)] with x hx
    exact hx.trans (by simp)
  refine ⟨δ,hδ,fun t ht S => (shifted_test hμ t S).trans_lt ?_⟩
  have hs := h (x := t) (by rwa [dist_zero_right])
  rwa [h0,dist_comm,dist_eq_norm] at hs

#print axioms small_shifts
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
