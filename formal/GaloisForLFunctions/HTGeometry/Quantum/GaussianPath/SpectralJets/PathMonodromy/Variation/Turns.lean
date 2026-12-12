import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Variation.Translation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Variation.Average
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Uniform tests of a retained pivot and its phase observations -/

open MeasureTheory Filter Set
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {r : ℕ}

abbrev torusLaw (r : ℕ) : Measure (UnitAddTorus (Fin r)) :=
  Measure.pi (fun _ : Fin r => AddCircle.haarAddCircle)

/-- Phase in turns, so that integral times are full windings. -/
def turns (t : ℝ) (v : Fin r → ℝ) : UnitAddTorus (Fin r) :=
  fun i => (↑(t * v i) : AddCircle (1:ℝ))

theorem turns_measurable (t : ℝ) : Measurable (turns (r := r) t) :=
  (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp
    ((continuous_const (y := t)).mul (continuous_apply i))).measurable

/-- A phase translation lifts to a frequency shift of size at most 1/t.
The extra real coordinate stays fixed. -/
private theorem lift_translation {t : ℝ} (ht : 0 < t) (a : UnitAddTorus (Fin r)) :
    ∃ h : ℝ × (Fin r → ℝ), ‖h‖ ≤ 1/t ∧ ∀ x : ℝ × (Fin r → ℝ),
      ((x+h).1,turns t (x+h).2) = (x.1,turns t x.2 + a) := by
  let w (i) := AddCircle.equivIco (1:ℝ) 0 (a i)
  refine ⟨(0,fun i => (w i).val / t),?_,?_⟩
  · rw [Prod.norm_mk,norm_zero]
    have h := (one_div_pos.mpr ht).le
    apply max_le h
    apply (pi_norm_le_iff_of_nonneg h).mpr
    intro i
    rw [norm_div,Real.norm_of_nonneg (w i).prop.1,Real.norm_of_nonneg ht.le]
    exact div_le_div_of_nonneg_right (by simpa only [zero_add] using (w i).prop.2.le) ht.le
  intro x
  refine Prod.ext (add_zero _) ?_
  funext i
  change (↑(t * (x.2 i + (w i).val / t)) : AddCircle (1:ℝ)) = ↑(t * x.2 i) + a i
  rw [mul_add,mul_div_cancel₀ _ ht.ne',AddCircle.coe_add]
  exact congrArg _ AddCircle.coe_equivIco

variable {μ : Measure (ℝ × (Fin r → ℝ))} [IsFiniteMeasure μ]

/-- At a finite winding the product-law error for every Borel test is
bounded by any uniform translation bound on the underlying joint law. -/
theorem test_at_turns {t ε : ℝ} (ht : 0 < t)
    (h : ∀ h : ℝ × (Fin r → ℝ), ‖h‖ ≤ 1/t → ∀ S : Set (ℝ × (Fin r → ℝ)),
      |μ.real ((fun x => x + h) ⁻¹' S) - μ.real S| ≤ ε)
    (S : Set (ℝ × UnitAddTorus (Fin r))) (hs : MeasurableSet S) :
    |μ.real {x | (x.1,turns t x.2) ∈ S} - (μ.fst.prod (torusLaw r)).real S| ≤ ε := by
  refine test_of_shifts (μ := μ) (torusLaw r) measurable_fst
    ((turns_measurable t).comp measurable_snd) hs ?_
  intro a
  obtain ⟨u,hu,he⟩ := lift_translation ht a
  have hb := h u hu {x | (x.1,turns t x.2) ∈ S}
  have heq : (fun x => x + u) ⁻¹' {x | (x.1,turns t x.2) ∈ S} =
      {x | (x.1,turns t x.2 + a) ∈ S} := by
    ext x
    exact iff_of_eq (congrArg (· ∈ S) (he x))
  rw [heq] at hb
  exact hb

/-- Joint total variation convergence to the original pivot times
Haar. No boundary condition or fixed choice of target is necessary. -/
theorem all_tests_at_turns (hμ : μ ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ S : Set (ℝ × UnitAddTorus (Fin r)), MeasurableSet S →
      |μ.real {x | (x.1,turns t x.2) ∈ S} - (μ.fst.prod (torusLaw r)).real S| ≤ ε := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin r → ℝ))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨δ,hδ,hd⟩ := small_shifts hμ hε
  filter_upwards [eventually_gt_atTop (1/δ)] with t ht
  have hp := (one_div_pos.mpr hδ).trans ht
  exact test_at_turns hp fun h hh S => (hd h (hh.trans_lt ((one_div_lt hp hδ).mpr ht)) S).le

#print axioms all_tests_at_turns
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
