import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.Resolution.Resampling

/-! # Conditional Gaussian mass of observations that resolve one hidden coordinate -/

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open private standard_gaussian_le_volume from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.UnivariateSublevel
noncomputable section

/-- Some candidate is admissible, and every admissible candidate is within
radius r of the physical value of the withheld coupling. -/
def resolvedReading {n : ℕ} {ι : Type*} (p : PathLabel n) (A : ι → Set (Coeff n)) (y : ι → ℝ)
    (r : ℝ) : Set (Coeff n) := {h | (∃ j, h∈A j) ∧ ∀ j, h∈A j → |h p-y j|≤r}

theorem measurableSet_resolvedReading {n : ℕ} {ι : Type*} [Countable ι] (p : PathLabel n)
    (A : ι → Set (Coeff n)) (hA : ∀ j, MeasurableSet (A j)) (y : ι→ℝ) (r : ℝ) :
    MeasurableSet (resolvedReading p A y r) := by
  have he : {h | ∃ j, h∈A j}=⋃ j, A j := by ext; simp
  have hall : {h : Coeff n | ∀ j, h∈A j → |h p-y j|≤r}=
      ⋂ j, ((A j)ᶜ ∪ {h | |h p-y j|≤r}) := by ext; simp [imp_iff_not_or]
  unfold resolvedReading
  change MeasurableSet ({h | ∃ j, h∈A j} ∩ {h : Coeff n | ∀ j, h∈A j → |h p-y j|≤r})
  rw [he,hall]
  exact (MeasurableSet.iUnion hA).inter (MeasurableSet.iInter fun j => (hA j).compl.union
    (measurableSet_le (((measurable_pi_apply p).sub measurable_const).abs) measurable_const))

/-- Resolving a hidden standard Gaussian coordinate to radius r costs at
most 2r, independently of how many exterior tests select the candidates. -/
theorem resolved_reading_probability {n : ℕ} {ι : Type*} [Countable ι] (p : PathLabel n)
    (A : ι → Set (Coeff n)) (hA : ∀ j, MeasurableSet (A j))
    (hind : ∀ j h x, update h p x ∈ A j ↔ h∈A j) (y : ι→ℝ) {r : ℝ} (hr : 0≤r) :
    (fieldLaw n).real (resolvedReading p A y r) ≤ 2*r := by
  let S := resolvedReading p A y r
  let γ := gaussianReal 0 1
  have hm := measurableSet_resolvedReading p A hA y r
  have hU := PrefixCouplings.resample_preserving γ p
  simp only [Measure.infinitePi_eq_pi] at hU
  have hf (h : Coeff n) : γ {x | update h p x∈S}≤ENNReal.ofReal (2*r) := by
    by_cases hh : ∃ j, h∈A j
    · obtain ⟨j,hj⟩ := hh
      have sub : {x | update h p x ∈ S} ⊆ Icc (y j-r) (y j+r) := by
        intro x hx
        have hc := hx.2 j ((hind j h x).mpr hj)
        rw [update_self] at hc
        obtain ⟨hl,hu⟩ := abs_le.mp hc
        exact ⟨by linarith only [hl],by linarith only [hu]⟩
      refine (measure_mono sub).trans ((standard_gaussian_le_volume _).trans_eq ?_)
      rw [Real.volume_Icc]
      congr 1
      ring
    · rw [show {x | update h p x∈S}=∅ from eq_empty_iff_forall_notMem.mpr (by
          intro x hx
          obtain ⟨j,hj⟩ := hx.1
          exact hh ⟨j,(hind j h x).mp hj⟩),measure_empty]
      exact zero_le
  have hbound : (fieldLaw n) S ≤ ENNReal.ofReal (2*r) := by
    rw [←hU.measure_preimage hm.nullMeasurableSet,Measure.prod_apply (hm.preimage hU.measurable)]
    exact (lintegral_mono hf).trans_eq (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))

#print axioms resolved_reading_probability
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
