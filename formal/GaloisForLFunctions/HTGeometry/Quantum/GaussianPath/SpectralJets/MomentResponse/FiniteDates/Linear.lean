import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.ConditionalFields
import GaloisForLFunctions.HTGeometry.GaussianDeterminantTubeUpperBound

/-! # One large coefficient excludes a thin interval -/

open Matrix Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields Dephasing.PairedFields.SpectralEdge
noncomputable section
open scoped ENNReal
variable {n : ℕ}

private theorem gaussian_segment (y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Set.Icc (y-r) (y+r)) ≤ r := by
  have h := gaussianReal_le_densityPeak_smul_volume (Set.Icc (y-r) (y+r))
  rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc,← ENNReal.ofReal_mul gaussianDensityPeak_pos.le] at h
  have hpk : gaussianDensityPeak ≤ 1 / 2 := by
    rw [gaussianDensityPeak,←one_div]
    exact one_div_le_one_div_of_le two_pos (Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three]))
  apply ENNReal.toReal_le_of_le_ofReal hr
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hpk hr]

private def resample (j : PathLabel n) (x : FieldPair n) : Coeff n :=
  fun i => if i=j then (x i).2 else (x i).1

private theorem resample_law (j : PathLabel n) :
    MeasurePreserving (resample j) (pairLaw n) (fieldLaw n) := by
  refine measurePreserving_pi (fun _ : PathLabel n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => gaussianReal 0 1) (f:=fun i z => if i=j then z.2 else z.1) ?_
  intro i
  by_cases h : i=j
  · simp only [if_pos h]
    exact measurePreserving_snd
  · simp only [if_neg h]
    exact measurePreserving_fst

/-- Resample only one field, leaving all other terms of the affine form
fixed on each fiber. -/
theorem affine_price (A : Coeff n) (u : ℝ) (j : PathLabel n) {δ r : ℝ}
    (hr : 0 ≤ r) (hn : 0 < |A j|) (hd : δ ≤ r * |A j|) :
    (fieldLaw n).real {g | |u+∑ i, g i*A i| < δ} ≤ r := by
  let E : Set (Coeff n) := {g | |u+∑ i, g i*A i| < δ}
  have hE : MeasurableSet E := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hm := resample_law j
  change (fieldLaw n).real E ≤ _
  rw [←show (pairLaw n).real (resample j ⁻¹' E) = (fieldLaw n).real E from
    congrArg ENNReal.toReal (hm.measure_preimage hE.nullMeasurableSet)]
  refine le_trans (sliced_field_bound _ (hE.preimage hm.measurable) ∅ hr ?_)
    (by rw [measureReal_empty,zero_add])
  intro x _
  let v := u + ∑ i ∈ univ.erase j, x i*A i
  let t := -v/A j
  let F := Set.Icc (t-r) (t+r)
  have hs : {g : Coeff n | (fun i => (x i,g i)) ∈ resample j ⁻¹' E} ⊆
      (fun g => g j) ⁻¹' F := by
    intro g hg
    let z := resample j (fun i => (x i,g i))
    have he : u+∑ i, z i*A i = (g j-t)*A j := by
      rw [←add_sum_erase _ _ (mem_univ j),show z j = g j by simp [z,resample]]
      have hl : ∑ i ∈ univ.erase j, z i*A i = ∑ i ∈ univ.erase j, x i*A i :=
        sum_congr rfl fun i hi => by simp [z,resample,(mem_erase.mp hi).1]
      rw [hl,sub_mul,show t*A j = -v from div_mul_cancel₀ _ (abs_pos.mp hn)]
      unfold v
      ring
    change |u+∑ i, z i*A i| < δ at hg
    rw [he,abs_mul] at hg
    have hh := abs_le.mp (le_of_mul_le_mul_right (hg.le.trans hd) hn)
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  apply (measureReal_mono hs).trans
  have hp := measurePreserving_eval (fun _ : PathLabel n => gaussianReal 0 1) j
  rw [Measure.real,hp.measure_preimage measurableSet_Icc.nullMeasurableSet]
  exact gaussian_segment t hr

#print axioms affine_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
