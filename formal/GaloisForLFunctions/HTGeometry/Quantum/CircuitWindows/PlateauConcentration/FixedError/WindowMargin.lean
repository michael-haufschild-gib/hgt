import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage

/-! # Robust hard centers at a prescribed physical error -/

open Filter Set MeasureTheory Topology Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Any fraction strictly below the hard-tier mass survives a positive error
increase. The strict distance superlevels exhaust the original hard tier. -/
theorem exists_hard_mass_margin {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (s : ℕ) (ε : ℝ) {b : ℝ}
    (hb : b < 1-volume.real (projectiveContinuousCircuitCaptureTarget e V s ε)) :
    ∃ η : ℝ, 0 < η ∧ b < 1-volume.real (projectiveContinuousCircuitCaptureTarget e V s (ε+η)) := by
  let A (t : ℝ) := projectiveContinuousCircuitCaptureTarget e V s t
  let f (x : Fin d → UnitAddCircle) := Metric.infDist (projectiveSpectralMatrix e V x) (phaseCircuitMatrixImageAtMost K s)
  have hmem (x) (t) : x ∈ (A t)ᶜ ↔ t < f x :=
    (not_congr ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).trans
      (hasProjectiveCircuitApproximation_iff_infDist _ s t))).trans not_le
  let η (j : ℕ) := 1/((j:ℝ)+1)
  let B (j : ℕ) := (A (ε+η j))ᶜ
  have hm : Monotone B := by
    intro i j hij x hx
    apply (hmem ..).mpr
    have hj : η j ≤ η i := one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
      (by linarith only [show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij])
    linarith only [hj,(hmem x (ε+η i)).mp hx]
  have hun : ⋃ j, B j = (A ε)ᶜ := by
    ext x
    rw [mem_iUnion,hmem]
    constructor
    · rintro ⟨j,hj⟩
      exact (lt_add_of_pos_right ε (by dsimp only [η]; positivity : 0<η j)).trans ((hmem ..).mp hj)
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨j,(hmem ..).mpr (by change ε+1/((j:ℝ)+1) < f x; linarith only [hj])⟩
  have h := (ENNReal.tendsto_toReal (measure_ne_top volume (⋃ j, B j))).comp
    (tendsto_measure_iUnion_atTop (μ:=volume) hm)
  change Tendsto (fun j => volume.real (B j)) atTop (𝓝 (volume.real (⋃ j, B j))) at h
  rw [hun,measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet,probReal_univ] at h
  obtain ⟨j,hj⟩ := (h.eventually_const_lt hb).exists
  refine ⟨η j,by dsimp only [η]; positivity,?_⟩
  change b < volume.real (A (ε+η j))ᶜ at hj
  rwa [measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet,probReal_univ] at hj

/-- Buffered hard centers guarantee a whole window at the original tolerance.
Projective speed is at most half the spectral width. -/
theorem hard_center_window {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) {ε η t : ℝ}
    (ht : t ∉ visitSet H s (ε+η)) (v : ℝ)
    (hv : circuitHamiltonianSpectralWidth H * |v-t| ≤ 2*η) : v ∉ visitSet H s ε := by
  intro hfit
  have hcheap := (hasProjectiveCircuitApproximation_iff_infDist _ s ε).mp hfit
  change orbitCircuitDistance H s v ≤ ε at hcheap
  obtain ⟨L,hL,hLip⟩ := orbitCircuitDistance_lipschitz_spectralWidth H s
  have hdist := hLip.dist_le_mul v t
  rw [Real.dist_eq,Real.dist_eq,hL] at hdist
  apply ht ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr ?_)
  change orbitCircuitDistance H s t ≤ ε+η
  linarith only [(abs_le.mp hdist).1,hcheap,hv]

/-- Complementary occupation on a translated real interval. -/
theorem hard_center_fraction {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (ε : ℝ)
    (a : ℝ → ℝ) {p : ℝ} (h : Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) :
    Tendsto (fun T => volume.real ((visitSet H s ε)ᶜ ∩ Icc (a T) (a T+T))/T) atTop (𝓝 (1-p)) := by
  apply (tendsto_const_nhds.sub h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  let C := visitSet H s ε
  let I := Icc (a T) (a T+T)
  have hC : MeasurableSet C := by
    have he : C = (orbitCircuitDistance H s) ⁻¹' Iic ε := Set.ext (fun _ => hasProjectiveCircuitApproximation_iff_infDist ..)
    rw [he]
    exact measurableSet_Iic.preimage (orbitCircuitDistance_lipschitz H s).continuous.measurable
  have he : Cᶜ ∩ I = I \ (C ∩ I) := by ext; simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]; tauto
  change 1-volume.real (C∩I)/(a T+T-a T) = volume.real (Cᶜ ∩ I)/T
  rw [he,measureReal_sdiff inter_subset_right (hC.inter measurableSet_Icc) measure_Icc_lt_top.ne,
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right hT.le),add_sub_cancel_left,sub_div,div_self hT.ne']

#print axioms exists_hard_mass_margin
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
