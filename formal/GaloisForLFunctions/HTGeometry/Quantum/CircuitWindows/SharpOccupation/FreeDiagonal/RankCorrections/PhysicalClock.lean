import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.Targets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates

/-! # Observation windows for rank-corrected circuit layers -/

open Matrix Set Filter Metric MeasureTheory Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open private shiftedLaw shifted_haar shifted_fraction from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.UniformWindows
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- Actual fits may change any l singular directions, at each date. -/
def dates {K : ℕ} (H : selfAdjoint (Reg K)) (r s l : ℕ) (ε : ℝ) : Set ℝ :=
  {t | ∃ M∈layerTargets K r s, ∃ R : Reg K, R.rank≤l ∧ ‖unitaryEvolution H.val t-M-R‖≤ε}

def fraction {K : ℕ} (H : selfAdjoint (Reg K)) (r s l : ℕ) (ε a T : ℝ) :=
  volume.real (dates H r s l ε ∩ Icc a (a+T))/T

private theorem layer_unitary {K r s : ℕ} {M : Reg K} (hm : M∈layerTargets K r s) : M∈unitary _ := by
  have hu {s : ℕ} {W : Reg K} (hw : W∈frames K s) : W∈unitary _ := by
    obtain ⟨⟨X,B⟩,⟨hX,_⟩,rfl⟩ := hw
    obtain ⟨c,hc,C,_,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX
    have hu' : c • (1 : Reg K)∈unitary _ := by
      rw [smul_one_eq_diagonal_const]
      exact StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _ (fun _ => hc)
    have hx : c • C.eval.val∈unitary _ := by
      simpa only [Matrix.smul_mul,one_mul] using mul_mem hu' C.eval.2
    exact mul_mem hx (SpanningDensity.ProductInputs.basisUnitary B).2
  obtain ⟨⟨W,w,V⟩,⟨hW,_,hV⟩,rfl⟩ := hm
  exact mul_mem (mul_mem (hu hW) (StaticLocalLaboratoryComplexityGrowthLaw.mem_unitaryGroup_diagonal_general _
    (fun i => Circle.norm_coe _))) (Unitary.star_mem (hu hV))

theorem corrected_clock_upper {K d : ℕ} (e : Bits K≃Fin (d+1)) (H : selfAdjoint (Reg K))
    (hi : MaximallyProjectiveEnergy (fun i => H.2.isHermitian.eigenvalues (e.symm i)))
    (r s l : ℕ) {ε : ℝ} (hε : ε≤2) (a : ℝ→ℝ) {b : ℝ}
    (hb : volume.real (tube e (hermitianEigenbasisUnitary H.2.isHermitian) r s l ε)<b) :
    ∀ᶠ T : ℝ in atTop, fraction H r s l ε (a T) T<b := by
  let E := fun i => H.2.isHermitian.eigenvalues (e.symm i)
  let f := RHTower.zeroProjectiveFrequency E
  let A := tube e (hermitianEigenbasisUnitary H.2.isHermitian) r s l ε
  have hA : IsClosed A := closed_rank_tube ..
  have hfit : dates H r s l ε ⊆ finiteClockPhasePoint f ⁻¹' A := by
    rintro t ⟨M,hm,R,hr,h⟩
    let U := unitaryEvolution H.val t
    have hU := CStarRing.norm_of_mem_unitary (unitaryEvolution_mem_unitary H.2 t)
    have hM := CStarRing.norm_of_mem_unitary (layer_unitary hm)
    have hR : ‖R‖≤4 := by
      have htri := norm_sub_le_norm_sub_add_norm_sub R (U-M) 0
      rw [sub_zero,sub_zero,norm_sub_rev R] at htri
      linarith only [htri,norm_sub_le U M,hU,hM,h,hε]
    have hh := (infDist_le_dist_of_mem (x:=U) (show M+R∈targets K r s l from ⟨M,hm,R,hr,hR,rfl⟩)).trans
      (show dist U (M+R)≤ε by simpa only [dist_eq_norm,sub_add_eq_sub_sub] using h)
    dsimp only [U] at hh
    rw [unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix e H.2.isHermitian,
      phase_distance _ _ (by simp [Complex.norm_exp])] at hh
    exact hh
  have hw := shifted_haar f (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hi) a
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hA
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hl
  have he : volume A<ENNReal.ofReal b := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top volume A)).mpr hb
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt he),eventually_gt_atTop (0:ℝ)] with T hT ht
  change (shiftedLaw f (a T) T : Measure _) A<ENNReal.ofReal b at hT
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hT
  rw [ENNReal.toReal_ofReal (measureReal_nonneg.trans hb.le)] at hh
  have ha : Continuous (fun t : ℝ => finiteClockPhasePoint f (a T+t)) :=
    (finiteClockPhasePoint_continuous f).comp (continuous_const.add continuous_id)
  change ((shiftedLaw f (a T) T : Measure _).real A)<b at hh
  rw [shiftedLaw,Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply ha.measurable hA.measurableSet] at hh
  have hfrac := shifted_fraction _ (hA.measurableSet.preimage (finiteClockPhasePoint_continuous f).measurable) (a T) T ht
  change (windowProbabilityMeasure T : Measure ℝ).real ((fun t : ℝ => a T+t) ⁻¹' (finiteClockPhasePoint f ⁻¹' A))<b at hh
  rw [hfrac] at hh
  apply lt_of_le_of_lt _ hh
  exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hfit)
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) ht.le

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
