import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.LayerTargets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.AbsoluteCoordinates

/-! # A closed spectral target for the physical diagonal-layer occupation -/

open Set Filter MeasureTheory Matrix Metric Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open private shiftedLaw shifted_haar shifted_fraction from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.UniformWindows
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

def phaseTube {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (r s : ℕ) (ε : ℝ) :=
  {z : UnitAddTorus (Fin d) | infDist (projectiveSpectralMatrix e V z) (layerTargets K r s)≤ε}

theorem closed_tube {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (r s : ℕ) (ε : ℝ) :
    IsClosed (phaseTube e V r s ε) :=
  isClosed_le ((continuous_infDist_pt _).comp (continuous_projectiveSpectralMatrix e V)) continuous_const

theorem tube_iff {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (r s : ℕ) (ε : ℝ)
    (z : UnitAddTorus (Fin d)) : z∈phaseTube e V r s ε ↔
    ∃ M∈layerTargets K r s, ‖projectiveSpectralMatrix e V z-M‖≤ε := by
  constructor
  · intro hh
    obtain ⟨M,hM,hm⟩ := (compact_targets K r s).exists_infDist_eq_dist (x:=projectiveSpectralMatrix e V z)
      (targets_nonempty K r s)
    exact ⟨M,hM,by simpa only [phaseTube,mem_setOf_eq,hm,dist_eq_norm] using hh⟩
  · rintro ⟨M,hM,hh⟩
    exact (infDist_le_dist_of_mem hM).trans (by simpa only [dist_eq_norm] using hh)

private theorem phase_fit_iff {K r s : ℕ} (X : Reg K) (q : ℂ) (hq : ‖q‖=1) (ε : ℝ) :
    (∃ M∈layerTargets K r s, ‖q • X-M‖≤ε) ↔ ∃ M∈layerTargets K r s, ‖X-M‖≤ε := by
  have go (A : Reg K) (c : ℂ) (hc : ‖c‖=1) (h : ∃ M∈layerTargets K r s, ‖A-M‖≤ε) :
      ∃ Y∈layerTargets K r s, ‖c • A-Y‖≤ε := by
    obtain ⟨M,hM,hf⟩ := h
    exact ⟨c • M,phase_closed_target hM c hc,by rwa [←smul_sub,norm_smul,hc,one_mul]⟩
  refine ⟨fun h => ?_,go X q hq⟩
  have hn : q≠0 := fun hz => by simp [hz] at hq
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using go (q • X) q⁻¹ (by rw [norm_inv,hq,inv_one]) h

theorem anchor_fit {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (r s : ℕ) (ε : ℝ)
    (z : UnitAddTorus (Bits K)) (h : UnitaryBalls.anchorMap e z∈phaseTube e V r s ε) :
    ∃ M∈layerTargets K r s, ‖V.val*UnitaryBalls.packet z*star V.val-M‖≤ε := by
  rw [UnitaryBalls.absolute_packet]
  exact (phase_fit_iff _ _ (Circle.norm_coe _) ε).mpr ((tube_iff ..).mp h)

/-- A strict Haar upper bound transfers to physical windows with
origins depending arbitrarily on observation length. -/
theorem clock_upper {K d : ℕ} (e : Bits K ≃ Fin (d+1)) (H : selfAdjoint (Reg K))
    (hi : MaximallyProjectiveEnergy (fun i => H.2.isHermitian.eigenvalues (e.symm i)))
    (r s : ℕ) (ε : ℝ) (a : ℝ → ℝ) {b : ℝ}
    (hb : volume.real (phaseTube e (hermitianEigenbasisUnitary H.2.isHermitian) r s ε)<b) :
    ∀ᶠ T : ℝ in atTop, layerFraction H r s ε (a T) T<b := by
  let E := fun i => H.2.isHermitian.eigenvalues (e.symm i)
  let f := RHTower.zeroProjectiveFrequency E
  let A := phaseTube e (hermitianEigenbasisUnitary H.2.isHermitian) r s ε
  have hA : IsClosed A := closed_tube .. 
  have hfit : finiteClockPhasePoint f ⁻¹' A={t | ∃ M∈layerTargets K r s, ‖unitaryEvolution H.val t-M‖≤ε} := by
    ext t
    rw [mem_preimage,tube_iff,mem_setOf_eq,unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix e H.2.isHermitian]
    exact (phase_fit_iff _ _ (by simp [Complex.norm_exp]) ε).symm
  have hw := shifted_haar f (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hi) a
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hA
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hl
  have he : volume A<ENNReal.ofReal b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top volume A)).mpr hb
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
  rw [hfrac,hfit] at hh
  exact hh

#print axioms clock_upper
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
