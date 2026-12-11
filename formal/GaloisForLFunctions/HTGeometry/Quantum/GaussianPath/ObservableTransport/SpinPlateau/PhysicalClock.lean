import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.CircuitCapture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PositiveBudget.OrbitFractions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover

/-! # Conditional clock fractions for a fixed laboratory readout -/
open Filter Set Matrix MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
open CircuitSynthesis.PauliAverages.Interpolation EmptyVisitFlux.Subdivisions.PositiveBudget
open private shifted_haar shiftedLaw shifted_fraction from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.UniformWindows
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
open private conjugate_distance from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.CircuitCapture
noncomputable section
private abbrev Reg (n : ℕ) := Matrix (Fin n→Bool) (Fin n→Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d→UnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Uniform closed-target upper bound, including translated windows and
nonmeasurable subevents when only their outer time fraction is needed. -/
private theorem window_upper {d : ℕ} (f : Fin d→ℝ) (hi : RationallyIndependentFrequency f)
    {A : Set (Tor d)} (hA : IsClosed A) {B : Set ℝ} (hB : B⊆finiteClockPhasePoint f ⁻¹' A)
    (o : ℝ→ℝ) {b : ℝ} (hb : volume.real A<b) :
    ∀ᶠ T : ℝ in atTop, volume.real (B ∩ Icc (o T) (o T+T))/T<b := by
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (shifted_haar f hi o) hA
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume] at hl
  have he := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top volume A)).mpr hb
  filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt he),eventually_gt_atTop (0:ℝ)] with T hT ht
  change (shiftedLaw f (o T) T : Measure _) A<ENNReal.ofReal b at hT
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hT
  rw [ENNReal.toReal_ofReal (measureReal_nonneg.trans hb.le)] at hh
  change (shiftedLaw f (o T) T : Measure _).real A<b at hh
  rw [shiftedLaw,Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (show Continuous (fun t : ℝ => finiteClockPhasePoint f (o T+t)) from
      (finiteClockPhasePoint_continuous f).comp (continuous_const.add continuous_id)).measurable hA.measurableSet] at hh
  have hfrac := shifted_fraction _ (hA.measurableSet.preimage (finiteClockPhasePoint_continuous f).measurable) (o T) T ht
  change (windowProbabilityMeasure T : Measure ℝ).real ((fun t : ℝ => o T+t) ⁻¹' (finiteClockPhasePoint f ⁻¹' A))<b at hh
  rw [hfrac] at hh
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hB)
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) ht.le) hh

/-- Times at which an adaptive s-gate circuit fits the conjugated
observable U(t) B U(t)* to the prescribed operator accuracy. -/
def spinFitTimes {n : ℕ} (H : selfAdjoint (Reg n)) (B : Reg n) (s : ℕ) (ε : ℝ) : Set ℝ :=
  {t | ∃ C : TwoQubitCircuit n, C.gateCount ≤ s ∧
    ‖unitaryEvolution H.val t*B*star (unitaryEvolution H.val t)-inBasis C.eval B‖≤ε}

private theorem phase_conjugation {n : ℕ} (M B : Reg n) (z : ℂ) (hz : ‖z‖=1) :
    (z • M)*B*star (z • M)=M*B*star M := by
  have hh : z*star z=1 := by
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  rw [star_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hh,one_smul]

/-- A single hard readout at twice the accuracy certifies absence of a
projective circuit approximation to the full propagator. -/
theorem full_fit_implies_spin_fit {n s : ℕ} (H : selfAdjoint (Reg n)) (B : Reg n) (hu : B∈unitary (Reg n))
    (t ε : ℝ) (h : HasProjectiveCircuitApproximation n ε s (unitaryEvolution H.val t)) :
    t∈spinFitTimes H B s (2*ε) := by
  obtain ⟨z,hz,C,hs,hfit⟩ := h
  let U : unitary (Reg n) := ⟨unitaryEvolution H.val t,unitaryEvolution_mem_unitary H.2 t⟩
  let V : unitary (Reg n) := ⟨z • C.eval.val,phase_unitary C.eval z hz⟩
  have he : inBasis V B=inBasis C.eval B := phase_conjugation _ B z hz
  refine ⟨C,hs,?_⟩
  change ‖inBasis U B-inBasis C.eval B‖≤2*ε
  rw [←he]
  exact (conjugate_distance U V _ hu).trans (mul_le_mul_of_nonneg_left hfit (by norm_num))

/-- Exact spectral-to-physical transfer cancels the scalar phase at
the level of the measured observable. -/
private theorem physical_orbit {n d : ℕ} (e : (Fin n→Bool)≃Fin (d+1)) (H : selfAdjoint (Reg n))
    (B : Reg n) (t : ℝ) :
    let V := hermitianEigenbasisUnitary H.2.isHermitian
    let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
    let A := star V.val*B*V.val
    spinOrbit e V A (RHTower.projectivePhysicalPhaseFlow E t)=
      unitaryEvolution H.val t*B*star (unitaryEvolution H.val t) := by
  intro V E A
  let θ := RHTower.projectivePhysicalPhaseFlow E t
  let Q := projectiveSpectralMatrix e V θ
  let z := Complex.exp (-(Complex.I*(t*H.2.isHermitian.eigenvalues (e.symm 0))))
  have he : unitaryEvolution H.val t=z • Q :=
    unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix e H.2.isHermitian t
  have hn : ‖z‖=1 := by simp [z,Complex.norm_exp]
  rw [he,phase_conjugation Q B z hn]
  change (Q*V.val)*(star V.val*B*V.val)*star (Q*V.val)=Q*B*star Q
  simp only [star_mul,mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul]

/-- On long observation windows the small share of circuit readouts
survives conditioning on a positive-mass full-date event with
Haar-null boundary. Window origins may vary with their lengths. -/
theorem physical_spin_share {n d : ℕ} (hn : 64≤n) (e : (Fin n→Bool)≃Fin (d+1))
    (H : selfAdjoint (Reg n)) (hE : MaximallyProjectiveEnergy (fun j => H.2.isHermitian.eigenvalues (e.symm j)))
    (B : Reg n) (hB : B.IsHermitian) (hu : B∈unitary (Reg n))
    (hd : ∀ i, ‖(star H.2.isHermitian.eigenvectorUnitary.val*B*H.2.isHermitian.eigenvectorUnitary.val) i i‖≤1/20)
    (F : Set (Tor d)) (hF : MeasurableSet F) (hf : volume (frontier F)=0) (hp : 0<volume.real F) (o : ℝ→ℝ)
    (η : ℝ) (hη : 0<η) :
    let E := fun j => H.2.isHermitian.eigenvalues (e.symm j)
    let S := {u : ℝ | RHTower.projectivePhysicalPhaseFlow E (2*u)∈F}
    let P := nearHilbertContinuousCircuitBudget n
    ∀ᶠ T : ℝ in atTop, conditionalShare (spinFitTimes H B P (1/5)) S (o T) T<1/(2:ℝ)^(31*P)+η := by
  intro E S P
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let A := star V.val*B*V.val
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_mul V.val hB
  have huA : A∈unitary (Reg n) := mul_mem (mul_mem (V⁻¹).2 hu) V.2
  have hin : inBasis V A=B := by
    change V.val*(star V.val*B*V.val)*star V.val=B
    simp only [mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul,mul_one]
  obtain ⟨K,hK,hsub,hcap⟩ := spin_capture hn e V A hA huA hd
  let p := 1/(2:ℝ)^(31*P)
  let f := RHTower.zeroProjectiveFrequency E
  let J := doubleSpectralPhase ⁻¹' closure F
  have hj : IsClosed J := isClosed_closure.preimage (by unfold doubleSpectralPhase; fun_prop)
  have hsub' : spinFitTimes H B P (1/5) ∩ S ⊆ finiteClockPhasePoint f ⁻¹' (K ∩ J) := by
    rintro u ⟨⟨C,hs,hu⟩,ht⟩
    refine ⟨hsub _ C hs ?_,?_⟩
    · change ‖spinOrbit e V A (RHTower.projectivePhysicalPhaseFlow E u)-inBasis C.eval (inBasis V A)‖≤_
      rw [hin,physical_orbit e H B u]; exact hu
    · let Φ := RHTower.projectivePhysicalPhaseFlowHom E
      change doubleSpectralPhase (Φ u)∈closure F
      apply subset_closure
      change Φ (2*u)∈F at ht
      simpa only [doubleSpectralPhase,two_zsmul,two_mul,map_add] using ht
  have hmass : volume.real (K ∩ J)≤p*volume.real F := by
    have h := hcap (closure F) isClosed_closure.measurableSet
    rw [show volume.real (closure F)=volume.real F from measureReal_congr (closure_ae_eq_of_null_frontier hf)] at h
    dsimp only [p]
    rwa [one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  let b := (p+η/2)*volume.real F
  have hn' : volume.real (K ∩ J)<b := hmass.trans_lt (mul_lt_mul_of_pos_right (show p<p+η/2 by linarith only [hη]) hp)
  have hnum := window_upper f (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hE)
    (hK.inter hj) hsub' o hn'
  have hden := full_date_fraction E hE F hF hf o
  have hlim := (show Tendsto (fun _ : ℝ => p+η) atTop (𝓝 (p+η)) from tendsto_const_nhds).mul hden
  have hb : b<(p+η)*volume.real F := mul_lt_mul_of_pos_right (by linarith only [hη]) hp
  filter_upwards [hnum,hlim.eventually_const_lt hb,hden.eventually_const_lt hp,eventually_gt_atTop (0:ℝ)] with T hN hD hdT ht
  have hq := (div_lt_iff₀ hdT).mpr (show _<(p+η)*_ from hN.trans hD)
  simpa only [conditionalShare,div_div_div_cancel_right₀ ht.ne'] using hq

#print axioms full_fit_implies_spin_fit
#print axioms physical_spin_share
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
