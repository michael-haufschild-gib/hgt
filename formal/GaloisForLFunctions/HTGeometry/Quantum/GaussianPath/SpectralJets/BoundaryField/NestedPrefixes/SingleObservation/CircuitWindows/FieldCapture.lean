import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.LocalBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ClockOffsets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SingleTargetWitness

/-! # Physical circuit captures with one unrevealed longitudinal coupling -/

open Set Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open FieldWindows PrefixCouplings SharpOccupation
open private near_simple move_phase transfer_capture from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture
open private volume_packetCapture_eq_projectiveTarget from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SingleTargetWitness
noncomputable section

/-- Largest Haar capture probability over all physical energy bases. -/
def frameCapacity (K s : ℕ) (η : ℝ) : ℝ≥0∞ :=
  ⨆ (e : (Fin K → Bool) ≃ Fin (2^K-1+1)) (V : unitary (Register K)),
    volume (projectiveContinuousCircuitCaptureTarget e V s η)

/-- The unknown terminal field changes both the phases and their physical
eigenspaces. A closed circuit target at any strictly relaxed error bounds
the probability, uniformly over the frozen basis. -/
theorem gaussian_conditional_circuit_capture :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ≪volume →
      ∀ o : ℝ→ℝ, Measurable o → ∀ (s : ℕ) (ε η : ℝ), ε<η → ∀ T : ℕ→ℝ, Tendsto T atTop atTop →
        atTop.limsup (fun n => μ {y | HasProjectiveCircuitApproximation (k+3) ε s
          (unitaryEvolution (boundaryHamiltonian ω k (y-ω (terminalCoordinate k))) (o y+T n))}) ≤
          frameCapacity (k+3) s η := by
  filter_upwards [gaussian_shifted_restriction,gaussian_boundary_projective_slopes] with ω hw hs k μ _ hac o ho s ε η hε T hT
  let c := ω (terminalCoordinate k)
  let H (y : ℝ) := boundaryHamiltonian ω k (y-c)
  let E := fieldEnergy ω k
  let r : Config k := fun _ => false
  have hH : Continuous H := (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).comp
    (continuous_id.sub continuous_const)
  have hE (i : Config k) : Continuous fun y => E y i := continuous_fieldEnergy ω k i
  obtain ⟨C,hC,hgood⟩ := hs k
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-c)).quasiMeasurePreserving
  have hZ : ∀ᵐ y ∂μ, Function.Injective (E y) := by
    filter_upwards [hac.ae_le (hshift.ae (measure_eq_zero_iff_ae_notMem.mp (hC.measure_zero volume)))] with y hy
    exact (hgood (y-c) (by simpa only [sub_eq_add_neg,mem_preimage] using hy)).1.injective
  apply probability_bound_of_local _ _ (Z:={y | Function.Injective (E y)}) hZ
  intro b hb
  have hnear := (packet_freezing hH (continuous_pi hE) hb r (sub_pos.mpr hε)).and (near_simple E hE hb)
  obtain ⟨O,hO,hopen,hm⟩ := _root_.mem_nhds_iff.mp hnear
  refine ⟨O,hopen,hm,?_⟩
  intro B hB hBO
  let S := packetCapture (H b) (E b) r s η
  have hu := hw k r μ hac o ho B hB S (closed_packetCapture (H b) (E b) r s η) T hT
  let perm (y : ℝ) := let e := Fintype.equivFin (Config k)
    (e.trans (Tuple.sort ((boundaryHermitian ω k (y-c)).eigenvalues ∘ e.symm))).trans e.symm
  have basis (y : ℝ) := (isOrthoEigenBasis_hermitian (H y) (boundaryHermitian ω k (y-c))).reindex (perm y)
  have hmass : volume S ≤ frameCapacity (k+3) s η := by
    obtain ⟨e,V,hh⟩ := volume_packetCapture_eq_projectiveTarget (basis b) hb r
      (Nat.sub_add_cancel (Nat.two_pow_pos (k+3))) s η
    change volume S=volume (projectiveContinuousCircuitCaptureTarget e V s η) at hh
    exact hh.le.trans ((le_iSup (fun W => volume (projectiveContinuousCircuitCaptureTarget e W s η)) V).trans
      (le_iSup (fun f : (Fin (k+3) → Bool) ≃ Fin (2^(k+3)-1+1) => ⨆ W, volume (projectiveContinuousCircuitCaptureTarget f W s η)) e))
  refine (Filter.limsup_le_limsup (.of_forall fun n => measure_mono ?_)).trans (hu.trans (mul_le_mul_left hmass _))
  rintro y ⟨hy,hyfit⟩
  refine ⟨hy,?_⟩
  obtain ⟨hfr,hi⟩ := hO (hBO hy)
  let a := anchorPhase (E y) r (o y+T n)
  have ha : ‖a‖=1 := by simp [a,anchorPhase,Complex.norm_exp]
  have hn : a≠0 := fun h => by simp [h] at ha
  let u := fieldPhase ω k r (o y+T n) y
  change HasProjectiveCircuitApproximation _ _ _ (unitaryEvolution (H y) (o y+T n)) at hyfit
  rw [evolution_eq_physicalPacket (basis y) hi r (o y+T n)] at hyfit
  have hraw := move_phase (a:=a⁻¹) (by rw [norm_inv,ha,inv_one]) hyfit
  change HasProjectiveCircuitApproximation _ _ _ (a⁻¹ • a • physicalPacket (H y) (E y) r u) at hraw
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at hraw
  exact transfer_capture hraw (hfr u)

#print axioms gaussian_conditional_circuit_capture
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
