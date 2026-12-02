import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.NestedWaits.SectionSupport
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.FirstScalarWait

/-! # Null forecasts for the actual scalar waits on one nested chain -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open NestedPrefixes NestedPrefixes.SingleObservation PrescribedTimes PrescribedTimes.ShortWindows
open PrefixCouplings PrecisionReturns
open private generator_at_update from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.OriginalDates
noncomputable section

/-- Elapsed time between this prefix's original gate crossing and first scalar return. -/
def scalarWait (k : ℕ) (ω : PathPauliDisorder) := prefixDip k 0 (1/10) ω-prefixCrossing k ω

theorem measurable_scalarWait (k : ℕ) : Measurable (scalarWait k) :=
  (measurable_prefixDip _ _ (by norm_num)).sub
    ((measurable_crossingOrigin ..).comp (gaussian_pauli_prefix_coordinates_law (k+1)).measurable)

/-- A null forecast may depend on every revealed coefficient, including all
smaller prefixes. The conclusion concerns the original, unmodified draw. -/
theorem gaussian_scalar_wait_avoids_forecasts (S : ℕ→Set (PathPauliDisorder×ℝ))
    (hS : ∀ k, MeasurableSet (S k)) (hnull : ∀ k ω, volume (Prod.mk ω ⁻¹' S k)=0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      (eraseTerminal (k+1) ω,scalarWait (k+1) ω)∉S (k+1) := by
  let A (k : ℕ) := (fun ω => (eraseTerminal (k+1) ω,scalarWait (k+1) ω)) ⁻¹' S (k+1)
  have hm (k : ℕ) : MeasurableSet (A k) := (hS _).preimage
    ((continuous_eraseTerminal _).measurable.prodMk (measurable_scalarWait _))
  apply eventually_avoid_null_sections (gaussianReal 0 1) (fun k => terminalCoordinate (k+1)) A hm
  filter_upwards [gaussian_conditional_scalar_wait_ac] with ω hω
  filter_upwards [hω] with k hk
  let j := k+1
  let i := terminalCoordinate j
  let η := eraseTerminal j ω
  have hw := hk (Prod.mk η ⁻¹' S j) (hnull j η)
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-ω i)).quasiMeasurePreserving.ae hw
  have hac : gaussianReal 0 1 ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
  filter_upwards [hac.ae_le hshift] with y hy
  let u := Function.update ω i y
  let H := prefixGenerator (j+1) (prefixPoint j u)
  let P := nearHilbertContinuousCircuitBudget (j+3)
  have hh : ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
      firstVisit H σ 0 (1/10)-σ∉Prod.mk η ⁻¹' S j := by
    dsimp only [H,u,i]
    rw [generator_at_update]
    exact hy
  obtain ⟨σ,hσ,he,hpre,hout⟩ := hh
  have hd (t : ℝ) : pathGateDistance (j+1) P (prefixPoint j u) t=orbitCircuitDistance H P t := rfl
  have ha : prefixCrossing j u=σ := crossingOrigin_eq_of_first hσ.le ((hd σ).trans he)
    (fun t ht => (hd t).trans_lt (hpre t ht))
  have hη : eraseTerminal j u=η := Function.update_idem ..
  change (eraseTerminal j u,scalarWait j u)∉S j
  rw [hη,scalarWait,prefixDip,ha]
  exact hout

#print axioms gaussian_scalar_wait_avoids_forecasts
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
