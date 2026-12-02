import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.ElapsedClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.PhysicalPoles
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.OriginalDates

/-! # Almost every longitudinal field avoids every candidate singular wait -/

open Set MeasureTheory Matrix ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open PrecisionReturns PrescribedTimes ShortWindows PrefixCouplings EntryWindows
open private det_reads_gap from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.RotationTests
open private generator_at_update from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.OriginalDates
noncomputable section

private theorem pole_sector (ω : PathPauliDisorder) (k : ℕ) (g : ℝ) (hg : g∈boundaryPoles ω k) :
    ∃ b : Bool, spinGapDet (pathPauliDisorderShell ω (k+1)).ofLp b g=0 := by
  let u := pathPauliDisorderShell ω (k+1)
  have hh := (isSelfAdjoint_pathHamiltonian u).isHermitian
  rcases (physical_boundary_poles ω k g).mp hg with h|h
  · exact ⟨false,(det_reads_gap (compression_hermitian hh false).1 g).mpr h⟩
  · exact ⟨true,(det_reads_gap (compression_hermitian hh true).1 g).mpr h⟩

private theorem sector_update (ω : PathPauliDisorder) (k : ℕ) (y g : ℝ) (b : Bool) :
    let u := Function.update ω (terminalCoordinate k) y
    spinGapDet (pathPauliDisorderShell u (k+1)).ofLp b g =
      spinGapDet (pathPauliDisorderShell ω (k+1)).ofLp b g := by
  intro u
  let z := y-ω (terminalCoordinate k)
  have hz := boundary_update ω k y 0
  simp only [boundaryHamiltonian,Complex.ofReal_zero,zero_smul,add_zero] at hz
  let Z := SpinExtension.lastPauli (k+2) 2
  change pathHamiltonian (pathPauliDisorderShell u (k+1)) =
    pathHamiltonian (pathPauliDisorderShell ω (k+1))+(z:ℂ) • Z at hz
  have hc : spinCompression (k+2) b Z=finiteQubitPauli 2 b b • 1 := compression_tensor ..
  unfold spinGapDet
  simp only [WithLp.toLp_ofLp]
  rw [hz,map_add,map_smul,hc,smul_smul,gapOperator_affine]
  simp only [gapOperator,sub_self,smul_zero,add_zero]

/-- On almost every field line the elapsed time from the actual first
crossing avoids the fixed numerator divided by any original pole. -/
theorem conditional_gap_exclusion (k : ℕ) (κ : ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ y : ℝ ∂(volume : Measure ℝ),
      let j := k+1
      let P := nearHilbertContinuousCircuitBudget (j+3)
      let H := (⟨boundaryHamiltonian ω j y,(boundaryHermitian ω j y).isSelfAdjoint⟩ :
        selfAdjoint (PrecisionReturns.Register (j+3)))
      ∀ σ : ℝ, 0<σ → orbitCircuitDistance H P σ=9/80 → (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) →
        let d := firstVisit H σ 0 (1/10)-σ
        ∀ g∈boundaryPoles ω j, g≠0 → d≠0 → d≠κ/g := by
  let j := k+1
  let p := nearHilbertContinuousCircuitBudget (j+3)
  let i := terminalCoordinate j
  have hR := resample_preserving (gaussianReal 0 1) i
  have hw := gaussian_elapsed_gap_exclusion k p 0 κ
  have hcond := Measure.ae_ae_of_ae_prod (hR.quasiMeasurePreserving.ae hw)
  filter_upwards [hcond] with ω hω
  have hal := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hω
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) (ω i)).quasiMeasurePreserving.ae hal
  filter_upwards [hshift] with y hy
  intro j' P H σ hσ he hpre d g hg hne hd
  let u := Function.update ω i (y+ω i)
  let x := prefixPoint j u
  have ht : prefixGenerator (j+1) x=H := by
    have h := generator_at_update j ω (y+ω i)
    simpa only [i,add_assoc,add_neg_cancel,add_zero] using h
  have hdist (t : ℝ) : pathGateDistance (j+1) p x t=orbitCircuitDistance H P t := by
    rw [←ht]; rfl
  have ho : crossingOrigin (j+1) p (9/80) x=σ := crossingOrigin_eq_of_first hσ.le ((hdist σ).trans he)
    (fun t h => (hdist t).trans_lt (hpre t h))
  have hw' : shellWait (k+2) p 0 (pathPauliDisorderShell u (k+2)).ofLp=d := by
    change firstCircuitVisit (prefixGenerator (j+1) x) 0 (crossingOrigin (j+1) p (9/80) x)-crossingOrigin (j+1) p (9/80) x=d
    rw [ho,ht]; rfl
  obtain ⟨b,hb⟩ := pole_sector ω j g hg
  have hu : spinGapDet (pathPauliDisorderShell u (k+2)).ofLp b g=0 :=
    (sector_update ω j (y+ω i) g b).trans hb
  rw [←hw'] at hd ⊢
  exact hy b g hne hu hd

#print axioms conditional_gap_exclusion
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
