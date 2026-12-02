import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.InvariantReadings
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.ConstantOrderDysonStratification
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # The first physical wait avoids every oriented terminal gap progression -/

open Set MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open PrescribedTimes Dephasing.GappedSpin.CentralCut.FreeAxis AccuracyScales.TenthPlateau
open private axis_frame from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.SpinPath
open private conjugate_path from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.PathConjugation
open private crossingTimes from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin
noncomputable section

/-- Read the physical elapsed time directly in the onsite and bond coefficients. -/
def shellWait (n j l : ℕ) (h : PathLabel n→ℝ) := crossingWait n j l (fun i => h (pathCoeffEquiv n i))

private theorem measurable_shellWait (n j l : ℕ) : Measurable (shellWait n j l) :=
  (measurable_crossingWait n j l).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (pathCoeffEquiv n i))

private theorem rotation_wait (n j l : ℕ) (s : ℝ) (h : PathLabel n→ℝ) :
    shellWait n j l (rotateLabels (axisRotation s) n h)=shellWait n j l h := by
  obtain ⟨F,hF⟩ := axis_frame s
  rw [←hF]
  let A (x : PathLabel n→ℝ) := (⟨pathHamiltonian (WithLp.toLp 2 x),isSelfAdjoint_pathHamiltonian _⟩ :
    selfAdjoint (SpinExtension.Register (n+2)))
  let θ (x : PathLabel n→ℝ) := fun i => x (pathCoeffEquiv n i)
  let g := rotateLabels F.R n h
  let R := fun _ : Fin (n+2) => F.U
  let W : Matrix.unitaryGroup (Fin (n+2)→Bool) ℂ := ⟨prodLocalMatrix R,prodLocalMatrix_mem_unitary _ fun _ => F.unitary⟩
  have hconj : conjSelfAdjoint W (A h)=A g := Subtype.ext (conjugate_path F (WithLp.toLp 2 h))
  have he (x : PathLabel n→ℝ) (b : ℕ) (t : ℝ) : pathGateDistance n b (θ x) t=orbitCircuitDistance (A x) b t := by
    unfold pathGateDistance orbitCircuitDistance
    rw [show numberedGenerator n (θ x)=pathHamiltonian (WithLp.toLp 2 x) from numberedGenerator_shell _]
  have hd (b : ℕ) (t : ℝ) : pathGateDistance n b (θ g) t=pathGateDistance n b (θ h) t := by
    rw [he,he,←hconj]
    exact (criticalHeight_prodLocalMatrix_conj_eq R (fun _ => F.unitary) (A h) b).1 t
  have hσ : crossingOrigin n j (9/80) (θ g)=crossingOrigin n j (9/80) (θ h) := by
    unfold crossingOrigin crossingTimes
    simp_rw [hd]
  have hw (b : ℝ) : crossingWait n j l (θ g)≤b ↔ crossingWait n j l (θ h)≤b := by
    rw [crossingWait_le_iff,crossingWait_le_iff,hσ]
    simp_rw [hd]
  exact le_antisymm ((hw _).mpr le_rfl) ((hw _).mp le_rfl)

/-- Before any resampling, every positive first wait avoids all candidate
clock progressions built from a nonzero terminal compression gap. The
same conclusion holds for every fixed budget and numerator. -/
theorem gaussian_elapsed_gap_exclusion (k j l : ℕ) (κ : ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, let u := pathPauliDisorderShell ω (k+2)
      let d := shellWait (k+2) j l u.ofLp
      ∀ b : Bool, ∀ g : ℝ, g≠0 → spinGapDet u.ofLp b g=0 → d≠0 → d≠κ/g := by
  let n := k+2
  let G (x : PathLabel n→ℝ) := κ/shellWait n j l x
  have h := gauge_reading_misses_gaps k G (measurable_const.div (measurable_shellWait ..))
    (fun s x => by dsimp only [G]; rw [rotation_wait])
  filter_upwards [(BlockDilations.prefix_measure n).quasiMeasurePreserving.ae h] with ω hn
  intro u d b g hg hgap hd he
  have he' : G u.ofLp=g := (div_eq_iff hd).mpr (by linarith only [(eq_div_iff hg).mp he])
  exact hn (he'.symm ▸ hg) b (he'.symm ▸ hgap)

#print axioms gaussian_elapsed_gap_exclusion
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
