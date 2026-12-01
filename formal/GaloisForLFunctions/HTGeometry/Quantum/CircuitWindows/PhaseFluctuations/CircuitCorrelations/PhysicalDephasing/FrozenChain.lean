import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation

/-! # Finite physical averaging at the observed circuit occupation -/

open Matrix Filter Set MeasureTheory Topology Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open SharpOccupation DiagonalSynthesis.CommutatorBounds
open private mean_square_le from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The smallest spacing of two distinct levels, capped at one. -/
def levelSeparation {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (E : I → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun p : I × I => if p.1=p.2 then 1 else |E p.1-E p.2|

private theorem positive_separation {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (E : I → ℝ) (hi : Function.Injective E) :
    0<levelSeparation E ∧ ∀ i j, i≠j → levelSeparation E≤|E i-E j| := by
  let f (p : I × I) : ℝ := if p.1=p.2 then 1 else |E p.1-E p.2|
  change 0<univ.inf' univ_nonempty f ∧ _
  constructor
  · apply (lt_inf'_iff _).mpr
    intro p _
    by_cases he : p.1=p.2
    · simp [f,he]
    · simpa only [f,if_neg he] using abs_pos.mpr (sub_ne_zero.mpr (fun h => he (hi h)))
  · intro i j h
    change univ.inf' univ_nonempty f ≤ |E i-E j|
    exact (inf'_le f (mem_univ (i,j))).trans_eq (if_neg h)

/-- Almost surely on every prefix, every phase of the true energy
basis is approximated by a finite physical time average. Its error is
controlled by actual long-time gate occupation and the gap-time product. -/
theorem gaussian_calibrated_phase_mean :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let D := projectiveSpectralMatrix e V
      let g := levelSeparation E
      0<g ∧ (∀ i j, i≠j → g≤|E i-E j|) ∧ ∀ s : ℕ, ∃ p : ℝ,
        (∀ a : ℝ→ℝ, Tendsto (fun t => visitFraction H s (1/10) (a t) (a t+t)) atTop (𝓝 p)) ∧
        ∀ z, ∀ T>0, ∀ δ>0, ∃ Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)),
          ‖D z-laboratoryWindow V E T Y‖<1/50+8*(1-p)+δ+T⁻¹*(Real.sqrt packConstant/g) := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction,gaussian_path_all_prefixes_maximally_projective]
    with ω hw hspec k
  intro K H E V e D g
  obtain ⟨hg,hsep⟩ := positive_separation E (hspec k).injective
  refine ⟨hg,hsep,?_⟩
  intro s
  let A := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  let p := volume.real A
  refine ⟨p,fun a => hw k s (1/10) a,?_⟩
  have hA : {y | 1/10<Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s)}=Aᶜ := by
    ext y
    change (1/10<Metric.infDist (D y) _) ↔ ¬y∈projectiveContinuousCircuitCaptureTarget e V s (1/10)
    rw [mem_projectiveContinuousCircuitCaptureTarget_iff]
    change _ ↔ ¬HasProjectiveCircuitApproximation K (1/10) s (D y)
    rw [hasProjectiveCircuitApproximation_iff_infDist,not_le]
  have hp : volume.real Aᶜ=1-p := by
    rw [measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget e V s (1/10)).measurableSet,probReal_univ]
  have hμ := mean_square_le (projectiveSpectralUnitary e V) (continuous_projectiveSpectralMatrix e V) s (1/10)
  change (∫ y, (Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2)≤
    (1/10:ℝ)^2+4*volume.real {y | 1/10<Metric.infDist (D y) _} at hμ
  rw [hA,hp] at hμ
  intro z T hT δ hδ
  obtain ⟨Y,hY,herr⟩ := calibrated_phase_mean e V E hg hT hsep s z δ hδ
  refine ⟨Y,hY,herr.trans_le ?_⟩
  change 2*(∫ y, (Metric.infDist (D y) _)^2)+δ+_≤_
  linarith only [hμ]

#print axioms gaussian_calibrated_phase_mean
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
