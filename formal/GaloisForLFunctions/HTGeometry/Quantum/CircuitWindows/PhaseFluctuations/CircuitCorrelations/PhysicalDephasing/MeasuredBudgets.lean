import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.HaarGateCount
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests

/-! # A fixed-tolerance phase quantile and physical-window simulation cost -/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Classical
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open private cap from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.HaarGateCount
open private mean_square_le from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.SpectralTests
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {K d : ℕ}

private theorem quantile_exists (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    ∃ s : ℕ, 99999/100000≤volume.real (projectiveContinuousCircuitCaptureTarget e V s (1/10)) := by
  let s := (4*K+1)*(2*K+2)*(2^K)^2
  have he : projectiveContinuousCircuitCaptureTarget e V s (1/10)=univ := eq_univ_of_forall fun x =>
    (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr (cap hK e V (by norm_num) x)
  refine ⟨s,?_⟩
  rw [he,probReal_univ]
  norm_num

/-- Least budget covering 99.999 percent of the torus at projective error one tenth. -/
def phaseQuantile (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :=
  Nat.find (quantile_exists hK e V)

theorem phaseQuantile_spec (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    99999/100000≤volume.real (projectiveContinuousCircuitCaptureTarget e V (phaseQuantile hK e V) (1/10)) :=
  Nat.find_spec (quantile_exists hK e V)

theorem phaseQuantile_min (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) {j : ℕ}
    (hj : j < phaseQuantile hK e V) :
    volume.real (projectiveContinuousCircuitCaptureTarget e V j (1/10))<99999/100000 :=
  lt_of_not_ge (Nat.find_min (quantile_exists hK e V) hj)

/-- At the stated quantile the mean squared error is at most
one hundredth plus the exceptional mass times the squared diameter. -/
theorem phaseQuantile_moment (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    let s := phaseQuantile hK e V
    (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K s))^2)
      ≤1/100+4/100000 := by
  intro s
  let A := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have he : {y | 1/10<Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K s)}=Aᶜ := by
    ext y
    change (1/10<Metric.infDist (projectiveSpectralMatrix e V y) _) ↔
      ¬y∈projectiveContinuousCircuitCaptureTarget e V s (1/10)
    rw [mem_projectiveContinuousCircuitCaptureTarget_iff]
    change _ ↔ ¬HasProjectiveCircuitApproximation K (1/10) s (projectiveSpectralMatrix e V y)
    rw [hasProjectiveCircuitApproximation_iff_infDist,not_le]
  have hm := mean_square_le (projectiveSpectralUnitary e V) (continuous_projectiveSpectralMatrix e V) s (1/10)
  change (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) _)^2)≤
    (1/10:ℝ)^2+4*volume.real {y | 1/10<Metric.infDist (projectiveSpectralMatrix e V y) _} at hm
  rw [he,measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet,probReal_univ] at hm
  have hq : 99999/100000≤volume.real A := phaseQuantile_spec hK e V
  linarith only [hm,hq]

private theorem drift_exists (hK : 2≤K) (H : selfAdjoint (Reg K)) (T : ℝ) :
    ∃ b : ℕ, ∀ t : ℝ, |t|≤T → HasProjectiveCircuitApproximation K (1/100000) b (unitaryEvolution H.val t) :=
  ⟨_,fun t _ => (DiagonalSynthesis.exact_evolution_gate_cap hK H t).approx (by norm_num)⟩

/-- Least common budget simulating the original evolution on [-T,T]
at fixed projective operator error one hundred-thousandth. -/
def driftCost (hK : 2≤K) (H : selfAdjoint (Reg K)) (T : ℝ) := Nat.find (drift_exists hK H T)

theorem driftCost_spec (hK : 2≤K) (H : selfAdjoint (Reg K)) (T : ℝ) :
    ∀ t : ℝ, |t|≤T → HasProjectiveCircuitApproximation K (1/100000) (driftCost hK H T)
      (unitaryEvolution H.val t) := Nat.find_spec (drift_exists hK H T)

end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
