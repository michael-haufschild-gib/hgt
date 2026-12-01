import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitHull
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.MeasuredBudgets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.HalfOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.AnchoredHull

/-! # Uniform synthesis from the phase quantile and a separated calibration spectrum -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open DiagonalSynthesis.CommutatorBounds
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Symmetric time horizon for resolving a spacing g to error one hundred-thousandth. -/
def resolvingWindow (g : ℝ) := 100000*(Real.sqrt packConstant+1)/g

/-- Gate bound after rounding a convex mean of circuits at budget l. -/
def roundedBudget (K l : ℕ) := 4*(K+1)*10000^3*((l+l)+2*K+1)+l

/-- The calibrating generator may assign arbitrary separated energies
to the target eigenbasis. Only the price of simulating its finite
window enters the bound for the original torus. -/
theorem quantile_clock {K d b : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (V : unitary (Reg K)) (H : selfAdjoint (Reg K)) (E : Bits K → ℝ)
    (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) {g : ℝ} (hg : 0<g)
    (hsep : ∀ i j, i≠j → g≤|E i-E j|)
    (hsim : ∀ t : ℝ, |t|≤resolvingWindow g → HasProjectiveCircuitApproximation K (1/100000) b (unitaryEvolution H.val t)) :
    let s := phaseQuantile hK e V
    ∀ z, HasProjectiveCircuitApproximation K (1/10) (roundedBudget K (b+(s+s)+b))
      (projectiveSpectralMatrix e V z) := by
  intro s z
  let T := resolvingWindow g
  let U := projectiveSpectralUnitary e V z
  let l := b+(s+s)+b
  have hhalf : 1/2<volume.real (projectiveContinuousCircuitCaptureTarget e V s (1/10)) :=
    (by norm_num : (1/2:ℝ)<99999/100000).trans_le (phaseQuantile_spec hK e V)
  obtain ⟨anchor,ha,hclose⟩ := majority_anchor e V hhalf z
  have hT : 0<T := by dsimp only [T,resolvingWindow]; positivity
  have hsmall : T⁻¹*(Real.sqrt packConstant/g)≤1/100000 := by
    rw [inv_mul_eq_div,div_le_iff₀ hT]
    dsimp only [T,resolvingWindow]
    field_simp [hg.ne']
    linarith
  obtain ⟨Y,hY,hwin⟩ := calibrated_phase_mean e V E hg hT hsep s z (1/100000) (by norm_num)
  obtain ⟨Z,hZ,hnear⟩ := circuit_hull_in_basis H V E hH hT.le hsim hY (δ:=1/100000) (by norm_num)
  have hd : ‖Z-U.val‖<41/2000 := by
    rw [norm_sub_rev]
    have ht := norm_sub_le_norm_sub_add_norm_sub U.val (laboratoryWindow V E T Y) Z
    have hμ := phaseQuantile_moment hK e V
    change (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K s))^2)≤_ at hμ
    change ‖U.val-laboratoryWindow V E T Y‖<_ at hwin
    linarith only [ht,hμ,hsmall,hwin,hnear]
  have hanchor : anchor.val∈phaseCircuitMatrixImageAtMost K l := by
    obtain ⟨w,hw,C,hc,hh⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp ha
    exact mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨w,hw,C,hc.trans (by dsimp only [l]; omega),hh⟩
  have hout := round_anchored_hull hK U anchor hanchor hclose hZ hd 10000 (by norm_num)
  rw [show (3/200+4*(41/2000)+30/((10000:ℕ):ℝ))=(1/10:ℝ) by norm_num] at hout
  exact hout

#print axioms quantile_clock
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
