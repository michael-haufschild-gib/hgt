import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.LocalizedTransport
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.LocalizedTorus
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.QuantileClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.WeightedHarmonic.Anchored

/-! # Every phase from the upper median and a calibrating clock -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Interpolation CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open DiagonalSynthesis.CommutatorBounds
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- A one-fortieth squared moment and uniform one-fifth anchor at budget l
give every phase at one tenth after calibrated rounding. -/
theorem moment_clock {K d b l : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (V : unitary (Reg K)) (H : selfAdjoint (Reg K)) (E : Bits K → ℝ)
    (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) {g : ℝ} (hg : 0<g)
    (hsep : ∀ i j, i≠j → g≤|E i-E j|)
    (hsim : ∀ t : ℝ, |t|≤resolvingWindow g → HasProjectiveCircuitApproximation K (1/100000) b (unitaryEvolution H.val t))
    (hanchorAt : ∀ z, ∃ A : unitary (Reg K), A.val∈phaseCircuitMatrixImageAtMost K l ∧
      ‖projectiveSpectralMatrix e V z-A.val‖≤1/5)
    (hcap : ∀ y, Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l) ≤ 1/5)
    (hμ : (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l))^2) ≤ 1/40) :
    ∀ z, HasProjectiveCircuitApproximation K (1/10) (localizedBudget K (b+(l+l)+b))
      (projectiveSpectralMatrix e V z) := by
  intro z
  let T := resolvingWindow g
  let U := projectiveSpectralUnitary e V z
  let L := b+(l+l)+b
  obtain ⟨anchor,ha,hclose⟩ := hanchorAt z
  have hT : 0<T := by dsimp only [T,resolvingWindow]; positivity
  have hsmall : T⁻¹*(Real.sqrt packConstant/g)≤1/100000 := by
    rw [inv_mul_eq_div,div_le_iff₀ hT]
    dsimp only [T,resolvingWindow]
    field_simp [hg.ne']
    linarith
  obtain ⟨Y,hY,hwin⟩ := moment_torus e V E hg hT hsep z (by norm_num : (0:ℝ)<1/100000) hcap hμ
  obtain ⟨Z,hZ,hnear⟩ := localized_circuit_hull e V H E hH z hT.le hsim hY (by norm_num : (0:ℝ)<1/100000)
  have hd : ‖Z-U.val‖<51/1000 := by
    rw [norm_sub_rev]
    have ht := norm_sub_le_norm_sub_add_norm_sub U.val (laboratoryWindow V E T Y) Z
    change ‖U.val-laboratoryWindow V E T Y‖<_ at hwin
    linarith only [ht,hsmall,hwin,hnear]
  have hanchor : anchor.val∈phaseCircuitMatrixImageAtMost K L := by
    obtain ⟨w,hw,C,hc,hh⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp ha
    exact mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨w,hw,C,hc.trans (by dsimp only [L]; omega),hh⟩
  exact round_localized_hull hK U anchor hanchor hclose (by norm_num) hZ hd

/-- The upper median and the cost of simulating a separated clock in
the same energy basis bound every phase at the original tolerance. -/
theorem median_clock {K d b : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (V : unitary (Reg K)) (H : selfAdjoint (Reg K)) (E : Bits K → ℝ)
    (hH : H.val=inBasis V (diagonal fun i => (E i:ℂ))) {g : ℝ} (hg : 0<g)
    (hsep : ∀ i j, i≠j → g≤|E i-E j|)
    (hsim : ∀ t : ℝ, |t|≤resolvingWindow g → HasProjectiveCircuitApproximation K (1/100000) b (unitaryEvolution H.val t)) :
    let s := upperMedian hK e V
    let l := s+s
    ∀ z, HasProjectiveCircuitApproximation K (1/10) (localizedBudget K (b+(l+l)+b))
      (projectiveSpectralMatrix e V z) := by
  intro s l
  exact moment_clock hK e V H E hH hg hsep hsim (majority_anchor e V (upperMedian_spec hK e V))
    (median_errors hK e V).1 (median_errors hK e V).2

#print axioms median_clock
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
