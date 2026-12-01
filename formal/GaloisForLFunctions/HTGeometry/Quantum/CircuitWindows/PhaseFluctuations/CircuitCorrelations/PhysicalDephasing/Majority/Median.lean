import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.HalfOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.MeasuredBudgets

/-! # Mean squared circuit error at twice the physical upper median -/

open Matrix Set MeasureTheory Metric
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
variable {K d : ℕ}
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

private theorem majority_exists (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    ∃ s : ℕ, 1/2<volume.real (projectiveContinuousCircuitCaptureTarget e V s (1/10)) :=
  ⟨_,(by norm_num : (1/2:ℝ)<99999/100000).trans_le (phaseQuantile_spec hK e V)⟩

/-- Least gate budget covering strictly more than half the independent phases. -/
def upperMedian (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :=
  Nat.find (majority_exists hK e V)

theorem upperMedian_spec (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    1/2<volume.real (projectiveContinuousCircuitCaptureTarget e V (upperMedian hK e V) (1/10)) :=
  Nat.find_spec (majority_exists hK e V)

theorem upperMedian_min (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) {j : ℕ}
    (hj : j < upperMedian hK e V) :
    volume.real (projectiveContinuousCircuitCaptureTarget e V j (1/10))≤1/2 :=
  le_of_not_gt (Nat.find_min (majority_exists hK e V) hj)

/-- The doubled budget fits every phase at one fifth, and over half at
one tenth. Its squared mean error is at most one fortieth. -/
theorem median_errors (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) :
    let s := upperMedian hK e V
    let D := projectiveSpectralMatrix e V
    let f y := infDist (D y) (phaseCircuitMatrixImageAtMost K (s+s))
    (∀ y, f y≤1/5) ∧ (∫ y, f y^2)≤1/40 := by
  intro s D f
  let A := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have hA : MeasurableSet A := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  have hp : 1/2<volume.real A := upperMedian_spec hK e V
  have hc : Continuous f := (Metric.continuous_infDist_pt _).comp (continuous_projectiveSpectralMatrix e V)
  have hcap (y) : f y≤1/5 := by
    obtain ⟨B,hB,he⟩ := majority_anchor e V hp y
    exact (infDist_le_dist_of_mem hB).trans (by simpa only [dist_eq_norm] using he)
  have hgood (y) (hy : y∈A) : f y≤1/10 := by
    obtain ⟨z,hz,C,hC,hh⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hy
    apply (hasProjectiveCircuitApproximation_iff_infDist ..).mp
    exact ⟨z,hz,C,hC.trans (by omega),hh⟩
  let b := Aᶜ.indicator fun _ => (3/100:ℝ)
  have hb : Integrable b volume := (integrable_const _).indicator hA.compl
  have hbound (y) : f y^2≤1/100+b y := by
    have hnon : 0≤f y := infDist_nonneg
    by_cases hy : y∈A
    · rw [show b y=0 from indicator_of_notMem (show y∉Aᶜ from fun h => h hy) _,add_zero]
      exact (pow_le_pow_left₀ hnon (hgood y hy) 2).trans_eq (by norm_num)
    · rw [show b y=3/100 from indicator_of_mem hy _]
      exact (pow_le_pow_left₀ hnon (hcap y) 2).trans_eq (by norm_num)
  have hi := integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const (1/100:ℝ)).add hb) hbound
  change (∫ y, f y^2)≤∫ y, 1/100+b y at hi
  rw [integral_add (integrable_const _) hb,integral_const,probReal_univ,one_smul,
    show (∫ y, b y)=volume.real Aᶜ*(3/100) by
      rw [show (∫ y, b y)=∫ _y in Aᶜ, (3/100:ℝ) from integral_indicator hA.compl,setIntegral_const,smul_eq_mul],
    measureReal_compl hA,probReal_univ] at hi
  exact ⟨hcap,by linarith only [hp,hi]⟩

#print axioms median_errors
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
