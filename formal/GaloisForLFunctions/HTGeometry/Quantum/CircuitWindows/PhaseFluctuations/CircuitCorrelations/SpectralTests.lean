import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
import GaloisForLFunctions.HTGeometry.UniformProjectiveContinuousCircuitFirstReturnLaw

/-! # Circuit occupation tested by a single spectral observable at the worst phase -/

open Matrix MeasureTheory Set Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {K d : ℕ}

private theorem mean_square_le (D : Tor d → unitary (Reg K)) (hD : Continuous (fun y => (D y).val))
    (s : ℕ) (ε : ℝ) :
    let f y := Metric.infDist (D y).val (phaseCircuitMatrixImageAtMost K s)
    (∫ y, f y^2)≤ε^2+4*volume.real {y | ε<f y} := by
  intro f
  let S := {y | ε<f y}
  have hc : Continuous f := (Metric.continuous_infDist_pt _).comp hD
  have hS : MeasurableSet S := (isOpen_lt continuous_const hc).measurableSet
  let b := S.indicator fun _ => (4:ℝ)
  have hb : Integrable b volume := (integrable_const _).indicator hS
  have hl (y : Tor d) : f y^2≤ε^2+b y := by
    have hn : 0≤f y := Metric.infDist_nonneg
    by_cases hy : y∈S
    · have hcap : f y≤2 := calc
        _ ≤ dist (D y).val 1 := Metric.infDist_le_dist_of_mem (one_mem_phaseCircuitMatrixImageAtMost K s)
        _ ≤ 2 := by
          rw [dist_eq_norm]
          simpa only [CStarRing.norm_coe_unitary,norm_one,one_add_one_eq_two] using
            norm_sub_le (D y).val (1:Reg K)
      rw [show b y=4 from indicator_of_mem hy _]
      nlinarith only [sq_nonneg ε,mul_nonneg (sub_nonneg.mpr hcap) (by linarith only [hn] : 0≤2+f y)]
    · rw [show b y=0 from indicator_of_notMem hy _,add_zero]
      exact pow_le_pow_left₀ hn (le_of_not_gt hy) 2
  have hi := integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const (ε^2)).add hb) hl
  change (∫ y, f y^2) ≤ ∫ y, ε^2+b y at hi
  rw [integral_add (integrable_const _) hb,integral_const,probReal_univ,one_smul,
    show (∫ y, b y)=volume.real S*4 by rw [show (∫ y, b y)=∫ y in S, (4:ℝ) from integral_indicator hS,
      setIntegral_const,smul_eq_mul],mul_comm (volume.real S)] at hi
  exact hi

/-- A real spectral reading that kills commutators with the chosen phase
has the same value before and after the common first-order correction.
One actual doubled-budget circuit attains its Haar-error bound. -/
theorem circuit_spectral_test (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitary (Reg K))
    (s : ℕ) (ε : ℝ) (z : Tor d) (L : Reg K →L[ℝ] ℝ)
    (hc : ∀ T : Reg K, L (T*projectiveSpectralMatrix e V z-projectiveSpectralMatrix e V z*T)=0) :
    let D := projectiveSpectralMatrix e V
    let p := volume.real {y | ε<Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s)}
    ∃ W∈phaseCircuitMatrixImageAtMost K (s+s), L (D z)≤L W+‖L‖*(2*ε^2+8*p) := by
  intro D p
  let B := phaseCircuitMatrixImageAtMost K (s+s)
  have hB : B.Nonempty := phaseCircuitMatrixImageAtMost_nonempty K _
  obtain ⟨W,hW,hw⟩ := (isCompact_phaseCircuitMatrixImageAtMost K (s+s)).exists_isMaxOn hB L.continuous.continuousOn
  refine ⟨W,hW,?_⟩
  obtain ⟨T,_,hT⟩ := all_phase_correlations e V s
  let M := D z+(T*D z-D z*T)
  obtain ⟨Y,hY,hy⟩ := Metric.exists_mem_closure_infDist_eq_dist
    (hB.mono (subset_convexHull ℝ B)) M
  have hhalf : closure (convexHull ℝ B) ⊆ {X | L X≤L W} :=
    closure_minimal (convexHull_min (fun x hx => isMaxOn_iff.mp hw x hx)
      (convex_halfSpace_le L.toLinearMap.isLinear _)) (isClosed_le L.continuous continuous_const)
  have hnear := mean_square_le (projectiveSpectralUnitary e V) (continuous_projectiveSpectralMatrix e V) s ε
  change (∫ y, (Metric.infDist (D y) (phaseCircuitMatrixImageAtMost K s))^2) ≤ ε^2+4*p at hnear
  have hd : ‖M-Y‖≤2*ε^2+8*p := calc
    _ = Metric.infDist M (convexHull ℝ B) := by rw [hy,dist_eq_norm]
    _ ≤ _ := (hT z).trans ((mul_le_mul_of_nonneg_left hnear zero_le_two).trans_eq (by ring))
  have hv := (le_abs_self (L (M-Y))).trans (L.le_opNorm (M-Y))
  rw [map_sub,show L M=L (D z) by rw [show M=D z+(T*D z-D z*T) from rfl,map_add,hc,add_zero]] at hv
  have hYW : L Y ≤ L W := hhalf hY
  exact (sub_le_iff_le_add'.mp (hv.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg L)))).trans
    (add_le_add hYW le_rfl)

#print axioms circuit_spectral_test
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
