import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.Median
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean

/-! # Calibration using only circuit products close to the target phase -/

open Matrix Finset Set MeasureTheory Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Sampling CircuitSynthesis.PauliAverages.Interpolation
open private product_mem mean_mem from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
open private back diagonal_error hull_contractive from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.CircuitMean
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Bounded circuits whose phased matrices lie in the stated ball about U. -/
def nearCircuits (K s : ℕ) (U : Reg K) (h : ℝ) :=
  phaseCircuitMatrixImageAtMost K s ∩ closedBall U h

private theorem dephase_residual {K d s : ℕ} (e : Bits K ≃ Fin (d+1))
    (V : unitary (Reg K)) (E : Bits K → ℝ) {g T : ℝ} (hg : 0<g) (hT : 0<T)
    (hsep : ∀ i j, i≠j → g≤|E i-E j|) (z : Tor d) (A Y : Reg K) (hY : Y∈convexHull ℝ (phaseCircuitMatrixImageAtMost K s))
    {b : ℝ} (he : let D := projectiveSpectralMatrix e V z; ‖Y-D-(A*D-D*A)‖≤b) :
    ‖projectiveSpectralMatrix e V z-laboratoryWindow V E T Y‖≤b+T⁻¹*(Real.sqrt packConstant/g) := by
  let D := projectiveSpectralMatrix e V z
  let p (i : Bits K) := fourier 1 (RHTower.zeroAnchoredPhase d z (e i))
  let B := inBasis V⁻¹ A
  let Z := inBasis V⁻¹ Y
  have hd : inBasis V⁻¹ D=diagonal p := back V _
  have hnear : ‖inBasis V⁻¹ (D+(A*D-D*A)-Y)‖≤b := by
    rw [inBasis,l2_opNorm_unitary_conj_eq (V⁻¹).2,norm_sub_rev,sub_add_eq_sub_sub]
    exact he
  have hadd (L M : Reg K) : inBasis V⁻¹ (L+M)=inBasis V⁻¹ L+inBasis V⁻¹ M := by
    simp only [inBasis,mul_add,add_mul]
  rw [←inBasis_sub,hadd,←inBasis_sub,←inBasis_mul,←inBasis_mul,hd] at hnear
  have hdiag := (diagonal_error p B Z).trans hnear
  have hZ : ‖Z‖≤1 := by
    change ‖(V⁻¹).val*Y*star (V⁻¹).val‖≤1
    rw [l2_opNorm_unitary_conj_eq (V⁻¹).2]
    exact hull_contractive hY
  have hw := (window_off_diagonal E hT hg hsep Z).trans (mul_le_of_le_one_right (by positivity) hZ)
  rw [norm_sub_rev] at hw
  change ‖inBasis V (diagonal p)-inBasis V (window E T Z)‖≤_
  rw [inBasis_sub,inBasis,l2_opNorm_unitary_conj_eq V.2]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (diagonal fun i => Z i i) _).trans (add_le_add hdiag hw)

/-- A one-fifth uniform anchor and one-fortieth squared moment localize the
translated product correlation at any gate budget. -/
theorem moment_grid {X : Type*} [Fintype X] [AddGroup X] {K d l : ℕ}
    (f : X →+ Tor d) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (E : Bits K → ℝ)
    {g T : ℝ} (hg : 0<g) (hT : 0<T) (hsep : ∀ i j, i≠j → g≤|E i-E j|) (z : X)
    (hcap : ∀ y, Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l) ≤ 1/5)
    (hμ : (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l))^2) ≤ 1/40) :
    let U := projectiveSpectralMatrix e V (f z)
    ∃ Y∈convexHull ℝ (nearCircuits K (l+l) U (2/5)),
      ‖U-laboratoryWindow V E T Y‖≤1/20+T⁻¹*(Real.sqrt packConstant/g) := by
  intro U
  let D := projectiveSpectralMatrix e V
  obtain ⟨a,A,hA,_,hcorr⟩ := haar_phase_correlations f e V l
  let P (x : X) := (A (z+x)).val*star (A x).val
  have hnear (x) : ‖D (a+f x)-(A x).val‖≤1/5 := (hA x).2.trans_le (hcap _)
  have hprod (x) : P x∈nearCircuits K (l+l) U (2/5) := by
    refine ⟨product_mem (hA (z+x)).1 (hA x).1,?_⟩
    rw [mem_closedBall,dist_eq_norm]
    have hU : U*D (a+f x)=D (a+f (z+x)) := by
      change projectiveSpectralMatrix e V _*projectiveSpectralMatrix e V _=_
      rw [phase_mul,map_add]
      congr 1
      abel
    have hmul : (P x-U)*(A x).val=((A (z+x)).val-D (a+f (z+x)))+U*(D (a+f x)-(A x).val) := by
      simp only [P,sub_mul,mul_sub,mul_assoc,(Unitary.mem_iff.mp (A x).2).1,mul_one,hU]
      abel
    rw [←CStarRing.norm_mul_mem_unitary (P x-U) (A x).2,hmul]
    apply (norm_add_le _ _).trans
    rw [norm_sub_rev,CStarRing.norm_mem_unitary_mul _ (show U∈unitary (Reg K) from (projectiveSpectralUnitary e V (f z)).2)]
    linarith only [hnear (z+x),hnear x]
  let Y := matrixMean P
  have hY : Y∈convexHull ℝ (nearCircuits K (l+l) U (2/5)) := mean_mem P _ hprod
  refine ⟨Y,hY,?_⟩
  have hh := dephase_residual e V E hg hT hsep (f z) _ Y
    (convexHull_mono inter_subset_left hY) (hcorr z)
  have hc : 2*(∫ y, (infDist (D y) (phaseCircuitMatrixImageAtMost K l))^2)≤1/20 :=
    (mul_le_mul_of_nonneg_left hμ (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  exact hh.trans (add_le_add hc le_rfl)

/-- Every product in the translated-grid correlation has the same local
support in the operator ball. Symmetric averaging calibrates its mean. -/
theorem median_grid {X : Type*} [Fintype X] [AddGroup X] {K d : ℕ} (hK : 2≤K)
    (f : X →+ Tor d) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K)) (E : Bits K → ℝ)
    {g T : ℝ} (hg : 0<g) (hT : 0<T) (hsep : ∀ i j, i≠j → g≤|E i-E j|) (z : X) :
    let s := upperMedian hK e V
    let l := s+s
    let U := projectiveSpectralMatrix e V (f z)
    ∃ Y∈convexHull ℝ (nearCircuits K (l+l) U (2/5)),
      ‖U-laboratoryWindow V E T Y‖≤1/20+T⁻¹*(Real.sqrt packConstant/g) := by
  intro s l
  exact moment_grid f e V E hg hT hsep z (median_errors hK e V).1 (median_errors hK e V).2

#print axioms median_grid
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
