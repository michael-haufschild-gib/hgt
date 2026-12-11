import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.LocalizedGrid

/-! # Target-localized calibration over the continuous phase torus -/

open Matrix Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open private embed grid_approx from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhaseTorus
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- Finite-grid moment bounds pass to every torus target by approximating its
displacement. -/
theorem moment_torus {K d l : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (E : Bits K → ℝ) {g T : ℝ} (hg : 0<g) (hT : 0<T) (hsep : ∀ i j, i≠j → g≤|E i-E j|)
    (z : Fin d → UnitAddCircle) {δ : ℝ} (hδ : 0<δ)
    (hcap : ∀ y, Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l) ≤ 1/5)
    (hμ : (∫ y, (Metric.infDist (projectiveSpectralMatrix e V y) (phaseCircuitMatrixImageAtMost K l))^2) ≤ 1/40) :
    let U := projectiveSpectralMatrix e V z
    ∃ Y∈convexHull ℝ (nearCircuits K (l+l) U (2/5+δ)),
      ‖U-laboratoryWindow V E T Y‖<1/20+T⁻¹*(Real.sqrt packConstant/g)+δ := by
  intro U
  obtain ⟨x,hx⟩ := grid_approx z
  have hl := (continuous_projectiveSpectralMatrix e V).continuousAt.tendsto.comp hx
  obtain ⟨q,hq⟩ := ((Metric.tendsto_nhds.mp hl) δ hδ).exists
  let D := projectiveSpectralMatrix e V (embed d q (x q))
  change dist D U<δ at hq
  obtain ⟨Y,hY,hw⟩ := moment_grid (embed d q) e V E hg hT hsep (x q) hcap hμ
  have hsub : nearCircuits K (l+l) D (2/5) ⊆ nearCircuits K (l+l) U (2/5+δ) := by
    intro B hB
    refine ⟨hB.1,mem_closedBall.mpr ?_⟩
    exact (dist_triangle B D U).trans (add_le_add (mem_closedBall.mp hB.2) hq.le)
  refine ⟨Y,convexHull_mono hsub hY,?_⟩
  have hdist : ‖U-D‖<δ := by simpa only [dist_eq_norm,norm_sub_rev U D] using hq
  have hh := norm_sub_le_norm_sub_add_norm_sub U D (laboratoryWindow V E T Y)
  change ‖D-laboratoryWindow V E T Y‖≤_ at hw
  linarith only [hh,hw,hdist]

/-- Rational grid displacements approximate an arbitrary target phase.
Both the support radius and the mean error pay only the grid mesh. -/
theorem median_torus {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (E : Bits K → ℝ) {g T : ℝ} (hg : 0<g) (hT : 0<T) (hsep : ∀ i j, i≠j → g≤|E i-E j|)
    (z : Fin d → UnitAddCircle) {δ : ℝ} (hδ : 0<δ) :
    let s := upperMedian hK e V
    let l := s+s
    let U := projectiveSpectralMatrix e V z
    ∃ Y∈convexHull ℝ (nearCircuits K (l+l) U (2/5+δ)),
      ‖U-laboratoryWindow V E T Y‖<1/20+T⁻¹*(Real.sqrt packConstant/g)+δ := by
  intro s l
  exact moment_torus e V E hg hT hsep z hδ (median_errors hK e V).1 (median_errors hK e V).2

#print axioms median_torus
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
