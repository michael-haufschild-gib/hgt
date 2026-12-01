import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance
import GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitInversion.BudgetDistance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ArcLaw

/-! # A forward relative-phase box implies a physical scalar fit -/

open Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open SharpOccupation
noncomputable section

/-- Positively oriented energy turns in one forward box imply a physical
fit up to scalar. Inverting the scalar fit changes the sign of time. -/
theorem visit_of_forward_box {N : ℕ} (H : selfAdjoint (Register N)) (j : Fin N → Bool)
    (t ε : ℝ) (hε : 0<ε) (hs : ε<Real.sqrt 2)
    (hb : ∀ z : {p // p≠j}, finiteClockPhasePoint (projectiveFrequency H.2.isHermitian.eigenvalues j) t z∈
       forwardUnitArc (physicalArc ε)) : t∈visitSet H 0 ε := by
  let E := H.2.isHermitian.eigenvalues
  let θ (i) := t*E i
  let r : Icc (0:ℝ) (1/2) := ⟨physicalArc ε,Ioo_subset_Icc_self (physicalArc_spec hε hs).1⟩
  have hA : (fun i => ((θ i/(2*Real.pi):ℝ):UnitAddCircle))∈enclosingUnitArc r := by
    apply mem_iUnion.mpr
    refine ⟨j,fun z hz => ?_⟩
    change ((θ z/(2*Real.pi):ℝ):UnitAddCircle)-((θ j/(2*Real.pi):ℝ):UnitAddCircle)∈forwardUnitArc r
    rw [←AddCircle.coe_sub,←sub_div,show θ z-θ j=t*(E z-E j) by dsimp [θ]; ring]
    exact hb ⟨z,hz⟩
  have hbound := (mem_enclosingUnitArc_iff_spectralEnclosingArcLength θ r).mp hA
  have hrad : 2*Real.pi*r.val=4*Real.arcsin (ε/2) := by
    dsimp only [r,physicalArc]
    field_simp [Real.pi_ne_zero]
    ring
  have hε' : ε≤2 := hs.le.trans (by norm_num)
  have hfit := (zeroGateApproximation_iff_enclosingArc H (-t) ⟨ε,hε.le,hε'⟩).mpr (by
    change spectralEnclosingArcLength (fun i => -(-t*E i))≤_
    simpa only [neg_mul,neg_neg,θ] using hbound.trans_eq hrad)
  apply (hasProjectiveCircuitApproximation_iff_infDist ..).mpr
  change orbitCircuitDistance H 0 t≤ε
  rw [←orbitCircuitDistance_neg_time H 0 t]
  exact (hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit

#print axioms visit_of_forward_box
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
