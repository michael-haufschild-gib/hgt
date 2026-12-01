import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.ConvexTargets
import GaloisForLFunctions.HTGeometry.TorusCoveringNumbers

/-! # One common commutator bound on the entire physical phase torus -/

open Matrix Filter MeasureTheory Set Metric Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
private abbrev Grid (d q : ℕ) := Fin d → ZMod (q+1)

private def embed (d q : ℕ) : Grid d q →+ Tor d where
  toFun x i := ZMod.toAddCircle (x i)
  map_zero' := funext fun _ => map_zero ZMod.toAddCircle
  map_add' x y := funext fun i => map_add ZMod.toAddCircle (x i) (y i)

private theorem grid_approx {d : ℕ} (z : Tor d) :
    ∃ x : ∀ q, Grid d q, Tendsto (fun q => embed d q (x q)) atTop (𝓝 z) := by
  choose j hj using fun (q : ℕ) (i : Fin d) => exists_circleGrid_close (q+1) (Nat.succ_pos q) (z i)
  let x (q : ℕ) (i : Fin d) : ZMod (q+1) := ((j q i).val:ℕ)
  refine ⟨x,tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  intro q
  change dist (ZMod.toAddCircle ((j q i).val:ZMod (q+1))) (z i)≤_
  rw [dist_comm,ZMod.toAddCircle_natCast]
  apply (hj q i).trans
  rw [Nat.cast_add,Nat.cast_one]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) q])

/-- For every fixed laboratory energy basis and budget, one contraction
controls the first-order error at all phases. The residual lies within
twice the Haar mean squared error of the convex hull of actual circuits
with at most twice the gate budget. -/
theorem all_phase_correlations {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitary (Reg K)) (s : ℕ) :
    let D := projectiveSpectralMatrix e V
    let B := phaseCircuitMatrixImageAtMost K s
    ∃ T : Reg K, ‖T‖≤1 ∧ ∀ z : Tor d,
      Metric.infDist (D z+(T*D z-D z*T)) (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))
        ≤2*(∫ y, (Metric.infDist (D y) B)^2) := by
  intro D B
  choose T hT hgrid using fun q : ℕ => grid_convex_target (embed d q) e V s
  have hball (q : ℕ) : T q∈closedBall (0:Reg K) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hT q
  obtain ⟨S,hS,φ,hφ,hlim⟩ := (isCompact_closedBall (0:Reg K) 1).tendsto_subseq hball
  refine ⟨S,by simpa only [mem_closedBall,dist_zero_right] using hS,fun z => ?_⟩
  obtain ⟨x,hx⟩ := grid_approx z
  let M (i : ℕ) := D (embed d (φ i) (x (φ i)))
  have hM : Tendsto M atTop (𝓝 (D z)) :=
    (continuous_projectiveSpectralMatrix e V).continuousAt.tendsto.comp (hx.comp hφ.tendsto_atTop)
  have hh := (Metric.continuous_infDist_pt (convexHull ℝ (phaseCircuitMatrixImageAtMost K (s+s)))).continuousAt.tendsto.comp
    (hM.add ((hlim.mul hM).sub (hM.mul hlim)))
  exact le_of_tendsto hh (.of_forall fun i => hgrid (φ i) (x (φ i)))

#print axioms all_phase_correlations
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
