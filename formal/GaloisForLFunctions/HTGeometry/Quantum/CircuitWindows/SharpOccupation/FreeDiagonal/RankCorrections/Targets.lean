import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.PhysicalCover
import GaloisForLFunctions.HTGeometry.MatrixRankSubadditive

/-! # Closed outer tubes for low-rank perturbations of circuit layers -/

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- A free diagonal circuit layer with an arbitrary rank-l perturbation of bounded norm. -/
def targets (K r s l : ℕ) : Set (Reg K) :=
  {X | ∃ M∈layerTargets K r s, ∃ R : Reg K, R.rank≤l ∧ ‖R‖≤4 ∧ X=M+R}

theorem mem_targets {K r s l : ℕ} {M : Reg K} (hM : M∈layerTargets K r s) :
    M∈targets K r s l := ⟨M,hM,0,by simp,by simp,(add_zero _).symm⟩

private theorem phase_target {K r s l : ℕ} {X : Reg K} (hX : X∈targets K r s l) (c : ℂ) (hc : ‖c‖=1) :
    c • X∈targets K r s l := by
  obtain ⟨M,hM,R,hr,hn,rfl⟩ := hX
  exact ⟨c • M,phase_closed_target hM c hc,c • R,(rank_smul_le c R).trans hr,
    by rwa [norm_smul,hc,one_mul],smul_add ..⟩

/-- Global phase leaves the distance to the corrected circuit family unchanged. -/
theorem phase_distance {K r s l : ℕ} (X : Reg K) (c : ℂ) (hc : ‖c‖=1) :
    infDist (c • X) (targets K r s l)=infDist X (targets K r s l) := by
  have ne : (targets K r s l).Nonempty := (targets_nonempty K r s).mono fun _ h => mem_targets h
  have go (Y : Reg K) (q : ℂ) (hq : ‖q‖=1) : infDist (q • Y) (targets K r s l) ≤ infDist Y (targets K r s l) := by
    apply (le_infDist ne).mpr
    intro Z hZ
    have hh := infDist_le_dist_of_mem (x:=q • Y) (phase_target hZ q hq)
    simpa only [dist_eq_norm,←smul_sub,norm_smul,hq,one_mul] using hh
  have hn : c≠0 := fun h => by simp [h] at hc
  refine le_antisymm (go X c hc) ?_
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using go (c • X) c⁻¹ (by rw [norm_inv,hc,inv_one])

def tube {K d : ℕ} (e : Bits K≃Fin (d+1)) (V : unitary (Reg K)) (r s l : ℕ) (ε : ℝ) :=
  {z : UnitAddTorus (Fin d) | infDist (projectiveSpectralMatrix e V z) (targets K r s l)≤ε}

theorem closed_rank_tube {K d : ℕ} (e : Bits K≃Fin (d+1)) (V : unitary (Reg K)) (r s l : ℕ) (ε : ℝ) :
    IsClosed (tube e V r s l ε) :=
  isClosed_le ((continuous_infDist_pt _).comp (continuous_projectiveSpectralMatrix e V)) continuous_const

/-- A positive tolerance enlargement converts every point of the closed
tube to an actual corrected fit in the absolute-phase coordinates. -/
theorem absolute_fit {K d r s l : ℕ} (e : Bits K≃Fin (d+1)) (V : unitary (Reg K))
    {ε E : ℝ} (he : ε<E) (z : UnitAddTorus (Bits K)) (hz : UnitaryBalls.anchorMap e z∈tube e V r s l ε) :
    ∃ M∈layerTargets K r s, ∃ R : Reg K, R.rank≤l ∧ ‖R‖≤4 ∧
      ‖V.val*UnitaryBalls.packet z*star V.val-M-R‖≤E := by
  have ne : (targets K r s l).Nonempty := (targets_nonempty K r s).mono fun _ h => mem_targets h
  have hh : infDist (V.val*UnitaryBalls.packet z*star V.val) (targets K r s l)<E := by
    rw [UnitaryBalls.absolute_packet,phase_distance _ _ (Circle.norm_coe _)]
    exact lt_of_le_of_lt hz he
  obtain ⟨Y,hY,hfit⟩ := (infDist_lt_iff ne).mp hh
  obtain ⟨M,hM,R,hr,hn,rfl⟩ := hY
  exact ⟨M,hM,R,hr,hn,by simpa only [dist_eq_norm,sub_add_eq_sub_sub] using hfit.le⟩

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
