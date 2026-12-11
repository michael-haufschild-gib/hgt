import GaloisForLFunctions.HTGeometry.ParameterCoverageBarrier
import GaloisForLFunctions.HTGeometry.PathShellPatchTransport
import GaloisForLFunctions.HTGeometry.MixedPeriodicCarrierObstruction

/-! # A common operator-norm net for evolutions with bounded integrated couplings -/
open Matrix Metric Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
noncomputable section
abbrev Reg (K : ℕ) := Matrix (Fin K→Bool) (Fin K→Bool) ℂ

/-- All physical generators, including a generator and time chosen after
seeing the target, share a net controlled by the integrated coupling length. -/
theorem generator_net (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    let m := Fintype.card (PathLabel n)
    ∃ A : Finset (Reg (n+2)), (A.card:ℝ) ≤ (1+8*B*Real.sqrt m)^m ∧
      ∀ (u : PathShell n) (t : ℝ), |t| * ‖u‖ ≤ B → ∃ X∈A,
        ‖unitaryEvolution (pathHamiltonian u) t-X‖ ≤ 1/4 := by
  intro m
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (PathLabel n)).symm
  let f (x : EuclideanSpace ℝ (Fin m)) := unitaryEvolution (pathHamiltonian (e x)) 1
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨Sum.inl (0,0)⟩
  obtain ⟨A,hA,hnum⟩ := exists_image_net_card_le hm hB (Real.sqrt_nonneg m) (by norm_num : (0:ℝ) < 1/4)
    (K:=closedBall 0 B) Subset.rfl f (by
      intro x _ y _
      rw [dist_eq_norm,←e.dist_map x y,dist_eq_norm]
      have hh := norm_unitaryEvolution_sub_le _ _ (isSelfAdjoint_pathHamiltonian (e x))
        (isSelfAdjoint_pathHamiltonian (e y)) 1
      calc
        _ ≤ ‖pathHamiltonian (e x)-pathHamiltonian (e y)‖ := by simpa only [abs_one,one_mul] using hh
        _ ≤ _ := norm_pathHamiltonianLM_sub_le (e x) (e y))
  refine ⟨A,?_,?_⟩
  · exact hnum.trans_eq (by congr 1; ring)
  · intro u t ht
    let x := e.symm (t • u)
    have hx : x∈closedBall 0 B := by
      rw [mem_closedBall,dist_zero_right]
      simpa only [x,e.symm.norm_map,norm_smul,Real.norm_eq_abs] using ht
    obtain ⟨X,hX,h⟩ := Set.mem_iUnion₂.mp (hA (Set.mem_image_of_mem f hx))
    refine ⟨X,hX,?_⟩
    have he : f x=unitaryEvolution (pathHamiltonian u) t := by
      dsimp only [f,x]
      rw [e.apply_symm_apply]
      change unitaryEvolution (pathHamiltonianLM n (t • u)) 1=_
      rw [map_smul,unitaryEvolution_smul_one]
      rfl
    rw [mem_closedBall,dist_eq_norm,he] at h
    exact h

#print axioms generator_net
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
