import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Deficit
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.MaskedGenerator

/-! # The antipodal deficit tested on one computational sheet -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open SpinPackets AntipodalError
open private embed_add from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Deficit
noncomputable section
variable {n : ℕ}

/-- If the global evolution avoids the antipode of a supported unitary,
each active compression avoids the same antipode up to its leakage. -/
theorem sheet_floor (u : PathShell n) (S : Finset (Fin (n+2))) (t : ℝ)
    (Y : unitary (Matrix (S→Bool) (S→Bool) ℂ)) (b : Fin (n+2)→Bool) :
    let U := unitaryEvolution (pathHamiltonian u) t
    let B := unitaryEvolution (compressed S b (pathHamiltonian u)) t
    let A := liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S Y.val
    deficit U A ≤ |t| *(sqrt 21*‖incidentShell u Sᶜ‖)+deficit B Y.val := by
  intro U B A
  let P := sheetProjection Sᶜ b
  let Z := liftLocalMatrix (A:=fun _ : Fin (n+2) => Bool) S B
  let Φ := Matrix.toEuclideanCLM (n:=Fin (n+2)→Bool) (𝕜:=ℂ)
  let ψ := Matrix.toEuclideanCLM (n:=S→Bool) (𝕜:=ℂ)
  let L := |t| *(sqrt 21*‖incidentShell u Sᶜ‖)
  have ht : ‖U*P-P*Z‖≤L := packet_transport u S b t
  have hU := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have hA : A∈unitary _ := by
    let e := configurationSplitEquiv (fun _ : Fin (n+2) => Bool) S
    let φ := Matrix.reindexAlgEquiv ℂ ℂ e
    apply Matrix.mem_unitaryGroup_iff.mpr
    apply φ.injective
    rw [map_mul,map_one,show φ (star A)=star (φ A) from rfl,
      show φ A=_ from reindex_liftLocalMatrix_eq_kronecker_one S Y.val,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ←Matrix.mul_kronecker_mul,Matrix.one_mul,show Y.val*Y.valᴴ=1 from (Unitary.mem_iff.mp Y.2).2,
      Matrix.one_kronecker_one]
  have hB := unitaryEvolution_mem_unitary
    (((isSelfAdjoint_pathHamiltonian u).isHermitian.submatrix (fill S b)).isSelfAdjoint) t
  let d := deficit U A
  have hd : 0≤d := sqrt_nonneg _
  have hd₂ : d≤2 := (sqrt_le_sqrt (sub_le_self 4 (sq_nonneg ‖U-A‖))).trans_eq (by norm_num)
  have hL : 0≤L := (norm_nonneg _).trans ht
  by_cases hs : d≤L
  · exact hs.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  apply le_add_of_sub_left_le
  apply (deficit_floor_iff B Y.val hB Y.2 (sub_nonneg.mpr (le_of_not_ge hs))
    ((sub_le_self _ hL).trans hd₂)).mpr
  intro v
  let x := embed S b v
  have hx : ‖x‖=‖v‖ := norm_embed S b v
  have hp : Φ P x=x := projection_embed S b v
  have hsum : Φ (P*Z+A) x=embed S b (ψ (B+Y.val) v) := by
    rw [map_add,_root_.add_apply,map_add,_root_.add_apply,map_mul,ContinuousLinearMap.mul_apply,
      show Φ Z x=embed S b (ψ B v) from action_embed S b B v,projection_embed,
      show Φ A x=embed S b (ψ Y.val v) from action_embed S b Y.val v,embed_add]
  have hh : Φ (U+A) x=Φ (U*P-P*Z) x+Φ (P*Z+A) x := by
    simp only [map_add,map_sub,map_mul,_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.mul_apply,hp]
    abel
  have h := (deficit_floor_iff U A hU hA hd hd₂).mp le_rfl x
  change d*‖x‖≤‖Φ (U+A) x‖ at h
  have he : ‖Φ (U*P-P*Z) x‖ ≤ L*‖v‖ :=
    ((Φ _).le_opNorm x).trans ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq (congrArg (_*·) hx))
  rw [hx,hh] at h
  have hbound := h.trans (norm_add_le ..)
  rw [hsum,norm_embed] at hbound
  change (d-L)*‖v‖≤‖ψ (B+Y.val) v‖
  linarith only [he,hbound]

#print axioms sheet_floor
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
