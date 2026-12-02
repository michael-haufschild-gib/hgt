import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.FrameMesh
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.Targets

/-! # Circuit nets for a corrected layer in a physical energy basis -/

open Matrix Finset Set MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

private theorem undo_conjugation {K : ℕ} (V : unitary (Reg K)) (R : Reg K) :
    V.val*(star V.val*R*V.val)*star V.val=R := by
  simp only [mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul,mul_one]

private theorem unframe {K : ℕ} (V C D : unitary (Reg K)) (w : Bits K→ℂ) :
    V.val*((V⁻¹*C).val*diagonal w*star (V⁻¹*D).val)*star V.val=C.val*diagonal w*star D.val := by
  change V.val*((star V.val*C.val)*diagonal w*star (star V.val*D.val))*star V.val=_
  rw [star_mul,star_star]
  simp only [mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul,mul_one]

/-- Transport both the fit and the rank error into the energy basis. -/
private theorem framed_fit {K : ℕ} (V C D : unitary (Reg K)) (w : Bits K→ℂ)
    (X M R : Reg K) {l : ℕ} {E : ℝ} (hM : M=C.val*diagonal w*star D.val)
    (hr : R.rank≤l) (hn : ‖R‖≤4) (he : ‖V.val*X*star V.val-M-R‖≤E) :
    ∃ Q : Reg K, Q.rank≤l ∧ ‖Q‖≤4 ∧ ‖X-(V⁻¹*C).val*diagonal w*star (V⁻¹*D).val-Q‖≤E := by
  let Q := star V.val*R*V.val
  have hq : Q.rank≤l := (rank_mul_le_left (star V.val*R) V.val).trans
    ((rank_mul_le_right (star V.val) R).trans hr)
  refine ⟨Q,hq,?_,?_⟩
  · dsimp only [Q]
    rwa [CStarRing.norm_mul_mem_unitary _ V.2,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)]
  · rw [←l2_opNorm_unitary_conj_eq V.2,mul_sub,mul_sub,sub_mul,sub_mul,
      undo_conjugation V R,unframe V C D w,←hM]
    exact he

/-- The same physical net covers each frame. The low-rank correction is
transported into the energy basis without discretizing its eigenvectors. -/
theorem circuit_mesh {K d j r s l : ℕ} (hK : 2≤K) (e : Bits K≃Fin (d+1)) (V : unitary (Reg K))
    (hrj : r+K≤j) (hsj : s+K≤j) {a η ε E : ℝ} (hη : 0<η) (hE : ε<E)
    (hb : ∀ C : TwoQubitCircuit K, C.gateCount≤r → ∀ B i k,
      ‖((V⁻¹*(C.eval*basisUnitary B)).val) i k‖≤a) :
    ∃ F : Finset (unitary (Reg K)), (F.card:ℝ)≤((j:ℝ)+1)*((((K:ℝ)+1)^2)*(1+4*(j:ℝ)/η)^32)^j ∧
      volume.real (tube e V r s l ε)≤volume.real (meshTarget F F l a η E) := by
  classical
  obtain ⟨G,hG,hcard⟩ := exists_budget_net K j η hη
  let F := G.image (fun X => V⁻¹*X)
  refine ⟨F,((Nat.cast_le (α:=ℝ)).mpr card_image_le).trans hcard,?_⟩
  have near (C : TwoQubitCircuit K) (hC : C.gateCount≤j) :
      ∃ X∈F, ‖(V⁻¹*C.eval).val-X.val‖≤η := by
    obtain ⟨W,hW,hh⟩ := hG C hC
    refine ⟨V⁻¹*W,mem_image_of_mem _ hW,?_⟩
    change ‖(V⁻¹).val*C.eval.val-(V⁻¹).val*W.val‖≤η
    rwa [←mul_sub,CStarRing.norm_mem_unitary_mul _ (V⁻¹).2]
  rw [←(UnitaryBalls.anchor_preserving e).measureReal_preimage (closed_rank_tube e V r s l ε).measurableSet.nullMeasurableSet]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  obtain ⟨M,hM,R,hR,hN,hfit⟩ := absolute_fit e V hE z hz
  obtain ⟨C,D,w,hC,hD,hw,hb',hmat⟩ := target_reduction hK V hb hM
  obtain ⟨Q,hQ,hN',he⟩ := framed_fit V C.eval D.eval w (UnitaryBalls.packet z) M R hmat hR hN hfit
  exact ⟨V⁻¹*C.eval,V⁻¹*D.eval,w,hw,hb',near C (hC.trans hrj),near D (hD.trans hsj),Q,hQ,hN',he⟩

end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
