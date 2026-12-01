import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.LayerTargets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ProductFrames
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.AbsoluteCoordinates

/-! # Removing scalar phases from the two prepared frames -/

open Matrix Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open DiagonalSynthesis
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

private theorem frame_realizes {K s : ℕ} (hK : 2≤K) {M : Reg K} (hM : M∈frames K s) :
    Realizes (s+K) M := by
  obtain ⟨⟨X,B⟩,⟨hX,_⟩,rfl⟩ := hM
  exact Realizes.mul (mem_phaseCircuitMatrixImageAtMost_iff.mp hX) (product_frame_realizes hK B)

private theorem entry_bound {K s : ℕ} (E : unitary (Reg K)) {a : ℝ}
    (hb : ∀ C : TwoQubitCircuit K, C.gateCount ≤ s → ∀ B i j,
      ‖((E⁻¹*(C.eval*basisUnitary B)).val) i j‖≤a) {W : Reg K} (hW : W∈frames K s) (i j : Bits K) :
    ‖(star E.val*W) i j‖≤a := by
  obtain ⟨⟨X,B⟩,⟨hX,_⟩,rfl⟩ := hW
  obtain ⟨c,hc,C,hC,rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hX
  change ‖(star E.val*((c • C.eval.val)*(basisUnitary B).val)) i j‖≤a
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,norm_smul,hc,one_mul]
  exact hb C hC B i j

/-- Every target is a sandwich of two actual circuit frames with all
scalar phases incorporated into the middle diagonal. The output-frame
overlap bound survives this change of representative. -/
theorem target_reduction {K r s : ℕ} (hK : 2≤K) (E : unitary (Reg K)) {a : ℝ}
    (hb : ∀ C : TwoQubitCircuit K, C.gateCount≤r → ∀ B i j,
      ‖((E⁻¹*(C.eval*basisUnitary B)).val) i j‖≤a) {M : Reg K} (hM : M∈layerTargets K r s) :
    ∃ (C D : TwoQubitCircuit K) (v : Bits K → ℂ), C.gateCount ≤ r+K ∧ D.gateCount ≤ s+K ∧
      (∀ i, ‖v i‖=1) ∧ (∀ i j, ‖((E⁻¹*C.eval).val) i j‖≤a) ∧
      M=C.eval.val*diagonal v*star D.eval.val := by
  obtain ⟨⟨W,w,V⟩,⟨hW,_,hV⟩,rfl⟩ := hM
  have hentry := entry_bound E hb hW
  obtain ⟨c,hc,C,hC,he⟩ := frame_realizes hK hW
  obtain ⟨d,hd,D,hD,he'⟩ := frame_realizes hK hV
  let v (i : Bits K) := (c*star d)*(w i:ℂ)
  refine ⟨C,D,v,hC,hD,fun i => ?_,fun i j => ?_,?_⟩
  · simp only [v,norm_mul,norm_star,hc,hd,Circle.norm_coe,one_mul]
  · have h := hentry i j
    rw [he,Matrix.mul_smul,Matrix.smul_apply,norm_smul,hc,one_mul] at h
    exact h
  · have hdiag : diagonal v=(c*star d) • diagonal (fun i => (w i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [h,v]
    change W=c • C.eval.val at he
    change V=d • D.eval.val at he'
    change W*diagonal (fun i => (w i:ℂ))*star V=_
    simp only [he,he',star_smul,hdiag,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (star d) c]

#print axioms target_reduction
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
