import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.FrameReduction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.ClockTube
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.FrameCover

/-! # Finite physical frame cost for a spectral phase tube -/

open Matrix Set Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- A common mesh of budget-j physical circuits supplies both frame
nets. Conjugating the fit back to energy coordinates preserves every
operator estimate and both copies of the same net cardinality. -/
theorem physical_cover {K d j r s : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (hrj : r+K≤j) (hsj : s+K≤j) {a η ε : ℝ} (hη : 0<η)
    (hb : ∀ C : TwoQubitCircuit K, C.gateCount≤r → ∀ B i k,
      ‖((V⁻¹*(C.eval*basisUnitary B)).val) i k‖≤a) :
    ∃ F : Finset (unitary (Reg K)),
      (F.card:ℝ)≤((j:ℝ)+1)*((((K:ℝ)+1)^2)*(1+4*(j:ℝ)/η)^32)^j ∧
      volume.real (phaseTube e V r s ε)≤volume.real (meshFits F F a η ε) := by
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
  rw [←(UnitaryBalls.anchor_preserving e).measureReal_preimage (closed_tube e V r s ε).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  obtain ⟨M,hM,hf⟩ := anchor_fit e V r s ε z hz
  obtain ⟨C,D,w,hC,hD,hw,hb',hmat⟩ := target_reduction hK V hb hM
  refine ⟨V⁻¹*C.eval,V⁻¹*D.eval,w,hw,hb',near C (hC.trans hrj),near D (hD.trans hsj),?_⟩
  rw [←l2_opNorm_unitary_conj_eq V.2,mul_sub,sub_mul]
  change ‖V.val*UnitaryBalls.packet z*star V.val-
    V.val*((star V.val*C.eval.val)*diagonal w*star (star V.val*D.eval.val))*star V.val‖≤ε
  have hid : V.val*((star V.val*C.eval.val)*diagonal w*star (star V.val*D.eval.val))*star V.val=M := by
    rw [hmat,star_mul,star_star]
    simp only [mul_assoc,←mul_assoc V.val (star V.val),(Unitary.mem_iff.mp V.2).2,one_mul,mul_one]
  rwa [hid]

#print axioms physical_cover
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
