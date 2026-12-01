import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
import GaloisForLFunctions.HTGeometry.StaticLocalLaboratoryComplexityUpper

/-! # Rounding phases and frames in a diagonal-layer fit -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open private gridPhase phase_near from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- A uniform mesh incurs one error for the whole diagonal layer. -/
theorem diagonal_mesh (m : ℕ) (hm : 0 < m) :
    ∃ p : Fin m → ℂ, (∀ l, ‖p l‖=1) ∧
      ∀ w : I → ℂ, (∀ i, ‖w i‖=1) → ∃ f : I → Fin m,
        ‖diagonal w-diagonal (fun i => p (f i))‖≤2*Real.pi/m := by
  refine ⟨gridPhase,fun _ => Complex.norm_exp_ofReal_mul_I _,?_⟩
  intro w hw
  choose f hf using fun i => phase_near hm (w i) (hw i)
  refine ⟨f,?_⟩
  rw [StaticLocalLaboratoryComplexityGrowthLaw.l2_opNorm_diagonal_sub]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hf

/-- Replacing both frames costs the sum of their operator errors and
preserves all coordinate overlap bounds up to the output-frame mesh. -/
theorem frame_error (W V W' V' D D' : unitary (Mat I)) :
    ‖W.val*D.val*star V.val-W'.val*D'.val*star V'.val‖≤
      ‖W.val-W'.val‖+‖D.val-D'.val‖+‖V.val-V'.val‖ := by
  have hs : ‖W.val*D.val*star V.val-W'.val*D.val*star V.val‖=‖W.val-W'.val‖ := by
    rw [←sub_mul,←sub_mul,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem V.2),
      CStarRing.norm_mul_mem_unitary _ D.2]
  have hd : ‖W'.val*D.val*star V.val-W'.val*D'.val*star V.val‖=‖D.val-D'.val‖ := by
    rw [←sub_mul,←mul_sub,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem V.2),CStarRing.norm_mem_unitary_mul _ W'.2]
  have hv : ‖W'.val*D'.val*star V.val-W'.val*D'.val*star V'.val‖=‖V.val-V'.val‖ := by
    rw [←mul_sub,←star_sub,CStarRing.norm_mem_unitary_mul _ (mul_mem W'.2 D'.2),norm_star]
  calc
    _ ≤ ‖W.val*D.val*star V.val-W'.val*D.val*star V.val‖+
      ‖W'.val*D.val*star V.val-W'.val*D'.val*star V'.val‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (W'.val*D.val*star V.val) (W'.val*D'.val*star V.val) (W'.val*D'.val*star V'.val)
      rw [hd,hv] at h
      rw [hs,add_assoc]
      exact add_le_add le_rfl h

omit [Nonempty I] in
theorem mesh_entry (W W' : Mat I) {a η : ℝ} (h : ∀ i j, ‖W i j‖≤a)
    (hn : ‖W-W'‖≤η) (i j : I) : ‖W' i j‖≤a+η := by
  have hd := (norm_entry_le_l2_opNorm (W-W') i j).trans hn
  change ‖W i j-W' i j‖≤η at hd
  have hh := norm_sub_le_norm_sub_add_norm_sub (W' i j) (W i j) 0
  rw [sub_zero,sub_zero,norm_sub_rev (W' i j)] at hh
  linarith only [hh,h i j,hd]

#print axioms diagonal_mesh
#print axioms frame_error
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
