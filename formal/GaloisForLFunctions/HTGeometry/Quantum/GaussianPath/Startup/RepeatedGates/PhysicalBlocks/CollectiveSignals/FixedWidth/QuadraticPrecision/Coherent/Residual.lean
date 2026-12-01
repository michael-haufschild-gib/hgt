import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Linear response of the relative circuit error at a local probe -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Linearizing at the physical evolution charges only the motion of
the chosen probe. The global distance of the evolution from identity
does not enter the remainder. -/
theorem relative_probe_linearization (U V : unitary (Mat I)) (P : Mat I) (hp : ‖P‖≤1) :
    let F := star U.val*V.val-1
    let X := star U.val*P*U.val
    ‖star V.val*P*V.val-X-(P*F-F*P)‖≤
      2*‖X-P‖*‖V.val-U.val‖+2*‖V.val-U.val‖^2 := by
  intro F X
  have hU := Unitary.mem_iff.mp U.2
  have hV := Unitary.mem_iff.mp V.2
  have hF : ‖F‖=‖V.val-U.val‖ := by
    change ‖star U.val*V.val-1‖=_
    rw [←hU.1,←mul_sub,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.2)]
  have hX : ‖X‖≤1 := by
    change ‖star U.val*P*U.val‖≤1
    rw [CStarRing.norm_mul_mem_unitary _ U.2,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.2)]
    exact hp
  have hprod : 1+F=star U.val*V.val := by dsimp only [F]; abel
  have hunit : star (1+F)*(1+F)=1 := by
    rw [hprod,star_mul,star_star,mul_assoc,←mul_assoc U.val,hU.2,one_mul,hV.1]
  have hstar : star F+F= -(star F*F) := by
    simp only [star_add,star_one,add_mul,mul_add,one_mul,mul_one] at hunit
    linear_combination (norm := abel) hunit
  have hrepr : U.val*(1+F)=V.val := by
    rw [hprod,←mul_assoc,hU.2,one_mul]
  have hread : star V.val*P*V.val=star (1+F)*X*(1+F) := by
    conv_lhs => rw [←hrepr,star_mul]
    simp only [X,mul_assoc]
  have heq : star V.val*P*V.val-X-(P*F-F*P)=
      ((X-P)*F-F*(X-P))+(-(star F*F)*X+star F*X*F) := by
    rw [hread,star_add,star_one,←hstar]
    noncomm_ring
  have hmul : ‖(X-P)*F-F*(X-P)‖≤2*‖X-P‖*‖F‖ := by
    exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))
  have hquad : ‖-(star F*F)*X+star F*X*F‖≤2*‖F‖^2 := by
    apply (norm_add_le _ _).trans
    rw [neg_mul,norm_neg]
    have h₁ := (norm_mul_le (star F*F) X).trans (mul_le_mul
      (norm_mul_le ..) hX (norm_nonneg _) (by positivity))
    have h₂ := (norm_mul_le (star F*X) F).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hX)) (norm_nonneg _))
    simp only [norm_star,mul_one] at h₁ h₂
    linarith only [h₁,h₂]
  rw [heq,←hF]
  exact (norm_add_le ..).trans (add_le_add hmul hquad)

#print axioms relative_probe_linearization
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
