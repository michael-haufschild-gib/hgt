import GaloisForLFunctions.HTGeometry.FiniteSpecialUnitaryLocalLogNullhomotopy
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Trace variation on the unitary chart avoiding the antipode -/

open Matrix Complex Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : CStarAlgebra (Mat I) := {}

/-- Sum of the principal eigenangles, with multiplicity. -/
def principalSum (U : unitary (Mat I)) : ℝ :=
  ((Unitary.argSelfAdjoint U : Mat I).trace).re

theorem principalSum_bound (U : unitary (Mat I)) : |principalSum U| ≤ Fintype.card I * π := by
  let A : Mat I := Unitary.argSelfAdjoint U
  change |A.trace.re| ≤ _
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  have h (i : I) : ‖A i i‖ ≤ π :=
    (norm_entry_le_l2_opNorm A i i).trans (Unitary.norm_argSelfAdjoint_le_pi U)
  change (∑ i, ‖A i i‖)≤Fintype.card I*π
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

private theorem exp_principal (U : unitary (Mat I)) (hU : ‖U.val-1‖<2) :
    Complex.exp (Complex.I*(principalSum U:ℂ))=U.val.det := by
  let A := Unitary.argSelfAdjoint U
  have h : (((A:Mat I).trace).re:ℂ)=(A:Mat I).trace := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,isHermitian_trace_eq_sum_eigenvalues A.2.isHermitian]
      simp
  rw [show (principalSum U:ℂ)=(A:Mat I).trace from h,←det_expUnitary_eq_exp_I_mul_trace,
    show selfAdjoint.expUnitary A=U from expUnitary_argSelfAdjoint hU]

/-- All lifts of the determinant on a connected chart have the same
endpoint variation. A constant phase multiplier does not affect it. -/
theorem principal_variation {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (U : X → unitary (Mat I)) (hU : Continuous U) (s : X→ℝ) (hs : Continuous s)
    (z : ℂ) (he : ∀ x, (U x).val.det=z*Complex.exp (Complex.I*(s x:ℂ)))
    (hchart : ∀ x, ‖(U x).val-1‖<2) (a b : X) :
    principalSum (U b)-principalSum (U a)=s b-s a := by
  let g (x : X) := principalSum (U x)-s x
  have hc : Continuous (fun x => Unitary.argSelfAdjoint (U x)) := by
    apply Unitary.continuousOn_argSelfAdjoint.comp_continuous hU
    intro x
    simpa [Metric.mem_ball,Subtype.dist_eq,dist_eq_norm] using hchart x
  have hf : Continuous (fun x => principalSum (U x)) := by
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).comp ((continuous_apply i).comp (continuous_subtype_val.comp hc))
  have hg (x : X) : Complex.exp (Complex.I*(g x:ℂ))=z := by
    rw [show (g x:ℂ)=(principalSum (U x):ℂ)-(s x:ℂ) from Complex.ofReal_sub ..,
      mul_sub,Complex.exp_sub,exp_principal _ (hchart x),he,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hdisc (x : X) : ∃ n : ℤ, g x-g a=(n:ℝ)*(2*π) := by
    have h := Complex.exp_eq_one_iff.mp (show Complex.exp (Complex.I*((g x:ℂ)-(g a:ℂ)))=1 by
      rw [mul_sub,Complex.exp_sub,hg,hg,div_self (hg a ▸ Complex.exp_ne_zero _)])
    obtain ⟨n,hn⟩ := h
    exact ⟨n,by simpa using congrArg Complex.im hn⟩
  have h := continuous_eq_zero_of_eq_int_mul a (fun x => g x-g a) ((hf.sub hs).sub continuous_const)
    (sub_self _) _ two_pi_pos hdisc b
  change (principalSum (U b)-s b)-(principalSum (U a)-s a)=0 at h
  linarith only [h]

#print axioms principal_variation
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
