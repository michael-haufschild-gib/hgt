import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.PassiveWires.DeterminantLift
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.AntipodalError.UnitaryFloor
import GaloisForLFunctions.HTGeometry.ObserverProfileStability

/-! # An antipodal witness on a finite walk of compressed generators -/

open Matrix Complex Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open AntipodalError
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : CStarAlgebra (Mat I) := {}

private def rel (H : selfAdjoint (Mat I)) (t : ℝ) (Q : unitary (Mat I)) :=
  (⟨unitaryEvolution H.val t,unitaryEvolution_mem_unitary H.2 t⟩ : unitary (Mat I))*star Q

private theorem exp_trace (H : selfAdjoint (Mat I)) (t : ℝ) :
    (unitaryEvolution H.val t).det=Complex.exp (Complex.I*((-t*H.val.trace.re:ℝ):ℂ)) := by
  let B := (-t) • H
  have hB : unitaryEvolution H.val t=(selfAdjoint.expUnitary B).val := by
    rw [selfAdjoint.expUnitary_coe,unitaryEvolution]
    apply congrArg NormedSpace.exp
    change t • ((-Complex.I) • H.val)=Complex.I • ((-t) • H.val)
    rw [neg_smul,smul_neg,neg_smul,smul_neg,smul_comm t Complex.I]
  rw [hB,det_expUnitary_eq_exp_I_mul_trace]
  have him : H.val.trace.im=0 := by rw [isHermitian_trace_eq_sum_eigenvalues H.2.isHermitian]; simp
  have hre : (H.val.trace.re:ℂ)=H.val.trace := by apply Complex.ext <;> simp [him]
  simp only [B,selfAdjoint.val_smul,Matrix.trace_smul,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.real_smul,hre]

private theorem step_variation (A B : selfAdjoint (Mat I)) (t : ℝ) (Q : unitary (Mat I))
    (h : |t| *‖B.val-A.val‖<deficit (unitaryEvolution A.val t) Q.val) :
    principalSum (rel B t Q)-principalSum (rel A t Q)= -t*(B.val.trace.re-A.val.trace.re) := by
  let G (x : unitInterval) := A+x.val • (B-A)
  let s (x : unitInterval) := -t*(G x).val.trace.re
  let U (x : unitInterval) := rel (G x) t Q
  have hG : Continuous G := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hevo : Continuous (fun x : unitInterval => unitaryEvolution (G x).val t) := by
    letI : NormedAlgebra ℚ (Mat I) := NormedAlgebra.restrictScalars ℚ ℂ (Mat I)
    unfold unitaryEvolution
    have hmat : Continuous (fun x : unitInterval => (G x).val) := continuous_subtype_val.comp hG
    exact NormedSpace.exp_continuous.comp ((hmat.const_smul (-Complex.I)).const_smul t)
  have hU : Continuous U := by
    let V (x : unitInterval) : unitary (Mat I) :=
      ⟨unitaryEvolution (G x).val t,unitaryEvolution_mem_unitary (G x).2 t⟩
    have hV : Continuous V := continuous_induced_rng.mpr hevo
    exact hV.mul (continuous_const (y:=star Q))
  have hs : Continuous s := by
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).comp ((continuous_apply i).comp (continuous_subtype_val.comp hG))
  have he (x) : (U x).val.det=(star Q.val).det*Complex.exp (Complex.I*(s x:ℂ)) := by
    change (unitaryEvolution (G x).val t*star Q.val).det=_
    rw [Matrix.det_mul,exp_trace,mul_comm]
  have hchart (x : unitInterval) : ‖(U x).val-1‖<2 := by
    let V : unitary (Mat I) := ⟨_,unitaryEvolution_mem_unitary (G x).2 t⟩
    change ‖((V*star Q).val)-1‖<2
    rw [←Unitary.norm_sub_eq]
    by_contra! hfar
    have hz : deficit V.val Q.val=0 := sqrt_eq_zero_of_nonpos (by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hfar 2
      linarith only [hh])
    have hd := deficit_perturb (unitaryEvolution A.val t) V.val Q.val
      (unitaryEvolution_mem_unitary A.2 t) V.2 Q.2
    rw [hz,zero_add] at hd
    have hdist : ‖A.val-(G x).val‖≤‖B.val-A.val‖ := by
      rw [norm_sub_rev]
      change ‖(A.val+x.val • (B.val-A.val))-A.val‖≤_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg x.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) x.property.2
    exact h.not_ge (hd.trans ((norm_unitaryEvolution_sub_le _ _ A.2 (G x).2 t).trans
      (mul_le_mul_of_nonneg_left hdist (abs_nonneg _))))
  have hh := principal_variation U hU s hs _ he hchart 0 1
  have h₀ : G 0=A := by change A+(0:ℝ) • (B-A)=A; rw [zero_smul,add_zero]
  have h₁ : G 1=B := by change A+(1:ℝ) • (B-A)=B; rw [one_smul]; abel
  simpa only [U,s,h₀,h₁,mul_sub] using hh

/-- If the trace variation exceeds a full turn per active dimension,
one vertex of the walk has complementary chord bounded by its maximum
step. The active unitary may be chosen arbitrarily. -/
theorem walk_antipode (M : ℕ→selfAdjoint (Mat I)) (N : ℕ) (t L : ℝ) (Q : unitary (Mat I))
    (hstep : ∀ j<N, |t| *‖(M (j+1)).val-(M j).val‖≤L)
    (hwind : 2*((Fintype.card I:ℝ)*π) < |t*((M N).val.trace.re-(M 0).val.trace.re)|) :
    ∃ j≤N, deficit (unitaryEvolution (M j).val t) Q.val≤L := by
  by_contra! h
  let f (j : ℕ) := principalSum (rel (M j) t Q)
  have hd (j : ℕ) (hj : j≤N) :
      f j-f 0= -t*((M j).val.trace.re-(M 0).val.trace.re) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j<N := by omega
      have he := step_variation (M j) (M (j+1)) t Q ((hstep j hj').trans_lt (h j hj'.le))
      have hprev := ih hj'.le
      change f (j+1)-f j=_ at he
      linarith only [he,hprev]
  have hh := abs_sub (f N) (f 0)
  rw [hd N le_rfl,neg_mul,abs_neg] at hh
  have hN : |f N|≤Fintype.card I*π := principalSum_bound (rel (M N) t Q)
  have h₀ : |f 0|≤Fintype.card I*π := principalSum_bound (rel (M 0) t Q)
  exact hwind.not_ge (hh.trans ((add_le_add hN h₀).trans_eq (two_mul _).symm))

#print axioms walk_antipode
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
