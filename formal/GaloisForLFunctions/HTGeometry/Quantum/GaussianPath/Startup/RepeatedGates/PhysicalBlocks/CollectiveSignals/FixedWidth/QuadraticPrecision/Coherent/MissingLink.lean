import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.Residual
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.LocalStates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.Orthogonality

/-! # A coherent trace increment for one missing causal link -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
variable {N : ℕ} {S T : Finset (Fin N)}

private theorem cycle_commutator (ρ P B F : Reg N) (hp : Commute ρ P) (hb : Commute ρ B) :
    (ρ*((P*F-F*P)*B)).trace=(ρ*(B*P-P*B)*F).trace := by
  have h₁ : (ρ*(P*F*B)).trace=(ρ*(B*P)*F).trace := by
    calc
      _ = (B*(ρ*(P*F))).trace := by rw [←mul_assoc ρ,Matrix.trace_mul_comm _ B]
      _ = _ := by rw [←mul_assoc B ρ,hb.symm.eq]; simp only [mul_assoc]
  have h₂ : (ρ*(F*P*B)).trace=(ρ*(P*B)*F).trace := by
    have hc : Commute ρ (P*B) := hp.mul_right hb
    calc
      _ = ((P*B)*(ρ*F)).trace := by rw [mul_assoc F,←mul_assoc ρ,Matrix.trace_mul_comm (ρ*F)]
      _ = _ := by rw [←mul_assoc,hc.symm.eq]
  simp only [sub_mul,mul_sub,Matrix.trace_sub,h₁,h₂]

private theorem zero_reading_charge (ρ X Y A B : Reg N) (hρ : ρ.PosSemidef) (htr : ρ.trace=1)
    (hB : B∈unitary _) (hz : (ρ*(Y*B)).trace=0) :
    (ρ*(X*B)).trace.re+(ρ*(A*B)).trace.re≤‖Y-X-A‖ := by
  have h := norm_trace_densityMatrix_mul_le hρ htr ((Y-X-A)*B)
  rw [CStarRing.norm_mul_mem_unitary _ hB] at h
  simp only [sub_mul,mul_sub,Matrix.trace_sub,hz,zero_sub] at h
  let z := -(ρ*(X*B)).trace-(ρ*(A*B)).trace
  have hh := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans h)
  dsimp only [z] at hh
  simp only [Complex.sub_re,Complex.neg_re] at hh
  linarith only [hh]

private theorem imaginary_step (a b : ℂ) : (a+(-Complex.I/2)*b).im=a.im-b.re/2 := by
  rw [show (-Complex.I/2:ℂ)=((-(1/2):ℝ):ℂ)*Complex.I by push_cast; ring,
    mul_assoc,Complex.add_im,Complex.im_ofReal_mul,Complex.I_mul_im]
  ring

/-- A causal absence forces one positive increment in the imaginary
expectation of the relative circuit error. The new state occupies only
the old support together with the tested block. -/
theorem missing_link_density_step (U V : unitary (Reg N)) (P B Q K : Reg N)
    (hP : P.IsHermitian) (hB : B.IsHermitian) (hPu : P∈unitary _) (hBu : B∈unitary _)
    (hP' : IsSiteSupported T P) (hB' : IsSiteSupported T B) (hQ' : IsSiteSupported T Q)
    (hK : IsSiteSupported T K) (hq : Q*Q=1) (hflip : Q*B= -(B*Q))
    (hmiss : Commute (star V.val*P*V.val) Q) (ρ : Reg N) (hd : Disjoint S T)
    (hs : IsSiteSupported S ρ) (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    let F := star U.val*V.val-1
    let X := star U.val*P*U.val
    let signal := (K.trace/(Fintype.card (Fin N → Bool):ℂ)).re
    ∃ R : Reg N, R.PosSemidef ∧ R.trace=1 ∧ IsSiteSupported (S∪T) R ∧
      (ρ*F).trace.im+(signal-‖X*B-K‖-(2*‖X-P‖*‖V.val-U.val‖+2*‖V.val-U.val‖^2))/2≤(R*F).trace.im := by
  intro F X signal
  let W := B*P
  have hW : star W=P*B := by rw [show W=B*P from rfl,star_mul,hP.isSelfAdjoint.star_eq,hB.isSelfAdjoint.star_eq]
  have htW : W.trace=(star W).trace := by rw [hW]; exact Matrix.trace_mul_comm ..
  let R := ρ+(-Complex.I/2) • (ρ*(W-star W))
  obtain ⟨hR,hr,hRS⟩ := tilt_disjoint_state hd hs hρ htr (hB'.matrix_mul hP') (mul_mem hBu hPu) htW
    (-Complex.I) (by simp) (by simp)
  refine ⟨R,hR,hr,hRS,?_⟩
  have hp := commute_of_isSiteSupported_disjoint hd hs hP'
  have hb := commute_of_isSiteSupported_disjoint hd hs hB'
  have hc := (commute_of_isSiteSupported_disjoint hd hs hQ').mul_left hmiss
  let X' := star V.val*P*V.val
  have hz : (ρ*(X'*B)).trace=0 := by rw [←mul_assoc]; exact trace_zero_of_flip _ _ Q hc hq hflip
  let A := P*F-F*P
  have hincr : (R*F).trace=(ρ*F).trace+(-Complex.I/2)*(ρ*(A*B)).trace := by
    change ((ρ+(-Complex.I/2) • (ρ*(W-star W)))*F).trace=_
    rw [add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,hW,smul_eq_mul]
    exact congrArg (fun w => (ρ*F).trace+(-Complex.I/2)*w) (cycle_commutator ρ P B F hp hb).symm
  have hx := norm_trace_densityMatrix_mul_le hρ htr (K-X*B)
  rw [mul_sub,Matrix.trace_sub,disjoint_state_reading hd hs htr hK,norm_sub_rev K (X*B)] at hx
  have hreading := (Complex.re_le_norm _).trans hx
  rw [Complex.sub_re] at hreading
  have hlin := relative_probe_linearization U V P (CStarRing.norm_of_mem_unitary hPu).le
  change ‖X'-X-A‖≤2*‖X-P‖*‖V.val-U.val‖+2*‖V.val-U.val‖^2 at hlin
  have hbnd := (zero_reading_charge ρ X X' A B hρ htr hBu hz).trans hlin
  rw [hincr,imaginary_step]
  dsimp only [signal]
  linarith only [hreading,hbnd]

#print axioms missing_link_density_step
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
