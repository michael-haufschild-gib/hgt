import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.ActiveSpan
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The norming space of a unitary residual lies on two spectral chords -/

open Matrix Module
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
open SharpOccupation AccuracyScales.TenthPlateau ReturnExcursions.LocalTangents.Multiplicity
open private StateSpace matAct_mul inner_matAct_star_left norm_matAct_le norm_sub_sq_complex inner_self_complex from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.EnvelopeTransversality
noncomputable section

private theorem normal_eq {N : ℕ} (X : Register N) {ψ : StateSpace N} (ha : ψ∈maxRightSingularSphere X) :
    (star X*X)*ᵥψ.ofLp=((‖X‖^2:ℝ):ℂ) • ψ.ofLp := by
  let r := ‖X‖
  let M := star X*X
  have hnorm : ‖M‖=r^2 := by
    dsimp only [M,r]
    rw [star_eq_conjTranspose,Matrix.l2_opNorm_conjTranspose_mul_self,sq]
  have hquad : inner ℂ ψ (matAct M ψ)=((r^2:ℝ):ℂ) := by
    dsimp only [M]
    rw [matAct_mul,←inner_matAct_star_left (star X),star_star,inner_self_complex,ha.2]
  have hbound : ‖matAct M ψ‖≤r^2 := by simpa only [hnorm,ha.1,mul_one] using norm_matAct_le M ψ
  have hdiff : ‖matAct M ψ-((r^2:ℝ):ℂ) • ψ‖^2≤0 := by
    rw [norm_sub_sq_complex,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg r),ha.1,mul_one]
    have hinner : (inner ℂ (matAct M ψ) (((r^2:ℝ):ℂ) • ψ)).re=(r^2)^2 := by
      rw [inner_smul_right,←inner_conj_symm,hquad,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re]
      ring
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hbound 2,hinner]
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp (sq_eq_zero_iff.mp (hdiff.antisymm (sq_nonneg _))).le)
  exact congrArg WithLp.ofLp he

/-- The kernel of a product has dimension at most the combined kernel
dimensions of its factors. Restrict the second factor to the product kernel. -/
private theorem ker_product {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ) :
    finrank ℂ (LinearMap.ker (A*B).mulVecLin)≤finrank ℂ (LinearMap.ker A.mulVecLin)+finrank ℂ (LinearMap.ker B.mulVecLin) := by
  let V := LinearMap.ker (A*B).mulVecLin
  let Y := LinearMap.ker A.mulVecLin
  let Z := LinearMap.ker B.mulVecLin
  let G : V →ₗ[ℂ] Y := (B.mulVecLin.comp V.subtype).codRestrict Y (fun v => by
    change A*ᵥ(B*ᵥv.val)=0
    rw [mulVec_mulVec]
    exact v.property)
  let J : LinearMap.ker G →ₗ[ℂ] Z := (V.subtype.comp (LinearMap.ker G).subtype).codRestrict Z (fun w => by
    exact congrArg Subtype.val w.property)
  have hj : Function.Injective J := by
    intro u v he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : Z => (x : I → ℂ)) he
  have h := G.finrank_range_add_finrank_ker
  exact h ▸ Nat.add_le_add G.range.finrank_le (LinearMap.finrank_le_finrank_of_injective hj)

/-- Worst singular directions of U−Q are killed by two linear factors
of Q*U. The two roots may coincide. -/
theorem active_rank_two_chords {N : ℕ} (U Q : unitary (Register N)) :
    let R := star Q.val*U.val
    ∃ a b : ℂ, activeRank (U.val-Q.val)≤
      finrank ℂ (LinearMap.ker (R-a • 1).mulVecLin)+finrank ℂ (LinearMap.ker (R-b • 1).mulVecLin) := by
  intro R
  let X := U.val-Q.val
  let r : ℂ := (‖X‖^2:ℝ)
  let c := 2-r
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (c^2-4) (by decide : 0<2)
  let a := (c+w)/2
  let b := (c-w)/2
  have hab : a+b=c := by dsimp only [a,b]; ring
  have hprod : a*b=1 := by dsimp only [a,b]; linear_combination -hw/4
  have hU : star U.val*U.val=1 := U.2.1
  have hQ : star Q.val*Q.val=1 := Q.2.1
  have hR : R*star R=1 := by
    change (star Q.val*U.val)*star (star Q.val*U.val)=1
    rw [star_mul,star_star,←mul_assoc,Matrix.mul_assoc _ U.val,U.2.2,mul_one,hQ]
  have he : star X*X=(2:ℂ) • 1-(R+star R) := by
    dsimp only [X,R]
    rw [star_sub,sub_mul,mul_sub,mul_sub,hU,hQ,star_mul,star_star,two_smul]
    abel
  let A := R-a • (1:Register N)
  let B := R-b • (1:Register N)
  have hpoly : A*B=R*(r • 1-star X*X) := by
    have hd : r • (1 : Register N)-star X*X=(r-2) • 1+(R+star R) := by
      rw [he,sub_smul]
      abel
    have hr : r-2= -(a+b) := by rw [hab]; dsimp only [c]; ring
    have hba : b*a=1 := (mul_comm b a).trans hprod
    rw [hd,mul_add,mul_add,hR,Matrix.mul_smul,mul_one,hr,neg_smul,add_smul]
    simp only [A,B,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,hba,one_smul]
    abel
  have hsub : activeSpan X≤LinearMap.ker (A*B).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ψ,hψ,rfl⟩
    change (A*B)*ᵥψ.ofLp=0
    rw [hpoly,←mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,normal_eq X hψ,sub_self,mulVec_zero]
  exact ⟨a,b,(Submodule.finrank_mono hsub).trans (ker_product A B)⟩

#print axioms active_rank_two_chords
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
