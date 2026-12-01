import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.UnitaryFrame.Center

/-! # Simultaneous correlations in one unitary frame -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
open private norm_mean_bound from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.UnitaryFrame.Center
open private mean_const mean_sub from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Rotation
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private def crossTerm (A B V : Mat I) := (A-1)*V*star (B-1)

omit [Nonempty I] in
private theorem expansion (A B V : Mat I) :
    A*V*star B=A*V+V*star B-V+crossTerm A B V := by
  rw [crossTerm,star_sub,star_one]
  noncomm_ring

private theorem cross_norm (A B : Mat I) (V : unitary (Mat I)) :
    ‖crossTerm A B V.val‖≤‖A-1‖*‖B-1‖ := by
  simpa only [crossTerm,CStarRing.norm_mul_mem_unitary _ V.2,norm_star] using
    norm_mul_le ((A-1)*V.val) (star (B-1))

omit [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty X] in
private theorem mean_add (A B : X → Mat I) :
    matrixMean (fun x => A x+B x)=matrixMean A+matrixMean B := by
  simp only [matrixMean,sum_add_distrib,smul_add]

/-- One unitary rotates all target matrices. For any permutation of the
samples, correlating left and right residuals in that order costs at most
four times their mean squared displacement in operator norm. -/
theorem unitary_frame_products (R : X → unitary (Mat I)) :
    let μ := (Fintype.card X:ℝ)⁻¹*∑ x, ‖(R x).val-1‖^2
    ∃ S : unitary (Mat I), ‖S.val-1‖^2≤μ ∧
      ∀ (π : Equiv.Perm X) (V : unitary (Mat I)),
        ‖matrixMean (fun x => (R (π x)).val*V.val*star (R x).val)-S.val*V.val*star S.val‖≤4*μ := by
  intro μ
  let T := matrixMean fun x => (R x).val
  let f (x : X) := ‖(R x).val-1‖
  obtain ⟨S,h₁,h₂⟩ := residual_unitary_center R
  refine ⟨S,h₁,fun π V => ?_⟩
  let Q (x : X) := crossTerm (R (π x)).val (R x).val V.val
  have hQ : ‖matrixMean Q‖≤μ := by
    have h := norm_mean_bound Q (fun x => (f (π x)^2+f x^2)/2) (fun x => by
      apply (cross_norm (R (π x)).val (R x).val V).trans
      change f (π x)*f x≤_
      nlinarith only [sq_nonneg (f (π x)-f x)])
    rw [←sum_div,sum_add_distrib,Equiv.sum_comp π (fun x => f x^2)] at h
    exact h.trans_eq (by dsimp only [μ,f]; ring)
  have hS : ‖crossTerm S.val S.val V.val‖≤μ := by
    apply (cross_norm S.val S.val V).trans
    rw [←sq]
    exact h₁
  have hl : matrixMean (fun x => (R (π x)).val*V.val)=T*V.val := by
    simp only [T,matrixMean,←sum_mul,Equiv.sum_comp π (fun x => (R x).val),Matrix.smul_mul]
  have hr : matrixMean (fun x => V.val*star (R x).val)=V.val*star T := by
    simp only [T,matrixMean,←mul_sum,star_smul,star_trivial,star_sum,Matrix.mul_smul]
  have he : matrixMean (fun x => (R (π x)).val*V.val*star (R x).val)-S.val*V.val*star S.val=
      ((T-S.val)*V.val+V.val*star (T-S.val))+(matrixMean Q-crossTerm S.val S.val V.val) := by
    conv_lhs => lhs; arg 1; ext x; rw [expansion]
    rw [mean_add,mean_sub,mean_add,mean_const,hl,hr,expansion S.val S.val V.val,sub_mul,star_sub,mul_sub]
    change _+matrixMean Q-_ = _
    abel
  rw [he]
  have hd : ‖T-S.val‖≤μ := (norm_sub_rev T S.val).le.trans h₂
  have hb := norm_add_le ((T-S.val)*V.val) (V.val*star (T-S.val))
  rw [CStarRing.norm_mul_mem_unitary _ V.2,CStarRing.norm_mem_unitary_mul _ V.2,norm_star] at hb
  linarith only [norm_add_le ((T-S.val)*V.val+V.val*star (T-S.val)) (matrixMean Q-crossTerm S.val S.val V.val),
    hb,hd,norm_sub_le (matrixMean Q) (crossTerm S.val S.val V.val),hQ,hS]

#print axioms unitary_frame_products
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
