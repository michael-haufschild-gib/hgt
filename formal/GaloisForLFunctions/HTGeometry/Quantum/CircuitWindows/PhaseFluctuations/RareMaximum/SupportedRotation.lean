import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! # A basis rotation supported on one energy subspace -/

namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
variable {A : Type*} [CStarAlgebra A]

/-- Orthogonal initial and final spaces turn the norm of a sum into a maximum. -/
private theorem orthogonal_corners (x y : A) (hl : star x*y=0) (hr : x*star y=0) :
    ‖x+y‖≤max ‖x‖ ‖y‖ := by
  have hl' : star y*x=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hl
  have hprod : (star x*x)*(star y*y)=0 := by
    rw [mul_assoc,←mul_assoc x,hr,zero_mul,mul_zero]
  have hnorm : ‖star (x+y)*(x+y)‖=max ‖star x*x‖ ‖star y*y‖ := by
    rw [star_add,add_mul,mul_add,mul_add,hl,hl',add_zero,zero_add]
    have hsa (z : A) : IsSelfAdjoint (star z*z) := by
      change star (star z*z)=star z*z
      rw [star_mul,star_star]
    exact (hsa x).norm_add_eq_max (hsa y) hprod
  simp only [CStarRing.norm_star_mul_self] at hnorm
  rcases le_total ‖x‖ ‖y‖ with h|h
  · rw [max_eq_right h]
    rw [max_eq_right (mul_self_le_mul_self (norm_nonneg x) h)] at hnorm
    nlinarith only [hnorm,norm_nonneg y,norm_nonneg (x+y)]
  · rw [max_eq_left h]
    rw [max_eq_left (mul_self_le_mul_self (norm_nonneg y) h)] at hnorm
    nlinarith only [hnorm,norm_nonneg x,norm_nonneg (x+y)]

/-- A perturbation supported in a projection has a small commutator
with any contraction having small compression to that projection. -/
theorem supported_commutator (P a d : A) (hp : IsSelfAdjoint P)
    (hq : ‖1-P‖≤1) (hL : P*a=a) (hR : a*P=a) (hd : ‖d‖≤1) :
    ‖a*d-d*a‖≤‖a‖*(1+2*‖P*d*P‖) := by
  let Q := 1-P
  have hQ : star Q=Q := by simp only [Q,star_sub,star_one,hp.star_eq]
  have haq : a*Q=0 := by rw [show Q=1-P by rfl,mul_sub,mul_one,hR,sub_self]
  have hqa : Q*a=0 := by rw [show Q=1-P by rfl,sub_mul,one_mul,hL,sub_self]
  have haq' : star a*Q=0 := by simpa only [star_mul,hQ,star_zero] using congrArg star hqa
  have hqa' : Q*star a=0 := by simpa only [star_mul,hQ,star_zero] using congrArg star haq
  let x := a*d*Q
  let y := -(Q*d*a)
  have hl : star x*y=0 := by
    simp only [x,y,star_mul,hQ,mul_neg]
    simp only [mul_assoc]
    rw [←mul_assoc (star a) Q (d*a),haq',zero_mul,mul_zero,mul_zero,neg_zero]
  have hr : x*star y=0 := by
    simp only [x,y,star_neg,star_mul,hQ,mul_neg]
    rw [mul_assoc,←mul_assoc Q (star a) _,hqa',zero_mul,mul_zero,neg_zero]
  have hx : ‖x‖≤‖a‖ := (norm_mul_le ..).trans <| (mul_le_of_le_one_right (norm_nonneg _) hq).trans
    ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hd))
  have hy : ‖y‖≤‖a‖ := by
    rw [show y= -(Q*d*a) by rfl,norm_neg]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_mul_le ..).trans (mul_le_one₀ hq (norm_nonneg _) hd)))
  let c := P*d*P
  have hdiag : ‖a*c-c*a‖≤2*(‖a‖*‖c‖) := by
    linarith only [norm_sub_le (a*c) (c*a),norm_mul_le a c,norm_mul_le c a,mul_comm ‖c‖ ‖a‖]
  have he : a*d-d*a=(x+y)+(a*c-c*a) := by
    have hac : a*c=a*d*P := by dsimp only [c]; rw [←mul_assoc,←mul_assoc,hR]
    have hca : c*a=P*d*a := by dsimp only [c]; rw [mul_assoc _ P a,hL]
    rw [hac,hca]
    dsimp only [x,y,Q]
    rw [mul_sub,mul_one,sub_mul,one_mul,sub_mul]
    abel
  rw [he]
  exact (norm_add_le ..).trans <| (add_le_add ((orthogonal_corners x y hl hr).trans (max_le hx hy))
    hdiag).trans_eq (by dsimp only [c]; ring)

private theorem projection_contractive {P : A} (hP : IsStarProjection P) : ‖P‖≤1 := by
  have he : star P*P=P := by rw [hP.isSelfAdjoint.star_eq]; exact hP.isIdempotentElem
  have hh := congrArg norm he
  rw [CStarRing.norm_star_mul_self] at hh
  nlinarith only [hh,norm_nonneg P]

/-- A unitary changing only the range of P perturbs a unitary
target by at most its displacement times one plus twice the norm
of the target compressed to P. -/
theorem localized_basis_rotation [Nontrivial A] (P : A) (hP : IsStarProjection P)
    (S D : unitary A) (hl : P*(S.val-1)=S.val-1) (hr : (S.val-1)*P=S.val-1) :
    ‖S.val*D.val*star S.val-D.val‖≤‖S.val-1‖*(1+2*‖P*D.val*P‖) := by
  have h := supported_commutator P (S.val-1) D.val hP.isSelfAdjoint
    (projection_contractive hP.one_sub) hl hr (CStarRing.norm_of_mem_unitary D.2).le
  have he : (S.val*D.val*star S.val-D.val)*S.val=(S.val-1)*D.val-D.val*(S.val-1) := by
    rw [sub_mul,mul_assoc _ (star S.val) S.val,(Unitary.mem_iff.mp S.2).1,mul_one,
      sub_mul,one_mul,mul_sub,mul_one]
    abel
  rw [←CStarRing.norm_mul_mem_unitary (S.val*D.val*star S.val-D.val) S.2,he]
  exact h

#print axioms localized_basis_rotation
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
