import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Joint

/-! # The signed covariance in physical coordinates -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {K : ℕ}

/-- Rotate the right generators to the mode frame, change their signs,
and rotate back through the left frame. -/
def partner (U V : Square K) (q : Fin K → Op I) (y : Fin K → ℝ) (i : Fin K) : Op I :=
  ∑ k, (U i k * y k) • rotate V q k

omit [Fintype I] [DecidableEq I] in
theorem partner_eq (U V : Square K) (q : Fin K → Op I) (y : Fin K → ℝ) (i : Fin K) :
    partner U V q y i = rotate (U * diagonal y * Vᵀ)ᵀ q i := by
  simp only [partner,rotate,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply,Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply,sum_smul]

omit [DecidableEq I] in
theorem partner_cross {p q : Fin K → Op I} (hc : cross p q)
    (U V : Square K) (y : Fin K → ℝ) (i j : Fin K) :
    ac (partner U V q y i) (p j) = 0 := by
  rw [partner_eq,ac_rotate_left]
  exact sum_eq_zero fun k _ => by rw [hc.symm k j,smul_zero]

theorem partner_ac {q : Fin K → Op I} (hq : family q (-1))
    (U V : Square K) (y : Fin K → ℝ) (i j : Fin K) :
    ac (partner U V q y i) (q j) =
      (U * diagonal y * Vᵀ) i j • (2:ℝ) • (-1 : Op I) := by
  rw [partner_eq,ac_rotate_left]
  unfold family at hq
  simp only [hq,smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true,transpose_apply]

private theorem right_mode {P Q E : Op I} {a : ℝ} (hs : Q * Q = -1)
    (ha : Q * P = -(P * Q)) (h : P * Q * E = a • E) : a • (Q * E) = P * E := by
  rw [←mul_smul_comm,←h,←mul_assoc,←mul_assoc,ha,neg_mul,mul_assoc,hs]
  simp

private theorem left_mode {P Q E : Op I} {a : ℝ} (hs : Q * Q = -1)
    (h : E * (P * Q) = a • E) : a • (E * Q) = -(E * P) := by
  rw [←smul_mul_assoc,←h,mul_assoc,mul_assoc,hs]
  simp

/-- The sign conditions determine the two actions of p on the joint sector. -/
theorem partner_actions {p q : Fin K → Op I} (hq : family q (-1)) (hc : cross p q)
    {U V : Square K} (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) {y : Fin K → ℝ} {E : Op I}
    (hr : ∀ k, rotate U p k * rotate V q k * E = y k • E)
    (hl : ∀ k, E * (rotate U p k * rotate V q k) = y k • E) (i : Fin K) :
    partner U V q y i * E = p i * E ∧ E * partner U V q y i = -(E * p i) := by
  have hr' (k) := right_mode ((hq.rotate hv).sq k) ((hc.rotate U V).symm.anti k k) (hr k)
  have hl' (k) := left_mode ((hq.rotate hv).sq k) (hl k)
  have he := unrotate hu p i
  constructor
  · rw [partner,Matrix.sum_mul]
    simp_rw [Matrix.smul_mul,mul_smul,hr']
    rw [←he,Matrix.sum_mul]
    simp only [Matrix.smul_mul]
  · rw [partner,Matrix.mul_sum]
    simp_rw [Matrix.mul_smul,mul_smul,hl',smul_neg,sum_neg_distrib]
    rw [←he,Matrix.mul_sum]
    simp only [Matrix.mul_smul]

#print axioms partner_actions
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
