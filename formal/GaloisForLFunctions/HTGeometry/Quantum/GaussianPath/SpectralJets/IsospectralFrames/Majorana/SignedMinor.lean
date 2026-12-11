import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Covariance

/-! # Signed minors as diagonal spin observables -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {K r : ℕ}

private def annihilator (a b : Op I) : Op I := (2:ℝ)⁻¹ • (a - b)

omit [DecidableEq I] in
private theorem annihilator_ac (a b c : Op I) :
    ac (annihilator a b) c = (2:ℝ)⁻¹ • (ac a c - ac b c) := by
  rw [ac,annihilator,smul_mul_assoc,mul_smul_comm,←smul_add,sub_mul,mul_sub,ac,ac]
  congr 1
  abel

omit [DecidableEq I] in
private theorem annihilator_left {a b E : Op I} (h : E * b = -(E * a)) :
    E * annihilator a b = E * a := by
  rw [annihilator,mul_smul_comm,mul_sub,h,sub_neg_eq_add,←two_smul ℝ,inv_smul_smul₀ two_ne_zero]

omit [DecidableEq I] in
private theorem annihilator_right {a b E : Op I} (h : b * E = a * E) :
    annihilator a b * E = 0 := by
  rw [annihilator,smul_mul_assoc,sub_mul,h,sub_self,smul_zero]

/-- In the joint sign sector every paired word on distinct left sites has
a diagonal coefficient given by a minor of the signed orthogonal matrix. -/
theorem signed_minor {p q : Fin K → Op I} (hp : family p 1) (hq : family q (-1)) (hc : cross p q)
    {U V : Square K} (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) {y : Fin K → ℝ} {E : Op I}
    (hr : ∀ k, rotate U p k * rotate V q k * E = y k • E)
    (hl : ∀ k, E * (rotate U p k * rotate V q k) = y k • E)
    (u v : Fin r → Fin K) (hi : Function.Injective u) :
    trace (E * paired (p ∘ u) (q ∘ v)) =
      ((U * diagonal y * Vᵀ).submatrix u v).det • trace E := by
  let B := fun i => annihilator (p (u i)) (partner U V q y (u i))
  have h := partner_actions hq hc hu hv hr hl
  apply paired_trace E _ _ B
  · exact fun i => annihilator_left (h (u i)).2
  · exact fun i => annihilator_right (h (u i)).1
  · intro i j hij
    apply add_eq_zero_iff_eq_neg.mp
    change ac (B i) (p (u j)) = 0
    unfold B
    rw [annihilator_ac,hp,if_neg (hi.ne hij),partner_cross hc,sub_self,smul_zero]
  · intro i j
    change ac (B i) (q (v j)) = _
    unfold B
    rw [annihilator_ac,hc,partner_ac hq,zero_sub,submatrix_apply]
    simp only [smul_neg,neg_neg]
    rw [smul_comm (2:ℝ)⁻¹,inv_smul_smul₀ two_ne_zero]

#print axioms signed_minor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames.Majorana
