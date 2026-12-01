import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.ShortArc
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Pulses.Mixtures.Rounding.TraceMean

/-! # Numerical-range readings for projective circuit averages -/

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Interpolation Sampling
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Expectation in one column of an arbitrarily chosen unitary basis. -/
def columnReading (V : unitary (Mat I)) (i : I) : Mat I →ₗ[ℂ] ℂ where
  toFun A := inBasis V⁻¹ A i i
  map_add' X Y := by simp only [inBasis,mul_add,add_mul,Matrix.add_apply]
  map_smul' z X := by simp only [inBasis,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]; rfl

theorem columnReading_norm (V : unitary (Mat I)) (i : I) (A : Mat I) :
    ‖columnReading V i A‖≤‖A‖ :=
  (norm_entry_le_l2_opNorm (inBasis V⁻¹ A) i i).trans_eq (l2_opNorm_unitary_conj_eq (V⁻¹).2 A)

theorem columnReading_star (V : unitary (Mat I)) (i : I) (A : Mat I) :
    columnReading V i (star A)=conj (columnReading V i A) := by
  change inBasis V⁻¹ (star A) i i=_
  rw [←inBasis_star]
  rfl

theorem columnReading_one (V : unitary (Mat I)) (i : I) : columnReading V i 1=1 := by
  change ((V⁻¹).val*1*star (V⁻¹).val) i i=1
  rw [mul_one,(Unitary.mem_iff.mp (V⁻¹).2).2,Matrix.one_apply_eq]

theorem columnReading_mean {X : Type*} [Fintype X] (V : unitary (Mat I)) (i : I) (A : X → Mat I) :
    columnReading V i (matrixMean A)=∑ x, (((Fintype.card X:ℝ)⁻¹:ℝ):ℂ)*columnReading V i (A x) := by
  simp only [matrixMean,←Complex.coe_smul,map_smul,map_sum,smul_eq_mul,mul_sum]

/-- Testing imaginary diagonal entries in every basis bounds the full
operator norm of a skew-adjoint operator. The eigenbasis of its
Hermitian generator attains the norm. -/
theorem norm_from_imaginary_readings (A : Mat I) (hA : A∈skewAdjoint (Mat I)) {a : ℝ} (ha : 0≤a)
    (h : ∀ V : unitary (Mat I), ∀ i, |(columnReading V i A).im|≤a) : ‖A‖≤a := by
  have hstar := (skewAdjoint.mem_iff.mp hA)
  let H : selfAdjoint (Mat I) := ⟨(-Complex.I) • A,by
    change star ((-Complex.I) • A)=_
    rw [star_smul,hstar]
    simp only [Complex.star_def,map_neg,Complex.conj_I,neg_neg,smul_neg,neg_smul]⟩
  let V := H.2.isHermitian.eigenvectorUnitary
  let E := H.2.isHermitian.eigenvalues
  have he : H.val=inBasis V (diagonal fun j => (E j:ℂ)) := isHermitian_eq_conj_diagonal H.2.isHermitian
  have hb : inBasis V⁻¹ (inBasis V (diagonal fun j => (E j:ℂ)))=diagonal (fun j => (E j:ℂ)) := by
    change star V.val*(V.val*_ *star V.val)*star (star V.val)=_
    simp only [star_star,mul_assoc,←mul_assoc (star V.val) V.val,(Unitary.mem_iff.mp V.2).1,one_mul,mul_one]
  have hr (j) : columnReading V j H.val=(E j:ℂ) := by
    change inBasis V⁻¹ H.val j j=_
    rw [he,hb,diagonal_apply_eq]
  have hE (j) : |E j|≤a := by
    have hh := congrArg Complex.re (hr j)
    change ((columnReading V j) ((-Complex.I) • A)).re=_ at hh
    simp only [map_smul,smul_eq_mul,neg_mul,Complex.neg_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg,Complex.ofReal_re] at hh
    exact hh ▸ h V j
  have hn : ‖H.val‖=‖A‖ := by simp [H,norm_smul]
  rw [←hn,he,inBasis,l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg ha).mpr
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hE

/-- The loss of real part in any column of a unitary is quadratic in its
operator displacement from the identity. -/
theorem columnReading_deficit (V W : unitary (Mat I)) (i : I) :
    1-(columnReading V i W.val).re≤‖W.val-1‖^2/2 := by
  have he : (W.val-1)*star (W.val-1)=(1-W.val)+(1-star W.val) := by
    rw [star_sub,star_one,sub_mul,mul_sub,(Unitary.mem_iff.mp W.2).2,mul_one,one_mul]
    abel
  have hn := (Complex.re_le_norm _).trans (columnReading_norm V i ((W.val-1)*star (W.val-1)))
  rw [CStarRing.norm_self_mul_star,he,map_add,map_sub,map_sub,columnReading_one,columnReading_star] at hn
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.conj_re] at hn
  rw [sq]
  linarith only [hn]

#print axioms norm_from_imaginary_readings
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
