import GaloisForLFunctions.HTGeometry.PhaseBandwidthInfimum
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.UnitaryL2OperatorNorm

/-! # Fourier coefficients of a contractive laboratory reading -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Apply the same reading to each individual energy line. -/
def weights (V : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ) (j : I) :=
  L (V.val*diagonal (fun i => if i=j then (1:ℂ) else 0)*star V.val)

omit [Nonempty I] in
theorem weights_sum (V : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ) (z : I → ℂ) :
    ∑ i, z i*weights V L i = L (V.val*diagonal z*star V.val) := by
  rw [←sum_smul_spectralProj z,Matrix.mul_sum,Matrix.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]
  rfl

/-- Align the diagonal phases against the complex coefficients. The
resulting unitary tests their full absolute sum in operator norm. -/
theorem weights_norm (V : unitary (Mat I)) (L : Mat I →L[ℂ] ℂ) (hL : ‖L‖≤1) :
    ∑ i, ‖weights V L i‖ ≤ 1 := by
  let b := weights V L
  let z (i : I) := conj (Complex.exp (((b i).arg:ℂ)*Complex.I))
  have hz (i : I) : ‖z i‖=1 := by simp [z]
  have hzb (i : I) : z i*b i=(‖b i‖:ℂ) := by
    let u := Complex.exp (((b i).arg:ℂ)*Complex.I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I _
    have h : (‖b i‖:ℂ)*u=b i := Complex.norm_mul_exp_arg_mul_I _
    change conj u*b i=_
    calc
      _ = conj u*((‖b i‖:ℂ)*u) := by rw [h]
      _ = (‖b i‖:ℂ)*(conj u*u) := by ring
      _ = _ := by rw [Complex.conj_mul',hu]; norm_num
  have he : (∑ i, (‖b i‖:ℂ))= L (V.val*diagonal z*star V.val) := by
    calc
      _ = ∑ i, z i*b i := sum_congr rfl fun i _ => (hzb i).symm
      _ = _ := weights_sum V L z
  have hn := L.le_opNorm (V.val*diagonal z*star V.val)
  rw [←he,←Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),
    l2_opNorm_unitary_conj_eq V.2,Matrix.l2_opNorm_diagonal] at hn
  exact hn.trans ((mul_le_mul hL ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hz i).le)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

omit [Nonempty I] in
/-- No independence among energy levels is used in the packet identity. -/
theorem weights_orbit (H : selfAdjoint (Mat I)) (L : Mat I →L[ℂ] ℂ) (t : ℝ) :
    ∑ i, Complex.exp (-(Complex.I*((t:ℂ)*(H.2.isHermitian.eigenvalues i:ℂ))))*
      weights H.2.isHermitian.eigenvectorUnitary L i = L (unitaryEvolution H.val t) := by
  rw [unitaryEvolution_spectral H.2.isHermitian,weights_sum]

#print axioms weights_norm
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
