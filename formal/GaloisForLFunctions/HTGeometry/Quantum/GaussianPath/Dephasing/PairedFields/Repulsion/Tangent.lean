import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Scores
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A variational frame near one Hermitian matrix

The tangent drops the part of the perturbation within degenerate
eigenspaces. No differentiability of the ordered spectrum is needed. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open NormedSpace
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def tangent (E : I → ℝ) (Y : Mat I) : Mat I :=
  Matrix.of fun i j => Y i j / ((E i-E j : ℝ) : ℂ)

omit [Fintype I] [DecidableEq I] in
theorem tangent_skew (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian) :
    tangent E Y ∈ skewAdjoint (Mat I) := by
  rw [skewAdjoint.mem_iff,Matrix.star_eq_conjTranspose]
  ext i j
  simp only [tangent,conjTranspose_apply,Matrix.of_apply,Matrix.neg_apply,
    star_div₀,hy.apply,Complex.star_def,Complex.conj_ofReal]
  rw [←neg_sub (E i) (E j),Complex.ofReal_neg,div_neg]

def rotation {S : Mat I} (hs : S ∈ skewAdjoint (Mat I)) (b : ℝ) : unitaryGroup I ℂ := by
  letI : NormedAlgebra ℚ (Mat I) := .restrictScalars ℚ ℂ (Mat I)
  exact ⟨exp (b • S),exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem b hs)⟩

def slope (S : Mat I) (b : ℝ) : Mat I := b⁻¹ • (exp (b • S)-1)

theorem rotation_sub {S : Mat I} (hs : S ∈ skewAdjoint (Mat I))
    {b : ℝ} (hb : b ≠ 0) :
    (rotation hs b).val = 1+b • slope S b := by
  rw [slope,smul_inv_smul₀ hb,add_comm,sub_add_cancel]
  rfl

theorem slope_limit (S : Mat I) :
    Tendsto (slope S) (𝓝[≠] 0) (𝓝 S) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp_smul_const S (0:ℝ))
  simp only [zero_add,zero_smul,exp_zero,one_mul] at h
  exact h

/-- Diagonal second variation in a trial frame of slope Z. -/
def response (E : I → ℝ) (Y : Mat I) (a b : ℝ) (Z : Mat I) (i : I) :=
  a*(∑ j, ‖Z i j‖^2*(E j-E i)) +
    ((Z*Y + Y*Zᴴ + b • (Z*Y*Zᴴ)) i i).re

private theorem tangent_term (d : ℝ) (y : ℂ) :
    let z := y / (d:ℂ)
    ‖z‖^2*(-d) + ((z * star y).re + (y * star z).re) = ‖y‖^2/d := by
  intro z
  have he : z * star y = ((‖y‖^2/d:ℝ):ℂ) := by
    rw [show z = y/(d:ℂ) from rfl,div_mul_eq_mul_div,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_div]
  have hf : y * star z = ((‖y‖^2/d:ℝ):ℂ) := by
    rw [←he,show z=y/(d:ℂ) from rfl,star_div₀,Complex.star_def,Complex.conj_ofReal,
      ←mul_div_assoc,div_mul_eq_mul_div]
  rw [he,hf,Complex.ofReal_re,show z=y/(d:ℂ) from rfl,norm_div,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs]
  by_cases hd : d=0
  · simp [hd]
  field_simp
  ring

omit [DecidableEq I] in
theorem tangent_response (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian) :
    response E Y 1 0 (tangent E Y) = shift E Y := by
  funext i
  rw [response,one_mul,zero_smul,add_zero,Matrix.add_apply,Complex.add_re,
    Matrix.mul_apply,Matrix.mul_apply,Complex.re_sum,Complex.re_sum,
    ←sum_add_distrib,←sum_add_distrib,shift]
  refine sum_congr rfl fun j _ => ?_
  rw [←hy.apply j i,conjTranspose_apply,←neg_sub (E i) (E j)]
  exact tangent_term _ _

#print axioms slope_limit
#print axioms tangent_response

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
