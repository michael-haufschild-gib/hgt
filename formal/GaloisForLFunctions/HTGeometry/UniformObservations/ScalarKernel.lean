import GaloisForLFunctions.HTGeometry.UniformObservations.RealReturn
import GaloisForLFunctions.HTGeometry.PSDKernelOperations

/-!
# A kernel constructed from a single scalar function

Average at four relative phases. Normalize sums with nonzero total
coefficient to fix equal inputs, using their fourth powers as weights.
The diagonal then reads twice the input scalar for every function
vanishing at zero. Hermitian symmetry already forces reality, hence
the reversible pair exchange and fourth-degree homogeneity.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open GaloisForLFunctions.HTGeometry
open Activation Reality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def kernel (R : V → ℂ) (z w : V) : ℂ :=
  (16 * R ((2 : ℂ)⁻¹ • (z+w)) + R (z-w) +
    4 * R ((1+I)⁻¹ • (z+I • w)) + 4 * R ((1-I)⁻¹ • (z-I • w)) -
    4 * R z - 4 * R w) / 8

theorem diagonal {R : V → ℂ} (r : R 0 = 0) (z : V) : kernel R z z = 2 * R z := by
  have p : 1+I ≠ 0 := by intro e; simpa using congrArg Complex.re e
  have q : 1-I ≠ 0 := by intro e; simpa using congrArg Complex.re e
  have a : z + I • z = (1+I) • z := by rw [add_smul,one_smul]
  have b : z - I • z = (1-I) • z := by rw [sub_smul,one_smul]
  rw [kernel,sub_self,r,a,b,← two_smul ℂ z,inv_smul_smul₀ two_ne_zero,
    inv_smul_smul₀ p,inv_smul_smul₀ q]
  ring

def average (R : V → ℂ) (z w : V) : ℂ :=
  (R (z+w) + R (z-w) + R (z+I • w) + R (z-I • w) - 4 * R z - 4 * R w) / 8

variable {E : Type*} [Fintype E] {N : Set (Set E)}

theorem at_zero (N : Set (Set E)) : returned N 0 = 0 := by
  simp only [returned,Pi.zero_apply,map_zero,mul_zero,sum_const_zero]

theorem real_of_diagonal (p : ∀ z, conj (kernel (returned N) z z) = kernel (returned N) z z) :
    RealReturn N := by
  intro z
  have u := p z
  rw [diagonal (at_zero N),map_mul,conj_ofNat] at u
  exact conj_eq_iff_im.mp (mul_left_cancel₀ two_ne_zero u)

theorem pairs (p : IsPSDKernel (kernel (returned N))) : Pairs N :=
  (reality_iff N).mp (real_of_diagonal (fun z => p.conj_symm z z))

theorem scale (p : Pairs N) (a : ℂ) (z : E → ℂ) :
    returned N (a • z) = (normSq a : ℂ)^2 * returned N z := by
  rw [returned_eq,returned_eq,Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [p.signal_perm,Pi.smul_apply,smul_eq_mul,map_mul,← mul_conj]
  ring

theorem normalized (p : Pairs N) :
    kernel (returned N) = average (returned N) := by
  have plus : normSq (1+I) = 2 := by
    rw [normSq_add,conj_I,one_mul,neg_re,I_re,normSq_one,normSq_I]
    norm_num
  have minus : normSq (1-I) = 2 := by
    rw [normSq_sub,conj_I,one_mul,neg_re,I_re,normSq_one,normSq_I]
    norm_num
  funext z w
  unfold kernel average
  rw [scale p,scale p,scale p,normSq_inv,normSq_inv,normSq_inv,plus,minus,normSq_ofNat]
  push_cast
  ring

#print axioms diagonal
#print axioms real_of_diagonal
#print axioms pairs
#print axioms scale
#print axioms normalized

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
