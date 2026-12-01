import GaloisForLFunctions.HTGeometry.AllReplicaCollectivePauliCasimir
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.ProductInputs.ArbitraryBases

/-! # One-spin measurements in arbitrary product bases -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open SpanningDensity.ProductInputs
noncomputable section

private theorem pauli_unitary (a : Fin 3) : finiteQubitPauli a ∈ unitary (Matrix Bool Bool ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,(finiteQubitPauli_isHermitian a).eq]
  exact finiteQubitPauli_mul_self a

/-- A rotated one-spin Z is a sum of Pauli observables with
coefficients of modulus at most one. -/
theorem rotated_z_expansion (U : Matrix.unitaryGroup Bool ℂ) :
    ∃ c : Fin 3 → ℂ, (∀ a, ‖c a‖≤1) ∧
      U.val*finiteQubitPauli 2*star U.val=∑ a, c a • finiteQubitPauli a := by
  let M := U.val*finiteQubitPauli 2*star U.val
  let c (a : Fin 3) := (finiteQubitPauli a*M).trace/2
  have hu : M∈unitary (Matrix Bool Bool ℂ) :=
    mul_mem (mul_mem U.2 (pauli_unitary 2)) (Unitary.star_mem U.2)
  refine ⟨c,?_,?_⟩
  · intro a
    let Y := finiteQubitPauli a*M
    have hy : ‖Y‖=1 := CStarRing.norm_of_mem_unitary (mul_mem (pauli_unitary a) hu)
    have he (v : Bool) : ‖Y v v‖≤1 := (norm_entry_le_l2_opNorm Y v v).trans_eq hy
    change ‖Y.trace/2‖≤1
    rw [norm_div]
    norm_num only [Complex.norm_two,div_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun v _ => he v).trans_eq (by simp))
  · have hz : M.trace=0 := by
      change (U.val*finiteQubitPauli 2*star U.val).trace=0
      rw [trace_mul_comm,←mul_assoc,(Unitary.mem_iff.mp U.2).1,one_mul]
      simp [trace,finiteQubitPauli]
    change M=∑ a, ((finiteQubitPauli a*M).trace/2) • finiteQubitPauli a
    have hd : M false false+M true true=0 := by simpa [trace,add_comm] using hz
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [finiteQubitPauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,smul_eq_mul] <;>
      first | linear_combination hd / 2
            | linear_combination ((M true false-M false true)/2)*Complex.I_sq
            | linear_combination ((M false true-M true false)/2)*Complex.I_sq
            | ring

/-- A local measurement in a product basis depends only on the selected
one-qubit frame, even if the other frames are chosen adaptively. -/
theorem product_conjugate {N : ℕ} (B : Fin N → Matrix.unitaryGroup Bool ℂ)
    (v : Fin N) (P : Matrix Bool Bool ℂ) :
    (basisUnitary B).val*finiteSingleSiteMatrix v P*star (basisUnitary B).val=
      finiteSingleSiteMatrix v ((B v).val*P*star (B v).val) := by
  change (finiteLocalMatrix fun w => (B w).val)*finiteSingleSiteMatrix v P*
    (finiteLocalMatrix fun w => (B w).val)ᴴ=_
  rw [finiteSingleSiteMatrix,finiteSingleSiteMatrix,finiteLocalMatrix_conjTranspose,
    finiteLocalMatrix_mul,finiteLocalMatrix_mul]
  congr 1
  funext w
  by_cases h : w=v
  · subst w; simp [Matrix.star_eq_conjTranspose]
  · simp only [if_neg h,mul_one]
    exact (Unitary.mem_iff.mp (B w).2).2

#print axioms rotated_z_expansion
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
