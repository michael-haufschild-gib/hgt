import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.CommutatorBounds.Sectors.Inverse
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.NormalForm
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Finite-time dephasing around a separated energy table -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open Matrix DiagonalSynthesis.CommutatorBounds.Sectors
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Keeping the full energy-diagonal part of an arbitrary perturbation leaves
an error linear in its strength plus a term quadratic in strength times time. -/
theorem separated_dephasing [Nonempty I] (d : I → ℝ) (V : Matrix I I ℂ) (hV : IsSelfAdjoint V)
    {g : ℝ} (hg : 0 < g) (hs : ∀ i j, i ≠ j → g ≤ |d i-d j|) (t : ℝ) :
    let D := diagonal fun i => (d i:ℂ)
    let A := diagonal fun i => V i i
    ‖unitaryEvolution (D+V) t-unitaryEvolution (D+A) t‖ ≤
      4*(1+|t| *‖V‖)*(Real.sqrt packConstant/g)*‖V‖ := by
  intro D A
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hd : Function.Injective d := by
    intro i j he
    by_contra h
    have hh := hs i j h
    rw [he,sub_self,abs_zero] at hh
    exact hg.not_ge hh
  have hdsa : IsSelfAdjoint D := by
    change (diagonal _)ᴴ = diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hasa : IsSelfAdjoint A := by
    change (diagonal _)ᴴ = diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact congrArg (fun M : Matrix I I ℂ => M i i) hV.star_eq
  have hA : ‖A‖ ≤ ‖V‖ := by
    dsimp only [A]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_entry_le_l2_opNorm V i i
  let X := inverse id d (V-A)
  have haxis : Across id (V-A) := by
    intro i j he
    change i=j at he
    subst j
    simp only [Matrix.sub_apply,A,Matrix.diagonal_apply_eq,sub_self]
  have hx := commutator_inverse id d hd (V-A) haxis
  have hnorm := norm_inverse_le id d hg hs (V-A)
  have hdis : ‖V-A‖ ≤ 2*‖V‖ := (norm_sub_le _ _).trans (by linarith only [hA])
  let c := Real.sqrt packConstant/g
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hg.le
  have hX : ‖X‖ ≤ c*(2*‖V‖) := hnorm.trans (mul_le_mul_of_nonneg_left hdis hc)
  have he := Dephasing.field_evolution_bound D V A X hdsa hV hasa hx 1 t
  simp only [one_smul,abs_one,one_pow,mul_one] at he
  change ‖unitaryEvolution (D+V) t-unitaryEvolution (D+A) t‖ ≤ _ at he
  have hE : ‖X*A-V*X‖ ≤ 2*‖V‖*‖X‖ := by
    calc _ ≤ ‖X*A‖+‖V*X‖ := norm_sub_le _ _
         _ ≤ ‖X‖*‖A‖+‖V‖*‖X‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
         _ ≤ ‖X‖*‖V‖+‖V‖*‖X‖ := add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) le_rfl
         _ = _ := by ring
  calc
    _ ≤ 2*‖X‖+|t| *‖X*A-V*X‖ := he
    _ ≤ 2*‖X‖+|t| *(2*‖V‖*‖X‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (abs_nonneg _))
    _ = (2+2*|t| *‖V‖)*‖X‖ := by ring
    _ ≤ (2+2*|t| *‖V‖)*(c*(2*‖V‖)) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by dsimp only [c]; ring

#print axioms separated_dephasing
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
