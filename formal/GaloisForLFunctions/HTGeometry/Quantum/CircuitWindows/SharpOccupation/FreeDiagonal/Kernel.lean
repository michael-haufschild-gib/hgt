import GaloisForLFunctions.RHTower.UnitaryEulerFactorRigidity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryDiagonal

/-! # Energy-basis readings of a free diagonal layer -/

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- The term contributed by one diagonal phase to every eigenline
reading of the circuit. Both frames are expressed in the energy basis. -/
def column (W V : Mat I) (w : ℂ) (j : I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => W i j*w*conj (V i j))

theorem diagonal_reading (W V : Mat I) (w : I → ℂ) (i : I) :
    (W*diagonal w*star V) i i=∑ j, (column W V (w j) j) i := by
  classical
  rw [mul_apply]
  simp [column]

/-- Delocalization in one of the two frames bounds the total squared
column norm independently of the other unitary and all the phases. -/
theorem column_energy (W V : Mat I) (hV : V∈unitary _) (w : I → ℂ) (hw : ∀ j, ‖w j‖=1)
    {κ : ℝ} (hW : ∀ i j, ‖W i j‖^2≤κ) :
    ∑ j, ‖column W V (w j) j‖^2 ≤ κ*Fintype.card I := by
  have hrow (i : I) : ∑ j, ‖V i j‖^2=1 := by
    simpa only [Complex.sq_norm] using RHTower.sum_normSq_row_of_mem_unitary hV i
  have h (i j : I) : ‖W i j*w j*conj (V i j)‖^2≤κ*‖V i j‖^2 := by
    simp only [norm_mul,hw,mul_one,Complex.norm_conj,mul_pow]
    exact mul_le_mul_of_nonneg_right (hW i j) (sq_nonneg _)
  calc
    _ = ∑ i, ∑ j, ‖W i j*w j*conj (V i j)‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact sum_comm
    _ ≤ ∑ i, ∑ j, κ*‖V i j‖^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by
      simp only [←mul_sum,hrow,mul_one,sum_const,card_univ,nsmul_eq_mul]
      exact mul_comm ..

#print axioms column_energy
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
