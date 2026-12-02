import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.EnergyWindows.HardBins.Intertwining
import GaloisForLFunctions.HTGeometry.PauliCompleteObserverPythagorasLaw

/-! # Evolution error after a complementary-space correction to trial columns -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.EnergyWindows.HardBins
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem squared_norm (X : Mat I) : hsNormSq X=hsNorm X^2 := by
  rw [hsNorm_sq,hsNormSq,Finset.sum_comm]

/-- Correcting trial columns by Y leaves a generator defect GY. Removing
the correction from both endpoint evolutions costs just twice its norm. -/
theorem corrected_columns {A B G W Y : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcorrect : A*(W+Y)-(W+Y)*B=G*Y) (t : ℝ) :
    hsNorm (unitaryEvolution A t*W-W*unitaryEvolution B t)≤
      (2+|t|*‖G‖)*hsNorm Y := by
  let U : unitaryGroup I ℂ := ⟨_,unitaryEvolution_mem_unitary hA.isSelfAdjoint t⟩
  let V : unitaryGroup I ℂ := ⟨_,unitaryEvolution_mem_unitary hB.isSelfAdjoint t⟩
  let E := U.val*(W+Y)-(W+Y)*V.val
  have hd := evolution_intertwiner hA hB (W+Y) t
  change hsNormSq E≤_ at hd
  rw [hcorrect,squared_norm,squared_norm,←mul_pow] at hd
  have he := (sq_le_sq₀ (hsNorm_nonneg E) (mul_nonneg (abs_nonneg t) (hsNorm_nonneg (G*Y)))).mp hd
  have he' := he.trans (mul_le_mul_of_nonneg_left (hsNorm_mul_le G Y) (abs_nonneg t))
  have hid : U.val*W-W*V.val=(E+Y*V.val)-U.val*Y := by
    dsimp only [E]
    rw [mul_add,add_mul]
    abel
  change hsNorm (U.val*W-W*V.val)≤_
  rw [hid]
  calc
    _ ≤ (hsNorm E+hsNorm (Y*V.val))+hsNorm (U.val*Y) :=
      (norm_sub_le (matVec E+matVec (Y*V.val)) (matVec (U.val*Y))).trans
        (add_le_add (norm_add_le (matVec E) (matVec (Y*V.val))) le_rfl)
    _ ≤ _ := by
      rw [hsNorm_unitaryMulRight_eq,hsNorm_unitaryMulLeft_eq]
      linarith only [he',show |t|*(‖G‖*hsNorm Y)+hsNorm Y+hsNorm Y=(2+|t|*‖G‖)*hsNorm Y by ring]

#print axioms corrected_columns
end
end GaloisForLFunctions.HTGeometry.Dephasing.EnergyWindows.HardBins
