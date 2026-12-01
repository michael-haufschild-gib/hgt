import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.PhysicalPhases

/-! # Number of energy levels outside the closing pair -/

open Set Filter Matrix MeasureTheory Real Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves
noncomputable section

theorem card_outside {I : Type} [Fintype I] [DecidableEq I] (i j : I) (hne : i≠j) :
    Fintype.card (Outside i j)=Fintype.card I-2 := by
  let S := (univ.erase i).erase j
  let e : Outside i j ≃ ↥S := Equiv.subtypeEquivRight (fun k => by
    change (k≠i ∧ k≠j) ↔ k ∈ (Finset.univ.erase i).erase j
    simp [and_comm])
  rw [Fintype.card_congr e,Fintype.card_coe]
  simp only [S,card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ i),card_univ]
  omega

end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves
