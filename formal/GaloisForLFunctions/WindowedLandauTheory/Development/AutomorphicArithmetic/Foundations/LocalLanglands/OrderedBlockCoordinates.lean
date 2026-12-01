import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import Mathlib.Data.Finset.Sort

/-! The occupied labels of a finite flag can be numbered in order,
with each fibre given its own finite matrix coordinates. -/

noncomputable section

namespace GlobalTheory.GLp

theorem exists_orderedBlockCoordinates {n : ℕ} (b : Fin n → ℕ) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : (Σ a : Fin m, Fin (d a)) ≃ Fin n),
      ∀ i j, parabolicLabel d e i ≤ parabolicLabel d e j ↔ b i ≤ b j := by
  classical
  let B := Finset.univ.image b
  let eB := B.orderIsoOfFin rfl
  let rank (i : Fin n) : Fin B.card :=
    eB.symm ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
  let d (a : Fin B.card) := Fintype.card {i : Fin n // rank i = a}
  let e := (Equiv.sigmaCongrRight fun a : Fin B.card =>
    (Fintype.equivFin {i : Fin n // rank i = a}).symm).trans (Equiv.sigmaFiberEquiv rank)
  refine ⟨B.card, d, e, fun i j => ?_⟩
  have hr (i : Fin n) : (e.symm i).1 = rank i := by
    change ((Equiv.sigmaCongrRight fun a : Fin B.card =>
      (Fintype.equivFin {i : Fin n // rank i = a}).symm).symm
        ((Equiv.sigmaFiberEquiv rank).symm i)).1 = rank i
    rfl
  change (e.symm i).1.val ≤ (e.symm j).1.val ↔ b i ≤ b j
  rw [hr, hr]
  exact eB.symm.le_iff_le

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_orderedBlockCoordinates
