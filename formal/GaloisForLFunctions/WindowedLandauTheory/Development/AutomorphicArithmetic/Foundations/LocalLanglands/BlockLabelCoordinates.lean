import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.Sum

/-! A finite block labelling can be realized by a dependent sum of its
fibres, retaining even the empty blocks between occupied labels. -/

noncomputable section

namespace GlobalTheory.GLp

theorem exists_blockCoordinates {n : ℕ} (b : Fin n → ℕ) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n), parabolicLabel d e = b := by
  classical
  let m := Finset.univ.sup b + 1
  let g (i : Fin n) : Fin m := ⟨b i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  let d (j : Fin m) := Fintype.card {i : Fin n // g i = j}
  let e : (Σ j : Fin m, Fin (d j)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun j => (Fintype.equivFin {i : Fin n // g i = j}).symm).trans
      (Equiv.sigmaFiberEquiv g)
  exact ⟨m, d, e, rfl⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_blockCoordinates
