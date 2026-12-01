import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.WhittakerCharacter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UpperUnitriangularPivot

/-! Pivot isolation over the prime field. -/

noncomputable section

open WindowedLandauTheory.MainNotions.ArithmeticCylinders

namespace GlobalTheory.GLq

variable {g : ℕ} [Fact g.Prime]

/-- The bottommost nonzero entry of the first column can be isolated from
its row and column by upper unitriangular operations. -/
theorem exists_unitriangular_pivot {n : ℕ} (A : Gn g (n + 1)) :
    ∃ (a b : upperUnitriangular g (n + 1)) (p : Fin (n + 1)) (v : (ZMod g)ˣ),
      let B : Mt g (n + 1) := ((a : Gn g (n + 1)) * A * b : Gn g (n + 1))
      B p 0 = v ∧ (∀ i, i ≠ p → B i 0 = 0) ∧ (∀ j, j ≠ 0 → B p j = 0) := by
  obtain ⟨a, b, p, v, h⟩ := GlobalTheory.GLp.exists_unitriangular_pivot (K := ZMod g) A
  refine ⟨⟨a.val, mem_upperUnitriangular.mpr ((GlobalTheory.GLp.mem_standardUnipotent_iff _).mp a.2)⟩,
    ⟨b.val, mem_upperUnitriangular.mpr ((GlobalTheory.GLp.mem_standardUnipotent_iff _).mp b.2)⟩,
    p, v, h⟩

end GlobalTheory.GLq
