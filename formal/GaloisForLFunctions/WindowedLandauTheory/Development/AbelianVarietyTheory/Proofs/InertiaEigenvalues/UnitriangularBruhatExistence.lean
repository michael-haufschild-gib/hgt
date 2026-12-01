import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.UnitriangularMonomialCosets
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UpperUnitriangularBruhat

/-! The upper unitriangular Bruhat decomposition over the prime field. -/

noncomputable section

open WindowedLandauTheory.MainNotions.ArithmeticCylinders

namespace GlobalTheory.GLq

/-- Upper unitriangular operations on both sides reduce any invertible
matrix to a permutation with nonzero column entries. -/
theorem exists_unitriangular_monomial (g : ℕ) [Fact g.Prime] (n : ℕ) (A : Gn g n) :
    ∃ (l r : upperUnitriangular g n) (σ : Equiv.Perm (Fin n)) (c : Fin n → (ZMod g)ˣ),
      A = (l : Gn g n) * monomialUnit σ c * r := by
  obtain ⟨l, r, σ, c, h⟩ := GlobalTheory.GLp.exists_unitriangular_monomial (ZMod g) n A
  have hσ : GlobalTheory.GLp.matrixMonomialUnit σ c = monomialUnit σ c := Units.ext rfl
  rw [hσ] at h
  exact ⟨⟨l.val, mem_upperUnitriangular.mpr ((GlobalTheory.GLp.mem_standardUnipotent_iff _).mp l.2)⟩,
    ⟨r.val, mem_upperUnitriangular.mpr ((GlobalTheory.GLp.mem_standardUnipotent_iff _).mp r.2)⟩,
    σ, c, h⟩

end GlobalTheory.GLq
