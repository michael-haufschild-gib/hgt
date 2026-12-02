import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicRootDepth

/-! The initial roots of unity bound the cyclotomic prime by one more than the field degree. -/

open NumberField

namespace UpperTheory.V.Tower

theorem cyclotomicPrime_le_degree :
    ∀ (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L], HasMuQ l L → l ≤ Module.finrank ℚ L + 1 := by
  intro l hl L _ _ hL
  obtain ⟨ζ, hζ⟩ := hL
  have hp := hl.out
  by_cases h2 : l = 2
  · subst h2
    have := Module.finrank_pos (R := ℚ) (M := L)
    omega
  · have hζ' : IsPrimitiveRoot ζ l := by simpa [UpperTheory.V.FW.ee, h2] using hζ
    have hdeg := minpoly.natDegree_le (A := ℚ) ζ
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ' hp.pos, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp] at hdeg
    omega

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.cyclotomicPrime_le_degree
