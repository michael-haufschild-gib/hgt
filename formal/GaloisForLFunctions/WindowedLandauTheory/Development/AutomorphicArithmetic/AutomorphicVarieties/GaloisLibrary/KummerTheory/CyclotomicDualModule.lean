import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Statement

/-! The p-adic dual of the locally constant character module of the
infinite cyclotomic fixing group. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum

namespace UpperTheory.V.Tower

abbrev XN (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω]
    (N : ℕ) := XDual N (cycZ L Ω l).ker ℤ_[l] (QZ l) →ₗ[ℤ_[l]] QZ l

abbrev XX (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] :=
  XN l L (AlgebraicClosure L) 1

abbrev XP (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L] :=
  XN l L (AlgebraicClosure L) l

end UpperTheory.V.Tower
