import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicDualModule
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.FiniteModuleGeneratorBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.PadicGaloisCharacterDual
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicAdditiveCharacterRank

/-! The linear duals of the cyclotomic character modules of a fixed
abelian field have a common generator bound. Imposing additional
decomposition conditions can only decrease the prime character rank. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum

namespace UpperTheory.V.Tower

theorem genLE_cyclotomicKernel_of_card (l : ℕ) [Fact l.Prime]
    (L : Type) [Field L] [NumberField L] (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
    (N r : ℕ) (h : let D := XDual 1 (cycZ L Ω l).ker (ZMod l) (ZMod l)
                  Finite D ∧ Nat.card D ≤ l ^ r) :
    GenLE ℤ_[l] (XN l L Ω N) r := by
  let H := (cycZ L Ω l).ker
  letI : Finite (XDual 1 H (ZMod l) (ZMod l)) := h.1
  have hle : XDual N H (ZMod l) (ZMod l) ≤ XDual 1 H (ZMod l) (ZMod l) := by
    intro φ hφ
    exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun A hA => by simp only [Nat.cast_one, map_one, lt_irrefl] at hA⟩
  let f := Submodule.inclusion hle
  have hf := Submodule.inclusion_injective hle
  exact xDual_padicQuotient_dual_generated L Ω l N r H
    (isClosed_singleton.preimage (continuous_cycZ L Ω l))
    ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans h.2⟩

theorem fixedCyclotomicTower_genLE (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] (hμ : ∃ ζ : L, IsPrimitiveRoot ζ (if l = 2 then 4 else l)) :
    ∃ r, ∀ (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (N : ℕ),
      GenLE ℤ_[l] (XN l L Ω N) r := by
  obtain ⟨r, hr⟩ := card_xDual_cyclotomicKernel l L hμ
  refine ⟨r, fun Ω _ _ _ N => ?_⟩
  exact genLE_cyclotomicKernel_of_card l L Ω N r (hr Ω)

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.fixedCyclotomicTower_genLE
