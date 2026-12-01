import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.InfiniteCyclotomicCharacterRank
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters

/-! Ferrero–Washington bounds the prime-exponent additive character
module of the full cyclotomic character kernel. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

theorem card_xDual_cyclotomicKernel
    (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F]
    (hμ : ∃ ζ : F, IsPrimitiveRoot ζ (if l = 2 then 4 else l)) :
    ∃ r, ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω],
      let X := XDual 1 (cycZ F Ω l).ker (ZMod l) (ZMod l)
      Finite X ∧ Nat.card X ≤ l ^ r := by
  obtain ⟨r, h⟩ := ferreroWashington_infiniteCyclotomic_unramified_characters (F := F) (l := l) hμ
  refine ⟨r, fun Ω _ _ _ => ?_⟩
  have he := h Ω
  rw [infiniteCyclotomicFixingSubgroup_eq_ker_cycZ] at he
  obtain ⟨hf, hc⟩ := he
  letI := hf
  let e := xDualOneEquivUnramifiedPrimeCharacters l (cycZ F Ω l).ker
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).le.trans hc⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.card_xDual_cyclotomicKernel
