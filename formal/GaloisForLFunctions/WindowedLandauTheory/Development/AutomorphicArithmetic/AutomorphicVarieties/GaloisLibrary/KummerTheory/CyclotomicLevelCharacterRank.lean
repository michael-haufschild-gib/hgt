import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedPrimeCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingSubgroups
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.UnramifiedAbsoluteCharacterFactor

/-! The unramified characters of a finite cyclotomic level inject
into the characters of its ordinary class group. -/

noncomputable section

open NumberField IntermediateField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

variable (F Ω) [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]

theorem card_cyclotomicLevel_unramified_characters (n : ℕ) (hn : 2 ≤ n) :
    let E := Fn F Ω l n
    let X := UnramifiedPrimeCharacters l (cyclotomicFixingSubgroup F Ω l n)
    Finite X ∧ Nat.card X ≤ (powMonoidHom l : ClassGroup (𝓞 E) →* ClassGroup (𝓞 E)).range.index := by
  intro E X
  letI : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  letI : IsTotallyComplex E := (fnCyc F Ω l n).2.2 hn
  obtain ⟨hY, hcard⟩ := GlobalTheory.Reciprocity.card_unramified_absolute_characters_le_classGroup E Ω l
  let Y := {χ : Gal(Ω/E) →* Multiplicative (ZMod l) //
    IsOpen (χ.ker : Set Gal(Ω/E)) ∧ ∀ A : ValuationSubring Ω, Ine (F := E) A ≤ χ.ker}
  letI : Finite Y := hY
  let e := E.fixingSubgroupEquiv
  let f (χ : X) : Y := ⟨χ.val.comp e.symm.toMonoidHom,
    χ.2.1.preimage (continuous_cyclotomicFixingSubgroup_equiv_symm F Ω l n),
    fun A σ hσ => χ.2.2 A (e.symm σ) ⟨mem_Dec.mpr (mem_Dec.mp hσ.1), hσ.2⟩⟩
  have hi : Function.Injective f := by
    intro χ θ h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have he := congrArg (fun q : Y => q.val (e x)) h
    change χ.val (e.symm (e x)) = θ.val (e.symm (e x)) at he
    simpa only [MulEquiv.symm_apply_apply] using he
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hcard⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.card_cyclotomicLevel_unramified_characters
