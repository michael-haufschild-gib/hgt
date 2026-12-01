import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global
import Mathlib.Data.ZMod.Basic

/-! Prime-exponent characters with open kernel that vanish on inertia,
and their restrictions to subgroups. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

def UnramifiedPrimeCharacters (l : ℕ) (H : Subgroup (G F Ω)) :=
  {χ : H →* Multiplicative (ZMod l) //
    IsOpen (χ.ker : Set H) ∧ ∀ (A : ValuationSubring Ω) (x : H), x.val ∈ Ine (F := F) A → χ x = 1}

def restrictUnramifiedPrimeCharacter {l : ℕ} {H L : Subgroup (G F Ω)} (h : H ≤ L)
    (χ : UnramifiedPrimeCharacters l L) : UnramifiedPrimeCharacters l H :=
  ⟨χ.val.comp (Subgroup.inclusion h), χ.2.1.preimage (continuous_subtype_val.subtype_mk _),
    fun A x hx => χ.2.2 A (Subgroup.inclusion h x) hx⟩

end UpperTheory.V.Kum
