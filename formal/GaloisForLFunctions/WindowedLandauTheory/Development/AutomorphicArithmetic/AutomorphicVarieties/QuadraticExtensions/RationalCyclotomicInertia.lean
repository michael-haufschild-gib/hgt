import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicComposita
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicFixingCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.GlobalA

/-! Inertia fixes roots of unity of order prime to the residue
characteristic. Consequently the modular cyclotomic character
vanishes on inertia at every place prime to the conductor. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Two

variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem inertia_le_galChar_ker (m : ℕ) [NeZero m] (A : ValuationSubring Ω)
    (hAm : ¬ A.valuation (m : Ω) < 1) : Ine (F := ℚ) A ≤ (galChar Ω m).ker := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  intro g hg
  have hv : A.valuation ζ ≤ 1 :=
    (valuation_eq_one_of_pow_eq_one A (NeZero.ne m) hζ.pow_eq_one).le
  have hf : g ζ = ζ := eq_of_pow_eq_one A hAm (by rw [← map_pow, hζ.pow_eq_one, map_one])
    hζ.pow_eq_one (hg.2 ζ hv)
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  simpa only [Nat.cast_one, Units.val_one] using
    galChar_eq_of_primitiveRoot Ω m g ζ hζ 1 (hf.trans (pow_one ζ).symm)

theorem cycZ_ker_le_galChar_primePow_ker (l : ℕ) [Fact l.Prime] (n : ℕ) :
    (cycZ ℚ Ω l).ker ≤ (galChar Ω (l ^ n)).ker := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  intro g hg
  have h₁ : ((cycZ ℚ Ω l g).val.toZModPow n) = 1 := by
    rw [MonoidHom.mem_ker.mp hg, Units.val_one, map_one]
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  rw [← Units.val_one] at h₁
  change ((cyclotomicCharacter Ω l g.toRingEquiv).val.toZModPow n) = _ at h₁
  rw [cyclotomicCharacter.toZModPow] at h₁
  exact h₁

theorem inertia_le_cycZ_ker (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω)
    (hA : ¬ A.valuation (l : Ω) < 1) :
    Ine (F := ℚ) A ≤ (cycZ ℚ Ω l).ker := by
  rw [← Kum.infiniteCyclotomicFixingSubgroup_eq_ker_cycZ]
  exact Kum.inertia_le_infiniteCyclotomicFixingSubgroup ℚ Ω l A hA

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.inertia_le_galChar_ker
