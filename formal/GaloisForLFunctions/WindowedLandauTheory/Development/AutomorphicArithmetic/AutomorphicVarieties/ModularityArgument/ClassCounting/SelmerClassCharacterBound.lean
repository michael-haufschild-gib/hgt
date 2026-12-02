import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerCharacterEquiv
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.EquivariantCyclotomicClassCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.UniformCyclotomicSelmerCharacterBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerLengthBoundStatements
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicLengthOfFiniteFiltrations

/-! The uniform finite-layer divisor bound controls the cardinality and
p-adic length of the global Selmer group. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology
open UpperTheory.V UpperTheory.V.Kum UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.ZK

theorem sSha : SSha := by
  intro L _ _ hComplex l c E B _ hTop hE hb
  let Ω := AlgebraicClosure L
  have hμ : HasMuQ l L := by
    apply (hasMuQ_iff_le_cZero l L).mpr
    have hc := (exists_primitiveRoot_iff_le_cZero l L c).mp hTop.2.2.1
    rw [UpperTheory.V.FW.ee]
    split_ifs with h
    · exact (hTop.2.1 h).trans hc
    · exact hTop.1.trans hc
  have he : (E : ℤ) ≠ 0 := by exact_mod_cast (show E ≠ 0 by omega)
  letI : IsTotallyComplex L := hComplex
  obtain ⟨hfin, hcard⟩ := card_cyclotomicSelmerCharacters_of_level_bound (L := L) (Ω := Ω) l E (max c 2) B (by
    intro n hn
    obtain ⟨ζ, γ, hL, f, hf⟩ := exists_injective_cyclotomicClassCharacters
      (Ω := Ω) l E c n hTop ((le_max_left c 2).trans hn) ((le_max_right c 2).trans hn)
    obtain ⟨hF, hN⟩ := hb (Fn L Ω l n) n ζ γ hL
    letI := hF
    exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hN⟩)
  let e := cyclotomicSelmerCharacterEquiv (F := L) (Ω := Ω) l (E : ℤ) hμ he
  let S := valuationSelmer L Ω l (E : ℤ)
  have hd : absoluteSelmer (absoluteQzTwist L Ω l (E : ℤ)) (Above L l) = S :=
    absoluteSelmer_eq_valuationSelmer l (absoluteQzTwist L Ω l (E : ℤ))
  let e' := ((LinearEquiv.ofEq _ _ hd).symm).trans e
  letI : Finite S := Finite.of_injective e' e'.injective
  obtain ⟨s, hs, hc⟩ := GlobalTheory.exists_length_eq_and_card_eq_pow ℤ_[l] S
  rw [GlobalTheory.card_residueField_padicInt, Nat.card_congr e'.toEquiv] at hc
  exact ⟨s, hs, hc ▸ hcard⟩

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.sSha
