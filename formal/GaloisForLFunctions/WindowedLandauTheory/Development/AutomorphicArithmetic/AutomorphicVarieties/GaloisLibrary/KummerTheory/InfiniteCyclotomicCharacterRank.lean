import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.AbsoluteCharacterExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.InertiaAtDivisorsCompact
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLevelCharacterRank
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IncreasingUnionCardinality
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.FerreroWashingtonBound

/-! The finite-level Ferrero–Washington bound persists at the
infinite cyclotomic level. Away from the cyclotomic prime, inertia
already fixes the entire tower. At that prime compactness lets the
unramifiedness condition descend to a finite level. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open Set

namespace UpperTheory.V.Kum

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime]

theorem card_infiniteCyclotomic_unramified_characters_of_level_bound (b : ℕ)
    (hb : ∀ n, 2 ≤ n →
      let X := UnramifiedPrimeCharacters l (cyclotomicFixingSubgroup F Ω l n)
      Finite X ∧ Nat.card X ≤ b) :
    let X := UnramifiedPrimeCharacters l (infiniteCyclotomicFixingSubgroup F Ω l)
    Finite X ∧ Nat.card X ≤ b := by
  intro X
  let L := cyclotomicFixingSubgroup F Ω l
  let H := infiniteCyclotomicFixingSubgroup F Ω l
  have hHL (n : ℕ) : H ≤ L n := iInf_le L n
  have hH : (H : Set (G F Ω)) = ⋂ n, (L n : Set (G F Ω)) := by
    ext x
    exact Subgroup.mem_iInf.trans Set.mem_iInter.symm
  have hL := cyclotomicFixingSubgroup_antitone F Ω l
  let restrict (n : ℕ) : UnramifiedPrimeCharacters l (L n) → X :=
    restrictUnramifiedPrimeCharacter (hHL n)
  let S (n : ℕ) := Set.range (restrict (n + 2))
  have hmono : Monotone S := by
    rintro i j hij χ ⟨ψ, rfl⟩
    let θ := restrictUnramifiedPrimeCharacter (hL (Nat.add_le_add_right hij 2)) ψ
    exact ⟨θ, Subtype.ext (MonoidHom.ext fun _ => rfl)⟩
  refine finite_card_of_increasing_cover S b hmono ?_ ?_
  · intro χ
    let C : Set (G F Ω) := {σ | ∃ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 ∧ σ ∈ Ine (F := F) A}
    have hC : IsClosed C := (isCompact_inertia_at_divisors (F := F) (Ω := Ω)
      (Fact.out : l.Prime).ne_zero).isClosed
    obtain ⟨n, ψ, hψ, hv, he⟩ := extend_absolute_character H L hL
      (isClosed_cyclotomicFixingSubgroup F Ω l) hH χ.val χ.2.1 C hC
      (by rintro x ⟨A, _, hA⟩; exact χ.2.2 A x hA)
    have hI (A : ValuationSubring Ω) (x : L n) (hx : x.val ∈ Ine (F := F) A) : ψ x = 1 := by
      by_cases hA : A.valuation (l : Ω) < 1
      · exact hv x ⟨A, hA, hx⟩
      · let y : H := ⟨x.val, inertia_le_infiniteCyclotomicFixingSubgroup F Ω l A hA hx⟩
        exact (he y x.2).trans (χ.2.2 A y hx)
    let θ : UnramifiedPrimeCharacters l (L n) := ⟨ψ, hψ, hI⟩
    let θ' := restrictUnramifiedPrimeCharacter (hL (Nat.le_add_right n 2)) θ
    exact ⟨n, θ', Subtype.ext (MonoidHom.ext fun x => he x (hHL n x.2))⟩
  · intro n
    obtain ⟨hfin, hnat⟩ := hb (n + 2) (by omega)
    exact ⟨Finite.of_surjective _ (Set.rangeFactorization_surjective (f := restrict (n + 2))),
      (Finite.card_range_le (restrict (n + 2))).trans hnat⟩

theorem ferreroWashington_infiniteCyclotomic_unramified_characters
    [IsAbelianGalois ℚ F] (hμ : ∃ ζ : F, IsPrimitiveRoot ζ (if l = 2 then 4 else l)) :
    ∃ r, ∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω],
      let X := UnramifiedPrimeCharacters l (infiniteCyclotomicFixingSubgroup F Ω l)
      Finite X ∧ Nat.card X ≤ l ^ r := by
  obtain ⟨r, hr⟩ := FW.ferreroWashington l F hμ
  refine ⟨r, fun Ω _ _ _ => card_infiniteCyclotomic_unramified_characters_of_level_bound F Ω l _ ?_⟩
  intro n hn
  letI := (fnCyc F Ω l n).1
  obtain ⟨hfin, hcard⟩ := card_cyclotomicLevel_unramified_characters F Ω l n hn
  exact ⟨hfin, hcard.trans (hr n (Fn F Ω l n))⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.ferreroWashington_infiniteCyclotomic_unramified_characters
