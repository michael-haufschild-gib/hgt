import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.BoundedCyclotomicCharacters
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicInvariantCharacterCovariance
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.IncreasingUnionCardinality

/-! The global Selmer characters are covered by the increasing family
of those coming from bounded characters of a finite cyclotomic layer. -/

noncomputable section

open NumberField UpperTheory.V.Kum

namespace UpperTheory.V.ZK

variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (l E : ℕ) [Fact l.Prime]

local notation "X" => Representation.invariants (cyclotomicCharacterTwist (F := L) (Ω := Ω) l l (E : ℤ))
local notation "Y" => BoundedCyclotomicCharacters (L := L) (Ω := Ω) l E

private def fromLevel (n : ℕ) : Set X :=
  {χ | ∃ ψ : Y n, ψ.toInfinite = invariantCyclotomicCharacterHom l E χ}

private theorem fromLevel_monotone : Monotone (fromLevel (L := L) (Ω := Ω) l E) := by
  rintro n m h χ ⟨ψ, hψ⟩
  exact ⟨ψ.restrict h, (BoundedCyclotomicCharacters.toInfinite_restrict ψ h).trans hψ⟩

private theorem exists_fromLevel (c : ℕ) (χ : X) :
    ∃ n, c ≤ n ∧ χ ∈ fromLevel l E n := by
  obtain ⟨n, hn, ψ, hp, ht, he⟩ := exists_cyclotomicEquivariantCharacter_extension
    l E c (invariantCyclotomicCharacterHom l E χ)
    (invariantCyclotomicCharacterHom_equivariant l E χ)
  exact ⟨n, hn, ⟨⟨ψ, hp, ht⟩, he⟩⟩

private theorem card_fromLevel (n B : ℕ) [Finite (Y n)] (hB : Nat.card (Y n) ≤ B) :
    Finite (fromLevel (L := L) (Ω := Ω) l E n) ∧
      Nat.card (fromLevel (L := L) (Ω := Ω) l E n) ≤ B := by
  classical
  have hψ (χ : fromLevel (L := L) (Ω := Ω) l E n) :
      ∃ ψ : Y n, ψ.toInfinite = invariantCyclotomicCharacterHom l E χ.val := χ.2
  choose f hf using hψ
  have hi : Function.Injective f := by
    intro χ η he
    apply Subtype.ext
    apply invariantCyclotomicCharacterHom_injective l E
    rw [← hf χ, ← hf η, he]
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans hB⟩

theorem card_cyclotomicSelmerCharacters_of_level_bound (c B : ℕ)
    (hb : ∀ n, c ≤ n → Finite (Y n) ∧ Nat.card (Y n) ≤ B) :
    Finite X ∧ Nat.card X ≤ B := by
  let S (n : ℕ) := fromLevel (L := L) (Ω := Ω) l E (max c n)
  refine finite_card_of_increasing_cover S B (fun _ _ h => fromLevel_monotone l E (max_le_max le_rfl h))
    (fun χ => ?_) fun n => ?_
  · obtain ⟨n, hn, hχ⟩ := exists_fromLevel l E c χ
    exact ⟨n, by simpa only [S, max_eq_right hn] using hχ⟩
  · obtain ⟨hf, hB⟩ := hb (max c n) (le_max_left _ _)
    letI := hf
    exact card_fromLevel l E _ B hB

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.card_cyclotomicSelmerCharacters_of_level_bound
