import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.QuadraticCyclotomicRankStep
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import Mathlib.Tactic.Ring

/-! The two added primes cost at most six times the base degree in
binary rank. The two quadratic adjunctions then multiply the rank
bound by four. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.V.FW UpperTheory.V.Kum

namespace UpperTheory.V.Two

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem xDualOne_eq_charOff (U : Subgroup (G ℚ Ω)) :
    XDual 1 U (ZMod 2) (ZMod 2) = CharOff U (inertiaAwayFrom 1) 2 := by
  ext φ
  constructor
  · rintro ⟨hφ, hadd, hI, _⟩
    refine ⟨hφ, hadd, ?_⟩
    rintro u ⟨A, _, hu⟩
    exact hI A u hu
  · rintro ⟨hφ, hadd, hI⟩
    refine ⟨hφ, hadd, fun A u hu => hI u ⟨A, by simp, hu⟩, ?_⟩
    intro A hA
    simp at hA

private theorem xDual_le_charOff (U : Subgroup (G ℚ Ω)) (N : ℕ) :
    XDual 1 U (ZMod 2) (ZMod 2) ≤ CharOff U (inertiaAwayFrom N) 2 := by
  intro φ hφ
  refine ⟨hφ.1, hφ.2.1, ?_⟩
  rintro u ⟨A, _, hA⟩
  exact hφ.2.2.1 A u hA

theorem dyadic_abelian_character_bound (M : AbF) (q d g : ℕ) [Fact q.Prime] [Fact d.Prime]
    (hq8 : q % 8 = 3) (hd16 : d % 16 = 7) (hcop : (q * d).Coprime M.m)
    (hbase : Finite (XDual 1 (dyadicCyclotomicSubgroup Ω (withI M)) (ZMod 2) (ZMod 2)) ∧
      Nat.card (XDual 1 (dyadicCyclotomicSubgroup Ω (withI M)) (ZMod 2) (ZMod 2)) ≤ 2 ^ g) :
    Finite (XDual 1 (dyadicCyclotomicSubgroup Ω (base2 M q d)) (ZMod 2) (ZMod 2)) ∧
      Nat.card (XDual 1 (dyadicCyclotomicSubgroup Ω (base2 M q d)) (ZMod 2) (ZMod 2)) ≤
        2 ^ (4 * (g + 6 * M.deg)) := by
  have hq2 : q.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hd2 : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [xDualOne_eq_charOff] at hbase
  let V := dyadicCyclotomicSubgroup Ω (withI M)
  have hVM : V = dyadicCyclotomicSubgroup Ω M := dyadicCyclotomicSubgroup_withI Ω M
  have hqOrb : PlaceOrbitBound V q (2 * M.deg) := by
    rw [hVM]
    exact placeOrbitBound_dyadicCyclotomicSubgroup Ω M q 2 (Or.inl ⟨hq8, rfl⟩)
  have hdOrb : PlaceOrbitBound V d (4 * M.deg) := by
    rw [hVM]
    exact placeOrbitBound_dyadicCyclotomicSubgroup Ω M d 4 (Or.inr ⟨hd16, rfl⟩)
  have hqI (A : ValuationSubring Ω) (hA : A.valuation (q : Ω) < 1) : Ine (F := ℚ) A ≤ V := by
    rw [hVM]
    exact inertia_le_dyadicCyclotomicSubgroup Ω M q
      (hq2.mul_right (Nat.Coprime.coprime_mul_right hcop)) A hA
  have hdI (A : ValuationSubring Ω) (hA : A.valuation (d : Ω) < 1) : Ine (F := ℚ) A ≤ V := by
    rw [hVM]
    exact inertia_le_dyadicCyclotomicSubgroup Ω M d
      (hd2.mul_right (Nat.Coprime.coprime_mul_left hcop)) A hA
  have h₁ := finite_card_characters_of_adjoinRamifiedPrime V 1 q 2 _ _ hq2 hqOrb hqI hbase
  rw [one_mul] at h₁
  have h₂ := finite_card_characters_of_adjoinRamifiedPrime V q d 2 _ _ hd2 hdOrb hdI h₁
  have h₃ := finite_card_charOff_of_quad Ω (withI M) q (q * d) _ (dvd_mul_right _ _) h₂
  have h₄ := finite_card_charOff_of_quad Ω ((withI M).sup (AbF.quad q)) d (q * d) _
    (dvd_mul_left _ _) h₃
  let U := dyadicCyclotomicSubgroup Ω (base2 M q d)
  let i := Submodule.inclusion (xDual_le_charOff U (q * d))
  letI : Finite (CharOff U (inertiaAwayFrom (q * d)) 2) := h₄.1
  refine ⟨Finite.of_injective i (Submodule.inclusion_injective _),
    (Nat.card_le_card_of_injective i (Submodule.inclusion_injective _)).trans (h₄.2.trans ?_)⟩
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  exact le_of_eq (by ring)

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.dyadic_abelian_character_bound
