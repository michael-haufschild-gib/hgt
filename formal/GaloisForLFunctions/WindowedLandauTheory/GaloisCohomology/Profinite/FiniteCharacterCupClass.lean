import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCharacterCarry
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-! A fixed coefficient paired with a rational circle character gives
the degree-two class of its integral carry. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

variable {R G H : Type} [CommRing R] [Group G] [Group H] (A : Rep R G) (B : Rep R H)

theorem charCocycle_add_identity (χ : Additive G →+ AddCircle (1 : ℚ)) (g h j : G) :
    charCocycle χ (g * h, j) + charCocycle χ (g, h) =
      charCocycle χ (h, j) + charCocycle χ (g, h * j) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [charCocycle_cast, mul_assoc]
  abel

/-- The cup of the integral connecting cocycle with an invariant coefficient. -/
noncomputable def characterCupCocycle (χ : Additive G →+ AddCircle (1 : ℚ))
    (a : A.ρ.invariants) : cocycles₂ A :=
  ⟨fun p => charCocycle χ p • (a : A), by
    rw [mem_cocycles₂_iff]
    intro g h j
    change charCocycle χ (g * h, j) • (a : A) + charCocycle χ (g, h) • (a : A) =
      A.ρ g (charCocycle χ (h, j) • (a : A)) + charCocycle χ (g, h * j) • (a : A)
    rw [map_zsmul, a.2 g, ← add_zsmul, ← add_zsmul, charCocycle_add_identity]⟩

/-- Cup product of a fixed class in degree zero with the integral character class. -/
noncomputable def finiteCharacterCup (χ : Additive G →+ AddCircle (1 : ℚ)) :
    A.ρ.invariants →+ H2 A where
  toFun a := H2π A (characterCupCocycle A χ a)
  map_zero' := by
    have h : characterCupCocycle A χ 0 = 0 := by
      apply Subtype.ext
      funext p
      exact zsmul_zero _
    rw [h, map_zero]
  map_add' a b := by
    have h : characterCupCocycle A χ (a + b) =
        characterCupCocycle A χ a + characterCupCocycle A χ b := by
      apply Subtype.ext
      funext p
      exact zsmul_add _ _ _
    rw [h, map_add]

theorem finiteCharacterCup_map (φ : H →* G) (f : Rep.res φ A ⟶ B)
    (χ : Additive G →+ AddCircle (1 : ℚ)) (a : A.ρ.invariants) :
    groupCohomology.map φ f 2 (finiteCharacterCup A χ a) =
      finiteCharacterCup B (χ.comp φ.toAdditive)
        ⟨f.hom (a : A), fun g => by
          rw [← Rep.hom_comm_apply f]
          exact congrArg f.hom (a.2 (φ g))⟩ := by
  change groupCohomology.map φ f 2 (H2π A (characterCupCocycle A χ a)) = _
  rw [H2π_comp_map_apply]
  change H2π B (mapCocycles₂ φ f (characterCupCocycle A χ a)) =
    H2π B (characterCupCocycle B (χ.comp φ.toAdditive) _)
  apply congrArg (fun c : cocycles₂ B => H2π B c)
  apply Subtype.ext
  funext p
  change f.hom (charCocycle χ (φ p.1, φ p.2) • (a : A)) =
    charCocycle (χ.comp φ.toAdditive) p • f.hom (a : A)
  rw [map_zsmul]
  rfl

private noncomputable def characterLiftAdd (χ ψ : Additive G →+ AddCircle (1 : ℚ)) (g : G) : ℚ :=
  reprIco ((χ + ψ) (Additive.ofMul g)) -
    reprIco (χ (Additive.ofMul g)) - reprIco (ψ (Additive.ofMul g))

private theorem characterLiftAdd_floor_cast (χ ψ : Additive G →+ AddCircle (1 : ℚ)) (g : G) :
    ((⌊characterLiftAdd χ ψ g⌋ : ℤ) : ℚ) = characterLiftAdd χ ψ g := by
  have h : (characterLiftAdd χ ψ g : AddCircle (1 : ℚ)) = 0 := by
    simp only [characterLiftAdd, AddCircle.coe_sub, coe_reprIco, AddMonoidHom.add_apply]
    abel
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  rw [zsmul_one] at hn
  rw [← hn, Int.floor_intCast]

theorem finiteCharacterCup_add_character (χ ψ : Additive G →+ AddCircle (1 : ℚ))
    (a : A.ρ.invariants) :
    finiteCharacterCup A (χ + ψ) a = finiteCharacterCup A χ a + finiteCharacterCup A ψ a := by
  change H2π A (characterCupCocycle A (χ + ψ) a) =
    H2π A (characterCupCocycle A χ a) + H2π A (characterCupCocycle A ψ a)
  rw [← map_add, H2π_eq_iff]
  refine ⟨fun g => ⌊characterLiftAdd χ ψ g⌋ • (a : A), ?_⟩
  funext p
  obtain ⟨g, h⟩ := p
  change A.ρ g (⌊characterLiftAdd χ ψ h⌋ • (a : A)) -
      ⌊characterLiftAdd χ ψ (g * h)⌋ • (a : A) + ⌊characterLiftAdd χ ψ g⌋ • (a : A) =
    charCocycle (χ + ψ) (g, h) • (a : A) -
      (charCocycle χ (g, h) • (a : A) + charCocycle ψ (g, h) • (a : A))
  simp only [map_zsmul, a.2 g, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
  apply congrArg (fun m : ℤ => m • (a : A))
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [characterLiftAdd_floor_cast, charCocycle_cast]
  unfold characterLiftAdd
  abel

/-- The character variable of the cup pairing is additive. -/
noncomputable def finiteCharacterCupCharacter (a : A.ρ.invariants) :
    (Additive G →+ AddCircle (1 : ℚ)) →+ H2 A where
  toFun χ := finiteCharacterCup A χ a
  map_zero' := by
    have h := finiteCharacterCup_add_character A 0 0 a
    apply add_left_cancel (a := finiteCharacterCup A 0 a)
    simpa only [zero_add, add_zero] using h.symm
  map_add' χ ψ := finiteCharacterCup_add_character A χ ψ a

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteCharacterCup
#print axioms GroundTheory.ProfCoh.finiteCharacterCup_map
#print axioms GroundTheory.ProfCoh.finiteCharacterCup_add_character
