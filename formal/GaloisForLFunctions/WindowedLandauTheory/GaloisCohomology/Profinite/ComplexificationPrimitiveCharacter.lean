import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclotomicComplexificationLayer
import GaloisForLFunctions.RHTower.Artin.ArtinEulerProductOfACyclotomicCharacterIsAHeckeLSeries

/-! The fourth-root character is faithful on the complexification
layer, so its Galois group has exponent dividing two. -/

noncomputable section

namespace GroundTheory.ProfCoh.CyclotomicLayer

open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.FiniteSubfield
open GaloisForLFunctions

local notation "ℚ̄" => AlgebraicClosure ℚ

abbrev complexificationRelativeField (K : FiniteSubfield) : IntermediateField K.1 ℚ̄ :=
  IntermediateField.extendScalars (le_characterLayer K (cyclotomicMod 4) (isOpen_ker_cyclotomicMod 4))

instance (K : FiniteSubfield) : NumberField (complexificationRelativeField K) :=
  inferInstanceAs (NumberField (complexificationLayer K).1)

instance (K : FiniteSubfield) : IsGalois K.1 (complexificationRelativeField K) :=
  inferInstanceAs (IsGalois K.1 (complexificationLayer K).1)

instance (K : FiniteSubfield) : IsCyclic Gal((complexificationRelativeField K)/K.1) :=
  inferInstanceAs (IsCyclic Gal((complexificationLayer K).1/K.1))

theorem exists_primitiveRoot_with_faithful_character (K : FiniteSubfield) :
    ∃ (z : 𝓞 (complexificationRelativeField K)) (hz : IsPrimitiveRoot z 4),
      Function.Injective (cyclotomicCharacter (G := Gal((complexificationRelativeField K)/K.1)) hz) := by
  let E := complexificationRelativeField K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℚ̄ 4
  have hζE : ζ ∈ E := by
    change ζ ∈ (complexificationLayer K).1
    rw [complexificationLayer_eq_sup, rootsOfUnityField_eq_adjoin hζ]
    exact (le_sup_right : ℚ⟮ζ⟯ ≤ K.1 ⊔ ℚ⟮ζ⟯) (mem_adjoin_simple_self ℚ ζ)
  let z : E := ⟨ζ, hζE⟩
  have hz : IsPrimitiveRoot z 4 :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ E.val.injective
  let tz : 𝓞 E := ⟨z, hz.isIntegral (by decide : 0 < (4 : ℕ))⟩
  have htz : IsPrimitiveRoot tz 4 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 E) E) hz
      (fun _ _ h => Subtype.ext h)
  refine ⟨tz, htz, cyclotomicCharacter_injective (K := K.1) (L := E) (G := Gal(E/K.1)) htz ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : (x : ℚ̄) ∈ adjoin K.1 ({ζ} : Set ℚ̄) := by
    let F := (adjoin K.1 ({ζ} : Set ℚ̄)).restrictScalars ℚ
    have hKF : K.1 ≤ F := fun y hy => (adjoin K.1 ({ζ} : Set ℚ̄)).algebraMap_mem ⟨y, hy⟩
    have hζF : ℚ⟮ζ⟯ ≤ F := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K.1 ζ)
    have hx : (x : ℚ̄) ∈ K.1 ⊔ ℚ⟮ζ⟯ := by
      rw [← rootsOfUnityField_eq_adjoin hζ, ← complexificationLayer_eq_sup]
      exact x.2
    exact (sup_le hKF hζF) hx
  have heq : (adjoin K.1 ({z} : Set E)).map E.val = adjoin K.1 ({ζ} : Set ℚ̄) := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  rw [← heq] at hx
  obtain ⟨y, hy, he⟩ := hx
  exact (E.val.injective he) ▸ hy

theorem pow_two_eq_one_complexificationGal (K : FiniteSubfield)
    (σ : Gal((complexificationRelativeField K)/K.1)) : σ ^ 2 = 1 := by
  obtain ⟨z, hz, hi⟩ := exists_primitiveRoot_with_faithful_character K
  let κ := cyclotomicCharacter (G := Gal((complexificationRelativeField K)/K.1)) hz
  apply hi
  rw [map_pow, map_one]
  letI : Fintype (ZMod 4)ˣ := Fintype.ofFinite _
  have hcard : Fintype.card (ZMod 4)ˣ = 2 := by
    rw [ZMod.card_units_eq_totient, show (4 : ℕ) = 2 ^ 2 from rfl,
      Nat.totient_prime_pow Nat.prime_two (by decide : 0 < (2 : ℕ))]
    norm_num
  rw [← hcard]
  exact pow_card_eq_one

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.exists_primitiveRoot_with_faithful_character
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.pow_two_eq_one_complexificationGal
