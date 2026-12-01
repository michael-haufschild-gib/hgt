import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalTameInertiaGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.PrimeRamificationCharacterBound
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! Orbits of places above a rational prime for a normal subgroup are
covered by coset representatives modulo its product with decomposition. -/

noncomputable section

open WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameKummer
open scoped Pointwise

namespace UpperTheory.V.FW

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem placeOrbitBound_of_decompositionIndex (p : ℕ) [Fact p.Prime]
    (V : Subgroup (G ℚ Ω)) [V.Normal] (A₀ : ValuationSubring Ω)
    (hA₀ : A₀.valuation (p : Ω) < 1) (hV : (V ⊔ Dec (F := ℚ) A₀).index ≠ 0) :
    PlaceOrbitBound V p (V ⊔ Dec (F := ℚ) A₀).index := by
  classical
  let H := V ⊔ Dec (F := ℚ) A₀
  letI : Finite (G ℚ Ω ⧸ H) := Nat.finite_of_card_ne_zero hV
  letI : Fintype (G ℚ Ω ⧸ H) := Fintype.ofFinite _
  let T := Finset.univ.image (fun q : G ℚ Ω ⧸ H => q.out • A₀)
  refine ⟨T, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card])
  · intro A hA
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA
    rwa [← map_natCast q.out p, valuation_smul_apply_lt_one_iff]
  · intro A hA
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_isPlaceOver
      (isPlaceOver_rationalPrimePlace A₀ p hA₀) (isPlaceOver_rationalPrimePlace A p hA)
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    have hm : h.val⁻¹ ∈ (V ⊔ Dec (F := ℚ) A₀ : Subgroup (G ℚ Ω)) := H.inv_mem h.2
    obtain ⟨v, hv, d, hd, he⟩ := Subgroup.mem_sup_of_normal_left.mp hm
    let r := (QuotientGroup.mk g : G ℚ Ω ⧸ H).out
    refine ⟨r • A₀, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      ⟨r * v * r⁻¹, Subgroup.Normal.conj_mem inferInstance v hv r⟩, ?_⟩
    have eg : g = r * v * d := by
      have e : v * d = h.val⁻¹ := he
      rw [mul_assoc, e, show r = g * h.val from hh, mul_inv_cancel_right]
    rw [eg, mul_smul (r * v) d, mem_Dec.mp hd, smul_smul]
    congr 1
    group

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.placeOrbitBound_of_decompositionIndex
