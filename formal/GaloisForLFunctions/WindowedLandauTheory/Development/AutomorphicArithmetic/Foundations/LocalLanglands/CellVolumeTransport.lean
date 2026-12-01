import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CellQuotientVolume
import Mathlib.Tactic.FieldSimp

/-! Relative quotient volume is multiplicative in the reference
subgroup and transports by automorphisms. A normalizing automorphism
therefore scales the volume by a factor independent of the test subgroup. -/

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G]

private theorem relativeVolume_eq_div_index {A B C : Subgroup G}
    (hCA : C ≤ A) (hCB : C ≤ B) (hCA' : C.relIndex A ≠ 0) :
    relativeVolume A B = (C.relIndex B : ℝ) / C.relIndex A := by
  rw [relativeVolume_eq_relIndex_mul hCB hCA', relativeVolume,
    relIndex_eq_one.mpr hCA, Nat.cast_one, mul_one_div]

theorem relativeVolume_mul_of_common_le {A B C T : Subgroup G}
    (hTA : T ≤ A) (hTB : T ≤ B) (hTC : T ≤ C)
    (hiA : T.relIndex A ≠ 0) (hiB : T.relIndex B ≠ 0) :
    relativeVolume A B * relativeVolume B C = relativeVolume A C := by
  rw [relativeVolume_eq_div_index hTA hTB hiA,
    relativeVolume_eq_div_index hTB hTC hiB,
    relativeVolume_eq_div_index hTA hTC hiA]
  field_simp [Nat.cast_ne_zero.mpr hiA, Nat.cast_ne_zero.mpr hiB]

theorem relativeVolume_map_mulEquiv {H : Type*} [Group H] (f : G ≃* H) (A B : Subgroup G) :
    relativeVolume (A.map f.toMonoidHom) (B.map f.toMonoidHom) = relativeVolume A B := by
  unfold relativeVolume
  rw [relIndex_map_map_of_injective _ _ f.injective, relIndex_map_map_of_injective _ _ f.injective]

end Subgroup

namespace Representation

variable {G H : Type*} [Group G] [Group H]

theorem quotientRelativeVolume_mul_of_common_le (P : Subgroup G) {A B C T : Subgroup G}
    (hTA : T ≤ A) (hTB : T ≤ B) (hTC : T ≤ C)
    (hiA : T.relIndex A ≠ 0) (hiB : T.relIndex B ≠ 0) :
    quotientRelativeVolume P A B * quotientRelativeVolume P B C = quotientRelativeVolume P A C := by
  unfold quotientRelativeVolume
  rw [div_mul_div_comm,
    Subgroup.relativeVolume_mul_of_common_le hTA hTB hTC hiA hiB,
    Subgroup.relativeVolume_mul_of_common_le (inf_le_inf_right P hTA) (inf_le_inf_right P hTB)
      (inf_le_inf_right P hTC) (intersection_relIndex_ne_zero P T A hiA)
      (intersection_relIndex_ne_zero P T B hiB)]

theorem quotientRelativeVolume_map_mulEquiv (f : G ≃* H) (P A B : Subgroup G) :
    quotientRelativeVolume (P.map f.toMonoidHom) (A.map f.toMonoidHom) (B.map f.toMonoidHom) =
      quotientRelativeVolume P A B := by
  unfold quotientRelativeVolume
  rw [← Subgroup.map_inf _ _ _ f.injective, ← Subgroup.map_inf _ _ _ f.injective,
    Subgroup.relativeVolume_map_mulEquiv, Subgroup.relativeVolume_map_mulEquiv]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem quotientRelativeVolume_mul_of_compact_open (P A B C : Subgroup G)
    (hAc : IsCompact (A : Set G)) (hAo : IsOpen (A : Set G))
    (hBc : IsCompact (B : Set G)) (hBo : IsOpen (B : Set G)) (hCo : IsOpen (C : Set G)) :
    quotientRelativeVolume P A B * quotientRelativeVolume P B C = quotientRelativeVolume P A C := by
  let T := (A ⊓ B) ⊓ C
  have hTo : IsOpen (T : Set G) := (hAo.inter hBo).inter hCo
  exact quotientRelativeVolume_mul_of_common_le P (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) inf_le_right
    (Subgroup.relIndex_ne_zero_of_compact_open hAc hTo)
    (Subgroup.relIndex_ne_zero_of_compact_open hBc hTo)

theorem quotientRelativeVolume_map_scale (f : G ≃ₜ* G) {P A B : Subgroup G}
    (hP : P.map f.toMonoidHom = P)
    (hAc : IsCompact (A : Set G)) (hAo : IsOpen (A : Set G)) (hBo : IsOpen (B : Set G)) :
    quotientRelativeVolume P A (B.map f.toMonoidHom) =
      quotientRelativeVolume P A (A.map f.toMonoidHom) * quotientRelativeVolume P A B := by
  have hA' : IsCompact ((A.map f.toMonoidHom : Subgroup G) : Set G) :=
    hAc.image f.continuous
  have hAo' : IsOpen ((A.map f.toMonoidHom : Subgroup G) : Set G) :=
    f.toHomeomorph.isOpenMap _ hAo
  have hBo' : IsOpen ((B.map f.toMonoidHom : Subgroup G) : Set G) :=
    f.toHomeomorph.isOpenMap _ hBo
  have he := quotientRelativeVolume_mul_of_compact_open P A (A.map f.toMonoidHom)
    (B.map f.toMonoidHom) hAc hAo hA' hAo' hBo'
  have h := quotientRelativeVolume_map_mulEquiv f.toMulEquiv P A B
  rw [hP] at h
  rw [h] at he
  exact he.symm

end Representation

#print axioms Representation.quotientRelativeVolume_map_scale
