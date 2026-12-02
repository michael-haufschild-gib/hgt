import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleDoubleDual
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! A rational character of a finite abelian Galois group factors
faithfully through a cyclic fixed field. -/

namespace GroundTheory.ProfCoh

open IntermediateField

theorem isCyclic_of_injective_rationalCharacter {G : Type} [CommGroup G] [Finite G]
    (χ : Additive G →+ QZ) (hχ : Function.Injective χ) : IsCyclic G := by
  letI : NeZero (Nat.card (Additive G)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨c, hc⟩ := QZ.exists_factor_zmod_card χ
  have hinj : Function.Injective c := by
    intro x y h
    apply hχ
    rw [← hc, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h]
  exact isCyclic_of_injective c.toMultiplicative hinj

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

local instance : CommGroup Gal(L/K) :=
  { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }

theorem exists_faithful_character_fixedField (χ : Additive Gal(L/K) →+ QZ) :
    let E := fixedField χ.toMultiplicative.ker
    letI : IsAbelianGalois K E := IsAbelianGalois.of_algHom E.val
    IsCyclic Gal(E/K) ∧
      ∃ ψ : Additive Gal(E/K) →+ QZ, Function.Injective ψ ∧
        ψ.comp (AlgEquiv.restrictNormalHom E).toAdditive = χ := by
  let E := fixedField χ.toMultiplicative.ker
  letI : IsAbelianGalois K E := IsAbelianGalois.of_algHom E.val
  letI : CommGroup Gal(E/K) :=
    { (inferInstance : Group Gal(E/K)) with mul_comm := IsMulCommutative.is_comm.comm }
  let r : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hk : r.ker = χ.toMultiplicative.ker :=
    E.restrictNormalHom_ker.trans (fixingSubgroup_fixedField χ.toMultiplicative.ker)
  have hker : r.toAdditive.ker = χ.ker := by
    ext x
    change x.toMul ∈ r.ker ↔ x.toMul ∈ χ.toMultiplicative.ker
    rw [hk]
    rfl
  obtain ⟨ψ, hψ⟩ := QZ.exists_comp_eq_of_ker_le r.toAdditive χ hker.le
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := (AlgEquiv.restrictNormalHom_surjective L (F := K) (K₁ := E)) x.toMul
    have hx' : Additive.ofMul (r s) = x := congrArg Additive.ofMul hs
    rw [← hx'] at hx ⊢
    have hχ : Additive.ofMul s ∈ χ.ker :=
      (DFunLike.congr_fun hψ (Additive.ofMul s)).symm.trans hx
    rw [← hker] at hχ
    exact hχ
  exact ⟨isCyclic_of_injective_rationalCharacter ψ hinj, ψ, hinj, hψ⟩

end GroundTheory.ProfCoh
