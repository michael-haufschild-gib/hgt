import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUnramifiedFrobenius

/-! A local field equivalence carries arithmetic Frobenius to arithmetic
Frobenius. A primitive residue root that generates the source determines both maps. -/

namespace GroundTheory.LocalField

open ValuativeRel _root_.IntermediateField

variable {F U V : Type*} [Field F] [Field U] [Field V]
  [ValuativeRel F] [ValuativeRel U] [ValuativeRel V]
  [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField U] [IsNonarchimedeanLocalField V]
  [Algebra F U] [Algebra F V] [ValuativeExtension F U] [ValuativeExtension F V]
  [FiniteDimensional F U] [FiniteDimensional F V]

private theorem residueOrder_ne_zero_in_base :
    ((Nat.card 𝓀[U] - 1 : ℕ) : 𝓀[F]) ≠ 0 := by
  intro h
  apply natCast_card_residueField_sub_one_ne_zero U
  rw [← map_natCast (algebraMap 𝓀[F] 𝓀[U]), h, map_zero]

theorem ramificationIndex_eq_one_of_algEquiv (e : U ≃ₐ[F] V)
    (hU : ramificationIndex F U = 1) : ramificationIndex F V = 1 := by
  obtain ⟨ζ, hζ, htop⟩ := exists_isPrimitiveRoot_adjoin_eq_top_of_unramified F U hU
  have htop' : adjoin F ({e ζ} : Set V) = ⊤ := by
    have h := adjoin_map F ({ζ} : Set U) e.toAlgHom
    rw [Set.image_singleton, htop, ← AlgHom.fieldRange_eq_map, e.fieldRange_eq_top] at h
    exact h.symm
  exact ramificationIndex_eq_one_of_adjoin_eq_top
    (hζ.map_of_injective e.injective) (residueOrder_ne_zero_in_base (F := F) (U := U)) htop'

theorem AlgEquiv.autCongr_frobenius (e : U ≃ₐ[F] V)
    (hU : ramificationIndex F U = 1) (hV : ramificationIndex F V = 1) :
    e.autCongr (frobenius F U hU) = frobenius F V hV := by
  obtain ⟨ζ, hζ, htop⟩ := exists_isPrimitiveRoot_adjoin_eq_top_of_unramified F U hU
  have heq : (e.toAlgHom.comp (frobenius F U hU).toAlgHom) =
      ((frobenius F V hV).toAlgHom.comp e.toAlgHom) := by
    apply AlgHom.ext_of_adjoin_eq_top (algebra_adjoin_eq_top_of_adjoin_eq_top htop)
    intro x hx
    have h : x = ζ := Set.mem_singleton_iff.1 hx
    subst x
    have hm := residueOrder_ne_zero_in_base (F := F) (U := U)
    change e (frobenius F U hU ζ) = frobenius F V hV (e ζ)
    rw [frobenius_apply_of_pow_eq_one hU hm hζ.pow_eq_one, map_pow,
      frobenius_apply_of_pow_eq_one hV hm (hζ.map_of_injective e.injective).pow_eq_one]
  apply AlgEquiv.ext
  intro x
  have h := DFunLike.congr_fun heq (e.symm x)
  change e (frobenius F U hU (e.symm x)) = frobenius F V hV (e (e.symm x)) at h
  rw [e.apply_symm_apply] at h
  exact h

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.ramificationIndex_eq_one_of_algEquiv
#print axioms GroundTheory.LocalField.AlgEquiv.autCongr_frobenius
