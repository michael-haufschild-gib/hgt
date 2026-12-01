import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.IntegerLattice

/-! Ramification index and residue degree multiply to the extension degree and are multiplicative in towers. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel

section Algebraic

variable (K L : Type*) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

abbrev ramificationIndex : ℕ := (IsLocalRing.maximalIdeal 𝒪[L]).ramificationIdx 𝒪[K]

abbrev residueDegree : ℕ := (IsLocalRing.maximalIdeal 𝒪[L]).inertiaDeg 𝒪[K]

end Algebraic

section Topological

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]

variable [FiniteDimensional K L]

theorem isDiscreteValuationRing : IsDiscreteValuationRing 𝒪[L] := inferInstance

theorem primesOver_eq : (IsLocalRing.maximalIdeal 𝒪[K]).primesOver 𝒪[L] =
    {IsLocalRing.maximalIdeal 𝒪[L]} := by
  ext P
  constructor
  · rintro ⟨hP, hl⟩
    have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (IsLocalRing.maximalIdeal 𝒪[K])
    exact IsLocalRing.eq_maximalIdeal this
  · rintro rfl
    exact ⟨inferInstance, inferInstance⟩

instance uniquePrimesOver : Unique ((IsLocalRing.maximalIdeal 𝒪[K]).primesOver 𝒪[L]) where
  default := ⟨IsLocalRing.maximalIdeal 𝒪[L], inferInstance, inferInstance⟩
  uniq P := Subtype.ext (Set.mem_singleton_iff.1 ((Set.ext_iff.1 (primesOver_eq K L) P.1).1 P.2))

theorem ramificationIndex_mul_residueDegree :
    ramificationIndex K L * residueDegree K L = Module.finrank K L := by
  let : Fintype ((IsLocalRing.maximalIdeal 𝒪[K]).primesOver 𝒪[L]) := Fintype.ofFinite _
  have := Ideal.sum_ramification_inertia_eq_finrank (IsLocalRing.maximalIdeal 𝒪[K]) 𝒪[L]
  rw [Fintype.sum_unique, finrank_integer] at this
  exact this

theorem maximalIdeal_ne_bot : IsLocalRing.maximalIdeal 𝒪[K] ≠ ⊥ :=
  IsDiscreteValuationRing.not_a_field _

theorem map_maximalIdeal :
    (IsLocalRing.maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] 𝒪[L]) =
      IsLocalRing.maximalIdeal 𝒪[L] ^ ramificationIndex K L := by
  have hne : (IsLocalRing.maximalIdeal 𝒪[K]).map (algebraMap 𝒪[K] 𝒪[L]) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (maximalIdeal_ne_bot K)
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal 𝒪[L]
    (IsPrincipalIdealRing.principal _) _ hne
  have hL : IsLocalRing.maximalIdeal 𝒪[L] ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have h : (IsLocalRing.maximalIdeal 𝒪[K]).ramificationIdx' (IsLocalRing.maximalIdeal 𝒪[L]) = n :=
    Ideal.ramificationIdx'_spec hn.le (by
      rw [hn]
      exact not_le_of_gt (Ideal.pow_succ_lt_pow hL n))
  rw [ramificationIndex, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ (maximalIdeal_ne_bot K), h,
    hn]

theorem ramificationIndex_pos : 0 < ramificationIndex K L := Ideal.ramificationIdx_pos _ _

theorem residueDegree_pos : 0 < residueDegree K L := Ideal.inertiaDeg_pos _ _

theorem residueDegree_eq_finrank : residueDegree K L = Module.finrank 𝓀[K] 𝓀[L] :=
  Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal 𝒪[K]) (IsLocalRing.maximalIdeal 𝒪[L])

end Topological

section Tower

variable (K L M : Type*) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Field M] [ValuativeRel M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

theorem valuativeExtension_trans [ValuativeExtension K L] [ValuativeExtension L M] :
    ValuativeExtension K M where
  vle_iff_vle a b := by
    rw [IsScalarTower.algebraMap_apply K L M, IsScalarTower.algebraMap_apply K L M,
      ValuativeExtension.vle_iff_vle, ValuativeExtension.vle_iff_vle]

variable [ValuativeExtension K L] [ValuativeExtension L M] [ValuativeExtension K M]

instance isScalarTower_integer : IsScalarTower 𝒪[K] 𝒪[L] 𝒪[M] :=
  IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))

theorem residueDegree_tower :
    residueDegree K M = residueDegree K L * residueDegree L M :=
  Ideal.inertiaDeg_tower _ _

theorem ramificationIndex_tower [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [FiniteDimensional L M] :
    ramificationIndex K M = ramificationIndex K L * ramificationIndex L M :=
  Ideal.ramificationIdx_tower _ _

end Tower

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.ramificationIndex_mul_residueDegree
