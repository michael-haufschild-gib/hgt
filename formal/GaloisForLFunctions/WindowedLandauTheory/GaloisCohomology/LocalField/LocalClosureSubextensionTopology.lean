import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AlgebraicLocalValuation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalIntermediateFields

/-! Finite subextensions carry the topology induced from the valued algebraic closure. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Topology Filter _root_.IntermediateField

section Topology

theorem topologicalSpace_eq_of_isValuativeTopology {R : Type*} [CommRing R] [ValuativeRel R]
    {t₁ t₂ : TopologicalSpace R} (h₁ : @IsValuativeTopology R _ _ t₁)
    (h₂ : @IsValuativeTopology R _ _ t₂) : t₁ = t₂ :=
  TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦
    (@IsValuativeTopology.mem_nhds_iff R _ _ t₁ h₁ s x).trans
      (@IsValuativeTopology.mem_nhds_iff R _ _ t₂ h₂ s x).symm

variable {K Ω : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]

omit [TopologicalSpace Ω] [IsValuativeTopology Ω] in

theorem exists_algebraMap_valuation_lt (γ : (ValueGroupWithZero Ω)ˣ) :
    ∃ a : K, a ≠ 0 ∧ valuation Ω (algebraMap K Ω a) < γ := by
  let := normedField K
  let := spectralNormedField K Ω
  obtain ⟨z, hz⟩ := valuation_surjective (γ : ValueGroupWithZero Ω)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact γ.ne_zero hz.symm
  obtain ⟨a, ha0, ha1⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hz0) ha1
  have ha : a ≠ 0 := norm_pos_iff.mp ha0
  refine ⟨a ^ n, pow_ne_zero _ ha, ?_⟩
  rw [← hz, ← (valuation Ω).vlt_iff_lt, ← not_vle, vle_iff_spectralNorm_le (K := K), not_le]
  change ‖algebraMap K Ω (a ^ n)‖ < ‖z‖
  rw [spectralNormedField_norm_algebraMap K Ω, norm_pow]
  exact hn

instance intermediateField_isValuativeTopology (E : IntermediateField K Ω) :
    IsValuativeTopology E := by
  have hmono := ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := Ω)
  have hval := IntermediateField.valuation_coe (E := E)
  have : ContinuousConstVAdd E E :=
    ⟨fun c ↦ continuous_induced_rng.2 (continuous_const.add continuous_subtype_val)⟩
  refine IsValuativeTopology.of_zero fun s ↦ ?_
  have hb := (IsValuativeTopology.hasBasis_nhds_zero Ω).comap ((↑) : E → Ω)
  rw [IsInducing.subtypeVal.nhds_eq_comap, ZeroMemClass.coe_zero]
  refine hb.mem_iff.trans ?_
  constructor
  · rintro ⟨γ, -, hγ⟩
    obtain ⟨a, ha0, ha⟩ := exists_algebraMap_valuation_lt (K := K) γ
    set b : E := algebraMap K E a
    have hb0 : b ≠ 0 := (_root_.map_ne_zero _).mpr ha0
    have hbv : valuation Ω (b : Ω) < γ := by
      rw [IntermediateField.coe_algebraMap_apply]
      exact ha
    refine ⟨Units.mk0 (valuation E b) (by simpa using hb0), fun z hz ↦ hγ ?_⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Units.val_mk0] at hz ⊢
    rw [hval] at hbv ⊢
    exact (hmono hz).trans hbv
  · rintro ⟨γ, hγ⟩
    have hγ0 : ValuativeExtension.mapValueGroupWithZero E Ω γ ≠ 0 := by
      rw [← map_zero (ValuativeExtension.mapValueGroupWithZero E Ω)]
      exact (hmono (zero_lt_iff.mpr γ.ne_zero)).ne'
    refine ⟨Units.mk0 _ hγ0, trivial, fun z hz ↦ hγ ?_⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Units.val_mk0] at hz ⊢
    rw [hval] at hz
    exact hmono.lt_iff_lt.mp hz

end Topology

section Inclusion

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [ValuativeRel Ω]

theorem IntermediateField.valuativeExtension_inclusion {E F : IntermediateField K Ω} (h : E ≤ F) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ValuativeExtension E F :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  ⟨fun a b ↦ by
    rw [← IntermediateField.coe_vle_coe_iff (L := Ω) a b,
      ← IntermediateField.coe_vle_coe_iff (L := Ω)]
    rfl⟩

end Inclusion

section Finite

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in

theorem valuativeRel_eq_finiteExtensionStructure {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [v : ValuativeRel L] [ValuativeExtension K L] :
    v = (finiteExtensionStructure K L).rel :=
  valuativeRel_eq_of_isAlgebraic K inferInstance (finiteExtensionStructure_valuativeExtension K L)

variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω]

variable [Algebra.IsAlgebraic K Ω]

instance intermediateField_isNonarchimedeanLocalField_of_finiteDimensional
    (L : IntermediateField K Ω) [FiniteDimensional K L] : IsNonarchimedeanLocalField L := by
  have hrel := valuativeRel_eq_finiteExtensionStructure K (L := L)
  have h1 : @IsNonarchimedeanLocalField L _ (finiteExtensionStructure K L).rel
      (finiteExtensionStructure K L).top :=
    finiteExtensionStructure_isNonarchimedeanLocalField K L
  rw [← hrel] at h1
  have hvt : IsValuativeTopology L := inferInstance
  have ht := topologicalSpace_eq_of_isValuativeTopology hvt h1.toIsValuativeTopology
  rw [← ht] at h1
  exact h1

theorem continuous_algEquiv_of_isAlgebraic (σ : Ω ≃ₐ[K] Ω) : Continuous σ := by
  refine continuous_of_continuousAt_zero σ.toRingEquiv.toAddEquiv.toAddMonoidHom ?_
  change Tendsto σ (𝓝 0) (𝓝 (σ 0))
  rw [map_zero, (IsValuativeTopology.hasBasis_nhds_zero Ω).tendsto_iff
      (IsValuativeTopology.hasBasis_nhds_zero Ω)]
  intro γ _
  refine ⟨γ, trivial, fun x hx ↦ ?_⟩
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [valuation_algEquiv_apply_of_isAlgebraic]
  exact hx

def homeomorphOfIsAlgebraic (σ : Ω ≃ₐ[K] Ω) : Ω ≃ₜ Ω where
  toEquiv := σ.toEquiv
  continuous_toFun := continuous_algEquiv_of_isAlgebraic σ
  continuous_invFun := continuous_algEquiv_of_isAlgebraic σ.symm

@[simp]
theorem coe_homeomorphOfIsAlgebraic (σ : Ω ≃ₐ[K] Ω) : ⇑(homeomorphOfIsAlgebraic σ) = σ :=
  rfl

end Finite

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.intermediateField_isNonarchimedeanLocalField_of_finiteDimensional
