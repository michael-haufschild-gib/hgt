import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalizedLocalValuation

/-! The uniformizer splits the valuation map on units and identifies integral units with its kernel. -/

namespace GroundTheory.LocalField

open ValuativeRel IsLocalRing
open scoped WithZero

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section UnitsDecomposition

noncomputable def unitsIncl : 𝒪[K]ˣ →* Kˣ :=
  Units.map (𝒪[K].subtype : 𝒪[K] →+* K).toMonoidHom

variable {K}

@[simp]
theorem coe_unitsIncl (u : 𝒪[K]ˣ) : ((unitsIncl K u : Kˣ) : K) = ((u : 𝒪[K]) : K) := rfl

theorem unitsIncl_injective : Function.Injective (unitsIncl K) := by
  intro u w h
  ext
  have := congrArg Units.val h
  simpa using this

theorem mem_range_unitsIncl_iff {x : Kˣ} :
    x ∈ (unitsIncl K).range ↔ normalizedValuation K x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    simpa using normalizedValuation_unit u
  · intro h
    have h1 : valuation K (x : K) = 1 := by
      rwa [← map_one (normalizedValuation K), normalizedValuation_eq_iff, map_one] at h
    have h2 : valuation K ((x⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, h1, inv_one]
    refine ⟨⟨⟨x, h1.le⟩, ⟨(x⁻¹ : Kˣ), h2.le⟩, ?_, ?_⟩, ?_⟩
    · ext; simp
    · ext; simp
    · ext; rfl

noncomputable def uniformizerUnit {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) : Kˣ :=
  Units.mk0 (ϖ : K) (by exact_mod_cast hϖ.ne_zero)

@[simp]
theorem coe_uniformizerUnit {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    ((uniformizerUnit hϖ : Kˣ) : K) = ϖ := rfl

noncomputable def unitsOfIntProd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    Multiplicative ℤ × 𝒪[K]ˣ →* Kˣ :=
  (zpowersHom Kˣ (uniformizerUnit hϖ)).coprod (unitsIncl K)

theorem coe_unitsOfIntProd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (n : Multiplicative ℤ)
    (u : 𝒪[K]ˣ) :
    ((unitsOfIntProd hϖ (n, u) : Kˣ) : K) = (ϖ : K) ^ n.toAdd * ((u : 𝒪[K]) : K) := by
  simp [unitsOfIntProd, zpowersHom_apply, Units.val_zpow_eq_zpow_val]

theorem normalizedValuation_unitsOfIntProd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (n : Multiplicative ℤ) (u : 𝒪[K]ˣ) :
    normalizedValuation K (unitsOfIntProd hϖ (n, u) : K) = WithZero.exp (-n.toAdd) := by
  rw [coe_unitsOfIntProd, map_mul, map_zpow₀, normalizedValuation_uniformizer hϖ,
    normalizedValuation_unit, mul_one, ← WithZero.exp_zsmul]
  congr 1
  simp

theorem unitsOfIntProd_bijective {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    Function.Bijective (unitsOfIntProd hϖ) := by
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨n, u⟩ h
    have hv := normalizedValuation_unitsOfIntProd hϖ n u
    rw [h, Units.val_one, map_one, ← WithZero.exp_zero, WithZero.exp_inj] at hv
    have hn : n = 1 := by
      rw [← toAdd_eq_zero]; omega
    subst hn
    have hu : unitsIncl K u = 1 := by
      simpa [unitsOfIntProd] using h
    rw [← map_one (unitsIncl K)] at hu
    rw [unitsIncl_injective hu]
    rfl
  · intro x
    obtain ⟨n, u, hx⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (K := K) hϖ x.ne_zero
    refine ⟨(Multiplicative.ofAdd n, u), ?_⟩
    ext
    rw [coe_unitsOfIntProd, hx, Units.smul_def, Algebra.smul_def, toAdd_ofAdd, mul_comm]
    rfl

noncomputable def unitsEquivIntProd {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    Kˣ ≃* Multiplicative ℤ × 𝒪[K]ˣ :=
  (MulEquiv.ofBijective (unitsOfIntProd hϖ) (unitsOfIntProd_bijective hϖ)).symm

theorem unitsEquivIntProd_symm_apply {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    (unitsEquivIntProd hϖ).symm p = unitsOfIntProd hϖ p := rfl

theorem unitsEquivIntProd_fst {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (x : Kˣ) :
    (unitsEquivIntProd hϖ x).1 = Multiplicative.ofAdd (ord (x : K)) := by
  set p := unitsEquivIntProd hϖ x
  have hx : x = unitsOfIntProd hϖ p := by
    rw [← unitsEquivIntProd_symm_apply, MulEquiv.symm_apply_apply]
  have hv := normalizedValuation_eq_exp_ord x.ne_zero
  rw [hx, normalizedValuation_unitsOfIntProd, WithZero.exp_inj, neg_inj] at hv
  simp only [← hx] at hv
  rw [← hv]
  rfl

theorem unitsEquivIntProd_uniformizer {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    unitsEquivIntProd hϖ (uniformizerUnit hϖ) = (Multiplicative.ofAdd 1, 1) := by
  rw [← MulEquiv.eq_symm_apply, unitsEquivIntProd_symm_apply]
  ext
  simp [coe_unitsOfIntProd]

theorem unitsEquivIntProd_unitsIncl {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (u : 𝒪[K]ˣ) :
    unitsEquivIntProd hϖ (unitsIncl K u) = (1, u) := by
  rw [← MulEquiv.eq_symm_apply, unitsEquivIntProd_symm_apply]
  ext
  simp [coe_unitsOfIntProd]

end UnitsDecomposition

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.unitsOfIntProd_bijective
