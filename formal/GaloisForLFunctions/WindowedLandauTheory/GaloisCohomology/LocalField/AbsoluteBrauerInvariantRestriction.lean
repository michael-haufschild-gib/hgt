import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteLocalBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.RelativeUnitCohomologyScalarTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisCohomologyBaseRestriction

/-! Under a finite local base extension the absolute Brauer invariant scales by the extension degree. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField ValuativeRel

section Square

variable (F F' Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  [Algebra F F'] [ValuativeExtension F F'] [FiniteDimensional F F']
  [Field Ω] [Algebra F' Ω] [Algebra F Ω] [IsScalarTower F F' Ω] [IsSepClosure F Ω] [IsSepClosure F' Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
  [ValuativeExtension F' Ω]

omit [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F'] [ValuativeExtension F F']
  [FiniteDimensional F F'] [ValuativeExtension F' Ω] in

theorem unitsInflationCochains_comp_cochainsMapAlong (E : IntermediateField F Ω)
    (E' : IntermediateField F' Ω) [FiniteDimensional F E] [Normal F E] [IsUnramified F E]
    [FiniteDimensional F' E'] [Normal F' E'] [Algebra E E'] [IsScalarTower F E E']
    (hι : ∀ x : E, ((algebraMap E E' x : E') : Ω) = x) :
    unitsInflationCochains E ≫ cochainsMapAlong (galRestrictScalars F F' Ω)
        (continuous_restrictScalarsHom_of_tower F F' Ω) (unitsResScalarsHom F F' Ω) =
      groupCohomology.cochainsMap (galRestrict F F' E E') (unitsResHomU F F' E E') ≫
        unitsInflationCochains E' := by
  have hres : ∀ σ : Ω ≃ₐ[F'] Ω, AlgEquiv.restrictNormalHom E (galRestrictScalars F F' Ω σ) =
      galRestrict F F' E E' (AlgEquiv.restrictNormalHom E' σ) := by
    intro σ
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    calc ((AlgEquiv.restrictNormalHom E (galRestrictScalars F F' Ω σ) x : E) : Ω)
        = σ (x : Ω) := AlgEquiv.restrictNormal_commutes (galRestrictScalars F F' Ω σ) E x
      _ = σ ((algebraMap E E' x : E') : Ω) := by rw [hι]
      _ = ((AlgEquiv.restrictNormalHom E' σ (algebraMap E E' x) : E') : Ω) :=
          (AlgEquiv.restrictNormal_commutes σ E' _).symm
      _ = ((algebraMap E E' (galRestrict F F' E E' (AlgEquiv.restrictNormalHom E' σ) x) : E') : Ω) := by
          rw [algebraMap_galRestrict_apply]
      _ = _ := hι _
  ext n x : 3
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι (galUnits F' Ω)).f n)).1 inferInstance
  funext g
  have hg : (fun i => AlgEquiv.restrictNormalHom E (galRestrictScalars F F' Ω (g i))) =
      ⇑(galRestrict F F' E E') ∘ fun i => AlgEquiv.restrictNormalHom E' (g i) :=
    funext fun i => hres (g i)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [cochainsComplexι_cochainsMapAlong_apply, unitsInflationCochains_f_hom_apply]
  beta_reduce
  erw [unitsInflationCochains_f_hom_apply]
  simp only [Function.comp_apply]
  rw [hg]
  apply Additive.toMul.injective
  apply Units.ext
  exact (hι _).symm

omit [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F'] [ValuativeExtension F F']
  [FiniteDimensional F F'] [ValuativeExtension F' Ω] in

theorem brauerRes_brauerInflation (E : IntermediateField F Ω)
    (E' : IntermediateField F' Ω) [FiniteDimensional F E] [Normal F E] [IsUnramified F E]
    [FiniteDimensional F' E'] [Normal F' E'] [Algebra E E'] [IsScalarTower F E E']
    (hι : ∀ x : E, ((algebraMap E E' x : E') : Ω) = x) (y : groupCohomology (galUnits F E) 2) :
    (brauerRes F F' Ω).hom ((brauerInflation E).hom y) =
      (brauerInflation E').hom ((unitsResH2Lift F F' E E').hom y) := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ 2)
    (unitsInflationCochains_comp_cochainsMapAlong F F' Ω E E' hι)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact congrArg (fun φ => φ.hom y) h

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
  [ValuativeExtension F' Ω] in

theorem unramifiedLevel_le_unramifiedLevel (n : ℕ+) :
    unramifiedLevel F Ω n ≤ (unramifiedLevel F' Ω n).restrictScalars F := by
  rw [unramifiedLevel_eq, adjoin_simple_le_iff, mem_restrictScalars]
  have hζ := isPrimitiveRoot_unramifiedRoot F Ω n
  have hζ' := isPrimitiveRoot_unramifiedRoot F' Ω n
  have hq := card_residueField_eq_pow F F'
  have hdvd : Nat.card 𝓀[F] ^ (n : ℕ) - 1 ∣ Nat.card 𝓀[F'] ^ (n : ℕ) - 1 := by
    rw [hq, ← pow_mul, mul_comm]
    exact pow_sub_one_dvd_pow_sub_one _ (dvd_mul_right _ _)
  have hpow : unramifiedRoot F Ω n ^ (Nat.card 𝓀[F'] ^ (n : ℕ) - 1) = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
  have : NeZero (Nat.card 𝓀[F'] ^ (n : ℕ) - 1) := ⟨by
    have := Nat.one_lt_pow n.ne_zero (one_lt_card_residueField F')
    omega⟩
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hpow
  rw [unramifiedLevel_eq, ← hi]
  exact pow_mem (mem_adjoin_simple_self F' _) i

theorem brauerInv_brauerRes (x : galoisBrauerGroup F Ω) :
    brauerInv F' Ω ((brauerRes F F' Ω).hom x) = Module.finrank F F' • brauerInv F Ω x := by
  obtain ⟨n, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x
  have hle := unramifiedLevel_le_unramifiedLevel F F' Ω n
  let ι : unramifiedLevel F Ω n →+* unramifiedLevel F' Ω n :=
    { toFun := fun a => ⟨a.1, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra (unramifiedLevel F Ω n) (unramifiedLevel F' Ω n) := ι.toAlgebra
  have : IsScalarTower F (unramifiedLevel F Ω n) (unramifiedLevel F' Ω n) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      apply Subtype.ext
      change ((algebraMap F (unramifiedLevel F' Ω n) a : unramifiedLevel F' Ω n) : Ω) =
        algebraMap F Ω a
      rw [IsScalarTower.algebraMap_apply F F' (unramifiedLevel F' Ω n) a,
        IsScalarTower.algebraMap_apply F F' Ω a]
      rfl
  have : ValuativeExtension (unramifiedLevel F Ω n) (unramifiedLevel F' Ω n) :=
    ⟨fun a b => by
      rw [← GroundTheory.LocalField.IntermediateField.coe_vle_coe_iff (L := Ω) a b,
        ← GroundTheory.LocalField.IntermediateField.coe_vle_coe_iff (L := Ω)]
      rfl⟩
  rw [brauerRes_brauerInflation F F' Ω (unramifiedLevel F Ω n) (unramifiedLevel F' Ω n)
      (fun _ => rfl), brauerInv_brauerInflation,
    brauerInv_brauerInflation, unramifiedLevelInv_apply, unramifiedLevelInv_apply,
    h2GalUnitsAddEquiv_unitsResH2Lift, unramifiedInv_unitsResH2]

end Square

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInv_brauerRes
