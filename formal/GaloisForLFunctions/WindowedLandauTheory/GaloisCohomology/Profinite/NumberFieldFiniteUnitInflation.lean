import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerEmbeddingScalarComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleUnitLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousUnitScalarNaturality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteUnitInflationComparison

/-! For a finite Galois level, inflation of algebraic units is the usual
finite-to-absolute inflation under the fixing-subgroup equivalence. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global FiniteSubfield IntermediateField

local notation "ℚ̄" => AlgebraicClosure ℚ

noncomputable section

variable {K : FiniteSubfield}

abbrev finiteLevelRelativeField (p : GLevel K) : IntermediateField K.1 ℚ̄ :=
  IntermediateField.extendScalars (show K.1 ≤ p.1.1 from p.2.1)

instance (p : GLevel K) : FiniteDimensional K.1 (finiteLevelRelativeField p) :=
  inferInstanceAs (FiniteDimensional K.1 p.1.1)

instance (p : GLevel K) : Normal K.1 (finiteLevelRelativeField p) :=
  inferInstanceAs (Normal K.1 p.1.1)

instance (p : GLevel K) : IsScalarTower K.1 (finiteLevelRelativeField p) ℚ̄ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance : IsGalois K.1 ℚ̄ := IsGalois.tower_top_of_isGalois ℚ K.1 ℚ̄

private theorem restrictHom_comp_numberFieldGalToFixing (p : GLevel K) :
    (restrictHom (F := K) (E := p.1)).comp (numberFieldGalToFixing K).toMonoidHom =
      AlgEquiv.restrictNormalHom (F := K.1) (K₁ := ℚ̄) (finiteLevelRelativeField p) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (coe_restrictHom_apply (F := K) (E := p.1) (numberFieldGalToFixing K σ) x).trans
    (AlgEquiv.restrictNormal_commutes σ (finiteLevelRelativeField p) x).symm

private def galUnitsRestrictZ {B M : Type} [Field B] [Field M] [Algebra B M]
    (E : IntermediateField B M) [Normal B E] :
    Rep.res (AlgEquiv.restrictNormalHom E) (galUnitsZ B E) ⟶ galUnitsZ B M :=
  Rep.ofHom ⟨(Units.map (algebraMap E M).toMonoidHom).toAdditive.toIntLinearMap,
    fun σ => LinearMap.ext fun x => by
      change Additive Eˣ at x
      apply Additive.toMul.injective
      apply Units.ext
      exact AlgEquiv.restrictNormal_commutes σ E ((x.toMul : Eˣ) : E)⟩

private theorem scalar_unitsInflation {B M : Type} [Field B] [Field M] [Algebra B M]
    [IsGalois B M] (E : IntermediateField B M) [FiniteDimensional B E] [Normal B E]
    (n : ℕ) (x : cohomology (galUnitsZ B E) n) :
    letI := krullTopology_discreteTopology_of_finiteDimensional B E
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom B M) n
      ((unitsInflation E n).hom ((cohomologyToGroupCohomology (galUnits.{0} B E) n).hom
        ((continuousUnitCohomologyScalarAddEquiv (galUnitsHom B E) n).symm x))) =
      (cohomologyMapAlong (AlgEquiv.restrictNormalHom E)
        (InfiniteGalois.restrictNormalHom_continuous E) (galUnitsRestrictZ E) n).hom x := by
  let z := (continuousUnitCohomologyScalarAddEquiv (galUnitsHom B E) n).symm x
  letI := krullTopology_discreteTopology_of_finiteDimensional B E
  have h := congrArg (fun f => f.hom z) (cohomologyToGroupCohomology_comp_unitsInflation E n)
  change continuousUnitCohomologyScalarAddEquiv (galUnitsHom B M) n
    ((unitsInflation E n).hom ((cohomologyToGroupCohomology (galUnits.{0} B E) n).hom z)) = _
  let r : Gal(M/B) →* Gal(E/B) := AlgEquiv.restrictNormalHom E
  let hr : Continuous r := InfiniteGalois.restrictNormalHom_continuous E
  let S := continuousUnitCohomologyScalarAddEquiv (galUnitsHom B M) n
  let T := continuousUnitCohomologyScalarAddEquiv (galUnitsHom B E) n
  have h₁ :
      (unitsInflation E n).hom ((cohomologyToGroupCohomology (galUnits.{0} B E) n).hom z) =
        (cohomologyMapAlong r hr (unitsRestrictHom E) n).hom z := h
  have h₂ := continuousUnitCohomologyScalarAddEquiv_mapAlong
    (galUnitsHom B E) (galUnitsHom B M) r hr (unitsRestrictHom E) (galUnitsRestrictZ E)
    (fun _ => rfl) n z
  exact (congrArg S h₁).trans (h₂.trans
    (congrArg (cohomologyMapAlong r hr (galUnitsRestrictZ E) n).hom (T.apply_symm_apply x)))

private theorem cochainsMapAlong_restrictNormal_comp {B F M Ω : Type}
    [Field B] [Field F] [Field M] [Field Ω]
    [Algebra B F] [Algebra B M] [Algebra B Ω] [Algebra F Ω] [IsScalarTower B F Ω]
    [Algebra.IsIntegral F Ω] [Normal B M]
    (E : IntermediateField B M) [Normal B E] (ι : M →ₐ[B] Ω)
    (hr : Continuous (AlgEquiv.restrictNormalHom E)) :
    cochainsMapAlong (AlgEquiv.restrictNormalHom E) hr (galUnitsRestrictZ E) ≫
        cochainsMapAlong (galRestrictAlong B F M Ω ι)
          (continuous_galRestrictAlong B F M Ω ι) (galUnitsZMapAlong B F M Ω ι) =
      cochainsMapAlong (galRestrictAlong B F E Ω (ι.comp E.val))
        (continuous_galRestrictAlong B F E Ω (ι.comp E.val))
        (galUnitsZMapAlong B F E Ω (ι.comp E.val)) := by
  rw [← cochainsMapAlong_comp]
  refine cochainsMapAlong_congr _ _ _ _ ?_ (fun _ => rfl)
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  apply (ι.comp E.val).injective
  let g := galRestrictAlong B F M Ω ι σ
  change ι ((AlgEquiv.restrictNormalHom E g x : E) : M) =
    (ι.comp E.val) (galRestrictAlong B F E Ω (ι.comp E.val) σ x)
  calc
    _ = ι (g (x : M)) := congrArg ι (AlgEquiv.restrictNormal_commutes g E x)
    _ = σ (ι (x : M)) := galRestrictAlong_commutes B F M Ω ι σ (x : M)
    _ = _ := (galRestrictAlong_commutes B F E Ω (ι.comp E.val) σ x).symm

theorem unitLevelCochainsInfl_comp_numberFieldUnitCochainMap (p : GLevel K) :
    unitLevelCochainsInfl p ≫ numberFieldUnitCochainMap K =
      cochainsMapAlong (AlgEquiv.restrictNormalHom (finiteLevelRelativeField p))
        (InfiniteGalois.restrictNormalHom_continuous (finiteLevelRelativeField p))
        (galUnitsRestrictZ (finiteLevelRelativeField p)) := by
  unfold unitLevelCochainsInfl numberFieldUnitCochainMap
  rw [← cochainsMapAlong_comp]
  exact cochainsMapAlong_congr _ _ _ _ (restrictHom_comp_numberFieldGalToFixing p) fun _ => rfl

def finiteLevelUnitCohomologyAddEquiv (p : GLevel K) (n : ℕ) :
    cohomology (galUnitsZ K.1 p.1.1) n ≃+
      groupCohomology (galUnits.{0} K.1 (finiteLevelRelativeField p)) n := by
  let E := finiteLevelRelativeField p
  letI := krullTopology_discreteTopology_of_finiteDimensional K.1 E
  exact (continuousUnitCohomologyScalarAddEquiv (galUnitsHom K.1 E) n).symm.trans
    ((cohomologyIsoGroupCohomology (galUnits.{0} K.1 E) n).toLinearEquiv.toAddEquiv)

theorem numberFieldUnitCohomologyAddEquiv_unitLevelInfl (p : GLevel K) (n : ℕ)
    (x : cohomology (galUnitsZ K.1 p.1.1) n) :
    numberFieldUnitCohomologyAddEquiv K n
        ((HomologicalComplex.homologyMap (unitLevelCochainsInfl p) n).hom x) =
      (unitsInflation (finiteLevelRelativeField p) n).hom (finiteLevelUnitCohomologyAddEquiv p n x) := by
  let E := finiteLevelRelativeField p
  letI := krullTopology_discreteTopology_of_finiteDimensional K.1 E
  apply (continuousUnitCohomologyScalarAddEquiv (galUnitsHom K.1 ℚ̄) n).injective
  have hL := numberFieldUnitCohomologyAddEquiv_scalar_apply K n
    ((HomologicalComplex.homologyMap (unitLevelCochainsInfl p) n).hom x)
  have hR := scalar_unitsInflation E n x
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (unitLevelCochainsInfl_comp_numberFieldUnitCochainMap p)
  rw [HomologicalComplex.homologyMap_comp] at h
  exact hL.trans ((congrArg (fun f => f.hom x) h).trans hR.symm)

theorem unitLevelCochainsInfl_comp_numberFieldToLocal
    {F Ω : Type} [Field F] [Field Ω] [Algebra K.1 F] [Algebra K.1 Ω]
    [Algebra F Ω] [IsScalarTower K.1 F Ω] [Algebra.IsIntegral F Ω]
    (ι : ℚ̄ →ₐ[K.1] Ω) (p : GLevel K) :
    let E := finiteLevelRelativeField p
    let e := ι.comp E.val
    unitLevelCochainsInfl p ≫ numberFieldUnitCochainMap K ≫
        cochainsMapAlong (galRestrictAlong K.1 F ℚ̄ Ω ι)
          (continuous_galRestrictAlong K.1 F ℚ̄ Ω ι) (galUnitsZMapAlong K.1 F ℚ̄ Ω ι) =
      cochainsMapAlong (galRestrictAlong K.1 F E Ω e)
        (continuous_galRestrictAlong K.1 F E Ω e) (galUnitsZMapAlong K.1 F E Ω e) := by
  let E := finiteLevelRelativeField p
  let S := cochainsMapAlong (galRestrictAlong K.1 F ℚ̄ Ω ι)
    (continuous_galRestrictAlong K.1 F ℚ̄ Ω ι) (galUnitsZMapAlong K.1 F ℚ̄ Ω ι)
  calc
    _ = (unitLevelCochainsInfl p ≫ numberFieldUnitCochainMap K) ≫ S :=
      (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ S) (unitLevelCochainsInfl_comp_numberFieldUnitCochainMap p)).trans
      (cochainsMapAlong_restrictNormal_comp E ι (InfiniteGalois.restrictNormalHom_continuous E))

theorem exists_numberFieldUnitCohomologyLevel_eq (x : galoisBrauerGroup K.1 ℚ̄) :
    ∃ (p : GLevel K) (y : cohomology (galUnitsZ K.1 p.1.1) 2),
      numberFieldUnitCohomologyAddEquiv K 2
        ((HomologicalComplex.homologyMap (unitLevelCochainsInfl p) 2).hom y) = x := by
  obtain ⟨E, z, hz⟩ := exists_brauerInflation_eq x
  let E₀ := E.toIntermediateField.restrictScalars ℚ
  letI : FiniteDimensional ℚ E₀ := FiniteDimensional.trans ℚ K.1 E.toIntermediateField
  obtain ⟨p, hp⟩ := GLevel.exists_le (K := K) ⟨E₀, inferInstance⟩
  have he : E.toIntermediateField ≤ finiteLevelRelativeField p := hp
  let y := (finiteLevelUnitCohomologyAddEquiv p 2).symm ((unitsInflationOfLE he 2).hom z)
  refine ⟨p, y, ?_⟩
  rw [numberFieldUnitCohomologyAddEquiv_unitLevelInfl, AddEquiv.apply_symm_apply]
  exact (congrArg (fun f => f.hom z) (unitsInflationOfLE_comp_unitsInflation he 2)).trans hz

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unitLevelCochainsInfl_comp_numberFieldUnitCochainMap

#print axioms GroundTheory.ProfCoh.numberFieldUnitCohomologyAddEquiv_unitLevelInfl

#print axioms GroundTheory.ProfCoh.unitLevelCochainsInfl_comp_numberFieldToLocal

#print axioms GroundTheory.ProfCoh.exists_numberFieldUnitCohomologyLevel_eq
