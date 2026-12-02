import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeCharacterUnitCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation

/-! Pullback along an embedding of fields commutes with finite-level
inflation and takes a character carry to the pulled-back character carry. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField

variable (K F L M : Type) [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
  (E : IntermediateField K L) (N : IntermediateField F M) [Algebra K N] [IsScalarTower K F N]
  [Normal K E] [Normal F N] (q : E →ₐ[K] N)

omit [Algebra K M] [IsScalarTower K F M] [Normal F N] in
theorem mapAlong_relativeCharacterUnitCup
    (χ : Additive Gal(E/K) →+ QZ) (a : Kˣ) :
    (groupCohomology.map (galRestrictAlong K F E N q) (galUnitsMapAlong K F E N q) 2).hom
        (relativeCharacterUnitCup K E χ (Additive.ofMul a)) =
      relativeCharacterUnitCup F N (χ.comp (galRestrictAlong K F E N q).toAdditive)
        (Additive.ofMul (Units.map (algebraMap K F : K →* F) a)) := by
  unfold relativeCharacterUnitCup
  simp only [AddMonoidHom.comp_apply]
  rw [finiteCharacterCup_map]
  congr 1
  apply Subtype.ext
  apply Additive.toMul.injective
  apply Units.ext
  change q (algebraMap K E (a : K)) = algebraMap F N (algebraMap K F (a : K))
  rw [q.commutes, IsScalarTower.algebraMap_apply K F N]

variable [IsGalois K L] [IsGalois F M] [FiniteDimensional K E] [FiniteDimensional F N]
  (e : L →ₐ[K] M)

theorem brauerMapAlong_brauerInflation
    (hq : ∀ x : E, (q x : M) = e (x : L))
    (z : groupCohomology (galUnits.{0} K E) 2) :
    (brauerMapAlong K F L M e).hom ((brauerInflation E).hom z) =
      (brauerInflation N).hom
        ((groupCohomology.map (galRestrictAlong K F E N q) (galUnitsMapAlong K F E N q) 2).hom z) := by
  have hres (σ : Gal(M/F)) :
      AlgEquiv.restrictNormalHom E (galRestrictAlong K F L M e σ) =
        galRestrictAlong K F E N q (AlgEquiv.restrictNormalHom N σ) := by
    apply AlgEquiv.ext
    intro x
    apply (N.val.toRingHom.comp q.toRingHom).injective
    let y₁ := AlgEquiv.restrictNormalHom E (galRestrictAlong K F L M e σ) x
    let y₂ := galRestrictAlong K F E N q (AlgEquiv.restrictNormalHom N σ) x
    have hy₁ : (y₁ : L) = galRestrictAlong K F L M e σ x :=
      AlgEquiv.restrictNormal_commutes (galRestrictAlong K F L M e σ) E x
    have hy₂ : q y₂ = AlgEquiv.restrictNormalHom N σ (q x) :=
      galRestrictAlong_commutes K F E N q (AlgEquiv.restrictNormalHom N σ) x
    change (q y₁ : M) = (q y₂ : M)
    calc
      (q y₁ : M) = e (y₁ : L) := hq y₁
      _ = σ (e x) := by rw [hy₁, galRestrictAlong_commutes]
      _ = σ (q x : M) := congrArg σ (hq x).symm
      _ = (q y₂ : M) := (AlgEquiv.restrictNormal_commutes σ N (q x)).symm.trans
        (congrArg Subtype.val hy₂).symm

  have h :
      unitsInflationCochains E ≫ cochainsMapAlong (galRestrictAlong K F L M e)
        (continuous_galRestrictAlong K F L M e) (galUnitsMapAlong K F L M e) =
      groupCohomology.cochainsMap (galRestrictAlong K F E N q) (galUnitsMapAlong K F E N q) ≫
        unitsInflationCochains N := by
    ext n x : 3
    apply (ModuleCat.mono_iff_injective ((cochainsComplexι (galUnits.{0} F M)).f n)).1 inferInstance
    funext g
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [cochainsComplexι_cochainsMapAlong_apply, unitsInflationCochains_f_hom_apply]
    beta_reduce
    erw [unitsInflationCochains_f_hom_apply]
    simp only [Function.comp_apply, hres]
    apply Additive.toMul.injective
    apply Units.ext
    exact (hq _).symm
  have hf := congrArg (fun f => HomologicalComplex.homologyMap f 2) h
  simp only [HomologicalComplex.homologyMap_comp] at hf
  exact congrArg (fun f => f.hom z) hf

end GroundTheory.ProfCoh
