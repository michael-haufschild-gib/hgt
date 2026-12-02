import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisRestrictionAlongEmbedding

/-! An embedding of top fields over a base extension induces the
corresponding map on continuous unit cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField

variable (K F L M : Type) [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
  [Normal K L] (e : L →ₐ[K] M)

noncomputable def galRestrictAlong : Gal(M/F) →* Gal(L/K) :=
  letI : Algebra L M := e.toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).comp (galRestrictScalars K F M)

theorem galRestrictAlong_commutes (σ : Gal(M/F)) (x : L) :
    e (galRestrictAlong K F L M e σ x) = σ (e x) := by
  letI : Algebra L M := e.toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (galRestrictScalars K F M σ) L x

theorem continuous_galRestrictAlong : Continuous (galRestrictAlong K F L M e) := by
  letI : Algebra L M := e.toRingHom.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact (continuous_restrictNormalHom_of_tower K L M).comp
    (continuous_restrictScalarsHom_of_tower K F M)

noncomputable def galUnitsMapAlong :
    Rep.res (galRestrictAlong K F L M e) (galUnits.{0} K L) ⟶ galUnits.{0} F M :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive Lˣ) (B := Additive Mˣ)
    (MonoidHom.toAdditive (Units.map (e : L →* M))), fun σ => by
    apply LinearMap.ext
    intro x
    change Additive Lˣ at x
    apply Additive.toMul.injective
    apply Units.ext
    exact galRestrictAlong_commutes K F L M e σ ((x.toMul : Lˣ) : L)⟩

variable [IsGalois K L] [IsGalois F M]

noncomputable def brauerMapAlong :
    galoisBrauerGroup K L ⟶ galoisBrauerGroup F M :=
  cohomologyMapAlong (galRestrictAlong K F L M e)
    (continuous_galRestrictAlong K F L M e) (galUnitsMapAlong K F L M e) 2

section SameBase

variable {J E Ω : Type} [Field J] [Field E] [Field Ω]
  [Algebra J E] [Algebra J Ω] [Normal J E] [Normal J Ω] (i : E →ₐ[J] Ω)

theorem galRestrictAlong_same_base_surjective : Function.Surjective (galRestrictAlong J J E Ω i) := by
  letI : Algebra E Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower J E Ω := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  intro x
  obtain ⟨σ, hσ⟩ := (AlgEquiv.restrictNormalHom_surjective Ω (K₁ := E) (F := J)) x
  refine ⟨σ, ?_⟩
  change AlgEquiv.restrictNormalHom E (galRestrictScalars J J Ω σ) = x
  rw [show galRestrictScalars J J Ω σ = σ from AlgEquiv.ext fun _ => rfl]
  exact hσ

end SameBase

end GroundTheory.ProfCoh
