import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousUnitScalarNaturality

/-! The map on unit cohomology induced by a field embedding commutes
with restriction of scalars from the lifted integers to the integers. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable (K F L M : Type) [Field K] [Field F] [Field L] [Field M]
  [Algebra K F] [Algebra K L] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
  [Normal K L] (e : L →ₐ[K] M)

noncomputable def galUnitsZMapAlong :
    Rep.res (galRestrictAlong K F L M e) (galUnitsZ K L) ⟶ galUnitsZ F M :=
  Rep.ofHom ⟨(Units.map (e : L →* M)).toAdditive.toIntLinearMap, fun σ => LinearMap.ext fun a => by
    change Additive Lˣ at a
    apply Additive.toMul.injective
    apply Units.ext
    exact galRestrictAlong_commutes K F L M e σ ((a.toMul : Lˣ) : L)⟩

variable [IsGalois K L] [IsGalois F M]

theorem continuousUnitCohomologyScalarAddEquiv_brauerMapAlong
    (x : galoisBrauerGroup K L) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom F M) 2
        ((brauerMapAlong K F L M e).hom x) =
      (cohomologyMapAlong (galRestrictAlong K F L M e) (continuous_galRestrictAlong K F L M e)
        (galUnitsZMapAlong K F L M e) 2).hom
          (continuousUnitCohomologyScalarAddEquiv (galUnitsHom K L) 2 x) :=
  continuousUnitCohomologyScalarAddEquiv_mapAlong (galUnitsHom K L) (galUnitsHom F M)
    (galRestrictAlong K F L M e) (continuous_galRestrictAlong K F L M e)
    (galUnitsMapAlong K F L M e) (galUnitsZMapAlong K F L M e) (fun _ => rfl) 2 x

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.continuousUnitCohomologyScalarAddEquiv_brauerMapAlong
