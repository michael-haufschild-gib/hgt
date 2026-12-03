import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyGroupEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteUnitInflationComparison

/-! Unit cohomology maps over a fixed base compose with field embeddings.
A bijective embedding induces an isomorphism, and subfield inclusion
induces relative Brauer inflation. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

section Composition

variable {K F J L M N : Type} [Field K] [Field F] [Field J] [Field L] [Field M] [Field N]
  [Algebra K F] [Algebra F J] [Algebra K J]
  [Algebra K L] [Algebra K M] [Algebra F M] [Algebra K N] [Algebra F N] [Algebra J N]
  [IsScalarTower K F M] [IsScalarTower K F N] [IsScalarTower K J N] [IsScalarTower F J N]
  [Normal K L] [Normal F M]

theorem galRestrictAlong_comp (e : L →ₐ[K] M) (f : M →ₐ[F] N) :
    (galRestrictAlong K F L M e).comp (galRestrictAlong F J M N f) =
      galRestrictAlong K J L N ((f.restrictScalars K).comp e) := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  let q := (f.restrictScalars K).comp e
  apply q.injective
  have h := galRestrictAlong_commutes K J L N q σ x
  have hE := galRestrictAlong_commutes K F L M e (galRestrictAlong F J M N f σ) x
  have hF := galRestrictAlong_commutes F J M N f σ (e x)
  exact ((congrArg f hE).trans hF).trans h.symm

variable [IsGalois K L] [IsGalois F M] [IsGalois J N]

theorem brauerMapAlong_comp (e : L →ₐ[K] M) (f : M →ₐ[F] N) :
    brauerMapAlong K J L N ((f.restrictScalars K).comp e) =
      brauerMapAlong K F L M e ≫ brauerMapAlong F J M N f := by
  unfold brauerMapAlong
  rw [← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (galRestrictAlong_comp (J := J) e f).symm
    (fun _ => Additive.toMul.injective (Units.ext rfl)) 2

end Composition

variable {K L M N : Type} [Field K] [Field L] [Field M] [Field N]
  [Algebra K L] [Algebra K M] [Algebra K N] [IsGalois K L] [IsGalois K M] [IsGalois K N]

theorem brauerMapAlong_sameBase_comp (e : L →ₐ[K] M) (f : M →ₐ[K] N) :
    brauerMapAlong K K L N (f.comp e) =
      brauerMapAlong K K L M e ≫ brauerMapAlong K K M N f :=
  brauerMapAlong_comp (J := K) e f

omit [Field M] [Field N] [Algebra K M] [Algebra K N] [IsGalois K M] [IsGalois K N] in
theorem brauerMapAlong_id_eq_res {F : Type} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] [IsGalois F L] :
    brauerMapAlong K F L L (AlgHom.id K L) = brauerRes K F L := by
  unfold brauerMapAlong brauerRes
  refine cohomologyMapAlong_congr _ _ _ _ ?_ (fun _ => Additive.toMul.injective (Units.ext rfl)) 2
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  exact galRestrictAlong_commutes K F L L (AlgHom.id K L) σ x

omit [Field N] [Algebra K N] [IsGalois K N] in
theorem isIso_brauerMapAlong_of_bijective (e : L →ₐ[K] M) (he : Function.Bijective e) :
    IsIso (brauerMapAlong K K L M e) := by
  let r := galRestrictAlong K K L M e
  have hinj : Function.Injective r := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    obtain ⟨z, rfl⟩ := he.2 x
    exact (galRestrictAlong_commutes K K L M e σ z).symm.trans
      ((congrArg (fun g : Gal(L/K) => e (g z)) hστ).trans
        (galRestrictAlong_commutes K K L M e τ z))
  let d := MulEquiv.ofBijective r ⟨hinj, galRestrictAlong_same_base_surjective e⟩
  have hd : Continuous d := continuous_galRestrictAlong K K L M e
  have hds : Continuous d.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := d.toEquiv) hd).symm.continuous
  have hf : Function.Bijective (galUnitsMapAlong K K L M e).hom :=
    (Units.mapEquiv (AlgEquiv.ofBijective e he).toRingEquiv.toMulEquiv).toAdditive.bijective
  exact isIso_cohomologyMapAlong_of_mulEquiv d hd hds (galUnitsMapAlong K K L M e) hf 2

omit [Field L] [Algebra K L] [IsGalois K L] [Field N] [Algebra K N] [IsGalois K N] in
theorem brauerMapAlong_val_eq_brauerInflation (E : IntermediateField K M)
    [FiniteDimensional K E] [IsGalois K E] :
    brauerMapAlong K K E M E.val =
      cohomologyToGroupCohomology (galUnits.{0} K E) 2 ≫ brauerInflation E := by
  rw [cohomologyToGroupCohomology_comp_unitsInflation]
  unfold brauerMapAlong
  refine cohomologyMapAlong_congr _ _ _ _ ?_ (fun _ => rfl) 2
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro a
  apply E.val.injective
  exact (galRestrictAlong_commutes K K E M E.val σ a).trans
    (AlgEquiv.restrictNormal_commutes σ E a).symm

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerMapAlong_sameBase_comp
#print axioms GroundTheory.ProfCoh.isIso_brauerMapAlong_of_bijective
#print axioms GroundTheory.ProfCoh.brauerMapAlong_val_eq_brauerInflation

#print axioms GroundTheory.ProfCoh.galRestrictAlong_comp
#print axioms GroundTheory.ProfCoh.brauerMapAlong_comp
#print axioms GroundTheory.ProfCoh.brauerMapAlong_id_eq_res
