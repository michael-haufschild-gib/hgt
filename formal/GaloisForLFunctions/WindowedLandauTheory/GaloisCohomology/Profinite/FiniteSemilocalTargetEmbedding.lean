import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteSemilocalEmbeddingCochains
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerSameBaseEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingBaseChange

/-! Semilocal evaluation commutes with embedding its target closure. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

variable {K L Ω Ω' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field Ω] [Field Ω'] [Algebra K L] [IsGalois K L] [Algebra K Ω] [Algebra K Ω']
  (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) Ω] [Algebra (v.adicCompletion K) Ω']
  [IsScalarTower K (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω']
  [IsGalois (v.adicCompletion K) Ω] [IsGalois (v.adicCompletion K) Ω']

local notation "F" => (v.adicCompletion K)

theorem finiteSemilocalToLocalCochains_comp_target (e : L →ₐ[K] Ω) (a : Ω →ₐ[F] Ω') :
    finiteSemilocalToLocalCochains v e ≫
      cochainsMapAlong (galRestrictAlong F F Ω Ω' a) (continuous_galRestrictAlong F F Ω Ω' a)
        (galUnitsZMapAlong F F Ω Ω' a) =
    finiteSemilocalToLocalCochains v ((a.restrictScalars K).comp e) := by
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  let P := completionEmbeddingPair v e
  let q := (a.restrictScalars K).comp e
  let Q := completionEmbeddingPair v q
  let r : Fin n → Gal(L/K) := galRestrictAlong K F L Ω' q ∘ g
  let r' : Fin n → Gal(L/K) := fun i =>
    galRestrictAlong K F L Ω e (galRestrictAlong F F Ω Ω' a (g i))
  change a (((((finiteSemilocalToLocalCochains v e).f n).hom x).1
    (galRestrictAlong F F Ω Ω' a ∘ g)).toMul.val) = _
  rw [finiteSemilocalToLocalCochains_apply, finiteSemilocalToLocalCochains_apply]
  have hr : r' = r := funext fun i =>
    DFunLike.congr_fun (galRestrictAlong_comp (J := F) e a) (g i)
  let b (s : Fin n → Gal(L/K)) : FiniteUnitsAbove L v := (x.1 s).toMul
  change a (P.2 (b r' P.1)) = Q.2 (b r Q.1)
  rw [hr]
  exact congrArg (fun p : Σ u : finitePlacesAbove L v, u.val.adicCompletion L →ₐ[F] Ω' =>
    p.2 (b r p.1)) (completionEmbeddingPair_comp_target v e a)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteSemilocalToLocalCochains_comp_target
