import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! Restricting an absolute local automorphism to a finite global field
agrees with restricting to its completion and using the decomposition group. -/

namespace GroundTheory.ProfCoh

open NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field Ω] [Algebra K Ω] (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω]
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
  (e : L →ₐ[K] Ω) (f : w.adicCompletion L →ₐ[v.adicCompletion K] Ω)

theorem decompositionMulEquiv_symm_galRestrictAlong
    (hf : ∀ x : L, f (algebraMap L (w.adicCompletion L) x) = e x)
    (σ : Gal(Ω/v.adicCompletion K)) :
    ((decompositionMulEquiv v w).symm
      (galRestrictAlong (v.adicCompletion K) (v.adicCompletion K) (w.adicCompletion L) Ω f σ) :
        Gal(L/K)) = galRestrictAlong K (v.adicCompletion K) L Ω e σ := by
  let F := v.adicCompletion K
  let c := galRestrictAlong F F (w.adicCompletion L) Ω f σ
  let d := (decompositionMulEquiv v w).symm c
  apply AlgEquiv.ext
  intro x
  apply e.injective
  have hx := decompositionMulEquiv_algebraMap v w d x
  have hd : decompositionMulEquiv v w d = c := (decompositionMulEquiv v w).apply_symm_apply c
  rw [hd] at hx
  change e (d.val x) = e (galRestrictAlong K F L Ω e σ x)
  calc
    e (d.val x) = f (algebraMap L (w.adicCompletion L) (d.val x)) := (hf _).symm
    _ = f (c (algebraMap L (w.adicCompletion L) x)) := congrArg f hx.symm
    _ = σ (f (algebraMap L (w.adicCompletion L) x)) := galRestrictAlong_commutes F F _ Ω f σ _
    _ = σ (e x) := congrArg σ (hf x)
    _ = e (galRestrictAlong K F L Ω e σ x) := (galRestrictAlong_commutes K F L Ω e σ x).symm

end GroundTheory.ProfCoh
