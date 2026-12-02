import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerMapAlongEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionDecompositionGroup

/-! The decomposition action on an infinite completion restricts to the
same automorphism of the global field. -/

namespace GroundTheory.ProfCoh

open NumberField InfinitePlace GlobalTheory.Reciprocity
open scoped NumberField.LiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [Field Ω] [Algebra K Ω] (v : InfinitePlace K)
  [Algebra v.Completion Ω] [IsScalarTower K v.Completion Ω]
  (w : InfinitePlace L) [w.1.LiesOver v.1]
  (e : L →ₐ[K] Ω) (f : w.Completion →ₐ[v.Completion] Ω)

local instance : IsGalois v.Completion w.Completion := isGalois_infiniteCompletion v w

theorem infiniteDecompositionMulEquiv_algebraMap
    (d : MulAction.stabilizer Gal(L/K) w) (x : L) :
    infiniteDecompositionMulEquiv v w d (algebraMap L w.Completion x) =
      algebraMap L w.Completion (d.val x) := by
  change infiniteDecompositionMulEquiv v w d (WithAbs.toAbs w.1 x : w.Completion) =
    (WithAbs.toAbs w.1 (d.val x) : w.Completion)
  rw [infiniteDecompositionMulEquiv_apply, infiniteDecomposition_smul_coe]
  rfl

theorem infiniteDecompositionMulEquiv_symm_galRestrictAlong
    (hf : ∀ x : L, f (algebraMap L w.Completion x) = e x)
    (σ : Gal(Ω/v.Completion)) :
    ((infiniteDecompositionMulEquiv v w).symm
      (galRestrictAlong v.Completion v.Completion w.Completion Ω f σ) : Gal(L/K)) =
        galRestrictAlong K v.Completion L Ω e σ := by
  let F := v.Completion
  let c := galRestrictAlong F F w.Completion Ω f σ
  let d := (infiniteDecompositionMulEquiv v w).symm c
  apply AlgEquiv.ext
  intro x
  apply e.injective
  have hx := infiniteDecompositionMulEquiv_algebraMap v w d x
  have hd : infiniteDecompositionMulEquiv v w d = c := (infiniteDecompositionMulEquiv v w).apply_symm_apply c
  rw [hd] at hx
  change e (d.val x) = e (galRestrictAlong K F L Ω e σ x)
  calc
    e (d.val x) = f (algebraMap L w.Completion (d.val x)) := (hf _).symm
    _ = f (c (algebraMap L w.Completion x)) := congrArg f hx.symm
    _ = σ (f (algebraMap L w.Completion x)) := galRestrictAlong_commutes F F _ Ω f σ _
    _ = σ (e x) := congrArg σ (hf x)
    _ = e (galRestrictAlong K F L Ω e σ x) := (galRestrictAlong_commutes K F L Ω e σ x).symm

end GroundTheory.ProfCoh
