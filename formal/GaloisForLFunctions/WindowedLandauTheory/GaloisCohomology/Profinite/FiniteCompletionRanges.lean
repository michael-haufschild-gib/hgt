import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCompletionCofinality
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingTower

/-! The chosen finite-level completions have nested images, and every
finite subfield of the local algebraic closure lies in one such image. -/

namespace GroundTheory.ProfCoh

open NumberField IsDedekindDomain IntermediateField GroundTheory.Global FiniteSubfield
open GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

noncomputable section

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield}
  (v : HeightOneSpectrum (𝓞 K.1))
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

private def levelEmbedding (p : GLevel K) :
    p.1.1 →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1) :=
  letI : IsScalarTower K.1 p.1.1 ℚ̄ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ι.comp (IsScalarTower.toAlgHom K.1 p.1.1 ℚ̄)

def finiteLevelCompletionPair (p : GLevel K) :
    Σ w : finitePlacesAbove p.1.1 v,
      w.val.adicCompletion p.1.1 →ₐ[v.adicCompletion K.1] AlgebraicClosure (v.adicCompletion K.1) :=
  completionEmbeddingPair v (levelEmbedding v ι p)

theorem finiteLevelCompletionRange_mono {p q : GLevel K} (h : p ≤ q) :
    (finiteLevelCompletionPair v ι p).2.fieldRange ≤ (finiteLevelCompletionPair v ι q).2.fieldRange := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  letI : IsScalarTower K.1 p.1.1 q.1.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have he (x : p.1.1) :
      levelEmbedding v ι q (algebraMap p.1.1 q.1.1 x) = levelEmbedding v ι p x := rfl
  obtain ⟨_, f, hf, _⟩ := exists_completionEmbeddingPair_transition v
    (levelEmbedding v ι p) (levelEmbedding v ι q) he
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, DFunLike.congr_fun hf x⟩

theorem exists_mem_finiteLevelCompletionRange (x : AlgebraicClosure (v.adicCompletion K.1)) :
    ∃ p : GLevel K, x ∈ (finiteLevelCompletionPair v ι p).2.fieldRange := by
  obtain ⟨p, w, g, hg, hx⟩ := exists_finiteLevel_completion_embedding_of_element v ι x
  have h : (⟨w, g⟩ :
      Σ w : finitePlacesAbove p.1.1 v,
        w.val.adicCompletion p.1.1 →ₐ[v.adicCompletion K.1] AlgebraicClosure (v.adicCompletion K.1)) =
      finiteLevelCompletionPair v ι p :=
    (existsUnique_completion_embedding_over v (levelEmbedding v ι p)).unique hg
      (completionEmbeddingPair_extends v (levelEmbedding v ι p))
  exact ⟨p, h ▸ hx⟩

theorem exists_le_finiteLevelCompletionRange
    (E : IntermediateField (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1)))
    [FiniteDimensional (v.adicCompletion K.1) E] :
    ∃ p : GLevel K, E ≤ (finiteLevelCompletionPair v ι p).2.fieldRange := by
  classical
  let F := v.adicCompletion K.1
  let b := Module.finBasis F E
  choose p hp using fun i => exists_mem_finiteLevelCompletionRange v ι (b i : AlgebraicClosure F)
  obtain ⟨q, hq⟩ := Finset.exists_le (Finset.univ.image p)
  refine ⟨q, fun x hx => ?_⟩
  let xE : E := ⟨x, hx⟩
  let P := (finiteLevelCompletionPair v ι q).2.fieldRange
  have hsum : (∑ i, (b.repr xE i) • (b i : AlgebraicClosure F)) = x := by
    have h := congrArg E.val.toLinearMap (b.sum_repr xE)
    simp only [map_sum, map_smul] at h
    exact h
  change x ∈ P.toSubmodule
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem P.toSubmodule _ (finiteLevelCompletionRange_mono v ι
      (hq _ (Finset.mem_image_of_mem p (Finset.mem_univ i))) (hp i))

end

end GroundTheory.ProfCoh
