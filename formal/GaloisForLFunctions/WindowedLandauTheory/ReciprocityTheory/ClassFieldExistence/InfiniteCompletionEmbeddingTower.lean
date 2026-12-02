import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionEmbeddingFromTensor
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionTowerScalars

/-! The chosen embeddings of infinite completions restrict to those at
the places below them. -/

namespace GlobalTheory.Reciprocity

open NumberField InfinitePlace
open scoped NumberField.LiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K L] [Algebra K Ω] (v : InfinitePlace K)
  [Algebra v.Completion Ω] [IsScalarTower K v.Completion Ω]

noncomputable def infiniteCompletionEmbeddingPair (e : L →ₐ[K] Ω) :
    Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] Ω :=
  (existsUnique_infiniteCompletion_embedding_over v e).exists.choose

theorem infiniteCompletionEmbeddingPair_extends (e : L →ₐ[K] Ω) (x : L) :
    (infiniteCompletionEmbeddingPair v e).2 (algebraMap L _ x) = e x :=
  (existsUnique_infiniteCompletion_embedding_over v e).exists.choose_spec x

variable {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

abbrev infinitePlaceBelow (v : InfinitePlace K) (u : infinitePlacesAbove M v) :
    infinitePlacesAbove L v := by
  let w := u.val.comap (algebraMap L M)
  have hw : w.comap (algebraMap K L) = v := by
    calc
      _ = u.val.comap (algebraMap K M) := by
        rw [IsScalarTower.algebraMap_eq K L M]
        rfl
      _ = v := InfinitePlace.LiesOver.comap_eq u.val v
  exact ⟨w, (mem_infinitePlacesAbove L v w).2 ⟨congrArg Subtype.val hw⟩⟩

theorem infiniteCompletionEmbeddingPair_transition_eq (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) :
    let q := infiniteCompletionEmbeddingPair v e'
    let w : infinitePlacesAbove L v := infinitePlaceBelow v q.1
    letI : w.val.1.LiesOver v.1 := (mem_infinitePlacesAbove L v w.val).1 w.prop
    letI : q.1.val.1.LiesOver w.val.1 := ⟨rfl⟩
    let f := IsScalarTower.toAlgHom (v.Completion) (w.val.Completion) (q.1.val.Completion)
    (⟨w, q.2.comp f⟩ : Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] Ω) = infiniteCompletionEmbeddingPair v e := by
  let q := infiniteCompletionEmbeddingPair v e'
  let w : infinitePlacesAbove L v := infinitePlaceBelow v q.1
  letI : w.val.1.LiesOver v.1 := (mem_infinitePlacesAbove L v w.val).1 w.prop
  letI : q.1.val.1.LiesOver w.val.1 := ⟨rfl⟩
  let f := IsScalarTower.toAlgHom (v.Completion) (w.val.Completion) (q.1.val.Completion)
  have hf (x : L) : f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
    letI : IsScalarTower L M q.1.val.Completion := .of_algebraMap_eq fun _ => rfl
    change algebraMap w.val.Completion q.1.val.Completion (algebraMap L w.val.Completion x) = _
    rw [← IsScalarTower.algebraMap_apply L w.val.Completion q.1.val.Completion,
      IsScalarTower.algebraMap_apply L M q.1.val.Completion]
  apply (existsUnique_infiniteCompletion_embedding_over v e).unique
  · intro x
    change q.2 (f (algebraMap L _ x)) = e x
    rw [hf, infiniteCompletionEmbeddingPair_extends, he]
  · exact infiniteCompletionEmbeddingPair_extends v e

theorem exists_infiniteCompletionEmbeddingPair_transition (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) :
    let p := infiniteCompletionEmbeddingPair v e
    let q := infiniteCompletionEmbeddingPair v e'
    p.1.val = q.1.val.comap (algebraMap L M) ∧
      ∃ f : p.1.val.Completion →ₐ[v.Completion] q.1.val.Completion,
        q.2.comp f = p.2 ∧
        ∀ x : L, f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
  let q := infiniteCompletionEmbeddingPair v e'
  let w : infinitePlacesAbove L v := infinitePlaceBelow v q.1
  letI : w.val.1.LiesOver v.1 := (mem_infinitePlacesAbove L v w.val).1 w.prop
  letI : q.1.val.1.LiesOver w.val.1 := ⟨rfl⟩
  let f := IsScalarTower.toAlgHom (v.Completion) (w.val.Completion) (q.1.val.Completion)
  have h := infiniteCompletionEmbeddingPair_transition_eq v e e' he
  change (⟨w, q.2.comp f⟩ : Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] Ω) = infiniteCompletionEmbeddingPair v e at h
  have hf (x : L) : f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
    apply q.2.injective
    have hc := congrArg (fun b : Σ w : infinitePlacesAbove L v, w.val.Completion →ₐ[v.Completion] Ω => b.2 (algebraMap L _ x)) h
    exact hc.trans ((infiniteCompletionEmbeddingPair_extends v e x).trans
      ((he x).symm.trans (infiniteCompletionEmbeddingPair_extends v e' (algebraMap L M x)).symm))
  change (infiniteCompletionEmbeddingPair v e).1.val = w.val ∧
    ∃ g : _ →ₐ[(v.Completion)] (q.1.val.Completion),
      q.2.comp g = (infiniteCompletionEmbeddingPair v e).2 ∧
        ∀ x : L, g (algebraMap L _ x) = algebraMap M _ (algebraMap L M x)
  rw [← h]
  exact ⟨rfl, f, rfl, hf⟩

end GlobalTheory.Reciprocity
