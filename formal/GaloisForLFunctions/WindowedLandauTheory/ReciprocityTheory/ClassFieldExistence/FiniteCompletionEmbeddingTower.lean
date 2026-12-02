import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingFromTensor
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.CompletionTowerScalars

/-! The completion selected by an embedding restricts to the selected
completion in every intermediate number field. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped GlobalTheory.Reciprocity.AdicLiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K L] [Algebra K Ω] (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω]

noncomputable def completionEmbeddingPair (e : L →ₐ[K] Ω) :
    Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω :=
  (existsUnique_completion_embedding_over v e).exists.choose

theorem completionEmbeddingPair_extends (e : L →ₐ[K] Ω) (x : L) :
    (completionEmbeddingPair v e).2 (algebraMap L _ x) = e x :=
  (existsUnique_completion_embedding_over v e).exists.choose_spec x

variable {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

abbrev finitePlaceBelow (v : HeightOneSpectrum (𝓞 K)) (u : finitePlacesAbove M v) :
    finitePlacesAbove L v := by
  let w := u.val.under (𝓞 L)
  have hw : w.asIdeal.LiesOver v.asIdeal :=
    ⟨(Ideal.over_def u.val.asIdeal v.asIdeal).trans
      (Ideal.under_under (A := 𝓞 K) (B := 𝓞 L) u.val.asIdeal).symm⟩
  exact ⟨w, (mem_finitePlacesAbove L v w).2 hw⟩

theorem completionEmbeddingPair_transition_eq (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) :
    let q := completionEmbeddingPair v e'
    let w : finitePlacesAbove L v := finitePlaceBelow v q.1
    letI : w.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v w.val).1 w.prop
    letI : q.1.val.asIdeal.LiesOver w.val.asIdeal := ⟨rfl⟩
    let f := IsScalarTower.toAlgHom (v.adicCompletion K) (w.val.adicCompletion L) (q.1.val.adicCompletion M)
    (⟨w, q.2.comp f⟩ : Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω) = completionEmbeddingPair v e := by
  let q := completionEmbeddingPair v e'
  let w : finitePlacesAbove L v := finitePlaceBelow v q.1
  letI : w.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v w.val).1 w.prop
  letI : q.1.val.asIdeal.LiesOver w.val.asIdeal := ⟨rfl⟩
  let f := IsScalarTower.toAlgHom (v.adicCompletion K) (w.val.adicCompletion L) (q.1.val.adicCompletion M)
  have hf (x : L) : f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
    exact AdicLiesOver.completionMap_algebraMap w.val q.1.val x
  apply (existsUnique_completion_embedding_over v e).unique
  · intro x
    change q.2 (f (algebraMap L _ x)) = e x
    rw [hf, completionEmbeddingPair_extends, he]
  · exact completionEmbeddingPair_extends v e

theorem exists_completionEmbeddingPair_transition (e : L →ₐ[K] Ω) (e' : M →ₐ[K] Ω)
    (he : ∀ x : L, e' (algebraMap L M x) = e x) :
    let p := completionEmbeddingPair v e
    let q := completionEmbeddingPair v e'
    p.1.val = q.1.val.under (𝓞 L) ∧
      ∃ f : p.1.val.adicCompletion L →ₐ[v.adicCompletion K] q.1.val.adicCompletion M,
        q.2.comp f = p.2 ∧
        ∀ x : L, f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
  let q := completionEmbeddingPair v e'
  let w : finitePlacesAbove L v := finitePlaceBelow v q.1
  letI : w.val.asIdeal.LiesOver v.asIdeal := (mem_finitePlacesAbove L v w.val).1 w.prop
  letI : q.1.val.asIdeal.LiesOver w.val.asIdeal := ⟨rfl⟩
  let f := IsScalarTower.toAlgHom (v.adicCompletion K) (w.val.adicCompletion L) (q.1.val.adicCompletion M)
  have h := completionEmbeddingPair_transition_eq v e e' he
  change (⟨w, q.2.comp f⟩ : Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω) = completionEmbeddingPair v e at h
  have hf (x : L) : f (algebraMap L _ x) = algebraMap M _ (algebraMap L M x) := by
    apply q.2.injective
    have hc := congrArg (fun b : Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω => b.2 (algebraMap L _ x)) h
    exact hc.trans ((completionEmbeddingPair_extends v e x).trans
      ((he x).symm.trans (completionEmbeddingPair_extends v e' (algebraMap L M x)).symm))
  change (completionEmbeddingPair v e).1.val = w.val ∧
    ∃ g : _ →ₐ[(v.adicCompletion K)] (q.1.val.adicCompletion M),
      q.2.comp g = (completionEmbeddingPair v e).2 ∧
        ∀ x : L, g (algebraMap L _ x) = algebraMap M _ (algebraMap L M x)
  rw [← h]
  exact ⟨rfl, f, rfl, hf⟩

end GlobalTheory.Reciprocity
