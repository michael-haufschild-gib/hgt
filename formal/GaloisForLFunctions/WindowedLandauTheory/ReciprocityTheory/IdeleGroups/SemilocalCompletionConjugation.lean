import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingTower

/-! Changing the global embedding by an automorphism transports the
selected place and acts by the corresponding semilocal automorphism. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K L] [Algebra K Ω] (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω]

private theorem finiteConjugatePlace_liesOver (σ : Gal(L/K)) (w : finitePlacesAbove L v) :
    (comapFinitePlace σ w.val).asIdeal.LiesOver v.asIdeal :=
  (mem_finitePlacesAbove L v _).1 (finiteConjugatePlace v σ w).prop

private noncomputable def finiteConjugateAlgHom (σ : Gal(L/K)) (w : finitePlacesAbove L v) :
    letI := finiteConjugatePlace_liesOver v σ w
    (comapFinitePlace σ w.val).adicCompletion L →ₐ[v.adicCompletion K] w.val.adicCompletion L := by
  letI := finiteConjugatePlace_liesOver v σ w
  refine { toRingHom := finiteConjugateMap σ w.val, commutes' := ?_ }
  intro b
  let u := comapFinitePlace σ w.val
  have h : (fun x => finiteConjugateMap σ w.val (AdicLiesOver.completionMap v u x)) =
      AdicLiesOver.completionMap v w.val :=
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) v).equalizer
      ((continuous_finiteConjugateMap σ w.val).comp (AdicLiesOver.continuous_completionMap v u))
      (AdicLiesOver.continuous_completionMap v w.val) (funext fun x => by
        simp only [Function.comp_apply, AdicLiesOver.completionMap_algebraMap]
        exact (finiteConjugateMap_algebraMap σ w.val (algebraMap K L x)).trans
          (congrArg (algebraMap L (w.val.adicCompletion L)) (σ.commutes x)))
  exact congrFun h b

theorem completionEmbeddingPair_comp_galois (e : L →ₐ[K] Ω) (σ : Gal(L/K)) :
    let P := completionEmbeddingPair v e
    letI := finiteConjugatePlace_liesOver v σ P.1
    (⟨finiteConjugatePlace v σ P.1, P.2.comp (finiteConjugateAlgHom v σ P.1)⟩ :
      Σ w : finitePlacesAbove L v, w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω) =
        completionEmbeddingPair v (e.comp σ.toAlgHom) := by
  intro P
  apply (existsUnique_completion_embedding_over v (e.comp σ.toAlgHom)).unique
  · intro x
    change P.2 (finiteConjugateMap σ P.1.val (algebraMap L _ x)) = e (σ x)
    rw [finiteConjugateMap_algebraMap]
    exact completionEmbeddingPair_extends v e _
  · exact completionEmbeddingPair_extends v _

theorem completionEmbeddingPair_units_comp_galois (e : L →ₐ[K] Ω) (σ : Gal(L/K))
    (a : FiniteUnitsAbove L v) :
    let P := completionEmbeddingPair v e
    let Q := completionEmbeddingPair v (e.comp σ.toAlgHom)
    Q.2 (a Q.1) = P.2 ((σ • a) P.1) := by
  intro P Q
  have h := congrArg (fun b : Σ w : finitePlacesAbove L v,
    w.val.adicCompletion L →ₐ[v.adicCompletion K] Ω => b.2 (a b.1))
    (completionEmbeddingPair_comp_galois v e σ)
  rw [← h]
  exact congrArg P.2 (coe_finiteUnitsAbove_smul v σ a P.1).symm

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.completionEmbeddingPair_units_comp_galois
