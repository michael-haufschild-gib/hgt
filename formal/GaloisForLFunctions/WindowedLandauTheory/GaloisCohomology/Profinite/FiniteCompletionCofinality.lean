import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.KrasnerDenseAdjoin
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionAlgebraicEmbedding
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingFromTensor
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleLimitDiagonalExactness

/-! The completions from finite Galois levels exhaust the algebraic
closure of a finite completion. Krasner's lemma places each local
algebraic element in the field of a nearby global element. -/

namespace GroundTheory.ProfCoh

open NumberField IsDedekindDomain IntermediateField GroundTheory.Global FiniteSubfield
open GlobalTheory.Reciprocity GlobalTheory.LocDec
open scoped GlobalTheory.Reciprocity.AdicLiesOver

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield}
  (v : HeightOneSpectrum (𝓞 K.1))
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

theorem exists_finiteLevel_completion_embedding_of_element
    (a : AlgebraicClosure (v.adicCompletion K.1)) :
    ∃ (p : GLevel K) (w : finitePlacesAbove p.1.1 v)
      (g : w.val.adicCompletion p.1.1 →ₐ[v.adicCompletion K.1] AlgebraicClosure (v.adicCompletion K.1)),
      (∀ x : p.1.1, g (algebraMap p.1.1 (w.val.adicCompletion p.1.1) x) = ι x) ∧
        a ∈ g.fieldRange := by
  let F := v.adicCompletion K.1
  let M := AlgebraicClosure F
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K.1 F).injective
  letI : NontriviallyNormedField F := completionNormedField v
  letI : NormedField M := spectralNorm.normedField F M
  letI : NormedAlgebra F M := spectralNorm.normedAlgebra F M
  letI : IsKrasner F M := IsKrasner.of_completeSpace_of_normal F M
  have hd : DenseRange ι := denseRange_of_isAlgClosed F K.1 ℚ̄
    (HeightOneSpectrum.denseRange_algebraMap K.1 v) ι
  obtain ⟨r, hr⟩ := exists_mem_adjoin_image_of_dense F M ι hd a
  have hfin : FiniteDimensional ℚ ℚ⟮r⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  obtain ⟨p, hp⟩ := GLevel.exists_le (K := K) ⟨ℚ⟮r⟯, hfin⟩
  have hrp : r ∈ p.1.1 := (show ℚ⟮r⟯ ≤ p.1.1 from hp) (mem_adjoin_simple_self ℚ r)
  letI : IsScalarTower K.1 p.1.1 ℚ̄ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := ι.comp (IsScalarTower.toAlgHom K.1 p.1.1 ℚ̄)
  obtain ⟨w, g, hg⟩ := exists_completion_embedding_over v e
  have hg' (x : p.1.1) : g (algebraMap p.1.1 (w.val.adicCompletion p.1.1) x) = ι x := hg x
  have hm : ι r ∈ g.fieldRange :=
    ⟨algebraMap p.1.1 (w.val.adicCompletion p.1.1) ⟨r, hrp⟩, hg' ⟨r, hrp⟩⟩
  exact ⟨p, w, g, hg', (adjoin_simple_le_iff.2 hm) hr⟩

end GroundTheory.ProfCoh
