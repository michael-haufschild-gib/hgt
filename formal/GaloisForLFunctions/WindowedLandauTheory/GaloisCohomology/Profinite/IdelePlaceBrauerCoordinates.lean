import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceCompletions
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceLevelToLocalCochains
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InfinitePlaceLevelToLocalCochains
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceLevelBrauerCoordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerCohomologyThroughCompletion

/-! Semilocal cohomology at each finite Galois level embeds in the
absolute local Brauer group, and the images exhaust that group. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GroundTheory.Global
open GlobalTheory.Reciprocity
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K : FiniteSubfield}

local instance (v : InfinitePlace K.1) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K.1 v.Completion).injective

local instance (v : HeightOneSpectrum (𝓞 K.1)) : CharZero (v.adicCompletion K.1) :=
  charZero_of_injective_algebraMap (algebraMap K.1 (v.adicCompletion K.1)).injective

def idelePlaceLevelToLocalCochains (p : GLevel K) : (v : IdelePlace K.1) →
    cochainsComplex (idelePlaceRep K.1 p.1.1 v) ⟶
      cochainsComplex (galUnitsZ (idelePlaceCompletion v) (AlgebraicClosure (idelePlaceCompletion v)))
  | .inl v => infinitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inl v)) p
  | .inr v => finitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inr v)) p

private def infinitePlaceRelativeCochains (p : GLevel K) (v : InfinitePlace K.1) :
    let w := (infiniteLevelCompletionPair v (idelePlaceLocalEmbedding (.inl v)) p).1
    cochainsComplex (idelePlaceRep K.1 p.1.1 (.inl v)) ⟶
      cochainsComplex (galUnitsZ v.Completion w.val.Completion) := by
  let w := (infiniteLevelCompletionPair v (idelePlaceLocalEmbedding (.inl v)) p).1
  letI := isGalois_infiniteCompletion v w.val
  exact cochainsMapAlong (A := idelePlaceRep K.1 p.1.1 (.inl v))
    (infinitePlaceGroupHom v w) (continuous_infinitePlaceGroupHom v w) (infinitePlaceEval v w)

private abbrev infinitePlaceRelativeEval (p : GLevel K) (v : InfinitePlace K.1) :=
  HomologicalComplex.homologyMap (infinitePlaceRelativeCochains p v) 2

def idelePlaceBrauerEval (p : GLevel K) : (v : IdelePlace K.1) →
    cohomology (idelePlaceRep K.1 p.1.1 v) 2 →+ idelePlaceBrauerGroup v
  | .inl v =>
    let e := infiniteLevelCompletionPair v (idelePlaceLocalEmbedding (.inl v)) p
    letI := isGalois_infiniteCompletion v e.1.val
    brauerThroughCompletion (F := v.Completion) (infinitePlaceRelativeEval p v) e.2
  | .inr v => finitePlaceLevelBrauerEval v (idelePlaceLocalEmbedding (.inr v)) p

theorem scalar_idelePlaceBrauerEval (p : GLevel K) (v : IdelePlace K.1)
    (x : cohomology (idelePlaceRep K.1 p.1.1 v) 2) :
    continuousUnitCohomologyScalarAddEquiv
      (galUnitsHom (idelePlaceCompletion v) (AlgebraicClosure (idelePlaceCompletion v))) 2
      (idelePlaceBrauerEval p v x) =
      (HomologicalComplex.homologyMap (idelePlaceLevelToLocalCochains p v) 2).hom x := by
  rcases v with v | v
  · let e := infiniteLevelCompletionPair v (idelePlaceLocalEmbedding (.inl v)) p
    letI := isGalois_infiniteCompletion v e.1.val
    exact scalar_brauerThroughCompletion_homologyMap_comp (infinitePlaceRelativeCochains p v) e.2 x
  · exact scalar_finitePlaceLevelBrauerEval v (idelePlaceLocalEmbedding (.inr v)) p x

theorem idelePlaceBrauerEval_injective (p : GLevel K) (v : IdelePlace K.1) :
    Function.Injective (idelePlaceBrauerEval p v) := by
  rcases v with v | v
  · let e := infiniteLevelCompletionPair v (idelePlaceLocalEmbedding (.inl v)) p
    letI := isGalois_infiniteCompletion v e.1.val
    have hf : IsIso (infinitePlaceRelativeEval p v) := isIso_infinitePlaceCohomologyEval v e.1 2
    exact injective_brauerThroughCompletion (infinitePlaceRelativeEval p v) e.2 hf
  · exact finitePlaceLevelBrauerEval_injective v (idelePlaceLocalEmbedding (.inr v)) p

theorem exists_idelePlaceBrauerEval_eq (v : IdelePlace K.1) (z : idelePlaceBrauerGroup v) :
    ∃ (p : GLevel K) (x : cohomology (idelePlaceRep K.1 p.1.1 v) 2), idelePlaceBrauerEval p v x = z := by
  rcases v with v | v
  · let ι := idelePlaceLocalEmbedding (K := K) (.inl v)
    obtain ⟨p, hp⟩ := exists_infiniteLevelCompletionPair_surjective v ι
    let e := infiniteLevelCompletionPair v ι p
    letI := isGalois_infiniteCompletion v e.1.val
    have hf : IsIso (infinitePlaceRelativeEval p v) := isIso_infinitePlaceCohomologyEval v e.1 2
    obtain ⟨x, hx⟩ := surjective_brauerThroughCompletion (infinitePlaceRelativeEval p v) e.2
      hf (hp p le_rfl) z
    exact ⟨p, x, hx⟩
  · exact exists_finitePlaceLevelBrauerEval_eq v (idelePlaceLocalEmbedding (.inr v)) z

theorem idelePlaceLevelCochainsMap_comp_toLocal {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1) :
    idelePlaceLevelCochainsMap h v ≫ idelePlaceLevelToLocalCochains q v =
      idelePlaceLevelToLocalCochains p v := by
  rcases v with v | v
  · exact idelePlaceLevelCochainsMap_comp_infinitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inl v)) h
  · exact idelePlaceLevelCochainsMap_comp_finitePlaceLevelToLocalCochains v (idelePlaceLocalEmbedding (.inr v)) h

theorem idelePlaceBrauerEval_transition {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1)
    (x : cohomology (idelePlaceRep K.1 p.1.1 v) 2) :
    idelePlaceBrauerEval q v ((HomologicalComplex.homologyMap (idelePlaceLevelCochainsMap h v) 2).hom x) =
      idelePlaceBrauerEval p v x := by
  apply (continuousUnitCohomologyScalarAddEquiv
    (galUnitsHom (idelePlaceCompletion v) (AlgebraicClosure (idelePlaceCompletion v))) 2).injective
  rw [scalar_idelePlaceBrauerEval, scalar_idelePlaceBrauerEval]
  have hc := congrArg (fun f => HomologicalComplex.homologyMap f 2)
    (idelePlaceLevelCochainsMap_comp_toLocal h v)
  rw [HomologicalComplex.homologyMap_comp] at hc
  exact congrArg (fun f => f.hom x) hc

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.idelePlaceBrauerEval_injective

#print axioms GroundTheory.ProfCoh.exists_idelePlaceBrauerEval_eq

#print axioms GroundTheory.ProfCoh.idelePlaceBrauerEval_transition
