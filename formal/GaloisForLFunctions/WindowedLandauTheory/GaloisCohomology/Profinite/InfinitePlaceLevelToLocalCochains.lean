import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteLevelEmbeddingRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InfinitePlaceCohomologyEvaluation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InfiniteCompletionRanges
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.InfiniteCompletionGaloisRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerEmbeddingScalarComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.SemilocalIdeleLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalCompletionEmbeddings

/-! The infinite semilocal maps to absolute local cochains
are compatible with inflation between finite Galois levels. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open GroundTheory.Global FiniteSubfield
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver NumberField.LiesOver

local notation "ℚ̄" => AlgebraicClosure ℚ

private abbrev infinitePlaceBaseCompletion (K : FiniteSubfield) (v : InfinitePlace K.1) :=
  v.Completion

variable {K : FiniteSubfield} (v : InfinitePlace K.1)
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.Completion))

local notation "Kᵥ" => (infinitePlaceBaseCompletion K v)
local notation "Ω" => AlgebraicClosure Kᵥ
local notation "P" => infiniteLevelCompletionPair v ι

local instance (p : GLevel K) : IsGalois Kᵥ (P p).1.val.Completion :=
  isGalois_infiniteCompletion v (P p).1.val

local notation "E" => finiteLevelFieldEmbedding ι

private theorem infinitePlaceGroupHom_comp_galRestrictAlong (p : GLevel K) :
    let w := (P p).1
    (infinitePlaceGroupHom v w).comp (galRestrictAlong Kᵥ Kᵥ (w.val.Completion) Ω (P p).2) =
      galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) := by
  let w := (P p).1
  exact MonoidHom.ext fun σ =>
    infiniteDecompositionMulEquiv_symm_galRestrictAlong v w.val (E p) (P p).2
      (infiniteCompletionEmbeddingPair_extends v (E p)) σ

def infinitePlaceLevelToLocalCochains (p : GLevel K) :
    cochainsComplex (idelePlaceRep K.1 p.1.1 (.inl v)) ⟶
      cochainsComplex (galUnitsZ Kᵥ Ω) :=
  let w := (P p).1
  (cochainsMapAlong (infinitePlaceGroupHom v w) (continuous_infinitePlaceGroupHom v w)
    (infinitePlaceEval v w)) ≫
  (cochainsMapAlong (galRestrictAlong Kᵥ Kᵥ (w.val.Completion) Ω (P p).2)
    (continuous_galRestrictAlong Kᵥ Kᵥ (w.val.Completion) Ω (P p).2)
    (galUnitsZMapAlong Kᵥ Kᵥ (w.val.Completion) Ω (P p).2))

theorem idelePlaceLevelCochainsMap_comp_infinitePlaceLevelToLocalCochains
    {p q : GLevel K} (h : p ≤ q) :
    idelePlaceLevelCochainsMap h (.inl v) ≫ infinitePlaceLevelToLocalCochains v ι q =
      infinitePlaceLevelToLocalCochains v ι p := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  let wp := (P p).1
  let wq := (P q).1
  let rp := (infinitePlaceGroupHom v wp).comp (galRestrictAlong Kᵥ Kᵥ (wp.val.Completion) Ω (P p).2)
  let rq := (infinitePlaceGroupHom v wq).comp (galRestrictAlong Kᵥ Kᵥ (wq.val.Completion) Ω (P q).2)
  have hp : rp = galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) :=
    infinitePlaceGroupHom_comp_galRestrictAlong v ι p
  have hq : rq = galRestrictAlong K.1 Kᵥ q.1.1 Ω (E q) :=
    infinitePlaceGroupHom_comp_galRestrictAlong v ι q
  have hr : (levelRestrict K p.1 q.1).comp rq = rp := by
    rw [hq, hp]
    exact levelRestrict_comp_galRestrictAlong (F := Kᵥ) ι h
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  let t : Fin n → Gal(p.1.1/K.1) := fun i => levelRestrict K p.1 q.1 (rq (g i))
  let u : Fin n → Gal(p.1.1/K.1) := rp ∘ g
  have htu : t = u := funext fun i => DFunLike.congr_fun hr (g i)
  let a (g : Fin n → Gal(p.1.1/K.1)) : InfiniteUnitsAbove p.1.1 v := (x.1 g).toMul
  change (P q).2 ((infiniteUnitsAboveExtension v (a t) wq : (wq.val.Completion)ˣ) : wq.val.Completion) =
    (P p).2 ((a u wp : (wp.val.Completion)ˣ) : wp.val.Completion)
  rw [htu]
  exact infiniteUnitsAboveExtension_completionEmbedding v (E p) (E q) (fun _ => rfl) (a u)

theorem finiteIdeleDiag_comp_infinitePlaceLevelToLocalCochains (p : GLevel K) :
    cochainsMap (finiteIdeleDiagMor K.1 p.1.1) ≫
        cochainsMap (idelePlaceProj K.1 p.1.1 (.inl v)) ≫ infinitePlaceLevelToLocalCochains v ι p =
      cochainsMapAlong (galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p))
        (continuous_galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p)) (galUnitsZMapAlong K.1 Kᵥ p.1.1 Ω (E p)) := by
  let w := (P p).1
  let r := (infinitePlaceGroupHom v w).comp
    (galRestrictAlong Kᵥ Kᵥ (w.val.Completion) Ω (P p).2)
  have hr : r = galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) :=
    infinitePlaceGroupHom_comp_galRestrictAlong v ι p
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  let a (g : Fin n → Gal(p.1.1/K.1)) : (p.1.1)ˣ := (x.1 g).toMul
  change (P p).2 (algebraMap p.1.1 (w.val.Completion) (a (r ∘ g) : p.1.1)) =
    E p (a (galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) ∘ g) : p.1.1)
  rw [hr]
  exact infiniteCompletionEmbeddingPair_extends v (E p) _

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.idelePlaceLevelCochainsMap_comp_infinitePlaceLevelToLocalCochains

#print axioms GroundTheory.ProfCoh.finiteIdeleDiag_comp_infinitePlaceLevelToLocalCochains
