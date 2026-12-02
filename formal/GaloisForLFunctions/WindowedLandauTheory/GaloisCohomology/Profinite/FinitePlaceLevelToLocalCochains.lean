import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteLevelEmbeddingRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceCohomologyEvaluation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCompletionRanges
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CompletionGaloisRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerEmbeddingScalarComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.SemilocalIdeleLevelMaps
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalCompletionEmbeddings

/-! The finite semilocal maps to absolute local cochains
are compatible with inflation between finite Galois levels. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open GroundTheory.Global FiniteSubfield
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver NumberField.LiesOver

local notation "ℚ̄" => AlgebraicClosure ℚ

private abbrev finitePlaceBaseCompletion (K : FiniteSubfield) (v : HeightOneSpectrum (𝓞 K.1)) :=
  v.adicCompletion K.1

variable {K : FiniteSubfield} (v : HeightOneSpectrum (𝓞 K.1))
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

local notation "Kᵥ" => (finitePlaceBaseCompletion K v)
local notation "Ω" => AlgebraicClosure Kᵥ
local notation "P" => finiteLevelCompletionPair v ι

local notation "E" => finiteLevelFieldEmbedding ι

private theorem finitePlaceGroupHom_comp_galRestrictAlong (p : GLevel K) :
    let w := (P p).1
    (finitePlaceGroupHom v w).comp (galRestrictAlong Kᵥ Kᵥ (w.val.adicCompletion p.1.1) Ω (P p).2) =
      galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) := by
  let w := (P p).1
  exact MonoidHom.ext fun σ =>
    decompositionMulEquiv_symm_galRestrictAlong v w.val (E p) (P p).2
      (completionEmbeddingPair_extends v (E p)) σ

def finitePlaceLevelToLocalCochains (p : GLevel K) :
    cochainsComplex (idelePlaceRep K.1 p.1.1 (.inr v)) ⟶
      cochainsComplex (galUnitsZ Kᵥ Ω) :=
  let w := (P p).1
  (cochainsMapAlong (finitePlaceGroupHom v w) (continuous_finitePlaceGroupHom v w)
    (finitePlaceEval v w)) ≫
  (cochainsMapAlong (galRestrictAlong Kᵥ Kᵥ (w.val.adicCompletion p.1.1) Ω (P p).2)
    (continuous_galRestrictAlong Kᵥ Kᵥ (w.val.adicCompletion p.1.1) Ω (P p).2)
    (galUnitsZMapAlong Kᵥ Kᵥ (w.val.adicCompletion p.1.1) Ω (P p).2))

theorem idelePlaceLevelCochainsMap_comp_finitePlaceLevelToLocalCochains
    {p q : GLevel K} (h : p ≤ q) :
    idelePlaceLevelCochainsMap h (.inr v) ≫ finitePlaceLevelToLocalCochains v ι q =
      finitePlaceLevelToLocalCochains v ι p := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  let wp := (P p).1
  let wq := (P q).1
  let rp := (finitePlaceGroupHom v wp).comp (galRestrictAlong Kᵥ Kᵥ (wp.val.adicCompletion p.1.1) Ω (P p).2)
  let rq := (finitePlaceGroupHom v wq).comp (galRestrictAlong Kᵥ Kᵥ (wq.val.adicCompletion q.1.1) Ω (P q).2)
  have hp : rp = galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) :=
    finitePlaceGroupHom_comp_galRestrictAlong v ι p
  have hq : rq = galRestrictAlong K.1 Kᵥ q.1.1 Ω (E q) :=
    finitePlaceGroupHom_comp_galRestrictAlong v ι q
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
  let a (g : Fin n → Gal(p.1.1/K.1)) : FiniteUnitsAbove p.1.1 v := (x.1 g).toMul
  change (P q).2 ((finiteUnitsAboveExtension v (a t) wq : (wq.val.adicCompletion q.1.1)ˣ) : wq.val.adicCompletion q.1.1) =
    (P p).2 ((a u wp : (wp.val.adicCompletion p.1.1)ˣ) : wp.val.adicCompletion p.1.1)
  rw [htu]
  exact finiteUnitsAboveExtension_completionEmbedding v (E p) (E q) (fun _ => rfl) (a u)

theorem finiteIdeleDiag_comp_finitePlaceLevelToLocalCochains (p : GLevel K) :
    cochainsMap (finiteIdeleDiagMor K.1 p.1.1) ≫
        cochainsMap (idelePlaceProj K.1 p.1.1 (.inr v)) ≫ finitePlaceLevelToLocalCochains v ι p =
      cochainsMapAlong (galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p))
        (continuous_galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p)) (galUnitsZMapAlong K.1 Kᵥ p.1.1 Ω (E p)) := by
  let w := (P p).1
  let r := (finitePlaceGroupHom v w).comp
    (galRestrictAlong Kᵥ Kᵥ (w.val.adicCompletion p.1.1) Ω (P p).2)
  have hr : r = galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) :=
    finitePlaceGroupHom_comp_galRestrictAlong v ι p
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  let a (g : Fin n → Gal(p.1.1/K.1)) : (p.1.1)ˣ := (x.1 g).toMul
  change (P p).2 (algebraMap p.1.1 (w.val.adicCompletion p.1.1) (a (r ∘ g) : p.1.1)) =
    E p (a (galRestrictAlong K.1 Kᵥ p.1.1 Ω (E p) ∘ g) : p.1.1)
  rw [hr]
  exact completionEmbeddingPair_extends v (E p) _

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.idelePlaceLevelCochainsMap_comp_finitePlaceLevelToLocalCochains

#print axioms GroundTheory.ProfCoh.finiteIdeleDiag_comp_finitePlaceLevelToLocalCochains
