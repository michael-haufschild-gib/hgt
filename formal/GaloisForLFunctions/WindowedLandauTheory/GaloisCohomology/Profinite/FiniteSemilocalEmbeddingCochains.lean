import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceProjections
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceCohomologyEvaluation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CompletionGaloisRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerEmbeddingScalarComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyInnerConjugation
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalCompletionConjugation

/-! A finite semilocal class maps to local cohomology by evaluation at
the place selected by an embedding and restriction of Galois arguments.
The induced map on cohomology is independent of that embedding. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver NumberField.LiesOver

variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field Ω] [Algebra K L] [IsGalois K L] [Algebra K Ω]
  (v : HeightOneSpectrum (𝓞 K))
  [Algebra (v.adicCompletion K) Ω] [IsScalarTower K (v.adicCompletion K) Ω]
  [IsGalois (v.adicCompletion K) Ω]

local notation "F" => (v.adicCompletion K)
local notation "P" => completionEmbeddingPair v
local notation "Aᵥ" => idelePlaceRep K L (Sum.inr v)

theorem finitePlaceGroupHom_comp_galRestrictAlong_embedding (e : L →ₐ[K] Ω) :
    let w := (P e).1
    (finitePlaceGroupHom v w).comp
      (galRestrictAlong F F (w.val.adicCompletion L) Ω (P e).2) =
        galRestrictAlong K F L Ω e :=
  MonoidHom.ext fun σ =>
    decompositionMulEquiv_symm_galRestrictAlong v (P e).1.val e (P e).2
      (completionEmbeddingPair_extends v e) σ

def finiteSemilocalToLocalCochains (e : L →ₐ[K] Ω) :
    cochainsComplex Aᵥ ⟶ cochainsComplex (galUnitsZ F Ω) :=
  let w := (P e).1
  let hGal : IsGalois F (w.val.adicCompletion L) := isGalois_adicCompletion v w.val
  letI : IsGalois F (w.val.adicCompletion L) := hGal
  letI : Normal F (w.val.adicCompletion L) := hGal.2
  let i : w.val.adicCompletion L →ₐ[F] Ω := (P e).2
  cochainsMapAlong (A := Aᵥ) (finitePlaceGroupHom v w) (continuous_finitePlaceGroupHom v w)
    (finitePlaceEval v w) ≫
  cochainsMapAlong (galRestrictAlong F F (w.val.adicCompletion L) Ω i)
    (continuous_galRestrictAlong F F (w.val.adicCompletion L) Ω i)
    (galUnitsZMapAlong F F (w.val.adicCompletion L) Ω i)

theorem finiteSemilocalToLocalCochains_apply (e : L →ₐ[K] Ω) (n : ℕ)
    (x : locallyConstantCochains Aᵥ n) (g : Fin n → Gal(Ω/F)) :
    ((((finiteSemilocalToLocalCochains v e).f n).hom x).1 g).toMul.val =
      (P e).2 (((x.1 (galRestrictAlong K F L Ω e ∘ g)).toMul : FiniteUnitsAbove L v) (P e).1) := by
  let w := (P e).1
  let hGal : IsGalois F (w.val.adicCompletion L) := isGalois_adicCompletion v w.val
  letI : IsGalois F (w.val.adicCompletion L) := hGal
  letI : Normal F (w.val.adicCompletion L) := hGal.2
  let i : w.val.adicCompletion L →ₐ[F] Ω := (P e).2
  let r := (finitePlaceGroupHom v w).comp
    (galRestrictAlong F F (w.val.adicCompletion L) Ω i)
  change (P e).2 (((x.1 (r ∘ g)).toMul : FiniteUnitsAbove L v) w) = _
  rw [show r = galRestrictAlong K F L Ω e from
    finitePlaceGroupHom_comp_galRestrictAlong_embedding v e]

private theorem galRestrictAlong_comp_galois (e : L →ₐ[K] Ω) (σ : Gal(L/K)) :
    galRestrictAlong K F L Ω (e.comp σ.toAlgHom) =
      (innerConjHom σ).comp (galRestrictAlong K F L Ω e) := by
  apply MonoidHom.ext
  intro τ
  apply AlgEquiv.ext
  intro x
  have h := galRestrictAlong_commutes K F L Ω (e.comp σ.toAlgHom) τ x
  change e (σ (galRestrictAlong K F L Ω (e.comp σ.toAlgHom) τ x)) = τ (e (σ x)) at h
  have h' := galRestrictAlong_commutes K F L Ω e τ (σ x)
  have hx := e.injective (h.trans h'.symm)
  apply σ.injective
  change σ (galRestrictAlong K F L Ω (e.comp σ.toAlgHom) τ x) =
    σ ((σ⁻¹ * galRestrictAlong K F L Ω e τ * σ) x)
  rw [hx]
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

private theorem innerConj_comp_finiteSemilocalToLocalCochains
    (e : L →ₐ[K] Ω) (σ : Gal(L/K)) :
    cochainsMapAlong (innerConjHom σ) (continuous_innerConjHom σ) (innerConjMor Aᵥ σ) ≫
      finiteSemilocalToLocalCochains v e =
        finiteSemilocalToLocalCochains v (e.comp σ.toAlgHom) := by
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    finiteSemilocalToLocalCochains_apply, finiteSemilocalToLocalCochains_apply]
  let q := e.comp σ.toAlgHom
  let a (r : Fin n → Gal(L/K)) : FiniteUnitsAbove L v := (x.1 r).toMul
  let y := a (galRestrictAlong K F L Ω q ∘ g)
  have hy :
      (fun i => innerConjHom σ (galRestrictAlong K F L Ω e (g i))) =
        galRestrictAlong K F L Ω q ∘ g := funext fun i =>
    (DFunLike.congr_fun (galRestrictAlong_comp_galois v e σ) (g i)).symm
  change (P e).2 ((σ • a (fun i => innerConjHom σ (galRestrictAlong K F L Ω e (g i))))
      (P e).1) = (P q).2 (y (P q).1)
  rw [hy]
  exact (completionEmbeddingPair_units_comp_galois v e σ y).symm

theorem homologyMap_finiteSemilocalToLocalCochains_eq (e e' : L →ₐ[K] Ω) (n : ℕ) :
    HomologicalComplex.homologyMap (finiteSemilocalToLocalCochains v e) n =
      HomologicalComplex.homologyMap (finiteSemilocalToLocalCochains v e') n := by
  letI : Algebra L Ω := e.toRingHom.toAlgebra
  letI : IsScalarTower K L Ω := .of_algebraMap_eq fun x => (e.commutes x).symm
  let σ : Gal(L/K) := e'.restrictNormal' L
  have he : e' = e.comp σ.toAlgHom := AlgHom.ext fun x =>
    (AlgHom.restrictNormal_commutes e' L x).symm
  rw [he, ← innerConj_comp_finiteSemilocalToLocalCochains v e σ,
    HomologicalComplex.homologyMap_comp]
  change _ = cohomologyInnerConj Aᵥ n σ ≫ _
  rw [cohomologyInnerConj_eq_id, Category.id_comp]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.homologyMap_finiteSemilocalToLocalCochains_eq
