import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteSemilocalEmbeddingCochains
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdelePlaceBaseRestriction
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingBaseChange
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisCohomologyBaseRestriction

/-! Restriction of a finite semilocal cochain commutes with restriction
of its local value in a common algebraic closure. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver

def unitsZResScalarsHom (F F' Ω : Type) [Field F] [Field F'] [Field Ω]
    [Algebra F F'] [Algebra F Ω] [Algebra F' Ω] [IsScalarTower F F' Ω] :
    Rep.res (galRestrictScalars F F' Ω) (galUnitsZ F Ω) ⟶ galUnitsZ F' Ω :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

theorem continuousUnitCohomologyScalarAddEquiv_brauerRes
    (F F' Ω : Type) [Field F] [Field F'] [Field Ω] [Algebra F F'] [Algebra F Ω] [Algebra F' Ω]
    [IsScalarTower F F' Ω] [IsGalois F Ω] [IsGalois F' Ω] (x : galoisBrauerGroup F Ω) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom F' Ω) 2 ((brauerRes F F' Ω).hom x) =
      (cohomologyMapAlong (galRestrictScalars F F' Ω)
        (continuous_restrictScalarsHom_of_tower F F' Ω) (unitsZResScalarsHom F F' Ω) 2).hom
        (continuousUnitCohomologyScalarAddEquiv (galUnitsHom F Ω) 2 x) :=
  continuousUnitCohomologyScalarAddEquiv_mapAlong (galUnitsHom F Ω) (galUnitsHom F' Ω)
    (galRestrictScalars F F' Ω) (continuous_restrictScalarsHom_of_tower F F' Ω)
    (unitsResScalarsHom F F' Ω) (unitsZResScalarsHom F F' Ω) (fun _ => rfl) 2 x

variable {K E L Ω : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field L] [NumberField L] [Field Ω] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L] [IsGalois K L] [IsGalois E L]
  [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
  (w : HeightOneSpectrum (𝓞 E))

local instance : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩

variable [Algebra ((w.under (𝓞 K)).adicCompletion K) Ω] [Algebra (w.adicCompletion E) Ω]
  [IsScalarTower K ((w.under (𝓞 K)).adicCompletion K) Ω] [IsScalarTower E (w.adicCompletion E) Ω]
  [IsScalarTower ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion E) Ω]
  [IsGalois ((w.under (𝓞 K)).adicCompletion K) Ω] [IsGalois (w.adicCompletion E) Ω]

local notation "v" => (w.under (𝓞 K))
local notation "F" => (HeightOneSpectrum.adicCompletion K v)
local notation "F'" => (w.adicCompletion E)

private theorem galRestrictScalars_comp_local (e : L →ₐ[E] Ω) :
    (galRestrictScalars K E L).comp (galRestrictAlong E F' L Ω e) =
      (galRestrictAlong K F L Ω (e.restrictScalars K)).comp (galRestrictScalars F F' Ω) := by
  ext σ a
  apply e.injective
  exact (galRestrictAlong_commutes E F' L Ω e σ a).trans
    (galRestrictAlong_commutes K F L Ω (e.restrictScalars K)
      (galRestrictScalars F F' Ω σ) a).symm

private theorem finiteSemilocal_eval_restrict (e : L →ₐ[E] Ω) (a : FiniteUnitsAbove L v) :
    let P := completionEmbeddingPair w e
    let Q := completionEmbeddingPair v (e.restrictScalars K)
    P.2 (a (finitePlaceAboveBase v w P.1)).val = Q.2 (a Q.1).val := by
  intro P Q
  exact congrArg (fun b : Σ u : finitePlacesAbove L v, u.val.adicCompletion L →ₐ[F] Ω =>
    b.2 (a b.1).val) (completionEmbeddingPair_restrict_base v w e)

theorem finiteSemilocalToLocalCochains_baseRestriction (e : L →ₐ[E] Ω) :
    cochainsMapAlong (galRestrictScalars K E L)
        (continuous_restrictScalarsHom_of_tower K E L) (idelePlaceResScalars (.inr w)) ≫
      finiteSemilocalToLocalCochains w e =
    finiteSemilocalToLocalCochains v (e.restrictScalars K) ≫
      cochainsMapAlong (galRestrictScalars F F' Ω)
        (continuous_restrictScalarsHom_of_tower F F' Ω) (unitsZResScalarsHom F F' Ω) := by
  ext n x : 3
  apply Subtype.ext
  funext g
  apply Additive.toMul.injective
  apply Units.ext
  let y : locallyConstantCochains (idelePlaceRep E L (.inr w)) n :=
    ((cochainsMapAlong (galRestrictScalars K E L) (continuous_restrictScalarsHom_of_tower K E L)
      (idelePlaceResScalars (.inr w))).f n).hom x
  change ((((finiteSemilocalToLocalCochains w e).f n).hom y).1 g).toMul.val =
    ((((finiteSemilocalToLocalCochains v (e.restrictScalars K)).f n).hom x).1
      (galRestrictScalars F F' Ω ∘ g)).toMul.val
  rw [finiteSemilocalToLocalCochains_apply, finiteSemilocalToLocalCochains_apply]
  let P := completionEmbeddingPair w e
  let Q := completionEmbeddingPair v (e.restrictScalars K)
  let a (g : Fin n → Gal(L/K)) : FiniteUnitsAbove L v := (x.1 g).toMul
  let r₁ : Fin n → Gal(L/K) := fun i => galRestrictScalars K E L (galRestrictAlong E F' L Ω e (g i))
  let r₂ : Fin n → Gal(L/K) := fun i =>
    galRestrictAlong K F L Ω (e.restrictScalars K) (galRestrictScalars F F' Ω (g i))
  change P.2 (a r₁ (finitePlaceAboveBase v w P.1)).val = Q.2 (a r₂ Q.1).val
  have h : r₁ = r₂ := funext fun i => DFunLike.congr_fun (galRestrictScalars_comp_local w e) (g i)
  rw [h]
  exact finiteSemilocal_eval_restrict w e (a r₂)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteSemilocalToLocalCochains_baseRestriction
