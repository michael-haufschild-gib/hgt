import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceProjections
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisTowerInflationExactness
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisCohomologyBaseRestriction
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionEmbeddingBaseChange

/-! Restricting a finite-level idele cochain to a larger base
takes each semilocal coordinate to its subfibre over the larger place. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity NumberField.LiesOver

variable {K E L : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field L] [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L]
  [IsScalarTower K E L] [IsGalois K L] [IsGalois E L]

def idelePlaceUnder (K : Type) [Field K] [NumberField K] [Algebra K E] :
    IdelePlace E → IdelePlace K
  | .inl w => .inl (w.comap (algebraMap K E))
  | .inr w => .inr (w.under (𝓞 K))

private def infinitePlaceOverUnder (w : InfinitePlace E) (u : infinitePlacesAbove L w) :
    infinitePlacesAbove L (w.comap (algebraMap K E)) :=
  ⟨u.val, (mem_infinitePlacesAbove L _ _).2 ⟨by
    have h := InfinitePlace.comap_comp u.val (algebraMap E L) (algebraMap K E)
    rw [← IsScalarTower.algebraMap_eq K E L, InfinitePlace.LiesOver.comap_eq u.val w] at h
    exact congrArg (fun z : InfinitePlace K => z.1) h⟩⟩

private abbrev finitePlaceOverUnder (w : HeightOneSpectrum (𝓞 E)) (u : finitePlacesAbove L w) :
    finitePlacesAbove L (w.under (𝓞 K)) :=
  letI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  finitePlaceAboveBase (w.under (𝓞 K)) w u

private def idelePlaceResAdd (w : IdelePlace E) :
    idelePlaceRep K L (idelePlaceUnder K w) →+ idelePlaceRep E L w :=
  match w with
  | .inl w =>
    (MonoidHom.pi fun u : infinitePlacesAbove L w =>
      Pi.evalMonoidHom (fun z : infinitePlacesAbove L (w.comap (algebraMap K E)) =>
        z.val.Completionˣ) (infinitePlaceOverUnder (K := K) w u)).toAdditive
  | .inr w =>
    (MonoidHom.pi fun u : finitePlacesAbove L w =>
      Pi.evalMonoidHom (fun z : finitePlacesAbove L (w.under (𝓞 K)) =>
        (z.val.adicCompletion L)ˣ) (finitePlaceOverUnder (K := K) w u)).toAdditive

attribute [local instance 2000] Rep.hV2

private def idelePlaceResLinear (w : IdelePlace E) :
    idelePlaceRep K L (idelePlaceUnder K w) →ₗ[ℤ] idelePlaceRep E L w where
  toFun := idelePlaceResAdd (K := K) (L := L) w
  map_add' := (idelePlaceResAdd (K := K) (L := L) w).map_add
  map_smul' n a := by
    let f := idelePlaceResAdd (K := K) (L := L) w
    exact (congrArg f (int_smul_eq_zsmul (idelePlaceRep K L (idelePlaceUnder K w)).hV2 n a)).trans
      ((map_zsmul f n a).trans (int_smul_eq_zsmul (idelePlaceRep E L w).hV2 n (f a)).symm)

def finiteIdeleResScalars : Rep.res (galRestrictScalars K E L) (finiteIdeleRep K L) ⟶
    finiteIdeleRep E L :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

omit [IsGalois K L] [IsGalois E L] in
private theorem idelePlaceResLinear_apply_proj (w : IdelePlace E) (a : finiteIdeleRep K L) :
    idelePlaceResLinear (K := K) (L := L) w
        ((idelePlaceProj K L (idelePlaceUnder K w)).hom a) =
      (idelePlaceProj E L w).hom ((finiteIdeleResScalars (K := K) (E := E) (L := L)).hom a) := by
  cases w <;> rfl

def idelePlaceResScalars (w : IdelePlace E) :
    Rep.res (galRestrictScalars K E L) (idelePlaceRep K L (idelePlaceUnder K w)) ⟶
      idelePlaceRep E L w :=
  Rep.ofHom ⟨idelePlaceResLinear (K := K) (L := L) w, fun g => LinearMap.ext fun a => by
    obtain ⟨b, rfl⟩ := idelePlaceProj_surjective K L (idelePlaceUnder K w) a
    let p := idelePlaceProj K L (idelePlaceUnder K w)
    let p' := idelePlaceProj E L w
    let f := finiteIdeleResScalars (K := K) (E := E) (L := L)
    let r := idelePlaceResLinear (K := K) (L := L) w
    let g' := galRestrictScalars K E L g
    change r ((idelePlaceRep K L (idelePlaceUnder K w)).ρ g' (p.hom b)) =
      (idelePlaceRep E L w).ρ g (r (p.hom b))
    calc
      _ = r (p.hom ((finiteIdeleRep K L).ρ g' b)) :=
        congrArg r (Rep.hom_comm_apply p g' b).symm
      _ = p'.hom (f.hom ((finiteIdeleRep K L).ρ g' b)) :=
        idelePlaceResLinear_apply_proj w _
      _ = p'.hom ((finiteIdeleRep E L).ρ g (f.hom b)) :=
        congrArg p'.hom (Rep.hom_comm_apply f g b)
      _ = (idelePlaceRep E L w).ρ g (p'.hom (f.hom b)) :=
        Rep.hom_comm_apply p' g _
      _ = _ := congrArg ((idelePlaceRep E L w).ρ g)
        (idelePlaceResLinear_apply_proj w b).symm⟩

theorem finiteIdeleResScalars_comp_idelePlaceProj (w : IdelePlace E) :
    (finiteIdeleResScalars (K := K) (E := E) (L := L)) ≫ idelePlaceProj E L w =
      (Rep.resFunctor (galRestrictScalars K E L)).map (idelePlaceProj K L (idelePlaceUnder K w)) ≫
        idelePlaceResScalars w := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  exact (idelePlaceResLinear_apply_proj (K := K) (L := L) w a).symm

theorem finiteIdeleResScalars_cochains_comp_idelePlaceProj (w : IdelePlace E) :
    cochainsMapAlong (galRestrictScalars K E L)
        (continuous_restrictScalarsHom_of_tower K E L) finiteIdeleResScalars ≫
      cochainsMap (idelePlaceProj E L w) =
    cochainsMap (idelePlaceProj K L (idelePlaceUnder K w)) ≫
      cochainsMapAlong (galRestrictScalars K E L)
        (continuous_restrictScalarsHom_of_tower K E L) (idelePlaceResScalars w) := by
  ext n x : 3
  apply Subtype.ext
  funext g
  exact congrArg (fun f => f.hom (x.1 (galRestrictScalars K E L ∘ g)))
    (finiteIdeleResScalars_comp_idelePlaceProj (K := K) (L := L) w)

theorem idelePlaceResScalars_finite_apply (w : HeightOneSpectrum (𝓞 E))
    (a : FiniteUnitsAbove L (w.under (𝓞 K))) (u : finitePlacesAbove L w) :
    (((idelePlaceResScalars (K := K) (L := L) (.inr w)).hom (Additive.ofMul a)).toMul :
      FiniteUnitsAbove L w) u = a (finitePlaceOverUnder w u) := rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteIdeleResScalars_comp_idelePlaceProj
