import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalIdeleExtension
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceProjections
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdeleLevelCochainMaps

/-! Inflation between finite idele levels commutes with projection
onto the completions above each base place. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global FiniteSubfield GlobalTheory.Reciprocity

noncomputable section

variable {K : FiniteSubfield}

private def idelePlaceCoefficientExtension {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1) :
    idelePlaceRep K.1 p.1.1 v →+ idelePlaceRep K.1 q.1.1 v :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  match v with
  | .inl v => (infiniteUnitsAboveExtension v).toAdditive
  | .inr v => (finiteUnitsAboveExtension v).toAdditive

private theorem idelePlaceCoefficientExtension_proj {p q : GLevel K} (h : p ≤ q)
    (v : IdelePlace K.1) (a : finiteIdeleRep K.1 p.1.1) :
    idelePlaceCoefficientExtension h v ((idelePlaceProj K.1 p.1.1 v).hom a) =
      (idelePlaceProj K.1 q.1.1 v).hom ((ideleLevelExtension h).hom a) := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  rcases v with v | v
  · exact congrArg Additive.ofMul (infiniteUnitsAboveExtension_proj v a.toMul)
  · exact congrArg Additive.ofMul (finiteUnitsAboveExtension_proj v a.toMul)

private def equivariantExtension {G H U V : Type} [Group G] [Group H]
    [CommGroup U] [CommGroup V] [MulDistribMulAction G U] [MulDistribMulAction H V]
    {A : Rep ℤ G} {B : Rep ℤ H} (r : H →* G) (f : Rep.res r A ⟶ B)
    (p : A ⟶ Rep.ofMulDistribMulAction G U) (q : B ⟶ Rep.ofMulDistribMulAction H V)
    (e : U →* V) (hp : Function.Surjective p.hom)
    (he : ∀ a : A, e.toAdditive (p.hom a) = q.hom (f.hom a)) :
    Rep.res r (Rep.ofMulDistribMulAction G U) ⟶ Rep.ofMulDistribMulAction H V := by
  refine Rep.ofHom ⟨e.toAdditive.toIntLinearMap, fun σ => LinearMap.ext fun x => ?_⟩
  obtain ⟨a, rfl⟩ := hp x
  change e.toAdditive ((Rep.ofMulDistribMulAction G U).ρ (r σ) (p.hom a)) =
    (Rep.ofMulDistribMulAction H V).ρ σ (e.toAdditive (p.hom a))
  rw [← Rep.hom_comm_apply p, he, he, ← Rep.hom_comm_apply q]
  exact congrArg q.hom (Rep.hom_comm_apply f σ a)

def idelePlaceLevelExtension {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1) :
    letI : Fact (p.1 ≤ q.1) := ⟨h⟩
    Rep.res (levelRestrict K p.1 q.1) (idelePlaceRep K.1 p.1.1 v) ⟶
      idelePlaceRep K.1 q.1.1 v := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  rcases v with v | v
  · exact equivariantExtension (levelRestrict K p.1 q.1) (ideleLevelExtension h)
      (idelePlaceProj K.1 p.1.1 (.inl v)) (idelePlaceProj K.1 q.1.1 (.inl v))
      (infiniteUnitsAboveExtension v) (infiniteProjAbove_surjective v)
      (idelePlaceCoefficientExtension_proj h (.inl v))
  · exact equivariantExtension (levelRestrict K p.1 q.1) (ideleLevelExtension h)
      (idelePlaceProj K.1 p.1.1 (.inr v)) (idelePlaceProj K.1 q.1.1 (.inr v))
      (finiteUnitsAboveExtension v) (finiteProjAbove_surjective v)
      (idelePlaceCoefficientExtension_proj h (.inr v))

abbrev idelePlaceLevelCochainsMap {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1) :
    cochainsComplex (idelePlaceRep K.1 p.1.1 v) ⟶ cochainsComplex (idelePlaceRep K.1 q.1.1 v) :=
  haveI : Fact (p.1 ≤ q.1) := ⟨h⟩
  cochainsMapAlong (levelRestrict K p.1 q.1) continuous_levelRestrict (idelePlaceLevelExtension h v)

theorem idelePlaceProj_map_comp {p q : GLevel K} (h : p ≤ q) (v : IdelePlace K.1) :
    cochainsMap (idelePlaceProj K.1 p.1.1 v) ≫ idelePlaceLevelCochainsMap h v =
      ideleLevelCochainsMap h ≫ cochainsMap (idelePlaceProj K.1 q.1.1 v) := by
  letI : Fact (p.1 ≤ q.1) := ⟨h⟩
  rcases v with v | v
  · ext n x : 3
    apply Subtype.ext
    funext g
    exact idelePlaceCoefficientExtension_proj h (.inl v) (x.1 fun i => levelRestrict K p.1 q.1 (g i))
  · ext n x : 3
    apply Subtype.ext
    funext g
    exact idelePlaceCoefficientExtension_proj h (.inr v) (x.1 fun i => levelRestrict K p.1 q.1 (g i))

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.idelePlaceProj_map_comp
