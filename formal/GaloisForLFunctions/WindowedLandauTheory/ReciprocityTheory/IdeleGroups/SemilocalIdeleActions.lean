import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleConjugateCoordinates
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePlaceFibres
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionNormOfBaseChange

/-! Projection onto the places over a single base place is an
equivariant surjection. The action applies the completed automorphism
at the inverse image of each coordinate. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GroundTheory.ProfCoh IdeleGroup
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev finiteConjugatePlace (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (u : finitePlacesAbove L v) : finitePlacesAbove L v :=
  ⟨comapFinitePlace σ u.val, (mem_finitePlacesAbove L v _).mpr
    ((finitePlace_under_eq_iff _ v).mp ((under_comapFinitePlace σ u.val).trans
      ((finitePlace_under_eq_iff u.val v).mpr inferInstance)))⟩

abbrev infiniteConjugatePlace (v : InfinitePlace K) (σ : Gal(L/K))
    (u : infinitePlacesAbove L v) : infinitePlacesAbove L v :=
  ⟨u.val.comap σ.toRingHom, (mem_infinitePlacesAbove L v _).mpr
    ⟨congrArg (fun w : InfinitePlace K => w.1) ((comap_comap_algEquiv σ u.val).trans
      (InfinitePlace.LiesOver.comap_eq u.val v))⟩⟩

abbrev FiniteUnitsAbove (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) := (u : finitePlacesAbove L v) → (u.val.adicCompletion L)ˣ

abbrev InfiniteUnitsAbove (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v : InfinitePlace K) := (u : infinitePlacesAbove L v) → u.val.Completionˣ

def finiteProjAbove (v : HeightOneSpectrum (𝓞 K)) : IdeleGroup L →* FiniteUnitsAbove L v :=
  MonoidHom.pi fun u => finiteProj u.val

def infiniteProjAbove (v : InfinitePlace K) : IdeleGroup L →* InfiniteUnitsAbove L v :=
  MonoidHom.pi fun u => infiniteProj u.val

theorem finiteProjAbove_surjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (finiteProjAbove (L := L) v) := by
  classical
  intro x
  refine ⟨∏ u : finitePlacesAbove L v, finiteEmbedding u.val (x u), ?_⟩
  funext w
  change finiteProj w.val (∏ u : finitePlacesAbove L v, finiteEmbedding u.val (x u)) = x w
  rw [map_prod, Fintype.prod_eq_single w]
  · exact finiteProj_finiteEmbedding w.val (x w)
  · intro u hu
    exact finiteProj_finiteEmbedding_of_ne (fun h => hu (Subtype.ext h.symm)) (x u)

theorem infiniteProjAbove_surjective (v : InfinitePlace K) :
    Function.Surjective (infiniteProjAbove (L := L) v) := by
  classical
  intro x
  refine ⟨∏ u : infinitePlacesAbove L v, infiniteEmbedding u.val (x u), ?_⟩
  funext w
  change infiniteProj w.val (∏ u : infinitePlacesAbove L v, infiniteEmbedding u.val (x u)) = x w
  rw [map_prod, Fintype.prod_eq_single w]
  · exact infiniteProj_infiniteEmbedding w.val (x w)
  · intro u hu
    exact infiniteProj_infiniteEmbedding_of_ne (fun h => hu (Subtype.ext h.symm)) (x u)

private def smulFiniteAbove (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K)) (x : FiniteUnitsAbove L v) :
    FiniteUnitsAbove L v := fun w =>
  Units.map (finiteConjugateMap σ w.val) (x (finiteConjugatePlace v σ w))

private def smulInfiniteAbove (v : InfinitePlace K) (σ : Gal(L/K)) (x : InfiniteUnitsAbove L v) :
    InfiniteUnitsAbove L v := fun w =>
  Units.map (infiniteConjugateMap σ w.val) (x (infiniteConjugatePlace v σ w))

scoped instance finiteUnitsAboveAction (v : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction Gal(L/K) (FiniteUnitsAbove L v) := by
  letI : SMul Gal(L/K) (FiniteUnitsAbove L v) := ⟨smulFiniteAbove v⟩
  exact (finiteProjAbove_surjective v).mulDistribMulAction (finiteProjAbove v)
    (fun σ x => funext fun w => Units.ext (coe_finiteProj_smul σ x w.val))

scoped instance infiniteUnitsAboveAction (v : InfinitePlace K) :
    MulDistribMulAction Gal(L/K) (InfiniteUnitsAbove L v) := by
  letI : SMul Gal(L/K) (InfiniteUnitsAbove L v) := ⟨smulInfiniteAbove v⟩
  exact (infiniteProjAbove_surjective v).mulDistribMulAction (infiniteProjAbove v)
    (fun σ x => funext fun w => Units.ext (coe_infiniteProj_smul σ x w.val))

theorem coe_finiteUnitsAbove_smul (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K))
    (x : FiniteUnitsAbove L v) (u : finitePlacesAbove L v) :
    (((σ • x) u : (u.val.adicCompletion L)ˣ) : u.val.adicCompletion L) =
      finiteConjugateMap σ u.val (x (finiteConjugatePlace v σ u)) :=
  rfl

theorem coe_infiniteUnitsAbove_smul (v : InfinitePlace K) (σ : Gal(L/K))
    (x : InfiniteUnitsAbove L v) (u : infinitePlacesAbove L v) :
    (((σ • x) u : u.val.Completionˣ) : u.val.Completion) =
      infiniteConjugateMap σ u.val (x (infiniteConjugatePlace v σ u)) :=
  rfl

theorem finiteProjAbove_smul (v : HeightOneSpectrum (𝓞 K)) (σ : Gal(L/K)) (x : IdeleGroup L) :
    finiteProjAbove v (σ • x) = σ • finiteProjAbove v x :=
  funext fun w => Units.ext (coe_finiteProj_smul σ x w.val)

theorem infiniteProjAbove_smul (v : InfinitePlace K) (σ : Gal(L/K)) (x : IdeleGroup L) :
    infiniteProjAbove v (σ • x) = σ • infiniteProjAbove v x :=
  funext fun w => Units.ext (coe_infiniteProj_smul σ x w.val)

end GlobalTheory.Reciprocity
