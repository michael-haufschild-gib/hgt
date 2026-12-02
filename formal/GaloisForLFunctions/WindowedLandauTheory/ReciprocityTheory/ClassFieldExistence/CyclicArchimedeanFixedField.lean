import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionDecompositionGroup

/-! In a finite cyclic extension every archimedean conjugation has square
one. The fixed field of the square kernel is unramified at infinity. -/

namespace GlobalTheory.Reciprocity

open NumberField IntermediateField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "Γ" => Gal(L/K)
local instance : CommGroup Γ := IsCyclic.commGroup

abbrev cyclicInvolutionSubgroup : Subgroup Γ :=
  (powMonoidHom 2 : Γ →* Γ).ker

theorem card_cyclicInvolutionSubgroup_dvd :
    Nat.card (cyclicInvolutionSubgroup (K := K) (L := L)) ∣ 2 := by
  rw [cyclicInvolutionSubgroup, IsCyclic.card_powMonoidHom_ker]
  exact Nat.gcd_dvd_right _ _

theorem infinitePlace_comap_fixed_cyclicInvolutionSubgroup (w : InfinitePlace L) :
    (w.comap (algebraMap (fixedField (cyclicInvolutionSubgroup (K := K) (L := L))) L)).IsUnramified K := by
  let D := cyclicInvolutionSubgroup (K := K) (L := L)
  let E := fixedField D
  by_cases hw : w.IsUnramified K
  · exact hw.comap E
  have hram : (InfinitePlace.mk w.embedding).IsRamified K := by
    rw [InfinitePlace.mk_embedding]
    exact InfinitePlace.isRamified_iff.mpr (InfinitePlace.not_isUnramified_iff.mp hw)
  obtain ⟨σ, hσ⟩ := InfinitePlace.exists_isConj_of_isRamified hram
  have hconj (x : L) : w.embedding (σ x) = star (w.embedding x) :=
    hσ.eq x
  have hs : σ ^ 2 = 1 := by
    ext x
    apply w.embedding.injective
    change w.embedding (σ (σ x)) = w.embedding x
    rw [hconj, hconj, star_star]
  have hsD : σ ∈ D := hs
  apply InfinitePlace.IsReal.isUnramified
  change (w.comap (algebraMap E L)).IsReal
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
  apply ComplexEmbedding.isReal_iff.mpr
  ext x
  change star (w.embedding (x : L)) = w.embedding (x : L)
  rw [← hconj]
  exact congrArg w.embedding ((mem_fixedField_iff D _).mp x.2 σ hsD)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.card_cyclicInvolutionSubgroup_dvd
#print axioms GlobalTheory.Reciprocity.infinitePlace_comap_fixed_cyclicInvolutionSubgroup
