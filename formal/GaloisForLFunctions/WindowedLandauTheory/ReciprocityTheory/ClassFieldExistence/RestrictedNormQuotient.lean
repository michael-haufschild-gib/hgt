import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RestrictedQuadraticIdelicNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RealUnitSign

/-! The quotient by restricted idelic norms is the product of
valuation residues at the selected primes and signs at real places. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions InfinitePlace.Completion
open scoped IsMulCommutative NumberField.LiesOver

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [IsTotallyReal K] [IsTotallyComplex L]

local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : Fintype G := Fintype.ofFinite _

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

private def finiteOrderResidue (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* Multiplicative (ZMod (v.asIdeal.inertiaDegIn (𝓞 L))) :=
  (Int.castAddHom (ZMod (v.asIdeal.inertiaDegIn (𝓞 L)))).toMultiplicative.comp (finiteUnitOrder v)

private theorem finiteOrderResidue_surjective (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (finiteOrderResidue (L := L) v) := by
  classical
  intro c
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective c.toAdd
  obtain ⟨j, hj⟩ := exists_ord_eq_ite v
  let u := finiteProj v j
  have hu : finiteUnitOrder v u = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    change ord v (finiteEmbedding v (finiteProj v j)) = 1
    rw [ord_finiteEmbedding_self]
    change ord v j = 1
    rw [hj, if_pos rfl]
  refine ⟨u ^ m, ?_⟩
  have he := (finiteUnitOrder v).map_zpow u m
  rw [hu] at he
  have ho : (finiteUnitOrder v (u ^ m)).toAdd = m := by
    have h := congrArg Multiplicative.toAdd he
    change (finiteUnitOrder v (u ^ m)).toAdd = m • (1 : ℤ) at h
    rwa [zsmul_eq_mul, mul_one] at h
  apply Multiplicative.toAdd.injective
  change (((finiteUnitOrder v (u ^ m)).toAdd : ℤ) : ZMod _) = c.toAdd
  rw [ho, hm]

private def completionUnitSign (v : InfinitePlace K) : v.Completionˣ →* Multiplicative (ZMod 2) :=
  realUnitSign.comp (Units.map (ringEquivRealOfIsReal (IsTotallyReal.isReal v)).toRingHom.toMonoidHom)

private theorem completionUnitSign_surjective (v : InfinitePlace K) :
    Function.Surjective (completionUnitSign v) :=
  realUnitSign_surjective.comp
    (Units.mapEquiv (ringEquivRealOfIsReal (IsTotallyReal.isReal v)).toMulEquiv).surjective

private def restrictedNormQuotient :
    idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) →*
      ((∀ v : S, Multiplicative (ZMod (v.val.asIdeal.inertiaDegIn (𝓞 L)))) ×
        (InfinitePlace K → Multiplicative (ZMod 2))) :=
  ((MonoidHom.pi fun v : S => (finiteOrderResidue (L := L) v.val).comp (finiteProj v.val)).prod
    (MonoidHom.pi fun v => (completionUnitSign v).comp (infiniteProj v))).comp
      (idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))).subtype

private theorem restrictedNormQuotient_surjective :
    Function.Surjective (restrictedNormQuotient (L := L) S) := by
  classical
  rintro ⟨c, d⟩
  choose f hf using fun v : S => finiteOrderResidue_surjective (L := L) v.val (c v)
  choose g hg using fun v : InfinitePlace K => completionUnitSign_surjective v (d v)
  let f' (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
    if hv : v ∈ S then f ⟨v, hv⟩ else 1
  let a : FiniteLocalUnitFamily K :=
    ⟨f', S.eventually_cofinite_notMem.mono fun v hv => by
      change f' v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
      rw [show f' v = 1 from dif_neg hv]
      exact one_mem _⟩
  let x := ofLocalUnits a g
  have hx : x ∈ idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) := fun v hv => (ord_eq_zero_iff_localIntegralUnit v x).mpr (by
    rw [finiteProj_ofLocalUnits]
    change f' v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units
    rw [show f' v = 1 from dif_neg hv]
    exact one_mem _)
  refine ⟨⟨x, hx⟩, Prod.ext (funext fun v => ?_) (funext fun v => ?_)⟩
  · change finiteOrderResidue (L := L) v.val (finiteProj v.val x) = c v
    rw [finiteProj_ofLocalUnits]
    change finiteOrderResidue (L := L) v.val (f' v.val) = c v
    rw [show f' v.val = f v from dif_pos v.2]
    exact hf v
  · change completionUnitSign v (infiniteProj v x) = d v
    rw [infiniteProj_ofLocalUnits]
    exact hg v

private theorem restrictedNormQuotient_ker (hur : ∀ v, IsUnramifiedPrime K L G v) :
    (restrictedNormQuotient (L := L) S).ker = (restrictedIdeleNorm (L := L) S).range := by
  ext x
  rw [mem_range_restrictedIdeleNorm_iff S hur]
  change restrictedNormQuotient (L := L) S x = 1 ↔ _
  have finite_iff (v : S) : finiteOrderResidue (L := L) v.val (finiteProj v.val x.val) = 1 ↔
      (v.val.asIdeal.inertiaDegIn (𝓞 L) : ℤ) ∣ ord v.val x.val := by
    rw [← Multiplicative.toAdd.injective.eq_iff]
    change (Int.cast (ord v.val (finiteEmbedding v.val (finiteProj v.val x.val))) :
      ZMod (v.val.asIdeal.inertiaDegIn (𝓞 L))) = 0 ↔ _
    rw [ord_finiteEmbedding_self]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd (ord v.val x.val) _
  have infinite_iff (v : InfinitePlace K) : completionUnitSign v (infiniteProj v x.val) = 1 ↔
      0 < extensionEmbeddingOfIsReal (IsTotallyReal.isReal v) (infiniteProj v x.val).val :=
    realUnitSign_eq_one_iff _
  constructor
  · intro h
    exact ⟨fun v hv => (finite_iff ⟨v, hv⟩).mp (congrArg (fun y => y.1 ⟨v, hv⟩) h),
      fun v => (infinite_iff v).mp (congrArg (fun y => y.2 v) h)⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext (funext fun v => (finite_iff v).mpr (h₁ v.val v.2))
      (funext fun v => (infinite_iff v).mpr (h₂ v))

theorem index_restrictedIdeleNorm (hur : ∀ v, IsUnramifiedPrime K L G v) :
    (restrictedIdeleNorm (L := L) S).range.index =
      (∏ v : S, v.val.asIdeal.inertiaDegIn (𝓞 L)) * 2 ^ Fintype.card (InfinitePlace K) := by
  classical
  rw [← restrictedNormQuotient_ker S hur, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (restrictedNormQuotient_surjective (L := L) S), Subgroup.card_top,
    Nat.card_prod, Nat.card_pi, Nat.card_pi]
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Finset.prod_const, Finset.card_univ]

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.index_restrictedIdeleNorm
