import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.QuadraticSUnitNormIndex
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.NormIndexIntersection
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FiniteIdelicArtin

/-! A local norm of an everywhere finitely unramified real-to-complex
quadratic extension is a global norm. On a large enough set of primes,
the Herbrand index and the Artin kernel identify the S-unit norms. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions Filter InfinitePlace.Completion
open scoped IsMulCommutative NumberField.LiesOver

namespace GlobalTheory.Reciprocity

open IdeleGroup

private theorem ord_diagonal_eq_ordAt {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ord v (diagonal K a) = ordAt K v (Additive.ofMul a) := by
  rw [← count_toFractionalIdeal, toFractionalIdeal_diagonal, count_toPrincipalIdeal]

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [IsTotallyReal K] [IsTotallyComplex L]

local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : Fintype G := Fintype.ofFinite _

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "SL" => primesAbove K L G S

private def sUnitGroupOfBase : Subgroup Kˣ :=
  ((sUnits L G SL).comap (baseIncl K L)).toSubgroup

private theorem mem_sUnitGroupOfBase_iff (a : Kˣ) :
    a ∈ sUnitGroupOfBase (L := L) S ↔ diagonal K a ∈ idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) := by
  constructor
  · intro ha v hv
    obtain ⟨w⟩ := exists_finitePlace_above (L := L) v
    have he := (finitePlace_under_eq_iff w.val v).mpr inferInstance
    have h := ha w.val (fun h => hv (he ▸ h))
    rw [ordAt_baseIncl, he] at h
    rw [ord_diagonal_eq_ordAt]
    exact (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.val.asIdeal v.ne_bot))
  · intro ha w hw
    rw [ordAt_baseIncl]
    change _ * ordAt K (w.under (𝓞 K)) (Additive.ofMul a) = 0
    rw [← ord_diagonal_eq_ordAt, ha _ hw, mul_zero]

private def sUnitDiagonal :
    sUnitGroupOfBase (L := L) S →* idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) :=
  ((diagonal K).comp (sUnitGroupOfBase (L := L) S).subtype).codRestrict _
    (fun a => (mem_sUnitGroupOfBase_iff S a.val).mp a.2)

private theorem range_sUnitDiagonal :
    (sUnitDiagonal (L := L) S).range = (diagonal K).range.subgroupOf (idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, (mem_sUnitGroupOfBase_iff S a).mpr (ha.symm ▸ x.2)⟩, Subtype.ext ha⟩

private def sUnitNormGroup : Subgroup Kˣ :=
  (((sUnits L G SL).map (actionNorm (fieldUnitsRep L G))).comap (baseIncl K L)).toSubgroup

private theorem exists_sUnit_norm_of_mem {a : Kˣ} (ha : a ∈ sUnitNormGroup (L := L) S) :
    ∃ y : Lˣ, Additive.ofMul y ∈ sUnits L G SL ∧ Units.map (Algebra.norm K : L →* K) y = a := by
  obtain ⟨z, hz, he⟩ := ha
  refine ⟨z.toMul, hz, Units.ext ((algebraMap K L).injective ?_)⟩
  change algebraMap K L (Algebra.norm K z.toMul.val) = algebraMap K L a.val
  rw [algebraMap_norm_eq_prod_smul K L G]
  rw [actionNorm_apply] at he
  have h := congrArg (fun x : Additive Lˣ => x.toMul.val) he
  rw [toMul_sum, Units.coe_prod] at h
  exact h

private theorem restrictedIdeleNorm_index_ne_zero (hur : ∀ v, IsUnramifiedPrime K L G v) :
    (restrictedIdeleNorm (L := L) S).range.index ≠ 0 := by
  rw [index_restrictedIdeleNorm S hur]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_) (pow_ne_zero _ (Nat.succ_ne_zero 1))
  obtain ⟨w⟩ := exists_finitePlace_above (L := L) v.val
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.val.asIdeal w.val.asIdeal G]
  exact (Ideal.inertiaDeg_pos (R := 𝓞 K) w.val.asIdeal).ne'

private theorem mem_sUnitNormGroup_of_restricted_norm (hur : ∀ v, IsUnramifiedPrime K L G v)
    (hSK : PrincipalOutside K (S : Set (HeightOneSpectrum (𝓞 K)))) (hSL : PrincipalOutside L (SL : Set _))
    (a : sUnitGroupOfBase (L := L) S)
    (ha : sUnitDiagonal (L := L) S a ∈ (restrictedIdeleNorm (L := L) S).range) :
    a.val ∈ sUnitNormGroup (L := L) S := by
  let A := sUnitGroupOfBase (L := L) S
  let d := sUnitDiagonal (L := L) S
  let U := ((sUnitNormGroup (L := L) S).subgroupOf A).map d
  let B := d.range
  let N := (restrictedIdeleNorm (L := L) S).range
  have hU : U ≤ N ⊓ B := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨y, hy, he⟩ := exists_sUnit_norm_of_mem S (show b.val ∈ sUnitNormGroup S from hb)
    have hy' : diagonal L y ∈ idelesIntegralOutside (SL : Set _) := by
      intro w hw
      rw [ord_diagonal_eq_ordAt]
      exact hy w hw
    refine ⟨⟨⟨diagonal L y, hy'⟩, Subtype.ext ?_⟩, ⟨b, rfl⟩⟩
    change ideleNorm (diagonal L y) = diagonal K b.val
    rw [ideleNorm_diagonal, he]
  have hd : Function.Injective d := fun b c h =>
    Subtype.ext (diagonal_injective K (congrArg Subtype.val h))
  have hcount : 2 * U.relIndex B = N.index := by
    have hb : B = (⊤ : Subgroup A).map d := d.range_eq_map
    rw [hb]
    change 2 * ((sUnitNormGroup (L := L) S).subgroupOf A |>.map d).relIndex ((⊤ : Subgroup A).map d) = N.index
    rw [Subgroup.relIndex_map_map_of_injective _ _ hd, Subgroup.relIndex_top_right]
    exact twice_sUnit_index_eq_restrictedIdeleNorm_index S hur hSK
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨m, f, _, _, hdiag, hm, hf⟩ := exists_finite_idelic_artin K L G
  have hk : (f.comp (idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))).subtype).ker = B ⊔ N :=
    (restrictedIdelicArtin_ker S hSL f ⟨m, hm, hf⟩ hdiag).trans
      (congrArg (· ⊔ N) (range_sUnitDiagonal S).symm)
  have hbound : (B ⊔ N).index ≤ 2 := by
    rw [← hk, Subgroup.index_ker, ← Algebra.IsQuadraticExtension.finrank_eq_two K L,
      ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have heq := eq_inf_of_norm_index U N B hU (restrictedIdeleNorm_index_ne_zero S hur) 2 hbound hcount
  have hm : d a ∈ U := heq.symm ▸ (show d a ∈ N ⊓ B from ⟨ha, ⟨a, rfl⟩⟩)
  obtain ⟨b, hb, he⟩ := hm
  exact (hd he) ▸ hb

theorem exists_norm_of_unramified_quadratic_local_conditions
    (hur : ∀ v, IsUnramifiedPrime K L G v) (a : Kˣ)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), (v.asIdeal.inertiaDegIn (𝓞 L) : ℤ) ∣ ord v (diagonal K a))
    (hinf : ∀ v : InfinitePlace K, 0 < extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
      (infiniteProj v (diagonal K a)).val) :
    ∃ y : Lˣ, Units.map (Algebra.norm K : L →* K) y = a := by
  classical
  have hF : {v : HeightOneSpectrum (𝓞 K) | ord v (diagonal K a) ≠ 0}.Finite :=
    Filter.mem_cofinite.mp (eventually_ord_eq_zero (diagonal K a))
  obtain ⟨S, hS, -, hSK, hSL⟩ := exists_finset_unramified_principalOutside K L G hF.toFinset
  have ha : diagonal K a ∈ idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) := fun v hv => by
    by_contra hn
    exact hv (hS (hF.mem_toFinset.mpr hn))
  let a₀ : sUnitGroupOfBase (L := L) S := ⟨a, (mem_sUnitGroupOfBase_iff S a).mpr ha⟩
  have hr : sUnitDiagonal (L := L) S a₀ ∈ (restrictedIdeleNorm (L := L) S).range :=
    (mem_range_restrictedIdeleNorm_iff S hur _).mpr ⟨fun v _ => hfin v, hinf⟩
  obtain ⟨y, -, h⟩ := exists_sUnit_norm_of_mem S (mem_sUnitNormGroup_of_restricted_norm S hur hSK hSL a₀ hr)
  exact ⟨y, h⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_norm_of_unramified_quadratic_local_conditions
