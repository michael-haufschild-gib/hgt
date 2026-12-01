import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RestrictedNormQuotient
import GaloisForLFunctions.RHTower.Artin.TheDegreeDividesTheNormIndexOfACyclicExtension

/-! For a real-to-complex quadratic extension unramified at finite
primes, the Herbrand formula identifies twice the S-unit norm index
with the restricted idelic norm index. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions
open scoped Classical IsMulCommutative NumberField NumberField.LiesOver Pointwise

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [IsTotallyReal K] [IsTotallyComplex L]

local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : Fintype G := Fintype.ofFinite _
attribute [local instance] primeMulAction infinitePlaceMulAction

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "SL" => primesAbove K L G S

local instance : Fintype SL := Fintype.ofFinite _

private def finitePlaceOrbitEquiv : MulAction.orbitRel.Quotient G SL ≃ S :=
  Equiv.ofBijective (fun ω => ⟨ω.out.val.under (𝓞 K), ω.out.2⟩) ⟨by
    intro ω ω' h
    have hu : ω.out.val.under (𝓞 K) = ω'.out.val.under (𝓞 K) := congrArg Subtype.val h
    have hconj : ∃ g : G, g • ω.out.val = ω'.out.val :=
      exists_smul_eq_of_under_eq hu
    obtain ⟨g, hg⟩ := hconj
    have hgg : g • ω.out = ω'.out := Subtype.ext hg
    have he : (Quotient.mk'' ω.out : MulAction.orbitRel.Quotient G SL) = Quotient.mk'' ω'.out :=
      Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by rw [← hgg, inv_smul_smul]⟩))
    simpa only [Quotient.out_eq'] using he, by
    intro v
    obtain ⟨w⟩ := exists_finitePlace_above (L := L) v.val
    have he := (finitePlace_under_eq_iff w.val v.val).mpr inferInstance
    let z : SL := ⟨w.val, by change w.val.under (𝓞 K) ∈ S; rw [he]; exact v.2⟩
    refine ⟨Quotient.mk'' z, ?_⟩
    apply Subtype.ext
    change (Quotient.mk'' z : MulAction.orbitRel.Quotient G SL).out.val.under (𝓞 K) = v.val
    have hq : (Quotient.mk'' (Quotient.mk'' z : MulAction.orbitRel.Quotient G SL).out :
        MulAction.orbitRel.Quotient G SL) = Quotient.mk'' z := Quotient.out_eq' _
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact' hq))
    rw [← hg]
    exact (under_smul K L G g z.val).trans he⟩

private theorem stabilizer_sPrime_eq (w : SL) :
    MulAction.stabilizer G w = MulAction.stabilizer G w.val.asIdeal := by
  ext g
  change g • w = w ↔ g • w.val.asIdeal = w.val.asIdeal
  have he : (g • w).val.asIdeal = g • w.val.asIdeal := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  exact ⟨fun h => he.symm.trans (congrArg (fun p : SL => p.val.asIdeal) h),
    fun h => Subtype.ext (HeightOneSpectrum.ext (he.trans h))⟩

private theorem prod_stabilizer_sPrime_eq (hur : ∀ v, IsUnramifiedPrime K L G v) :
    (∏ ω : MulAction.orbitRel.Quotient G SL, Nat.card (MulAction.stabilizer G ω.out)) =
      ∏ v : S, v.val.asIdeal.inertiaDegIn (𝓞 L) := by
  classical
  apply Fintype.prod_equiv (finitePlaceOrbitEquiv (L := L) S)
  intro ω
  let w := ω.out.val
  let v := w.under (𝓞 K)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let w' : finitePlacesAbove L v := ⟨w, (mem_finitePlacesAbove L v w).mpr ⟨rfl⟩⟩
  have he := ramificationIdx_eq_one_of_trivial_inertia v w'
    (hur v w.asIdeal w.isMaximal inferInstance)
  change Nat.card (MulAction.stabilizer G ω.out) = v.asIdeal.inertiaDegIn (𝓞 L)
  rw [stabilizer_sPrime_eq, card_decompositionGroup v w, he, one_mul,
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal G]

private theorem prod_stabilizer_infinite_eq :
    (∏ ω : MulAction.orbitRel.Quotient G (InfinitePlace L),
      Nat.card (MulAction.stabilizer G ω.out)) = 2 ^ Fintype.card (InfinitePlace K) := by
  classical
  refine (prod_card_stabilizer_infinitePlace K G).trans ?_
  congr 1
  apply Fintype.card_congr (Equiv.subtypeUnivEquiv fun v : InfinitePlace K => ?_)
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  rw [InfinitePlace.isUnramifiedIn_comap, InfinitePlace.not_isUnramified_iff]
  exact ⟨IsTotallyComplex.isComplex w, IsTotallyReal.isReal _⟩

theorem twice_sUnit_index_eq_restrictedIdeleNorm_index
    (hur : ∀ v, IsUnramifiedPrime K L G v)
    (hS : PrincipalOutside K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    2 * (((sUnits L G SL).map (actionNorm (fieldUnitsRep L G))).comap
      (baseIncl K L)).relIndex ((sUnits L G SL).comap (baseIncl K L)) =
      (restrictedIdeleNorm (L := L) S).range.index := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have hd : InvariantDivisorsDescend L G SL :=
    invariantDivisorsDescend_primesAbove S (fun v _ => hur v) hS
  have h := card_mul_relIndex_comap_map_actionNorm_sUnits (K := K) hd hσ
  have hc : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  rw [hc] at h
  exact h.trans ((congrArg₂ (· * ·) (prod_stabilizer_infinite_eq (K := K) (L := L))
    (prod_stabilizer_sPrime_eq S hur)).trans
      ((mul_comm _ _).trans (index_restrictedIdeleNorm S hur).symm))

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.twice_sUnit_index_eq_restrictedIdeleNorm_index
