import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.SIdelicNormKernel
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.QuadraticUnramifiedLocalNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.RealPlaceComplexNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicNormOfLocalUnits

/-! For a quadratic extension unramified at finite places, with
real base and complex upper field, the restricted idelic norm is
given by residue degree divisibility and positivity at the real places. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions InfinitePlace.Completion
open scoped IsMulCommutative NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver Pointwise

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [IsTotallyReal K] [IsTotallyComplex L]

local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : Fintype G := Fintype.ofFinite _

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "SL" => (GaloisForLFunctions.primesAbove K L G S : Set (HeightOneSpectrum (𝓞 L)))

theorem exists_finitePlace_above (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty (finitePlacesAbove L v) := by
  let P := GaloisForLFunctions.primeAbove K L v
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨P, (inferInstance : P.IsMaximal).isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  exact ⟨⟨w, (mem_finitePlacesAbove L v w).mpr inferInstance⟩⟩

theorem mem_range_restrictedIdeleNorm_iff (hur : ∀ v, IsUnramifiedPrime K L G v)
    (x : idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))) :
    x ∈ (restrictedIdeleNorm (L := L) S).range ↔
      (∀ v ∈ S, (v.asIdeal.inertiaDegIn (𝓞 L) : ℤ) ∣ ord v x.val) ∧
        (∀ v : InfinitePlace K, 0 < extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
          (infiniteProj v x.val).val) := by
  classical
  constructor
  · rintro ⟨y, rfl⟩
    constructor
    · intro v _
      change _ ∣ ord v (ideleNorm y.val)
      rw [ord_ideleNorm]
      apply Finset.dvd_sum
      intro w _
      rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.val.asIdeal G]
      exact dvd_mul_right _ _
    · intro v
      change 0 < extensionEmbeddingOfIsReal (IsTotallyReal.isReal v)
        (infiniteProj v (ideleNorm y.val)).val
      rw [infiniteProj_ideleNorm]
      exact infiniteLocalNorm_isPositive v (IsTotallyReal.isReal v) _
  · rintro ⟨hfin, hinf⟩
    letI : Finite (SL) := GaloisForLFunctions.finite_primesAbove K L G S
    have hSL : (SL).Finite := Set.toFinite _
    have hloc (v : HeightOneSpectrum (𝓞 K)) :
        ∃ z : ∀ w : finitePlacesAbove L v, (w.val.adicCompletion L)ˣ,
          (∀ w, w.val ∉ SL → z w ∈ (Submonoid.ofClass (w.val.adicCompletionIntegers L)).units) ∧
          finiteLocalNorm L v z = finiteProj v x.val := by
      obtain ⟨w⟩ := exists_finitePlace_above (L := L) v
      have he := ramificationIdx_eq_one_of_trivial_inertia v w
        (hur v w.val.asIdeal w.val.isMaximal inferInstance)
      let u := finiteProj v x.val
      let N := Units.map (Algebra.norm (v.adicCompletion K) : w.val.adicCompletion L →* v.adicCompletion K)
      have hu (hv : v ∉ S) : u ∈ unitsLevel v 0 := by
        rw [unitsLevel_zero]
        exact (ord_eq_zero_iff_localIntegralUnit v x.val).mp (x.2 v hv)
      have hN : ∃ y : (w.val.adicCompletion L)ˣ, (v ∉ S → y ∈ unitsLevel w.val 0) ∧ N y = u := by
        by_cases hv : v ∈ S
        · have hd := hfin v hv
          rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.val.asIdeal G] at hd
          have ho : ord v (finiteEmbedding v u) = ord v x.val := by
            rw [ord_finiteEmbedding_self]
            change ord v x.val = ord v x.val
            rfl
          obtain ⟨y, hy⟩ := exists_unramified_quadratic_local_norm_of_dvd_ord v w he u (ho.symm ▸ hd)
          exact ⟨y, fun h => (h hv).elim, hy⟩
        · obtain ⟨y, hy, he'⟩ := exists_unit_norm_of_unramified_quadratic v w he u (hu hv)
          exact ⟨y, fun _ => hy, he'⟩
      obtain ⟨y, hy, hN⟩ := hN
      let z := Pi.mulSingle (M := fun a : finitePlacesAbove L v => (a.val.adicCompletion L)ˣ) w y
      refine ⟨z, fun a ha => ?_, (finiteLocalNorm_mulSingle v w y).trans hN⟩
      by_cases haw : a = w
      · subst a
        have hv : v ∉ S := by
          have h := (finitePlace_under_eq_iff w.val v).mpr inferInstance
          change w.val.under (𝓞 K) ∉ S at ha
          rwa [h] at ha
        rw [← unitsLevel_zero]
        simpa only [z, Pi.mulSingle_eq_same] using hy hv
      · dsimp only [z]
        rw [Pi.mulSingle_eq_of_ne haw]
        exact one_mem _
    have hInf (v : InfinitePlace K) : infiniteProj v x.val ∈ (infiniteLocalNorm L v).range :=
      exists_infiniteLocalNorm_of_pos v (IsTotallyReal.isReal v) _ (hinf v)
    obtain ⟨y, hy, hyU⟩ := exists_ideleNorm_preimage_integralOutside x.val hSL hloc hInf
    have hy' : y ∈ idelesIntegralOutside SL := fun w hw => (ord_eq_zero_iff_localIntegralUnit w y).mpr (hyU w hw)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.mem_range_restrictedIdeleNorm_iff
