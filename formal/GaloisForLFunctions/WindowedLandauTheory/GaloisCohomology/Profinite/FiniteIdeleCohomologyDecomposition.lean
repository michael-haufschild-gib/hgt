import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteIdeleCohomologyCoordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.UnramifiedSemilocalCohomology
import GaloisForLFunctions.HTGeometry.ABHN.HasseFiniteRamification
import Mathlib.Algebra.DirectSum.Basic

/-! Positive-degree cohomology of finite-extension ideles is the direct sum of its semilocal cohomology groups. A restricted representative supplies finite support. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity GaloisForLFunctions
open GaloisForLFunctions.HTGeometry.ABHN
open scoped DirectSum

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local instance : DiscreteTopology G :=
  krullTopology_discreteTopology_of_finiteDimensional K L

local instance (A : Rep ℤ G) : IsDiscreteRep A := ⟨fun _ => isOpen_discrete _⟩

private def ramifiedPlaces : Finset (HeightOneSpectrum (𝓞 K)) :=
  ((numberFieldExtension_finite_ramifiedPrimes (K := K) (L := L)).image
    (fun w => w.under (𝓞 K))).toFinset

variable (n : ℕ) [NeZero n]

private theorem isZero_restrictedIntegralCohomology (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ramifiedPlaces K L ⊆ S) (v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) :
    Limits.IsZero (cohomology (restrictedPlaceRep K L S (.inr (.inr v))) n) := by
  obtain ⟨w⟩ := nonempty_finitePlacesAbove (L := L) v.val
  letI hu : Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal := by
    by_contra h
    have hw : w.val.under (𝓞 K) = v.val :=
      (finitePlace_under_eq_iff w.val v.val).2 inferInstance
    exact v.property (hS ((Set.Finite.mem_toFinset _).2 ⟨w.val, h, hw⟩))
  letI := w.val.isPrime
  have he : w.val.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  exact (isZero_groupCohomology_integralUnitsAbove_of_unramified v.val w he n).of_iso
    (cohomologyIsoGroupCohomology _ n)

def ideleCohomologyCoordinates : cohomology (finiteIdeleRep K L) n →+
    (v : IdelePlace K) → cohomology (idelePlaceRep K L v) n where
  toFun x v := (cohomologyMap (idelePlaceProj K L v) n).hom x
  map_zero' := funext fun v => map_zero (cohomologyMap (idelePlaceProj K L v) n).hom
  map_add' x y := funext fun v => map_add (cohomologyMap (idelePlaceProj K L v) n).hom x y

private theorem cohomologyMap_restricted_infinite (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : cohomology (restrictedIdeleRep K L S) n) (v : InfinitePlace K) :
    ideleCohomologyCoordinates K L n
        ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) (.inl v) =
      (cohomologyMap (restrictedIdelePlaceProj K L S (.inl v)) n).hom y := by
  change (cohomologyMap (idelePlaceProj K L (.inl v)) n).hom
      ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) = _
  rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, restrictedIdeleInclusion_comp_infinite] <;> rfl

private theorem cohomologyMap_restricted_finite (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : cohomology (restrictedIdeleRep K L S) n) (v : S) :
    ideleCohomologyCoordinates K L n
        ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) (.inr v.val) =
      (cohomologyMap (restrictedIdelePlaceProj K L S (.inr (.inl v))) n).hom y := by
  change (cohomologyMap (idelePlaceProj K L (.inr v.val)) n).hom
      ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) = _
  rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, restrictedIdeleInclusion_comp_finite] <;> rfl

private theorem cohomologyMap_restricted_integral_eq_zero (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ramifiedPlaces K L ⊆ S) (y : cohomology (restrictedIdeleRep K L S) n)
    (v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) :
    ideleCohomologyCoordinates K L n
      ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) (.inr v.val) = 0 := by
  haveI := (ModuleCat.isZero_iff_subsingleton.1
    (isZero_restrictedIntegralCohomology K L n S hS v))
  change (cohomologyMap (idelePlaceProj K L (.inr v.val)) n).hom
      ((cohomologyMap (restrictedIdeleInclusion K L S) n).hom y) = 0
  rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, restrictedIdeleInclusion_comp_integral,
    cohomologyMap_comp, ModuleCat.comp_apply]
  rw [Subsingleton.elim ((cohomologyMap (restrictedIdelePlaceProj K L S (.inr (.inr v))) n).hom y) 0,
    map_zero]

theorem ideleCohomologyCoordinates_injective :
    Function.Injective (ideleCohomologyCoordinates K L n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨S, hS, y, rfl⟩ := exists_restrictedIdeleCohomology_eq K L n (ramifiedPlaces K L) x
  suffices hy : y = 0 by rw [hy, map_zero]
  apply (restrictedIdeleCohomologyPlaceProj_bijective K L S n).1
  funext v
  change (cohomologyMap (restrictedIdelePlaceProj K L S v) n).hom y =
    (cohomologyMap (restrictedIdelePlaceProj K L S v) n).hom 0
  rw [map_zero]
  rcases v with v | v | v
  · rw [← cohomologyMap_restricted_infinite, hx, Pi.zero_apply] <;> rfl
  · rw [← cohomologyMap_restricted_finite, hx, Pi.zero_apply] <;> rfl
  · exact (ModuleCat.isZero_iff_subsingleton.1
      (isZero_restrictedIntegralCohomology K L n S hS v)).elim _ _

private theorem exists_ideleCohomologySupport (x : cohomology (finiteIdeleRep K L) n) :
    ∃ T : Finset (IdelePlace K), ∀ v ∉ T, ideleCohomologyCoordinates K L n x v = 0 := by
  classical
  obtain ⟨S, hS, y, rfl⟩ := exists_restrictedIdeleCohomology_eq K L n (ramifiedPlaces K L) x
  refine ⟨Finset.univ.disjSum S, ?_⟩
  rintro (v | v) hv
  · exact (hv (by simp)).elim
  · exact cohomologyMap_restricted_integral_eq_zero K L n S hS y
      ⟨v, fun h => hv (by simpa using h)⟩

private def ideleCohomologyDirectSumFun (x : cohomology (finiteIdeleRep K L) n) :
    ⨁ v : IdelePlace K, cohomology (idelePlaceRep K L v) n := by
  classical
  exact DFinsupp.mk (exists_ideleCohomologySupport K L n x).choose
    (fun v => ideleCohomologyCoordinates K L n x v.val)

@[simp] private theorem ideleCohomologyDirectSumFun_apply
    (x : cohomology (finiteIdeleRep K L) n) (v : IdelePlace K) :
    ideleCohomologyDirectSumFun K L n x v = ideleCohomologyCoordinates K L n x v := by
  classical
  unfold ideleCohomologyDirectSumFun
  by_cases h : v ∈ (exists_ideleCohomologySupport K L n x).choose
  · exact DFinsupp.mk_of_mem h
  · rw [DFinsupp.mk_of_notMem h, (exists_ideleCohomologySupport K L n x).choose_spec v h]

def ideleCohomologyDirectSum : cohomology (finiteIdeleRep K L) n →+
    ⨁ v : IdelePlace K, cohomology (idelePlaceRep K L v) n where
  toFun := ideleCohomologyDirectSumFun K L n
  map_zero' := by ext v; simp
  map_add' x y := by ext v; simp

theorem ideleCohomologyDirectSum_bijective :
    Function.Bijective (ideleCohomologyDirectSum K L n) := by
  classical
  constructor
  · intro x y h
    apply ideleCohomologyCoordinates_injective K L n
    funext v
    simpa only [ideleCohomologyDirectSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      ideleCohomologyDirectSumFun_apply] using congrArg (fun d => d v) h
  · intro z
    let S := ramifiedPlaces K L ∪ z.support.preimage Sum.inr Sum.inr_injective.injOn
    have hS : ramifiedPlaces K L ⊆ S := Finset.subset_union_left
    let zS : (v : RestrictedIdeleIndex K S) → cohomology (restrictedPlaceRep K L S v) n
      | .inl v => z (.inl v)
      | .inr (.inl v) => z (.inr v.val)
      | .inr (.inr _) => 0
    obtain ⟨y, hy⟩ := (restrictedIdeleCohomologyPlaceProj_bijective K L S n).2 zS
    refine ⟨(cohomologyMap (restrictedIdeleInclusion K L S) n).hom y, ?_⟩
    ext v
    change ideleCohomologyDirectSumFun K L n _ v = z v
    rw [ideleCohomologyDirectSumFun_apply]
    rcases v with v | v
    · rw [cohomologyMap_restricted_infinite]
      exact congrFun hy (.inl v)
    · by_cases hv : v ∈ S
      · rw [cohomologyMap_restricted_finite K L n S y ⟨v, hv⟩]
        exact congrFun hy (.inr (.inl ⟨v, hv⟩))
      · rw [cohomologyMap_restricted_integral_eq_zero K L n S hS y ⟨v, hv⟩]
        exact (DFinsupp.notMem_support_iff.1 fun h =>
          hv (Finset.mem_union_right _ (Finset.mem_preimage.2 h))).symm

def finiteIdeleCohomologyDecomposition :
    cohomology (finiteIdeleRep K L) n ≃+
      ⨁ v : IdelePlace K, cohomology (idelePlaceRep K L v) n :=
  AddEquiv.ofBijective (ideleCohomologyDirectSum K L n)
    (ideleCohomologyDirectSum_bijective K L n)

theorem finiteIdeleCohomologyDecomposition_apply
    (x : cohomology (finiteIdeleRep K L) n) (v : IdelePlace K) :
    finiteIdeleCohomologyDecomposition K L n x v = (cohomologyMap (idelePlaceProj K L v) n).hom x :=
  ideleCohomologyDirectSumFun_apply K L n x v

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finiteIdeleCohomologyDecomposition
