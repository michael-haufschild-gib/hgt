import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleProductOverBase
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalHerbrandQuotients
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalFixedUnitDescent
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedIdeleCohomologyDescent
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.SUnitHerbrandDegreeProduct
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePrimeRamificationIndex

/-! Unramified integral factors have trivial cyclic Tate groups. The
remaining local factors multiply to the Herbrand quotient of S-ideles. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GaloisForLFunctions
open GroundTheory.Global GroundTheory.GroupCoh GroundTheory.ProfCoh
open scoped NumberField.LiesOver GlobalTheory.Reciprocity.AdicLiesOver GlobalTheory.Reciprocity

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "G" => Gal(L/K)
local instance : CommGroup G := IsCyclic.commGroup
local instance : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
attribute [local instance] primeMulAction

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "T" => galoisPrimesAbove K L S

local instance : MulDistribMulAction G (sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L)))) :=
  sIdelesGaloisAction T

local notation "ρS" => Rep.ρ (restrictedIdeleRep K L S)

private theorem cycHerbrand_integralFactors (hram : ∀ v, v ∉ S → IsUnramifiedPrime K L G v)
    (σ : G) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cycHerbrand (Representation.ofMulDistribMulAction G
      ((v : ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)) → IntegralUnitsAbove L v.val)) σ = 1 := by
  let V := ↥((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ)
  let U (v : V) := IntegralUnitsAbove L v.val
  have hT (v : V) :
      Subsingleton (CycTateZero (Representation.ofMulDistribMulAction G (U v)) σ) ∧
        Subsingleton (CycTateNegOne (Representation.ofMulDistribMulAction G (U v)) σ) := by
    obtain ⟨w⟩ := nonempty_finitePlacesAbove (L := L) v.val
    have he := ramificationIdx_eq_one_of_isUnramifiedPrime v.val w (hram v.val v.2)
    exact subsingleton_cycTate_integralUnitsAbove v.val w he hσ
  letI (v : V) := (hT v).1
  letI (v : V) := (hT v).2
  letI := (cycTateZeroMulPiEquiv U σ).toEquiv.subsingleton
  letI := (cycTateNegOneMulPiEquiv U σ).toEquiv.subsingleton
  rw [cycHerbrand_eq, Nat.card_unique, Nat.card_unique, Nat.cast_one, div_one]

theorem cycHerbrand_restrictedIdeleRep (hram : ∀ v, v ∉ S → IsUnramifiedPrime K L G v)
    (σ : G) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    HasHerbrandQuotient (cycSubOne ρS σ)
      (cycNorm ρS) ∧
    cycHerbrand ρS σ = (localDegreesProduct (L := L) S : ℚ) := by
  classical
  let e := sIdelesBaseProductEquiv (K := K) (L := L) S
  have he (g : G) (a : Additive (sIdeles (K := L) (T : Set (HeightOneSpectrum (𝓞 L))))) :
      e.toAdditive (ρS g a) =
        Representation.ofMulDistribMulAction G (sIdelesBaseProduct (K := K) (L := L) S) g (e.toAdditive a) :=
    congrArg Additive.ofMul (sIdelesBaseProductEquiv_smul (K := K) (L := L) S g a.toMul)
  let P := sIdelesBaseProduct (K := K) (L := L) S
  let ρP := Representation.ofMulDistribMulAction G P
  have hproduct : cycHerbrand ρP σ = (localDegreesProduct (L := L) S : ℚ) := by
    change cycHerbrand (Representation.ofMulDistribMulAction G
      (sIdelesBaseProduct (K := K) (L := L) S)) σ = _
    rw [cycHerbrand_mulProd, cycHerbrand_mulProd,
      cycHerbrand_integralFactors S hram σ hσ, mul_one, cycHerbrand_mulPi, cycHerbrand_mulPi]
    simp only [localDegreesProduct, Nat.cast_mul, Nat.cast_prod]
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      let w := (nonempty_infinitePlacesAbove (L := L) v).some
      rw [cycHerbrand_infiniteUnitsAbove_eq_degree v w hσ]
      have hv : v.IsUnramifiedIn L ↔ w.val.IsUnramified K :=
        (Iff.of_eq (congrArg (fun u : InfinitePlace K => u.IsUnramifiedIn L)
          (InfinitePlace.LiesOver.comap_eq w.val v).symm)).trans
          InfinitePlace.isUnramifiedIn_comap
      by_cases h : w.val.IsUnramified K
      · rw [InfinitePlace.Completion.finrank_eq_one_of_isUnramified v h, if_pos (hv.mpr h)]
      · rw [InfinitePlace.Completion.finrank_eq_two_of_isRamified v
          (InfinitePlace.isRamified_iff.mpr (InfinitePlace.not_isUnramified_iff.mp h)),
          if_neg (fun hv' => h (hv.mp hv'))]
    · apply Finset.prod_congr rfl
      intro v _
      let w := (nonempty_finitePlacesAbove (L := L) v.val).some
      rw [cycHerbrand_finiteUnitsAbove_eq_degree v.val w hσ,
        finiteCompletion_finrank_eq_ramification_mul_inertia L v.val w.val,
        Ideal.ramificationIdxIn_eq_ramificationIdx v.val.asIdeal w.val.asIdeal G,
        Ideal.inertiaDegIn_eq_inertiaDeg v.val.asIdeal w.val.asIdeal G, Nat.cast_mul]
  have hval : cycHerbrand ρS σ = (localDegreesProduct (L := L) S : ℚ) :=
    (cycHerbrand_congr (ρ := ρS) (ρ' := ρP) e.toAdditive he σ).trans hproduct
  refine ⟨?_, hval⟩
  have hnz : cycHerbrand ρS σ ≠ 0 := by
    rw [hval]
    exact Nat.cast_ne_zero.mpr (localDegreesProduct_ne_zero S)
  rw [cycHerbrand_eq] at hnz
  exact ⟨Nat.finite_of_card_ne_zero fun h => hnz (by rw [h, Nat.cast_zero, zero_div]),
    Nat.finite_of_card_ne_zero fun h => hnz (by rw [h, Nat.cast_zero, div_zero])⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.cycHerbrand_restrictedIdeleRep
