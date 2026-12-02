import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleGaloisActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.SUnitHerbrandDegreeProduct
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicPeriodicOperators
import GaloisForLFunctions.RHTower.Artin.TheHerbrandIndicesOfAPermutationModule

/-! Transporting the S-unit norm index through diagonal ideles computes
the Herbrand quotient of the first term in the restricted idele sequence. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GaloisForLFunctions
open GroundTheory.Global GroundTheory.GroupCoh

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "Γ" => Gal(L/K)
local instance : CommGroup Γ := IsCyclic.commGroup
attribute [local instance] primeMulAction infinitePlaceMulAction

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "T" => primesAbove K L Γ S
local notation "U" => Subgroup.comap (diagonal L) (sIdeles (T : Set (HeightOneSpectrum (𝓞 L))))

local instance : Fintype T := Fintype.ofFinite _
local instance : MulDistribMulAction Γ U := sUnitsGaloisAction T

abbrev restrictedSUnitRep := Representation.ofMulDistribMulAction Γ U

theorem cycHerbrand_restrictedSUnitRep (hram : ∀ v, v ∉ S → IsUnramifiedPrime K L Γ v)
    (hcl : PrincipalOutside K (S : Set (HeightOneSpectrum (𝓞 K))))
    (σ : Γ) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    HasHerbrandQuotient (cycSubOne (restrictedSUnitRep (L := L) S) σ)
      (cycNorm (restrictedSUnitRep (L := L) S)) ∧
    cycHerbrand (restrictedSUnitRep (L := L) S) σ =
      (localDegreesProduct (L := L) S : ℚ) / Module.finrank K L := by
  let ρ := restrictedSUnitRep (L := L) S
  let i : Additive U →+ Additive Lˣ := (Subgroup.subtype U).toAdditive
  have hi : Function.Injective i := (Subgroup.subtype_injective U)
  have hirange : i.range = sUnits L Γ T := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ w hw
      change ordAt L w (Additive.ofMul y.toMul.val) = 0
      rw [← ord_diagonal_eq_ordAt]
      exact y.toMul.2 w hw
    · intro hx
      refine ⟨Additive.ofMul ⟨x.toMul, fun w hw => ?_⟩, rfl⟩
      rw [ord_diagonal_eq_ordAt]
      exact hx w hw
  have hDiff (u : Additive U) : i (cycSubOne ρ σ u) = actionDiff (fieldUnitsRep L Γ) σ (i u) := by
    rw [cycSubOne_apply, actionDiff_apply, map_sub]
    rfl
  have hNorm (u : Additive U) : i (cycNorm ρ u) = actionNorm (fieldUnitsRep L Γ) (i u) := by
    rw [cycNorm_apply, actionNorm_apply, map_sum]
    rfl
  have h0 : Nat.card (CycTateZero ρ σ) =
      herbrandSubIndex (actionDiff (fieldUnitsRep L Γ) σ) (actionNorm (fieldUnitsRep L Γ))
        (sUnits L Γ T) := by
    change herbrandIndex (cycSubOne ρ σ) (cycNorm ρ) = _
    rw [herbrandIndex_eq_herbrandSubIndex_range i hi hDiff hNorm, hirange]
  have h1 : Nat.card (CycTateNegOne ρ σ) =
      herbrandSubIndex (actionNorm (fieldUnitsRep L Γ)) (actionDiff (fieldUnitsRep L Γ) σ)
        (sUnits L Γ T) := by
    change herbrandIndex (cycNorm ρ) (cycSubOne ρ σ) = _
    rw [herbrandIndex_eq_herbrandSubIndex_range i hi hNorm hDiff, hirange]
  letI : FaithfulSMul Γ L := IsGaloisGroup.faithful K
  have hD := invariantDivisorsDescend_primesAbove (G := Gal(L/K)) S hram hcl
  have hne : Nat.card (CycTateZero ρ σ) ≠ 0 := by
    rw [h0]
    exact herbrandSubIndex_actionDiff_sUnits_ne_zero hD hσ
  have hc1 : Nat.card (CycTateNegOne ρ σ) = 1 :=
    h1.trans (herbrandSubIndex_actionNorm_sUnits_eq_one hD hσ)
  refine ⟨⟨Nat.finite_of_card_ne_zero hne,
    Nat.finite_of_card_ne_zero (fun h => Nat.zero_ne_one (h.symm.trans hc1))⟩, ?_⟩
  have h := (card_mul_herbrandSubIndex_sUnits_eq hD hσ).trans
    (product_stabilizers_eq_localDegreesProduct (L := L) S)
  rw [← h0, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at h
  change cycHerbrand ρ σ = _
  rw [cycHerbrand_eq, hc1, Nat.cast_one, div_one]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne')).2
  exact_mod_cast (mul_comm _ _).trans h

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.cycHerbrand_restrictedSUnitRep
