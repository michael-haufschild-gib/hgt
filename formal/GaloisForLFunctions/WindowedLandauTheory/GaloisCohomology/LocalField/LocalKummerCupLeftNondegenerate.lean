import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenKummerCupCarry
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FaithfulFiniteResidueCharacter
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCharacterNormKernel
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisBrauerInflationInjective
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclicNormIndex

/-! A residue character orthogonal to all Kummer classes must be trivial.
Otherwise its cyclic fixed field has a proper norm subgroup. -/

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField groupCohomology GroundTheory.LocalField

attribute [local instance 2000] Rep.hV2

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] {n : ℕ}
  (U : OpenSubgroup Gal(Ω/K))

local notation "H" => (U : Subgroup Gal(Ω/K))
local notation "F" => fixedField H

theorem eq_zero_of_forall_openKummerCup_eq_zero_left (hn : (n : K) ≠ 0)
    (x : cohomology (zmodRep.{0} H n) 1)
    (h : ∀ y : cohomology (Rep.res (H).subtype (galRootsOfUnity.{0} K Ω n)) 1,
      cupPairing (zmodMulPairing n (Rep.res (H).subtype (galRootsOfUnity.{0} K Ω n))
        (nsmul_res_galRootsOfUnity_eq_zero hn H)) (rfl : 1 + 1 = 2) x y = 0) :
    x = 0 := by
  letI : NeZero n := ⟨ne_zero_of_natCast_ne_zero' hn⟩
  letI : FiniteDimensional K F := finiteDimensional_fixedField_openSubgroup U
  letI : IsSepClosure F Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K F Ω⟩
  letI : ValuativeRel F := (finiteExtensionStructure K F).rel
  letI : TopologicalSpace F := (finiteExtensionStructure K F).top
  letI : IsNonarchimedeanLocalField F := finiteExtensionStructure_isNonarchimedeanLocalField K F
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 1 x
  let e := galFixedFieldEquivOpen U
  let ψ : Gal(Ω/F) →* Multiplicative (ZMod n) :=
    { toFun := fun σ => Multiplicative.ofAdd (zmodCocycleHom z (e σ))
      map_one' := by
        have hz := zmodCocycleHom_mul z 1 1
        rw [one_mul] at hz
        have hzero := add_right_cancel ((zero_add (zmodCocycleHom z 1)).trans hz)
        rw [map_one, ← hzero]
        rfl
      map_mul' := fun σ τ => by rw [map_mul, zmodCocycleHom_mul]; rfl }
  have hopen : IsOpen (ψ.ker : Set Gal(Ω/F)) :=
    ((isLocallyConstant_zmodCocycleHom z).comp_continuous
      (continuous_galFixedFieldEquivOpen U)) ({0} : Set (ZMod n))
  obtain ⟨E, c, hci, hc⟩ := exists_faithful_finite_residue_character ψ hopen
  let L := E.toIntermediateField
  letI : IsCyclic Gal(L/F) := isCyclic_of_injective c.toMultiplicative hci
  letI : ValuativeRel L := (finiteExtensionStructure F L).rel
  letI : TopologicalSpace L := (finiteExtensionStructure F L).top
  letI : IsNonarchimedeanLocalField L := finiteExtensionStructure_isNonarchimedeanLocalField F L
  letI : ValuativeExtension F L := finiteExtensionStructure_valuativeExtension F L
  let χ := (QZ.zmodToQZ n).comp c
  have hinj : Function.Injective χ := (QZ.zmodToQZ_injective n).comp hci
  have hnorm (a : Fˣ) : a ∈ (normUnits F L).range := by
    apply (relativeCharacterUnitCup_eq_zero_iff_norm_of_faithful F L χ hinj a).1
    change relativeCharacterUnitCup F L ((QZ.zmodToQZ n).comp c) (Additive.ofMul a) = 0
    rw [relativeCharacterUnitCup_zmod]
    apply (brauerInflation_injective L).eq_iff.1
    rw [← openCohomologyIso_kummerCup_eq_carry U hn z a L c hc]
    rw [h]
    change (openCohomologyIso U 2).hom.hom
      ((cohomologyMap (kummerSequenceRes (K := K) n H).f 2).hom 0) =
        (brauerInflation L).hom 0
    simp only [map_zero]
    exact (openCohomologyIso U 2).hom.hom.map_zero
  have hall : (normUnits F L).range = ⊤ := eq_top_iff.2 fun a _ => hnorm a
  have hdeg := natCard_units_quotient_range_normUnits (K := F) (L := L)
  change (normUnits F L).range.index = Module.finrank F L at hdeg
  rw [hall, Subgroup.index_top] at hdeg
  have hcard : Nat.card Gal(L/F) = 1 := (IsGalois.card_aut_eq_finrank F L).trans hdeg.symm
  letI := (Nat.card_eq_one_iff_unique.mp hcard).1
  rw [cohomologyπ_one_eq_zero_iff_of_trivial _ (fun _ _ => rfl)]
  intro g
  obtain ⟨σ, rfl⟩ := e.surjective g
  have hz : zmodCocycleHom z (e σ) = 0 := by
    change (ψ σ).toAdd = 0
    rw [← hc σ, Subsingleton.elim (AlgEquiv.restrictNormalHom L σ) 1]
    exact c.map_zero
  exact ULift.ext _ _ hz

end GroundTheory.ProfCoh

