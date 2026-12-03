import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCarryBockstein
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerBocksteinCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenGaloisSubgroupCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteBrauerCocycleInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeUnitCarryCocycles

/-! The unit image of a Kummer cup on an open subgroup is the inflated carry
from any finite layer on which its residue character is defined. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField GaloisForLFunctions.HTGeometry.ABHN

attribute [local instance 2000] Rep.hV2

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {n : ℕ} (U : OpenSubgroup Gal(Ω/K))

local notation "H" => (U : Subgroup Gal(Ω/K))
local notation "F" => fixedField H

/-- Regard a unit of the fixed field as an invariant under the open subgroup. -/
noncomputable def openKummerUnitInvariant (a : Fˣ) :
    (Rep.res (H).subtype (galUnits.{0} K Ω)).ρ.invariants :=
  (invariantsGalUnitsAddEquiv H).symm (Additive.ofMul a)

private theorem openKummerCarry_cocyclesMapAlong [NeZero n]
    (z : cocycles (zmodRep.{0} H n) 1) (a : Fˣ)
    (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (c : Additive Gal(E/F) →+ ZMod n)
    (hc : ∀ σ : Gal(Ω/F),
      c (Additive.ofMul (AlgEquiv.restrictNormalHom E σ)) = zmodCocycleHom z (galFixedFieldEquivOpen U σ))
    (w : cocycles (Rep.res (H).subtype (galUnits.{0} K Ω)) 2)
    (w' : cocycles (galUnits.{0} F Ω) 2)
    (hwc : ∀ g h : H, cochainOf _ (cocycleι _ 2 w) ![g, h] =
      (cyclicCarry n (zmodCocycleHom z g) (zmodCocycleHom z h) : ℤ) •
        ((openKummerUnitInvariant U a).val : Rep.res (H).subtype (galUnits.{0} K Ω)))
    (hwc' : ∀ s : Fin 2 → Gal(Ω/F), cochainOf _ (cocycleι _ 2 w') s =
      (unitsRestrictHom E).hom (carryUnitsCocycle c a
        (AlgEquiv.restrictNormalHom E (s 0), AlgEquiv.restrictNormalHom E (s 1)))) :
    cocyclesMapAlong (galFixedFieldEquivOpen U).toMonoidHom (continuous_galFixedFieldEquivOpen U)
      (galUnitsOpenHom U) 2 w = w' := by
  let A : Rep.{0} (ULift.{0} ℤ) H := Rep.res (H).subtype (galUnits.{0} K Ω)
  let v : A.ρ.invariants := openKummerUnitInvariant U a
  apply cocycleι_injective
  apply cochainOf_injective
  rw [cochainOf_cocycleι_cocyclesMapAlong]
  funext s
  rw [hwc']
  let g := galFixedFieldEquivOpen U (s 0)
  let h := galFixedFieldEquivOpen U (s 1)
  have hs : (fun i => galFixedFieldEquivOpen U (s i)) = ![g, h] := by
    funext i
    fin_cases i <;> rfl
  change (galUnitsOpenHom U).hom (cochainOf A (cocycleι A 2 w)
    (fun i => galFixedFieldEquivOpen U (s i))) = _
  rw [hs, hwc]
  change (cyclicCarry n (zmodCocycleHom z g) (zmodCocycleHom z h) : ℤ) • (v : A) =
    (unitsRestrictHom E).hom (carryUnitsCocycle c a
      (AlgEquiv.restrictNormalHom E (s 0), AlgEquiv.restrictNormalHom E (s 1)))
  rw [natCast_zsmul]
  change _ = (unitsRestrictHom E).hom
    (cyclicCarry n (c (Additive.ofMul (AlgEquiv.restrictNormalHom E (s 0))))
      (c (Additive.ofMul (AlgEquiv.restrictNormalHom E (s 1)))) •
        Additive.ofMul (Units.map (algebraMap F E : F →* E) a))
  rw [hc, hc, map_nsmul]
  rfl

private theorem openCohomologyIso_bocksteinCup_eq_carry
    (hn : n ≠ 0) [NeZero n] (z : cocycles (zmodRep.{0} H n) 1) (a : Fˣ)
    (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (c : Additive Gal(E/F) →+ ZMod n)
    (hc : ∀ σ : Gal(Ω/F),
      c (Additive.ofMul (AlgEquiv.restrictNormalHom E σ)) = zmodCocycleHom z (galFixedFieldEquivOpen U σ)) :
    (openCohomologyIso U 2).hom
      (cupPairing (intMulPairing H (Rep.res (H).subtype (galUnits.{0} K Ω)))
        (rfl : 2 + 0 = 2)
        ((δ (bockSeq_shortExact H n hn) 1 2 rfl).hom (cohomologyπ _ 1 z))
        ((H0Iso _).inv.hom (openKummerUnitInvariant U a))) =
      (brauerInflation E).hom (H2π _ (carryUnitsCocycle c a)) := by
  let A : Rep.{0} (ULift.{0} ℤ) H := Rep.res (H).subtype (galUnits.{0} K Ω)
  letI : IsDiscreteRep A := isDiscreteRep_res_openSubgroup_galUnits U
  let v : A.ρ.invariants := openKummerUnitInvariant U a
  have hcoc := @exists_cocycle_cupPairing_δ_bockSeq H (inferInstanceAs (Group H))
    (inferInstanceAs (TopologicalSpace H)) (inferInstanceAs (IsTopologicalGroup H))
    n hn A (inferInstanceAs (IsDiscreteRep A)) z v
  obtain ⟨w, hw, hwc⟩ := hcoc
  letI : IsSepClosure F Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K F Ω⟩
  obtain ⟨w', hw', hwc'⟩ := exists_cocycle_brauerInflation E (carryUnitsCocycle c a)
  have hC := openKummerCarry_cocyclesMapAlong U z a E c hc w w' hwc hwc'
  calc
    _ = (openCohomologyIso U 2).hom (cohomologyπ A 2 w) :=
      congrArg (openCohomologyIso U 2).hom hw.symm
    _ = cohomologyπ (galUnits.{0} F Ω) 2 w' := by
      rw [openCohomologyIso_hom, cohomologyMapAlong_cohomologyπ, hC]
    _ = _ := hw'.symm

theorem openCohomologyIso_kummerCup_eq_carry
    (hn : (n : K) ≠ 0) [NeZero n] (z : cocycles (zmodRep.{0} H n) 1) (a : Fˣ)
    (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (c : Additive Gal(E/F) →+ ZMod n)
    (hc : ∀ σ : Gal(Ω/F),
      c (Additive.ofMul (AlgEquiv.restrictNormalHom E σ)) = zmodCocycleHom z (galFixedFieldEquivOpen U σ)) :
    (openCohomologyIso U 2).hom
        ((cohomologyMap (kummerSequenceRes (K := K) n H).f 2).hom
          (cupPairing (zmodMulPairing n (Rep.res (H).subtype (galRootsOfUnity.{0} K Ω n))
            (nsmul_res_galRootsOfUnity_eq_zero hn H)) (rfl : 1 + 1 = 2) (cohomologyπ _ 1 z)
            ((δ (kummerSequenceRes_shortExact n H hn) 0 1 rfl).hom
              ((H0Iso _).inv.hom (openKummerUnitInvariant U a))))) =
      (brauerInflation E).hom (H2π _ (carryUnitsCocycle c a)) := by
  rw [cohomologyMap_cupPairing_zmodMul_δ hn]
  exact openCohomologyIso_bocksteinCup_eq_carry U (ne_zero_of_natCast_ne_zero' hn) z a E c hc

end GroundTheory.ProfCoh
