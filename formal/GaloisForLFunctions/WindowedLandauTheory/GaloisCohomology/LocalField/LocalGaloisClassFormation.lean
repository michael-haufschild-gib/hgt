import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenGaloisSubgroupCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteBrauerInvariantRestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisUnitCohomologyOne

/-! Hilbert 90 and the Brauer invariant on finite fixed fields give the local class formation. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField ValuativeRel

section Formation

variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  [ValuativeRel Ksep] [TopologicalSpace Ksep] [IsValuativeTopology Ksep] [ValuativeExtension K Ksep]

local instance intermediateField_isSepClosure (E : IntermediateField K Ksep) :
    IsSepClosure E Ksep :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E Ksep⟩

noncomputable def localInv (U : OpenSubgroup Gal(Ksep/K)) : H2Open (galUnits.{0} K Ksep) U →+ QZ :=
  (brauerInv (fixedField (U : Subgroup Gal(Ksep/K))) Ksep).comp
    (openCohomologyIso U 2).hom.hom.toAddMonoidHom

theorem localInv_apply (U : OpenSubgroup Gal(Ksep/K)) (x : H2Open (galUnits.{0} K Ksep) U) :
    localInv K Ksep U x =
      brauerInv (fixedField (U : Subgroup Gal(Ksep/K))) Ksep ((openCohomologyIso U 2).hom.hom x) :=
  AddMonoidHom.comp_apply _ _ x

theorem localInv_bijective (U : OpenSubgroup Gal(Ksep/K)) : Function.Bijective (localInv K Ksep U) := by
  have bij {X Y : ModuleCat (ULift.{0} ℤ)} (i : X ≅ Y) : Function.Bijective i.hom.hom :=
    i.toLinearEquiv.bijective
  have he := bij (openCohomologyIso U 2)
  have hB := brauerInv_bijective (fixedField (U : Subgroup Gal(Ksep/K))) Ksep
  constructor
  · intro x y hxy
    exact he.1 (hB.1 (by simpa only [localInv_apply] using hxy))
  · intro z
    obtain ⟨w, hw⟩ := hB.2 z
    obtain ⟨x, hx⟩ := he.2 w
    exact ⟨x, by rw [localInv_apply, hx, hw]⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ksep]
  [TopologicalSpace Ksep] [IsValuativeTopology Ksep] [ValuativeExtension K Ksep] in

theorem isZero_H1_open (U : OpenSubgroup Gal(Ksep/K)) :
    Limits.IsZero (cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) 1) :=
  (isZero_cohomology_one_galUnits (K := fixedField (U : Subgroup Gal(Ksep/K))) (L := Ksep)).of_iso
    (openCohomologyIso U 1)

theorem localInv_res (U V : OpenSubgroup Gal(Ksep/K)) (h : V ≤ U) (x : H2Open (galUnits.{0} K Ksep) U) :
    localInv K Ksep V ((cohomologyResLE (galUnits.{0} K Ksep) (show (V : Subgroup Gal(Ksep/K)) ≤ U from h)
      2).hom x) = (V : Subgroup Gal(Ksep/K)).relIndex U • localInv K Ksep U x := by
  let _ := (IntermediateField.inclusion (fixedField_le_fixedField h)).toRingHom.toAlgebra
  have : IsScalarTower (fixedField (U : Subgroup Gal(Ksep/K))) (fixedField (V : Subgroup Gal(Ksep/K)))
      Ksep := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K (fixedField (U : Subgroup Gal(Ksep/K)))
      (fixedField (V : Subgroup Gal(Ksep/K))) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (fixedField (U : Subgroup Gal(Ksep/K)))
      (fixedField (V : Subgroup Gal(Ksep/K))) := Module.Finite.of_restrictScalars_finite K _ _
  have : ValuativeExtension (fixedField (U : Subgroup Gal(Ksep/K)))
      (fixedField (V : Subgroup Gal(Ksep/K))) :=
    GroundTheory.LocalField.IntermediateField.valuativeExtension_inclusion (fixedField_le_fixedField h)
  have hsq := congrArg (fun φ => φ.hom x) (cohomologyResLE_comp_openCohomologyIso h 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hsq
  rw [localInv_apply, localInv_apply, hsq, ← brauerRes_eq, brauerInv_brauerRes,
    relIndex_eq_finrank h]

noncomputable def localClassFormation : ClassFormation (galUnits.{0} K Ksep) where
  inv := localInv K Ksep
  isZero_H1_open_subgroups := isZero_H1_open K Ksep
  inv_res := localInv_res K Ksep
  inv_bijective := localInv_bijective K Ksep

theorem localClassFormation_inv (U : OpenSubgroup Gal(Ksep/K)) :
    (localClassFormation K Ksep).inv U = localInv K Ksep U := by
  simp only [localClassFormation]

end Formation

section SepClosure

variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]

noncomputable def localClassFormationOfIsSepClosure : ClassFormation (galUnits.{0} K Ksep) :=
  letI := algebraicValuativeRel K Ksep
  letI := algebraicTopology K Ksep
  haveI := algebraicTopology_isValuativeTopology K Ksep
  haveI := algebraicValuativeRel_valuativeExtension K Ksep
  localClassFormation K Ksep

end SepClosure

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.localClassFormationOfIsSepClosure
