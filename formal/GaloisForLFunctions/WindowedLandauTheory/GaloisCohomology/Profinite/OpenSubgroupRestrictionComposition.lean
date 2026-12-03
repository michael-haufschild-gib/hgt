import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ClassFormationInvariants

/-! Restriction along a subgroup inclusion factors through restriction to the nested subgroup. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section ResLE

variable (A : Rep.{u} k G) [IsDiscreteRep A]

@[reassoc]
theorem cohomologyResLE_comp {U V W : Subgroup G} (hVU : V ≤ U) (hWV : W ≤ V) (n : ℕ) :
    cohomologyResLE A hVU n ≫ cohomologyResLE A hWV n = cohomologyResLE A (hWV.trans hVU) n := by
  rw [cohomologyResLE, cohomologyResLE, cohomologyResLE, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ rfl (fun _ => rfl) n

end ResLE

section SubgroupOf

variable {U V : Subgroup G} (h : V ≤ U)

omit [IsTopologicalGroup G] in

theorem continuous_subgroupOfEquivOfLe : Continuous (Subgroup.subgroupOfEquivOfLe h).toMonoidHom :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [IsTopologicalGroup G] in

theorem continuous_subgroupOfEquivOfLe_symm :
    Continuous (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

variable (A : Rep.{u} k G)

def resSubgroupOfHom :
    Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A)) ⟶ Rep.res V.subtype A :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

variable [IsDiscreteRep A]

instance isDiscreteRep_res_subgroupOf :
    IsDiscreteRep (Rep.res (V.subgroupOf U).subtype (Rep.res U.subtype A)) := by
  letI : IsDiscreteRep (Rep.res U.subtype A) := isDiscreteRep_res_subtype A U
  exact isDiscreteRep_res_subtype (Rep.res U.subtype A) (V.subgroupOf U)

theorem cohomologyResLE_eq_cohomologyRes_comp (n : ℕ) :
    cohomologyResLE A h n = cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n := by
  rw [cohomologyRes, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (by ext; rfl) (fun _ => rfl) n

instance isIso_cohomologyMapAlong_resSubgroupOfHom (n : ℕ) :
    IsIso (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n) :=
  isIso_cohomologyMapAlong_of_mulEquiv (Subgroup.subgroupOfEquivOfLe h).symm
    (continuous_subgroupOfEquivOfLe_symm h) (continuous_subgroupOfEquivOfLe h) (resSubgroupOfHom h A)
    (show Function.Bijective (id : A → A) from Function.bijective_id) n

theorem cohomologyResLE_apply_eq_zero_iff (n : ℕ) (x : cohomology (Rep.res U.subtype A) n) :
    (cohomologyResLE A h n).hom x = 0 ↔
      (cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n).hom x = 0 := by
  rw [cohomologyResLE_eq_cohomologyRes_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hinj : Function.Injective (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
      (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact ⟨fun hx => hinj (by rw [hx, map_zero]), fun hx => by rw [hx, map_zero]⟩

end SubgroupOf

namespace PreClassFormation

variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)

theorem resLE_eq_zero_iff {U V : OpenSubgroup G} (h : V ≤ U) (hV : Function.Injective (F.inv V))
    (x : H2Open C U) :
    (cohomologyResLE C (show (V : Subgroup G) ≤ U from h) 2).hom x = 0 ↔
      (V : Subgroup G).relIndex U • F.inv U x = 0 := by
  rw [← F.inv_res U V h x]
  exact ⟨fun hx => by rw [hx, map_zero], fun hx => hV (by rw [hx, map_zero])⟩

end PreClassFormation

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyResLE_comp
#print axioms GroundTheory.ProfCoh.cohomologyResLE_apply_eq_zero_iff
