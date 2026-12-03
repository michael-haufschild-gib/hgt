import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ClassFormationCorestriction

/-! The invariant for the ambient group agrees with the invariant on its
top open subgroup and is preserved by corestriction. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Rep.{u} k G} [IsDiscreteRep A]

theorem isIso_cohomologyRes_top (m : ℕ) :
    IsIso (cohomologyRes A ((⊤ : OpenSubgroup G) : Subgroup G) m) := by
  let T : Subgroup G := ⊤
  let e : T ≃* G := Subgroup.topEquiv
  have he : Continuous e.toMonoidHom := continuous_subtype_val
  have he' : Continuous e.symm.toMonoidHom := continuous_id.subtype_mk _
  change IsIso (cohomologyMapAlong e.toMonoidHom he (𝟙 (Rep.res T.subtype A)) m)
  exact isIso_cohomologyMapAlong_of_mulEquiv e he he' _ Function.bijective_id m

theorem cohomologyRes_top_comp (U : OpenSubgroup G) (m : ℕ) :
    cohomologyRes A ((⊤ : OpenSubgroup G) : Subgroup G) m ≫
      cohomologyResLE A (show (U : Subgroup G) ≤ ⊤ from le_top) m =
      cohomologyRes A (U : Subgroup G) m := by
  rw [cohomologyRes_eq, cohomologyResLE, cohomologyRes_eq, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ rfl (fun _ => rfl) m

namespace ClassFormation

variable [CompactSpace G] (C : ClassFormation A)

def absoluteInv : cohomology A 2 →+ QZ :=
  (C.inv ⊤).comp (cohomologyRes A ((⊤ : OpenSubgroup G) : Subgroup G) 2).hom.toAddMonoidHom

theorem absoluteInv_cohomologyCores (U : OpenSubgroup G) (x : H2Open A U) :
    C.absoluteInv ((cohomologyCores U A 2).hom x) = C.inv U x := by
  let T : OpenSubgroup G := ⊤
  let r := cohomologyRes A (T : Subgroup G) 2
  letI : IsIso r := isIso_cohomologyRes_top 2
  obtain ⟨w, hw⟩ := C.cohomologyResLE_surjective (show U ≤ T from le_top) x
  obtain ⟨z, rfl⟩ := (asIso r).toLinearEquiv.surjective w
  change (cohomologyResLE A (show (U : Subgroup G) ≤ (T : Subgroup G) from le_top) 2).hom
    (r.hom z) = x at hw
  have hres : (cohomologyRes A U 2).hom z = x := by
    have h := congrArg (fun f => f.hom z) (cohomologyRes_top_comp (A := A) U 2)
    exact h.symm.trans hw
  have hcores : (cohomologyCores U A 2).hom x = (U : Subgroup G).index • z := by
    rw [← hres]
    exact congrArg (fun f => f.hom z) (cohomologyRes_comp_cohomologyCores U A 2)
  have hinv := C.inv_res T U le_top (r.hom z)
  rw [hw] at hinv
  change C.inv U x = (U : Subgroup G).relIndex (⊤ : Subgroup G) • C.absoluteInv z at hinv
  rw [Subgroup.relIndex_top_right] at hinv
  rw [hcores, map_nsmul]
  exact hinv.symm

end ClassFormation

end GroundTheory.ProfCoh
