import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCorestriction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenSubgroupRestrictionComposition

/-! Corestriction on nested open subgroups preserves the invariant of a
class formation. In degree two, divisibility makes restriction surjective. -/

namespace QZ

theorem exists_nsmul_eq {n : ℕ} (hn : n ≠ 0) (x : QZ) : ∃ y : QZ, n • y = x := by
  obtain ⟨q, rfl⟩ := mk_surjective x
  refine ⟨mk (q / n), ?_⟩
  rw [← mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

end QZ

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

abbrev openSubgroupOf (U V : OpenSubgroup G) : OpenSubgroup (U : Subgroup G) where
  toSubgroup := (V : Subgroup G).subgroupOf U
  isOpen' := V.isOpen.preimage continuous_subtype_val

variable (A : Rep.{u} k G) [IsDiscreteRep A] {U V : OpenSubgroup G} (h : V ≤ U)

noncomputable def cohomologyCoresLE (n : ℕ) :
    cohomology (Rep.res (V : Subgroup G).subtype A) n ⟶
      cohomology (Rep.res (U : Subgroup G).subtype A) n :=
  let j : (V : Subgroup G) ≤ U := h
  inv (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe j).symm.toMonoidHom
    (continuous_subgroupOfEquivOfLe_symm j) (resSubgroupOfHom j A) n) ≫
    cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype A) n

theorem cohomologyResLE_comp_cohomologyCoresLE (n : ℕ) :
    cohomologyResLE A (show (V : Subgroup G) ≤ U from h) n ≫ cohomologyCoresLE A h n =
      (V : Subgroup G).relIndex U • 𝟙 _ := by
  rw [cohomologyResLE_eq_cohomologyRes_comp, cohomologyCoresLE, Category.assoc,
    IsIso.hom_inv_id_assoc]
  exact cohomologyRes_comp_cohomologyCores (openSubgroupOf U V)
    (Rep.res (U : Subgroup G).subtype A) n

namespace ClassFormation

variable {A} (F : ClassFormation A)

include F in
theorem cohomologyResLE_surjective :
    Function.Surjective (cohomologyResLE A (show (V : Subgroup G) ≤ U from h) 2).hom := by
  intro x
  let W := openSubgroupOf U V
  have hi : (W : Subgroup (U : Subgroup G)).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨q, hq⟩ := QZ.exists_nsmul_eq hi (F.inv V x)
  obtain ⟨y, hy⟩ := (F.inv_bijective U).2 q
  refine ⟨y, (F.inv_bijective V).1 ?_⟩
  rw [F.inv_res U V h y, hy]
  exact hq

/-- Corestriction induces the identity under the rational-circle invariants. -/
theorem inv_cohomologyCoresLE (x : H2Open A V) :
    F.inv U ((cohomologyCoresLE A h 2).hom x) = F.inv V x := by
  obtain ⟨y, rfl⟩ := F.cohomologyResLE_surjective h x
  have he := congrArg (fun f => f.hom y) (cohomologyResLE_comp_cohomologyCoresLE A h 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply] at he
  rw [he, F.inv_res U V h y, map_nsmul]

end ClassFormation

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.ClassFormation.inv_cohomologyCoresLE
