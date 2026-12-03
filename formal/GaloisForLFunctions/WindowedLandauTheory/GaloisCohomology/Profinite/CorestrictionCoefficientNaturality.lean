import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ClassFormationCorestriction

/-! The coinduction trace commutes with equivariant coefficient maps.
Transport through Shapiro gives the same naturality for corestriction. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

private theorem coindTrace_naturality (U : OpenSubgroup G) {A B : Rep.{u} k G}
    (f : A ⟶ B) :
    Rep.coindMap (U : Subgroup G).subtype ((Rep.resFunctor (U : Subgroup G).subtype).map f) ≫
        coindTrace (U : Subgroup G) B =
      coindTrace (U : Subgroup G) A ≫ f := by
  ext z
  change (coindTrace (U : Subgroup G) B).hom
      ((Rep.coindMap (U : Subgroup G).subtype ((Rep.resFunctor (U : Subgroup G).subtype).map f)).hom z) =
    f.hom ((coindTrace (U : Subgroup G) A).hom z)
  rw [coindTrace_hom_apply, coindTrace_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction c using QuotientGroup.induction_on with
  | H g =>
    rw [coindTraceTerm_apply, coindTraceTerm_apply]
    exact (Rep.hom_comm_apply f g (z.1 g⁻¹)).symm

theorem cohomologyCores_naturality (U : OpenSubgroup G) {A B : Rep.{u} k G}
    [IsDiscreteRep A] [IsDiscreteRep B] (f : A ⟶ B) (n : ℕ) :
    cohomologyCores U A n ≫ cohomologyMap f n =
      cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map f) n ≫ cohomologyCores U B n := by
  rw [cohomologyCores, cohomologyCores, Category.assoc, ← cohomologyMap_comp,
    ← coindTrace_naturality, cohomologyMap_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, shapiroMap_naturality]

theorem cohomologyCoresLE_naturality {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (f : A ⟶ B) {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyCoresLE A h n ≫ cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map f) n =
      cohomologyMap ((Rep.resFunctor (V : Subgroup G).subtype).map f) n ≫
        cohomologyCoresLE B h n := by
  let W := openSubgroupOf U V
  let fU := (Rep.resFunctor (U : Subgroup G).subtype).map f
  let fV := (Rep.resFunctor (V : Subgroup G).subtype).map f
  let fW := (Rep.resFunctor (W : Subgroup (U : Subgroup G)).subtype).map fU
  let j : (V : Subgroup G) ≤ U := h
  let g := (Subgroup.subgroupOfEquivOfLe j).symm.toMonoidHom
  let eA := cohomologyMapAlong g (continuous_subgroupOfEquivOfLe_symm j) (resSubgroupOfHom j A) n
  let eB := cohomologyMapAlong g (continuous_subgroupOfEquivOfLe_symm j) (resSubgroupOfHom j B) n
  have hs : cohomologyMap fW n ≫ eB = eA ≫ cohomologyMap fV n := by
    dsimp only [eA, eB]
    rw [← cohomologyMapAlong_identity_hom, ← cohomologyMapAlong_identity_hom,
      ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_congr _ _ _ _ (MonoidHom.ext fun _ => rfl) (fun _ => rfl) n
  have hs' : inv eA ≫ cohomologyMap fW n = cohomologyMap fV n ≫ inv eB := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact hs
  change (inv eA ≫ cohomologyCores W _ n) ≫ cohomologyMap fU n =
    cohomologyMap fV n ≫ (inv eB ≫ cohomologyCores W _ n)
  rw [Category.assoc, cohomologyCores_naturality, ← Category.assoc, hs', Category.assoc]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyCoresLE_naturality
