import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCohomologyRepresentatives
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FilteredHomology

/-! Finite cochain inflation is compatible with refinement, and vanishing is detected at a refinement. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] (A : Rep.{u} k G)

noncomputable def invariantsInclusion {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    Rep.res (quotientMapOfLE h) (A.quotientToInvariants (U : Subgroup G)) ⟶
      A.quotientToInvariants (V : Subgroup G) :=
  Rep.ofHom ⟨Submodule.inclusion (fun _ hx s => hx ⟨s, h s.2⟩),
    fun g => QuotientGroup.induction_on g fun _ => LinearMap.ext fun _ => rfl⟩

@[simp]
theorem invariantsInclusion_hom_apply {U V : OpenNormalSubgroup G} (h : V ≤ U)
    (x : Representation.invariants (A.ρ.comp (U : Subgroup G).subtype)) :
    ((invariantsInclusion A h).hom x : A) = x :=
  rfl

noncomputable abbrev transitionCochains {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    inhomogeneousCochains (A.quotientToInvariants (U : Subgroup G)) ⟶
      inhomogeneousCochains (A.quotientToInvariants (V : Subgroup G)) :=
  groupCohomology.cochainsMap (quotientMapOfLE h) (invariantsInclusion A h)

noncomputable def transition {U V : OpenNormalSubgroup G} (h : V ≤ U) (n : ℕ) :
    groupCohomology (A.quotientToInvariants (U : Subgroup G)) n ⟶
      groupCohomology (A.quotientToInvariants (V : Subgroup G)) n :=
  groupCohomology.map (quotientMapOfLE h) (invariantsInclusion A h) n

variable [IsTopologicalGroup G] [IsDiscreteRep A]

theorem transitionCochains_comp_inflationCochains {U V : OpenNormalSubgroup G} (h : V ≤ U) :
    transitionCochains A h ≫ inflationCochains A V = inflationCochains A U := by
  ext n : 1
  rw [← cancel_mono ((cochainsComplexι A).f n), HomologicalComplex.comp_f, Category.assoc]
  ext x : 2
  rfl

theorem transition_comp_inflation {U V : OpenNormalSubgroup G} (h : V ≤ U) (n : ℕ) :
    transition A h n ≫ inflation A V n = inflation A U n := by
  unfold transition inflation
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [transitionCochains_comp_inflationCochains]

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- A coboundary of an inflated finite cocycle is already a coboundary at a finite refinement. -/
theorem exists_transition_eq_zero (n : ℕ) (U : OpenNormalSubgroup G)
    (y : groupCohomology (A.quotientToInvariants (U : Subgroup G)) n)
    (hy : (inflation A U n).hom y = 0) :
    ∃ (V : OpenNormalSubgroup G) (h : V ≤ U), (transition A h n).hom y = 0 := by
  let C := inhomogeneousCochains (A.quotientToInvariants (U : Subgroup G))
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance y
  change (HomologicalComplex.homologyMap (inflationCochains A U) n).hom
    ((C.homologyπ n).hom z) = 0 at hy
  rw [homologyMap_homologyπ_apply, homologyπ_eq_zero_iff, iCycles_cyclesMap_apply] at hy
  obtain ⟨w, hw⟩ := hy
  let m := (ComplexShape.up ℕ).prev n
  obtain ⟨W, b, hb⟩ := exists_inflationCochains_f_eq A m w
  let V := U ⊓ W
  have hU : V ≤ U := inf_le_left
  have hW : V ≤ W := inf_le_right
  have hcomp (T : OpenNormalSubgroup G) (h : V ≤ T) (i : ℕ)
      (v : (inhomogeneousCochains (A.quotientToInvariants (T : Subgroup G))).X i) :
      ((inflationCochains A V).f i).hom (((transitionCochains A h).f i).hom v) =
        ((inflationCochains A T).f i).hom v :=
    congrArg (fun η => (η.f i).hom v) (transitionCochains_comp_inflationCochains A h)
  refine ⟨V, hU, ?_⟩
  change (HomologicalComplex.homologyMap (transitionCochains A hU) n).hom
    ((C.homologyπ n).hom z) = 0
  rw [homologyMap_homologyπ_apply, homologyπ_eq_zero_iff, iCycles_cyclesMap_apply]
  refine ⟨((transitionCochains A hW).f m).hom b, ?_⟩
  apply inflationCochains_f_injective A V n
  rw [hom_f_d_apply, hcomp W hW m, hb, hcomp U hU n]
  exact hw

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_transition_eq_zero
