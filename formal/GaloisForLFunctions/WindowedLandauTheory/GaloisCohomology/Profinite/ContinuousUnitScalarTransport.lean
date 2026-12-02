import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyFunctoriality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CoeGalRootsOfUnityHomApply
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Restricting the lifted integers to the integers identifies the
continuous cochain complexes of the two unit representations. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {G M : Type} [Group G] [CommGroup M] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* Monoid.End M)
  [IsDiscreteRep (Rep.of (intRepOfMonoidEnd.{0} φ))]
  [IsDiscreteRep (Rep.of (zRepOfMonoidEnd φ))]

private noncomputable abbrev intScalars : ModuleCat (ULift.{0} ℤ) ⥤ ModuleCat ℤ :=
  ModuleCat.restrictScalars (ULift.ringEquiv (R := ℤ)).symm.toRingHom

noncomputable def continuousUnitCochainScalarIso :
    ((intScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (cochainsComplex (Rep.of (intRepOfMonoidEnd.{0} φ)))) ≅
      cochainsComplex (Rep.of (zRepOfMonoidEnd φ)) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) (fun i j hij => ?_)
  · exact LinearEquiv.toModuleIso (LinearEquiv.refl _ _)
  · subst hij
    ext x : 2
    apply Subtype.ext
    funext g
    simp only [Functor.mapHomologicalComplex_obj_d, cochainsComplex_d]
    change (inhomogeneousCochains.d (Rep.of (zRepOfMonoidEnd φ)) i).hom x.1 g =
      (inhomogeneousCochains.d (Rep.of (intRepOfMonoidEnd.{0} φ)) i).hom x.1 g
    simp only [inhomogeneousCochains.d_hom_apply, zRepOfMonoidEnd_apply,
      intRepOfMonoidEnd_apply]
    congr 1

noncomputable def continuousUnitCohomologyScalarIso (n : ℕ) :
    intScalars.obj (cohomology (Rep.of (intRepOfMonoidEnd.{0} φ)) n) ≅
      cohomology (Rep.of (zRepOfMonoidEnd φ)) n := by
  let C := cochainsComplex (Rep.of (intRepOfMonoidEnd.{0} φ))
  haveI : intScalars.PreservesHomology := inferInstance
  refine ((C.sc n).mapHomologyIso intScalars).symm ≪≫ ?_
  exact HomologicalComplex.homologyMapIso (continuousUnitCochainScalarIso φ) n

noncomputable def continuousUnitCohomologyScalarAddEquiv (n : ℕ) :
    cohomology (Rep.of (intRepOfMonoidEnd.{0} φ)) n ≃+
      cohomology (Rep.of (zRepOfMonoidEnd φ)) n :=
  (continuousUnitCohomologyScalarIso φ n).toLinearEquiv.toAddEquiv

end GroundTheory.ProfCoh
