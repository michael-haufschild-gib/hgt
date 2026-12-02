import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousUnitScalarTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! Changing the coefficient ring from the lifted integers to the integers
commutes with pullback that uses the same coefficient homomorphism. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {G H M N : Type} [Group G] [Group H] [CommGroup M] [CommGroup N]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  (φ : G →* Monoid.End M) (ψ : H →* Monoid.End N)
  [IsDiscreteRep (Rep.of (intRepOfMonoidEnd.{0} φ))]
  [IsDiscreteRep (Rep.of (intRepOfMonoidEnd.{0} ψ))]
  [IsDiscreteRep (Rep.of (zRepOfMonoidEnd φ))]
  [IsDiscreteRep (Rep.of (zRepOfMonoidEnd ψ))]

variable (r : H →* G) (hr : Continuous r)
  (f : Rep.res r (Rep.of (intRepOfMonoidEnd.{0} φ)) ⟶ Rep.of (intRepOfMonoidEnd.{0} ψ))
  (fZ : Rep.res r (Rep.of (zRepOfMonoidEnd φ)) ⟶ Rep.of (zRepOfMonoidEnd ψ))

theorem continuousUnitCohomologyScalarAddEquiv_mapAlong
    (hf : ∀ m : Additive M, f.hom m = fZ.hom m) (n : ℕ)
    (x : cohomology (Rep.of (intRepOfMonoidEnd.{0} φ)) n) :
    continuousUnitCohomologyScalarAddEquiv ψ n ((cohomologyMapAlong r hr f n).hom x) =
      (cohomologyMapAlong r hr fZ n).hom (continuousUnitCohomologyScalarAddEquiv φ n x) := by
  let F := ModuleCat.restrictScalars (ULift.ringEquiv (R := ℤ)).symm.toRingHom
  let FC := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let C := cochainsComplex (Rep.of (intRepOfMonoidEnd.{0} φ))
  let D := cochainsComplex (Rep.of (intRepOfMonoidEnd.{0} ψ))
  let p : C ⟶ D := cochainsMapAlong r hr f
  let pZ := cochainsMapAlong r hr fZ
  let eC := continuousUnitCochainScalarIso φ
  let eD := continuousUnitCochainScalarIso ψ
  have hC : FC.map p ≫ eD.hom = eC.hom ≫ pZ := by
    ext i a : 3
    apply Subtype.ext
    funext g
    exact hf (a.1 (r ∘ g))
  have hH := congrArg (fun t => HomologicalComplex.homologyMap t n) hC
  simp only [HomologicalComplex.homologyMap_comp] at hH
  haveI : F.PreservesHomology := inferInstance
  have hF : F.map (HomologicalComplex.homologyMap p n) ≫ ((D.sc n).mapHomologyIso F).inv =
      ((C.sc n).mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap (FC.map p) n :=
    ShortComplex.mapHomologyIso_inv_naturality (F := F)
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) n).map p)
  let iC : F.obj (C.homology n) ⟶ ((FC.obj C).homology n) := ((C.sc n).mapHomologyIso F).inv
  let iD : F.obj (D.homology n) ⟶ ((FC.obj D).homology n) := ((D.sc n).mapHomologyIso F).inv
  have h :
      F.map (HomologicalComplex.homologyMap p n) ≫ (continuousUnitCohomologyScalarIso ψ n).hom =
        (continuousUnitCohomologyScalarIso φ n).hom ≫ HomologicalComplex.homologyMap pZ n := by
    change _ ≫ (iD ≫ HomologicalComplex.homologyMap eD.hom n) =
      (iC ≫ HomologicalComplex.homologyMap eC.hom n) ≫ _
    calc
      _ = (F.map (HomologicalComplex.homologyMap p n) ≫ iD) ≫
          HomologicalComplex.homologyMap eD.hom n := (Category.assoc _ _ _).symm
      _ = (iC ≫ HomologicalComplex.homologyMap (FC.map p) n) ≫
          HomologicalComplex.homologyMap eD.hom n := congrArg (· ≫ _) hF
      _ = iC ≫ (HomologicalComplex.homologyMap (FC.map p) n ≫
          HomologicalComplex.homologyMap eD.hom n) := Category.assoc _ _ _
      _ = iC ≫ (HomologicalComplex.homologyMap eC.hom n ≫
          HomologicalComplex.homologyMap pZ n) := congrArg (iC ≫ ·) hH
      _ = _ := (Category.assoc _ _ _).symm
  exact congrArg (fun t => t.hom x) h

end GroundTheory.ProfCoh
