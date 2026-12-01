import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceExact
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceUniversal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceCochains
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCoefficientScalarExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.KInjectiveAugmentationComparison
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! A natural section family lifts to injective resolutions. Exactness
preserves the source augmentation, and the target resolution extends
the map across that quasi-isomorphism. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry CochainComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem phiE_map {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
    {F G : Shv R} (f : F ⟶ G) (A : Sq p) (a : Sec F A.V) :
    Sec.map ((phi p R).map f) ((phiE p F).app A a) =
      (phiE p G).app A (Sec.map f a) := by
  rw [phiE_app, phiE_app, phiSec_map, DS.map_inc, Sec.map_res]

theorem exists_phi_aug {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
    [IsFinite p] (F : Shv R) :
    ∃ ε : sgl ((phi p R).obj F) ⟶ ((phi p R).mapHomologicalComplex (ComplexShape.up ℤ)).obj (res R F),
      QuasiIso ε ∧ sglι ((phi p R).obj F) ≫ ε.f 0 = (phi p R).map (resι R F) := by
  let Φ := phi p R
  let C := ComplexShape.up ℤ
  let M := Φ.mapHomologicalComplex C
  letI : Φ.PreservesHomology := (Φ.exact_tfae.out 1 2).mp (correspondence_map_exact p)
  let e : M.obj (sgl F) ≅ sgl (Φ.obj F) :=
    (HomologicalComplex.singleMapHomologicalComplex Φ C 0).app F
  letI : IsIso e.inv := e.isIso_inv
  letI : QuasiIso e.inv := quasiIso_of_isIso e.inv
  let a : (HomologicalComplex.single (Shv R) C 0).obj F ⟶ res R F := resAug F
  letI : QuasiIso a := inferInstanceAs (QuasiIso (injectiveResolution F).ι')
  have hMa : QuasiIso (M.map a) := HomologicalComplex.quasiIso_map_of_preservesHomology a Φ
  let ε : sgl (Φ.obj F) ⟶ M.obj (res R F) := e.inv ≫ M.map a
  refine ⟨ε, quasiIso_comp e.inv (M.map a) (hφ' := hMa), ?_⟩
  have he : sglι (Φ.obj F) ≫ e.inv.f 0 = Φ.map (sglι F) := by
    change sglι (Φ.obj F) ≫ ((HomologicalComplex.singleMapHomologicalComplex Φ C 0).inv.app F).f 0 =
      Φ.map (sglι F)
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    change (HomologicalComplex.singleObjXSelf C 0 (Φ.obj F)).inv ≫
      (HomologicalComplex.singleObjXSelf C 0 (Φ.obj F)).hom ≫ Φ.map (sglι F) = Φ.map (sglι F)
    exact (HomologicalComplex.singleObjXSelf C 0 (Φ.obj F)).inv_hom_id_assoc _
  have hf : sglι F ≫ (resAug F).f 0 = resι R F := rfl
  calc
    sglι (Φ.obj F) ≫ ε.f 0 =
        sglι (Φ.obj F) ≫ e.inv.f 0 ≫ Φ.map ((resAug F).f 0) := rfl
    _ = Φ.map (sglι F) ≫ Φ.map ((resAug F).f 0) := by
      rw [← Category.assoc, he]
      rfl
    _ = Φ.map (resι R F) := (Φ.map_comp _ _).symm.trans (congrArg Φ.map hf)

theorem exists_resolutionFamily {q : ℕ} {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p]
    {F G : Shv (ZMod q)} (t : Fam0 p F G) :
    ∃ τ : Fam p (res (ZMod q) F) (res (ZMod q) G),
      ∀ A a, (τ.deg 0).app A (Sec.map (resι _ F) a) = Sec.map (resι _ G) (t.app A a) := by
  let Φ := phi p (ZMod q)
  let I := res (ZMod q) F
  let J := res (ZMod q) G
  let M := Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨f, hf, _⟩ := existsUnique_correspondenceHom t
  obtain ⟨ε, hε, hε₀⟩ := exists_phi_aug p F
  letI := hε
  letI : J.IsStrictlyGE 0 :=
    inferInstanceAs ((injectiveResolution G).cochainComplex.IsStrictlyGE 0)
  letI : J.IsKInjective :=
    inferInstanceAs (injectiveResolution G).cochainComplex.IsKInjective
  let g : sgl (Φ.obj F) ⟶ J := (singleFunctor _ 0).map f ≫ resAug G
  obtain ⟨m, hm⟩ := extend_from_single_zero (Φ.obj F) (M.obj I) J ε g
  have h₀ : Φ.map (resι _ F) ≫ m.f 0 = f ≫ resι _ G := by
    have hm₀ : ε.f 0 ≫ m.f 0 = ((singleFunctor _ 0).map f).f 0 ≫ (resAug G).f 0 :=
      congrArg (fun m => m.f 0) hm
    have hnat : sglι (Φ.obj F) ≫ ((singleFunctor (Shv (ZMod q)) 0).map f).f 0 =
        f ≫ sglι G := by
      change sglι (Φ.obj F) ≫ ((HomologicalComplex.single (Shv (ZMod q)) (ComplexShape.up ℤ) 0).map f).f 0 =
        f ≫ sglι G
      rw [HomologicalComplex.single_map_f_self]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (Φ.obj F)).inv_hom_id_assoc _
    calc
      Φ.map (resι _ F) ≫ m.f 0 = (sglι (Φ.obj F) ≫ ε.f 0) ≫ m.f 0 :=
        congrArg (fun z : Φ.obj F ⟶ (M.obj I).X 0 => z ≫ m.f 0) hε₀.symm
      _ = sglι (Φ.obj F) ≫ (ε.f 0 ≫ m.f 0) := Category.assoc _ _ _
      _ = sglι (Φ.obj F) ≫ (((singleFunctor _ 0).map f).f 0 ≫ (resAug G).f 0) :=
        congrArg (fun z => sglι (Φ.obj F) ≫ z) hm₀
      _ = (sglι (Φ.obj F) ≫ ((singleFunctor _ 0).map f).f 0) ≫ (resAug G).f 0 :=
        (Category.assoc _ _ _).symm
      _ = (f ≫ sglι G) ≫ (resAug G).f 0 := congrArg (fun z => z ≫ (resAug G).f 0) hnat
      _ = f ≫ resι _ G := Category.assoc _ _ _
  refine ⟨⟨fun s => ?_, fun A s t a => ?_⟩, fun A a => ?_⟩
  · refine ⟨fun A => ((m.f s).hom.app (Opposite.op A.U)).hom.toAddMonoidHom.comp
      ((phiE p (I.X s)).app A), fun {A B} u a => ?_⟩
    change Sec.res u.g (Sec.map (m.f s) ((phiE p (I.X s)).app B a)) =
      Sec.map (m.f s) ((phiE p (I.X s)).app A (Sec.res u.k a))
    rw [← (phiE p (I.X s)).nat u]
    exact (Sec.map_res (m.f s) u.g _).symm
  · change Sec.map (m.f s ≫ J.d s t) ((phiE p (I.X s)).app A a) =
      Sec.map (m.f t) ((phiE p (I.X t)).app A (Sec.map (I.d s t) a))
    have hc : m.f s ≫ J.d s t = Φ.map (I.d s t) ≫ m.f t := m.comm s t
    rw [hc]
    change Sec.map (m.f t) (Sec.map (Φ.map (I.d s t)) ((phiE p (I.X s)).app A a)) = _
    rw [phiE_map]
  · change Sec.map (m.f 0) ((phiE p (I.X 0)).app A (Sec.map (resι _ F) a)) =
      Sec.map (resι _ G) (t.app A a)
    rw [← phiE_map]
    change Sec.map (Φ.map (resι _ F) ≫ m.f 0) ((phiE p F).app A a) = _
    rw [h₀]
    change Sec.map (resι _ G) (Sec.map f ((phiE p F).app A a)) = _
    rw [hf]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.exists_resolutionFamily
