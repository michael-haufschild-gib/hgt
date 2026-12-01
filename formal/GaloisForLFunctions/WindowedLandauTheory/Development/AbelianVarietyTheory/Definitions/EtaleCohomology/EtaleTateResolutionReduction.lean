import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleReductionAugmentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateReductionSheaf
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.KInjectiveAugmentationComparison
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Reduction of the Tate twist extends to the chosen injective resolutions.
In degree zero it sends a primitive-root class to its reduced class. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex

namespace GlobalTheory.EtC

private def extShLift {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {F : Shv R} {G : Shv S}
    (f : F ⟶ (sheafCompose Scheme.etaleTopology
      (ModuleCat.restrictScalars.{1,1,1} (uliftHom φ))).obj G) :
    (extSh φ).obj F ⟶ G :=
  let A := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom φ)).whiskerRight Scheme.{0}ᵒᵖ
  let B := sheafificationAdjunction Scheme.etaleTopology (ModuleCat.{1} (ULift.{1} S))
  (B.homEquiv _ _).symm ((A.homEquiv _ _).symm f.hom)

private theorem extShLift_sec {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {F : Shv R} {G : Shv S}
    (f : F ⟶ (sheafCompose Scheme.etaleTopology
      (ModuleCat.restrictScalars.{1,1,1} (uliftHom φ))).obj G) (U : Scheme.{0}) (x : Sec F U) :
    Sec.map (extShLift φ f) (extSh.sec φ F U x) = Sec.map f x := by
  let A := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom φ)).whiskerRight Scheme.{0}ᵒᵖ
  let B := sheafificationAdjunction Scheme.etaleTopology (ModuleCat.{1} (ULift.{1} S))
  let a := (A.homEquiv _ _).symm f.hom
  have hB : toSheafify Scheme.etaleTopology _ ≫ (extShLift φ f).hom = a :=
    (B.homEquiv _ _).apply_symm_apply a
  have hA := (A.homEquiv _ _).apply_symm_apply f.hom
  rw [Adjunction.homEquiv_unit] at hA
  have hb := congrArg (fun d => (d.app (op U)).hom
    ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom φ)).unit.app (F.obj.obj (op U)) x)) hB
  have ha := congrArg (fun d => (d.app (op U)).hom x) hA
  change Sec.map (extShLift φ f) (extSh.sec φ F U x) = (a.app (op U)).hom _ at hb
  change (a.app (op U)).hom
    ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftHom φ)).unit.app (F.obj.obj (op U)) x) =
    Sec.map f x at ha
  exact hb.trans ha

private def semiMapOfExt {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {I : Cx R} {J : Cx S} (m : extCx φ I ⟶ J) : SemiMap I J where
  app U s := ((m.f s).hom.app (op U)).hom.toAddMonoidHom.comp (extSh.sec φ (I.X s) U)
  nat g s x := by
    change Sec.res g (Sec.map (m.f s) (extSh.sec φ (I.X s) _ x)) =
      Sec.map (m.f s) (extSh.sec φ (I.X s) _ (Sec.res g x))
    rw [← Sec.map_res]
    exact congrArg (Sec.map (m.f s)) (extSh.sec_res φ (I.X s) g x)
  comm U s t x := by
    change Sec.map (m.f s ≫ J.d s t) (extSh.sec φ (I.X s) U x) =
      Sec.map (m.f t) (extSh.sec φ (I.X t) U (Sec.map (I.d s t) x))
    have hc := congrArg (fun f => Sec.map f (extSh.sec φ (I.X s) U x)) (m.comm s t)
    exact hc.trans (congrArg (Sec.map (m.f t)) (extSh.sec_map φ (I.d s t) U x))

private theorem extAug_compare_degree_zero {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {F : Shv R} {G : Shv S} (α : (extSh φ).obj F ⟶ G)
    (m : extCx φ (res R F) ⟶ res S G)
    (hm : extAug φ F ≫ m = (singleFunctor (Shv S) 0).map α ≫ resAug G) :
    (extSh φ).map (resι R F) ≫ m.f 0 = α ≫ resι S G := by
  let A := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((extSh φ).obj F)
  have h := congrArg (fun f => HomologicalComplex.Hom.f f 0) hm
  have hl : (extAug φ F ≫ m).f 0 = A.hom ≫ (extSh φ).map (resι R F) ≫ m.f 0 := by
    change (((HomologicalComplex.singleMapHomologicalComplex (extSh φ) (ComplexShape.up ℤ) 0).inv.app F).f 0 ≫
      (extSh φ).map ((resAug F).f 0)) ≫ m.f 0 = _
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self, resι, Functor.map_comp]
    exact Category.assoc _ _ _
  have hr : ((singleFunctor (Shv S) 0).map α ≫ resAug G).f 0 = A.hom ≫ α ≫ resι S G := by
    rw [HomologicalComplex.comp_f, resι]
    change ((HomologicalComplex.single (Shv S) (ComplexShape.up ℤ) 0).map α).f 0 ≫ (resAug G).f 0 = _
    rw [HomologicalComplex.single_map_f_self]
    simp only [resAug, Category.assoc]
    rfl
  rw [hl, hr] at h
  exact (cancel_epi A.hom).mp h

theorem redMap_exists {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q) (i : ℤ) :
    ∃ ρ : SemiMap (res (ZMod Q) (tw Q i)) (res (ZMod q) (tw q i)),
      ∀ (U : Scheme.{0}) (z : Prim Q Γ(U, ⊤)),
        ρ.app U 0 (resGen i z) = resGen i (z.powDivisor hq) := by
  let φ := ZMod.castHom hq (ZMod q)
  let F := tw Q i
  let G := tw q i
  let α : (extSh φ).obj F ⟶ G := extShLift φ (twistReduceSheaf hq i)
  haveI : QuasiIso (extAug φ F) := quasiIso_extAug hq i
  haveI : (res (ZMod q) G).IsStrictlyGE 0 :=
    inferInstanceAs ((injectiveResolution G).cochainComplex.IsStrictlyGE 0)
  haveI (n : ℤ) : Injective ((res (ZMod q) G).X n) :=
    inferInstanceAs (Injective ((injectiveResolution G).cochainComplex.X n))
  haveI : (res (ZMod q) G).IsKInjective :=
    CochainComplex.isKInjective_of_injective (res (ZMod q) G) 0
  obtain ⟨m, hm⟩ := CochainComplex.extend_from_single_zero ((extSh φ).obj F)
    (extCx φ (res (ZMod Q) F)) (res (ZMod q) G) (extAug φ F)
    ((singleFunctor (Shv (ZMod q)) 0).map α ≫ resAug G)
  have h := extAug_compare_degree_zero φ α m hm
  refine ⟨semiMapOfExt φ m, fun U z => ?_⟩
  change Sec.map (m.f 0) (extSh.sec φ _ U (Sec.map (resι (ZMod Q) F) (twGen i z))) =
    Sec.map (resι (ZMod q) G) (twGen i (z.powDivisor hq))
  rw [← extSh.sec_map]
  change Sec.map ((extSh φ).map (resι (ZMod Q) F) ≫ m.f 0) (extSh.sec φ F U (twGen i z)) = _
  rw [h]
  change Sec.map (resι (ZMod q) G) (Sec.map α (extSh.sec φ F U (twGen i z))) = _
  rw [extShLift_sec]
  exact congrArg (fun x : Sec (tw q i) U => Sec.map (resι (ZMod q) G) x)
    (twistReduceSheaf_generator hq i U z)

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.redMap_exists
