import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleReductionAugmentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.KInjectiveAugmentationComparison

/-! Restricting coefficients preserves local liftability of sections,
so it preserves the exactness of sheaf complexes. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex

namespace GlobalTheory.EtC

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def restrSh : Shv S ⥤ Shv R :=
  sheafCompose Scheme.etaleTopology (ModuleCat.restrictScalars.{1,1,1} (uliftHom φ))

instance : (restrSh φ).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    ext U x
    rfl

abbrev restrCx : Cx S ⥤ Cx R := (restrSh φ).mapHomologicalComplex (ComplexShape.up ℤ)

theorem acyclic_restrCx (K : Cx S) (hK : K.Acyclic) : ((restrCx φ).obj K).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  apply (exact_iff_locally_lifts _).mpr
  have h := (K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)).mp (hK n)
  exact (exact_iff_locally_lifts (K.sc' (n - 1) n (n + 1))).mp h

theorem quasiIso_restrCx {K L : Cx S} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((restrCx φ).map f) := by
  apply (quasiIso_iff_mappingCone_acyclic _).mpr
  have h := acyclic_restrCx φ (mappingCone f) ((quasiIso_iff_mappingCone_acyclic f).mp inferInstance)
  exact fun n => (h n).of_iso (mappingCone.mapHomologicalComplexIso f (restrSh φ))

def restrAug (F : Shv S) : sgl ((restrSh φ).obj F) ⟶ (restrCx φ).obj (res S F) :=
  (HomologicalComplex.singleMapHomologicalComplex (restrSh φ) (ComplexShape.up ℤ) 0).inv.app F ≫
    (restrCx φ).map (resAug F)

instance (F : Shv S) : QuasiIso (restrAug φ F) := by
  letI : QuasiIso (resAug F) := inferInstanceAs (QuasiIso (injectiveResolution F).ι')
  let f := (restrCx φ).map (resAug F)
  let e := (HomologicalComplex.singleMapHomologicalComplex (restrSh φ) (ComplexShape.up ℤ) 0).app F
  change QuasiIso (e.inv ≫ f)
  letI : IsIso e.inv := e.isIso_inv
  letI : QuasiIso e.inv := quasiIso_of_isIso e.inv
  exact quasiIso_comp e.inv f (hφ' := quasiIso_restrCx φ (resAug F))

theorem exists_restrResolutionMap (F : Shv S) :
    ∃ m : (restrCx φ).obj (res S F) ⟶ res R ((restrSh φ).obj F),
      restrAug φ F ≫ m = resAug ((restrSh φ).obj F) := by
  let G := (restrSh φ).obj F
  let I := res R G
  letI : I.IsStrictlyGE 0 := inferInstanceAs ((injectiveResolution G).cochainComplex.IsStrictlyGE 0)
  letI (n : ℤ) : Injective (I.X n) := inferInstanceAs (Injective ((injectiveResolution G).cochainComplex.X n))
  letI : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  exact CochainComplex.extend_from_single_zero G _ I (restrAug φ F) (resAug G)

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.quasiIso_restrCx
#print axioms GlobalTheory.EtC.exists_restrResolutionMap
