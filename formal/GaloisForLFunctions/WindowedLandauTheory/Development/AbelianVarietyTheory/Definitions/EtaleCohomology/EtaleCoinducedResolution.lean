import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCoinductionAugmentation
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleFreeHomInjective
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-! Applying hom from a free sheaf to the resolution of a restricted
coinduced sheaf has zero cohomology in positive degrees. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

namespace GlobalTheory.EtC

private theorem lift_homSh {R : Type} [CommRing R] (J X : Shv R)
    (hJ : Module.Injective (ULift.{1} R) (X ⟶ J))
    (T : ShortComplex (ModuleCat.{1} (ULift.{1} R))) (he : T.Exact)
    (f : X ⟶ (homSh J).obj (op T.X₂)) (hf : f ≫ (homSh J).map T.f.op = 0) :
    ∃ g : X ⟶ (homSh J).obj (op T.X₃), g ≫ (homSh J).map T.g.op = f := by
  let E := ModuleCat.of (ULift.{1} R) (X ⟶ J)
  letI : Injective E := Module.injective_object_of_injective_module _ _
  let k : T.X₂ ⟶ E := ModuleCat.ofHom (homShEquiv J X T.X₂ f)
  have h₀ : homShEquiv J X T.X₁ 0 = 0 := by
    have hzero : (0 : X ⟶ (homSh J).obj (op T.X₂)) ≫ (homSh J).map (0 : T.X₁ ⟶ T.X₂).op = 0 :=
      Limits.zero_comp
    rw [← hzero, homShEquiv_natural_left, ModuleCat.hom_zero, LinearMap.comp_zero]
  have hk : T.f ≫ k = 0 := by
    apply ModuleCat.hom_ext
    change k.hom.comp T.f.hom = 0
    exact (homShEquiv_natural_left J X _ _ T.f f).symm.trans (by rw [hf, h₀])
  let l := he.descToInjective k hk
  refine ⟨(homShEquiv J X T.X₃).symm l.hom, (homShEquiv J X T.X₂).injective ?_⟩
  rw [homShEquiv_natural_left, Equiv.apply_symm_apply]
  exact congrArg ModuleCat.Hom.hom (he.comp_descToInjective k hk)

local instance (R : Type) [CommRing R] : HasExt.{1} (Shv R) := hasExt_of_enoughInjectives _

private def coindResolution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (J : Shv R) [Injective J] : InjectiveResolution ((restrSh φ).obj ((coindSh φ).obj J)) := by
  letI := coindAug_quasiIso φ J
  exact
    { cocomplex := coindCx φ J
      injective := fun n => homSh_injective J ((scalarsRes φ).complex.X n)
      ι := coindAug φ J }

theorem coinduced_free_ext_eq_zero {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (J : Shv R) [Injective J] (P : PSh) (n : ℕ)
    (x : Ext ((free R).obj P) ((restrSh φ).obj ((coindSh φ).obj J)) (n + 1)) : x = 0 := by
  let I := coindResolution φ J
  obtain ⟨f, hf, rfl⟩ := I.extMk_surjective x (n + 2) rfl
  apply (I.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).mpr
  change f ≫ (coindCx φ J).d (n + 1) (n + 2) = 0 at hf
  rw [coindCx_d] at hf
  change ∃ g, g ≫ (coindCx φ J).d n (n + 1) = f
  rw [coindCx_d]
  exact lift_homSh J ((free R).obj P) (HomInj.hom_free_injective R J P) _
    ((scalarsRes φ).exact_succ n) _ hf

theorem restricted_injective_free_ext_eq_zero {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (J : Shv S) [Injective J] (P : PSh) (n : ℕ)
    (x : Ext ((free R).obj P) ((restrSh φ).obj J) (n + 1)) : x = 0 := by
  let adj := restrCoindAdj φ
  let j := Injective.ι ((restrSh φ).obj J)
  let i := adj.homEquiv _ _ j
  letI : (restrSh φ).Faithful := ⟨fun {X Y f g} h => by
    apply Sheaf.hom_ext
    ext U x
    exact congrArg (fun k => (k.hom.app U).hom x) h⟩
  letI : Mono i := inferInstanceAs (Mono (adj.homEquiv _ _ j))
  let r := Injective.factorThru (𝟙 J) i
  let e := Ext.mk₀ ((restrSh φ).map i)
  let d := Ext.mk₀ ((restrSh φ).map r)
  have hcomp : e.comp d (zero_add 0) = Ext.mk₀ (𝟙 ((restrSh φ).obj J)) := by
    rw [Ext.mk₀_comp_mk₀, ← Functor.map_comp, Injective.comp_factorThru, (restrSh φ).map_id]
  have hz : x.comp e (add_zero _) = 0 :=
    coinduced_free_ext_eq_zero φ _ P n _
  have hzero := congrArg (fun y => Ext.comp y d (add_zero (n + 1))) hz
  rw [Ext.comp_assoc_of_second_deg_zero, hcomp, Ext.comp_mk₀_id, Ext.zero_comp] at hzero
  exact hzero

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.coinduced_free_ext_eq_zero
#print axioms GlobalTheory.EtC.restricted_injective_free_ext_eq_zero
