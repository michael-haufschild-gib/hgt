import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleSimplicialCohomology
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective

/-! The sheaf of linear maps from a module into an injective étale sheaf
is injective when the source module is projective. Currying identifies
its hom groups with module-valued hom groups. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory

namespace GlobalTheory.EtC

variable {R : Type} [CommRing R]

instance (M : (ModuleCat.{1} (ULift.{1} R))ᵒᵖ) :
    ((linearCoyoneda (ULift.{1} R) (ModuleCat.{1} (ULift.{1} R))).obj M).IsRightAdjoint :=
  (ihom.adjunction M.unop).isRightAdjoint

def homSh (J : Shv R) : (ModuleCat.{1} (ULift.{1} R))ᵒᵖ ⥤ Shv R where
  obj M := (sheafCompose _ ((linearCoyoneda (ULift.{1} R) (ModuleCat.{1} (ULift.{1} R))).obj M)).obj J
  map f := (sheafCompose_map _ ((linearCoyoneda (ULift.{1} R) (ModuleCat.{1} (ULift.{1} R))).map f)).app J
  map_id M := by ext; simp
  map_comp f g := by ext; simp

instance (J : Shv R) : (homSh J).Additive where
  map_add {M N f g} := by
    ext U x
    exact Preadditive.add_comp _ _ _ f.unop g.unop x

def homShEval (J X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (f : X ⟶ (homSh J).obj (op M)) (m : M) : X ⟶ J :=
  ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun x => (show M ⟶ J.obj.obj U from (f.hom.app U).hom x).hom m
          map_add' := fun x y => by
            rw [(f.hom.app U).hom.map_add]; rfl
          map_smul' := fun r x => by
            rw [(f.hom.app U).hom.map_smul]; rfl }
     naturality := fun U V g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        have h := congrArg (fun k => (show M ⟶ J.obj.obj V from k).hom m)
          (congrArg (fun k => (ModuleCat.Hom.hom k) x) (f.hom.naturality g))
        exact h }⟩

def homShCurry (J X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (f : X ⟶ (homSh J).obj (op M)) :
    M →ₗ[ULift.{1} R] (X ⟶ J) where
  toFun m := homShEval J X M f m
  map_add' m n := by
    apply Sheaf.hom_ext; ext U x
    exact (show M ⟶ J.obj.obj U from (f.hom.app U).hom x).hom.map_add m n
  map_smul' r m := by
    apply Sheaf.hom_ext; ext U x
    exact (show M ⟶ J.obj.obj U from (f.hom.app U).hom x).hom.map_smul r m

def homShUncurry (J X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (l : M →ₗ[ULift.{1} R] (X ⟶ J)) :
    X ⟶ (homSh J).obj (op M) :=
  ⟨{ app := fun U => ModuleCat.ofHom
        { toFun := fun x => (show M ⟶ J.obj.obj U from ModuleCat.ofHom
            { toFun := fun m => ((l m).hom.app U).hom x
              map_add' := fun m n => by rw [l.map_add]; rfl
              map_smul' := fun r m => by rw [l.map_smul]; rfl })
          map_add' := fun x y => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            exact ((l m).hom.app U).hom.map_add x y
          map_smul' := fun r x => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
            exact ((l m).hom.app U).hom.map_smul r x }
     naturality := fun U V g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
        exact congrArg (fun k => (ModuleCat.Hom.hom k) x) ((l m).hom.naturality g) }⟩

def homShEquiv (J X : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) :
    (X ⟶ (homSh J).obj (op M)) ≃ (M →ₗ[ULift.{1} R] (X ⟶ J)) where
  toFun := homShCurry J X M
  invFun := homShUncurry J X M
  left_inv f := by
    apply Sheaf.hom_ext; ext U x
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
    rfl
  right_inv l := by
    apply LinearMap.ext; intro m
    apply Sheaf.hom_ext; ext U x
    rfl

theorem homShEquiv_natural_left (J X : Shv R) (M N : ModuleCat.{1} (ULift.{1} R)) (p : M ⟶ N)
    (f : X ⟶ (homSh J).obj (op N)) :
    homShEquiv J X M (f ≫ (homSh J).map p.op) = (homShEquiv J X N f) ∘ₗ p.hom := by
  apply LinearMap.ext; intro m
  apply Sheaf.hom_ext; ext U x
  rfl

theorem homShEquiv_natural_right (J X Y : Shv R) (M : ModuleCat.{1} (ULift.{1} R)) (i : X ⟶ Y)
    (f : Y ⟶ (homSh J).obj (op M)) :
    homShEquiv J X M (i ≫ f) = (Linear.leftComp (ULift.{1} R) J i) ∘ₗ (homShEquiv J Y M f) := by
  apply LinearMap.ext; intro m
  apply Sheaf.hom_ext; ext U x
  rfl

theorem homSh_injective (J : Shv R) [Injective J] (M : ModuleCat.{1} (ULift.{1} R))
    [Projective M] : Injective ((homSh J).obj (op M)) := by
  haveI : Module.Projective (ULift.{1} R) M := (IsProjective.iff_projective M).2 ‹_›
  constructor
  intro X Y g i _
  have hs : Function.Surjective (Linear.leftComp (ULift.{1} R) J i) :=
    fun k => ⟨Injective.factorThru k i, Injective.comp_factorThru k i⟩
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ (homShEquiv J X M g) hs
  refine ⟨(homShEquiv J Y M).symm f, ?_⟩
  apply (homShEquiv J X M).injective
  rw [homShEquiv_natural_right, Equiv.apply_symm_apply, hf]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.homSh_injective
