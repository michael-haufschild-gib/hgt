import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCochainCoefficients
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! Étale cohomology of a simplicial presheaf uses its sheafified
free chain complex and an injective resolution of the coefficient sheaf. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex

namespace GlobalTheory.EtC

abbrev Shv (R : Type) [CommRing R] : Type 2 := Sheaf (Scheme.etaleTopology.{0}) (ModuleCat.{1} (ULift.{1} R))

variable (R : Type) [CommRing R]

instance : HasSheafify (Scheme.etaleTopology.{0}) (ModuleCat.{1} (ULift.{1} R)) := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  infer_instance

instance : IsGrothendieckAbelian.{1} (Shv R) := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ (ModuleCat.{1} (ULift.{1} R))

abbrev PSh : Type 1 := Scheme.{0}ᵒᵖ ⥤ Type

abbrev Spc : Type 1 := SimplicialObject PSh

abbrev Cx : Type 2 := CochainComplex (Shv R) ℤ

def freeP : PSh ⥤ (Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) :=
  (Functor.whiskeringRight _ _ _).obj (uliftFunctor.{1} ⋙ ModuleCat.free (ULift.{1} R))

def free : PSh ⥤ Shv R := freeP R ⋙ presheafToSheaf _ _

def chainsN : Spc ⥤ ChainComplex (Shv R) ℕ :=
  (SimplicialObject.whiskering _ _).obj (free R) ⋙ AlgebraicTopology.alternatingFaceMapComplex (Shv R)

def chains : Spc ⥤ Cx R := chainsN R ⋙ ComplexShape.embeddingDownNat.extendFunctor (Shv R)

def res (F : Shv R) : Cx R := (injectiveResolution F).cochainComplex

def resι (F : Shv R) : F ⟶ (res R F).X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).inv ≫ (injectiveResolution F).ι'.f 0

def resMap {F G : Shv R} (φ : F ⟶ G) : res R F ⟶ res R G :=
  HomologicalComplex.extendMap (InjectiveResolution.desc φ (injectiveResolution G) (injectiveResolution F))
    ComplexShape.embeddingUpNat

abbrev HK (K : Cx R) (F : Shv R) (n : ℤ) : Type 1 := CohomologyClass K (res R F) n

instance (priority := low) (K L : Cx R) (n : ℤ) : Module R (CohomologyClass K L n) :=
  letI := cmodule (ULift.{1} R) K L n
  Module.compHom _ (ULift.ringEquiv.symm : R ≃+* ULift.{1} R).toRingHom

abbrev H (E : Spc) (F : Shv R) (n : ℤ) : Type 1 := HK R ((chains R).obj E) F n

abbrev disc : PSh ⥤ Spc := SimplicialObject.const _

def sch : Scheme.{0} ⥤ Spc := yoneda ⋙ disc

abbrev sp (A : Type) [CommRing A] : Spc := sch.obj (Spec (CommRingCat.of A))

abbrev spMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : sp B ⟶ sp A := sch.map (Spec.map (CommRingCat.ofHom f))

def HK.pre {K L : Cx R} {m : ℤ} (z : Cocycle K L m) (F : Shv R) (n k : ℤ) (h : m + n = k) : HK R L F n →+ HK R K F k :=
  cpre z (res R F) n k h

def HK.pull {K L : Cx R} (f : K ⟶ L) (F : Shv R) (n : ℤ) : HK R L F n →+ HK R K F n :=
  HK.pre R (Cocycle.ofHom f) F n n (zero_add n)

def HK.ext (K : Cx R) {F G : Shv R} {n : ℤ} (z : Cocycle (res R F) (res R G) n) (m k : ℤ) (h : m + n = k) :
    HK R K F m →+ HK R K G k := cpost K z m k h

def HK.post (K : Cx R) {F G : Shv R} (φ : F ⟶ G) (n : ℤ) : HK R K F n →+ HK R K G n :=
  HK.ext R K (Cocycle.ofHom (resMap R φ)) n n (add_zero n)

def pull {E E' : Spc} (f : E ⟶ E') (F : Shv R) (n : ℤ) : H R E' F n →+ H R E F n := HK.pull R ((chains R).map f) F n

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex in
variable (R : Type) [CommRing R] in
theorem _root_.GlobalTheory.EtC.pull_id (E : _root_.GlobalTheory.EtC.Spc)
    (F : _root_.GlobalTheory.EtC.Shv R) (n : ℤ) (x : _root_.GlobalTheory.EtC.H R E F n) :
    _root_.GlobalTheory.EtC.pull R (𝟙 E) F n x = x := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  simp only [_root_.GlobalTheory.EtC.pull, _root_.GlobalTheory.EtC.HK.pull,
    _root_.GlobalTheory.EtC.HK.pre,
    _root_.GlobalTheory.EtC.cpre_mk, Functor.map_id]
  congr 1
  ext : 1
  simp [_root_.GlobalTheory.EtC.zcomp]

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex in
variable (R : Type) [CommRing R] in
theorem _root_.GlobalTheory.EtC.pull_comp {E E' E'' : _root_.GlobalTheory.EtC.Spc} (f : E ⟶ E')
    (g : E' ⟶ E'') (F : _root_.GlobalTheory.EtC.Shv R) (n : ℤ) (x : _root_.GlobalTheory.EtC.H R E'' F n) :
    _root_.GlobalTheory.EtC.pull R (f ≫ g) F n x =
      _root_.GlobalTheory.EtC.pull R f F n (_root_.GlobalTheory.EtC.pull R g F n x) := by
  obtain ⟨x, rfl⟩ := x.mk_surjective
  simp only [_root_.GlobalTheory.EtC.pull, _root_.GlobalTheory.EtC.HK.pull,
    _root_.GlobalTheory.EtC.HK.pre,
    _root_.GlobalTheory.EtC.cpre_mk, Functor.map_comp]
  congr 1
  ext : 1
  simp [_root_.GlobalTheory.EtC.zcomp, Cochain.ofHom_comp]

def pullL {E E' : Spc} (f : E ⟶ E') (F : Shv R) (n : ℤ) : H R E' F n →ₗ[R] H R E F n where
  toFun := pull R f F n
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := x.mk_surjective
    let z := Cocycle.ofHom ((chains R).map f)
    let a : ULift.{1} R := ULift.up r
    change CohomologyClass.mk (zcomp z (a • x) (zero_add n)) =
      CohomologyClass.mk (a • zcomp z x (zero_add n))
    apply congrArg CohomologyClass.mk
    apply Cocycle.ext
    change z.1.comp (a • x.1) (zero_add n) = a • z.1.comp x.1 (zero_add n)
    exact Cochain.comp_smul z.1 a x.1 (zero_add n)

def Eqv {E E' : Spc} (f : E ⟶ E') (F : Shv R) : Prop := ∀ n, Function.Bijective (pull R f F n)

abbrev Sx (E : Spc) (p : ℕ) (U : Scheme.{0}) : Type := (E.obj (op (SimplexCategory.mk p))).obj (op U)

abbrev Sec {R : Type} [CommRing R] (F : Shv R) (U : Scheme.{0}) : Type 1 := F.obj.obj (op U)

abbrev Sec.res {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}}
    (g : V ⟶ U) (x : Sec F U) : Sec F V := (F.obj.map g.op).hom x

abbrev Sec.map {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G)
    {U : Scheme.{0}} (x : Sec F U) : Sec G U := (φ.hom.app (op U)).hom x

def Sx.face {E : Spc} {p : ℕ} {U : Scheme.{0}} (x : Sx E (p + 1) U) (i : Fin (p + 2)) : Sx E p U := (E.δ i).app (op U) x

def Sx.res {E : Spc} {p : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E p U) : Sx E p V := (E.obj (op (SimplexCategory.mk p))).map g.op x

def Sx.map {E E' : Spc} (f : E ⟶ E') {p : ℕ} {U : Scheme.{0}} (x : Sx E p U) : Sx E' p U :=
  (f.app (op (SimplexCategory.mk p))).app (op U) x

def freeGen (P : PSh) (U : Scheme.{0}) (x : P.obj (op U)) : Sec ((free R).obj P) U :=
  ((toSheafify Scheme.etaleTopology ((freeP R).obj P)).app (op U)).hom (ModuleCat.freeMk (ULift.up x))

def chainsXIso (E : Spc) (p : ℕ) : ((chains R).obj E).X (-(p : ℤ)) ≅ (free R).obj (E.obj (op (SimplexCategory.mk p))) :=
  ((chainsN R).obj E).extendXIso ComplexShape.embeddingDownNat (i := p) rfl

variable {R} in

def ev {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
    (x : Sx E p U) : Sec (I.X s) U :=
  ((((chainsXIso R E p).inv ≫ α.v _ _ h).hom.app (op U))).hom (freeGen R _ U x)

def ofRings (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) : Shv R := (presheafToSheaf _ _).obj (Scheme.Γ ⋙ M)

variable {R} in

def ofRings.sec (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0}) (x : M.obj Γ(U, ⊤)) : Sec (ofRings R M) U :=
  ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ M)).app (op U)).hom x

def const (M : Type) [AddCommGroup M] [Module R M] : Shv R :=
  ofRings R ((Functor.const _).obj (ModuleCat.of (ULift.{1} R) (ULift.{1} M)))

abbrev coef : Shv R := const R R

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.pullL
#print axioms GlobalTheory.EtC.pull_comp
