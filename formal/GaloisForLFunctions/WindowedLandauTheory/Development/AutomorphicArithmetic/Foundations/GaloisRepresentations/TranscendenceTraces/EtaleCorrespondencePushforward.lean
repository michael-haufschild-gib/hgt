import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceComposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleLocalLifting

/-! A correspondence for a composite acts after pullback along its
source map by restricting the input sections along the induced
pullback square. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

def Sq.pullSource {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S) (A : Sq p) : Sq (h ≫ p) :=
  ⟨A.U, pullback h A.v, A.u, pullback.fst h A.v, pullback.snd h A.v ≫ A.r,
    (IsPullback.of_hasPullback h A.v).paste_vert A.pb⟩

def Sec.restrictionAddHom {R : Type} [CommRing R] (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) : Sec F U →+ Sec F V :=
  (F.obj.map g.op).hom.toAddMonoidHom

private theorem pullSource_map_condition {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S} {A B : Sq p} (t : A.To B) :
    pullback.fst h A.v ≫ h = (pullback.snd h A.v ≫ t.k) ≫ B.v := by
  rw [Category.assoc, t.hv]
  exact pullback.condition

private noncomputable def pullSource_map {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S} {A B : Sq p} (t : A.To B) :
    pullback h A.v ⟶ pullback h B.v :=
  pullback.lift (pullback.fst h A.v) (pullback.snd h A.v ≫ t.k) (pullSource_map_condition h t)

private theorem pullSource_map_fst {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S} {A B : Sq p} (t : A.To B) :
    pullSource_map h t ≫ pullback.fst h B.v = pullback.fst h A.v := pullback.lift_fst _ _ _

private theorem pullSource_map_snd {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S} {A B : Sq p} (t : A.To B) :
    pullSource_map h t ≫ pullback.snd h B.v = pullback.snd h A.v ≫ t.k := pullback.lift_snd _ _ _

private theorem pullSource_map_r {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S} {A B : Sq p} (t : A.To B) :
    pullSource_map h t ≫ pullback.snd h B.v ≫ B.r = (pullback.snd h A.v ≫ A.r) ≫ t.g := by
  rw [← Category.assoc, pullSource_map_snd, Category.assoc, t.hr, Category.assoc]

private noncomputable def Sq.To.pullSource {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S) {A B : Sq p} (t : A.To B) :
    (Sq.pullSource h p A).To (Sq.pullSource h p B) :=
  ⟨t.g, pullSource_map h t, t.hu, pullSource_map_fst h t, pullSource_map_r h t⟩

private theorem res_pullSource_map {R : Type} [CommRing R] {F : Shv R} {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') {p : Z' ⟶ S}
    {A B : Sq p} (t : A.To B) (a : Sec F B.V) :
    Sec.res (pullSource_map h t) (Sec.res (pullback.snd h B.v) a) = Sec.res (pullback.snd h A.v) (Sec.res t.k a) := by
  rw [← Sec.res_comp, ← Sec.res_comp, pullSource_map_snd]

private noncomputable def pushforwardSections {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S) {R' R : Type} [CommRing R']
    [CommRing R] {F : Shv R'} {G : Shv R} (τ : Fam0 (h ≫ p) F G) : Fam0 p F G where
  app A := (τ.app (Sq.pullSource h p A)).comp (Sec.restrictionAddHom F (pullback.snd h A.v))
  nat {A B} t a := (τ.nat (Sq.To.pullSource h p t) (Sec.res (pullback.snd h B.v) a)).trans
    (congrArg (τ.app (Sq.pullSource h p A)) (res_pullSource_map h t a))

def Fam.pushforward {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S) {R' R : Type} [CommRing R']
    [CommRing R] {I : Cx R'} {J : Cx R} (τ : Fam (h ≫ p) I J) : Fam p I J where
  deg s := pushforwardSections h p (τ.deg s)
  comm A s t a := (τ.comm (Sq.pullSource h p A) s t (Sec.res (pullback.snd h A.v) a)).trans
    (congrArg ((τ.deg t).app (Sq.pullSource h p A)) (Sec.map_res (I.d s t) (pullback.snd h A.v) a))


theorem Fam.op_pushforward {Z Z' S : Scheme.{0}} (h : Z ⟶ Z') (p : Z' ⟶ S)
    {R' R : Type} [CommRing R'] [CommRing R] {I : Cx R'} {J : Cx R}
    (τ : Fam (h ≫ p) I J) (n : ℤ) (x : CohomologyClass ((chains R').obj (sch.obj Z')) I n) :
    τ.op n (cpre (Cocycle.ofHom ((chains R').map (sch.map h))) I n n (zero_add n) x) =
      (Fam.pushforward h p τ).op n x := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  change τ.op n (CohomologyClass.mk (zcomp (Cocycle.ofHom ((chains R').map (sch.map h))) a (zero_add n))) =
    (Fam.pushforward h p τ).op n (CohomologyClass.mk a)
  rw [Fam.op_mk, Fam.op_mk]
  apply congrArg CohomologyClass.mk
  symm
  apply Fam.cocycleMap_unique
  intro k s hs A
  let B := Sq.pullSource h p A
  let j := pullback.snd h A.v
  change ev (τ.cochainMap n ((Cochain.ofHom ((chains R').map (sch.map h))).comp a.1 (zero_add n))) k s hs B.U B.u =
    (τ.deg s).app B (Sec.res j (ev a.1 k s hs A.V A.v))
  refine (τ.cochainMap_image _ k s hs B).trans ?_
  apply congrArg ((τ.deg s).app B)
  rw [CochainEvaluation.ev_pull, CochainEvaluation.ev_res]
  have he : Sx.map (sch.map h) (p := k) B.v = Sx.res (E := sch.obj Z') (p := k) j A.v := by
    change pullback.fst h A.v ≫ h = pullback.snd h A.v ≫ A.v
    exact pullback.condition
  exact congrArg (fun f : B.V ⟶ Z' => ev a.1 k s hs B.V f) he

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.Fam.op_pushforward
