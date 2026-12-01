import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolution
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceComposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleAdditiveResolutionComparison

/-! Two section families on Tate resolutions induce the same
cohomology map when they agree on the augmented sections. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S} {q : ℕ}
    {I J : Cx (ZMod q)}

private abbrev phiCx (p : Z ⟶ S) (q : ℕ) :=
  (phi p (ZMod q)).mapHomologicalComplex (ComplexShape.up ℤ)

private def phiFamily (p : Z ⟶ S) (I : Cx (ZMod q)) : Fam p I ((phiCx p q).obj I) where
  deg s := phiE p (I.X s)
  comm A s t a := phiE_map p (I.d s t) A a

private def postSection {F G H : Shv (ZMod q)} (t : Fam0 p F G) (f : G ⟶ H) :
    Fam0 p F H where
  app A := ((f.hom.app (op A.U)).hom.toAddMonoidHom).comp (t.app A)
  nat {A B} u a := by
    change Sec.res u.g (Sec.map f (t.app B a)) = Sec.map f (t.app A (Sec.res u.k a))
    rw [← t.nat u a, Sec.map_res]

private def preSection {F G H : Shv (ZMod q)} (f : F ⟶ G) (t : Fam0 p G H) :
    Fam0 p F H where
  app A := (t.app A).comp ((f.hom.app (op A.V)).hom.toAddMonoidHom)
  nat {A B} u a := by
    change Sec.res u.g (t.app B (Sec.map f a)) = t.app A (Sec.map f (Sec.res u.k a))
    rw [t.nat u, Sec.map_res]

private theorem exists_chainMap_of_family (τ : Fam p I J) :
    ∃ f : (phiCx p q).obj I ⟶ J,
      ∀ s A a, Sec.map (f.f s) ((phiE p (I.X s)).app A a) = (τ.deg s).app A a := by
  choose f hf _ using fun s => existsUnique_correspondenceHom (τ.deg s)
  refine ⟨⟨f, fun s t _ => ?_⟩, hf⟩
  apply (existsUnique_correspondenceHom (postSection (τ.deg s) (J.d s t))).unique
  · intro A a
    exact congrArg (Sec.map (J.d s t)) (hf s A a)
  · intro A a
    change Sec.map (f t) (Sec.map ((phi p (ZMod q)).map (I.d s t)) ((phiE p (I.X s)).app A a)) =
      Sec.map (J.d s t) ((τ.deg s).app A a)
    rw [phiE_map, hf, τ.comm]

private theorem op_of_chainMap (τ : Fam p I J) (f : (phiCx p q).obj I ⟶ J)
    (hf : ∀ s A a, Sec.map (f.f s) ((phiE p (I.X s)).app A a) = (τ.deg s).app A a)
    (n : ℤ) (x : CohomologyClass ((chains (ZMod q)).obj (sch.obj Z)) I n) :
    τ.op n x = cpush _ f n ((phiFamily p I).op n x) := by
  rw [← semiOfChainMap_op, ← Fam.op_post]
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [Fam.op_mk, Fam.op_mk]
  congr 1
  apply Fam.cocycleMap_unique
  intro k s hs A
  have h := ((phiFamily p I).post (semiOfChainMap f)).cochainMap_image a.1 k s hs A
  let v := ev a.1 k s hs A.V A.v
  change _ = Sec.map (f.f s) ((phiE p (I.X s)).app A v) at h
  exact h.trans (hf s A v)

theorem correspondence_maps_cohomology_eq [IsFinite p]
    {F G : Shv (ZMod q)} (τ υ : Fam p (res (ZMod q) F) (res (ZMod q) G))
    (h : ∀ (A : Sq p) (a : Sec F A.V),
      (τ.deg 0).app A (Sec.map (resι (ZMod q) F) a) =
        (υ.deg 0).app A (Sec.map (resι (ZMod q) F) a))
    (n : ℤ) (x : H (ZMod q) (sch.obj Z) F n) :
    τ.op n x = υ.op n x := by
  obtain ⟨f, hf⟩ := exists_chainMap_of_family τ
  obtain ⟨g, hg⟩ := exists_chainMap_of_family υ
  obtain ⟨ε, hε, he⟩ := exists_phi_aug p F
  letI := hε
  have heq : (phi p (ZMod q)).map (resι (ZMod q) F) ≫ f.f 0 =
      (phi p (ZMod q)).map (resι (ZMod q) F) ≫ g.f 0 := by
    apply (existsUnique_correspondenceHom (preSection (resι (ZMod q) F) (τ.deg 0))).unique
    · intro A a
      change Sec.map (f.f 0)
        (Sec.map ((phi p (ZMod q)).map (resι (ZMod q) F)) ((phiE p F).app A a)) = _
      rw [phiE_map, hf]
      rfl
    · intro A a
      change Sec.map (g.f 0)
        (Sec.map ((phi p (ZMod q)).map (resι (ZMod q) F)) ((phiE p F).app A a)) = _
      rw [phiE_map, hg]
      exact (h A a).symm
  have hh : ε ≫ f = ε ≫ g := by
    apply HomologicalComplex.from_single_hom_ext
    let A := (phi p (ZMod q)).obj F
    letI : IsIso (sglι A) := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).isIso_inv
    apply (cancel_epi (sglι A)).mp
    calc
      sglι A ≫ (ε ≫ f).f 0 = (sglι A ≫ ε.f 0) ≫ f.f 0 := (Category.assoc _ _ _).symm
      _ = (phi p (ZMod q)).map (resι (ZMod q) F) ≫ f.f 0 := congrArg (· ≫ f.f 0) he
      _ = (phi p (ZMod q)).map (resι (ZMod q) F) ≫ g.f 0 := heq
      _ = (sglι A ≫ ε.f 0) ≫ g.f 0 := congrArg (· ≫ g.f 0) he.symm
      _ = sglι A ≫ (ε ≫ g).f 0 := Category.assoc _ _ _
  letI : (res (ZMod q) G).IsKInjective :=
    inferInstanceAs (injectiveResolution G).cochainComplex.IsKInjective
  obtain ⟨H⟩ := homotopy_of_equal_on_quasiIso ε f g hh
  rw [op_of_chainMap τ f hf, op_of_chainMap υ g hg]
  exact cpush_eq_of_homotopy _ H n _

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.correspondence_maps_cohomology_eq
