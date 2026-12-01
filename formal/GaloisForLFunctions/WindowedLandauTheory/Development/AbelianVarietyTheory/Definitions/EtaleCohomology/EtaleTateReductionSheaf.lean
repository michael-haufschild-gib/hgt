import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateReductionModules

/-! The reduction on primitive-root generators is natural in the
section ring and hence induces a morphism of étale sheaves. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

variable {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (i : ℤ)

private def twistReduceFunctor :
    twF Q i ⟶ twF q i ⋙ ModuleCat.restrictScalars.{1, 1, 1} (twistCoefficientReduction h) where
  app A := twistReduceModule h i A
  naturality {A B} f := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext
    intro z b
    have hb : Finsupp.single z b = b • Finsupp.single z (1 : ULift.{1} (ZMod Q)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hb, map_smul, map_smul]
    congr 1
    change (twistReduceModule h i B).hom
        (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map f.hom) (Finsupp.single z 1))) =
      ((twF q i).map f).hom ((twistReduceModule h i A).hom (Submodule.Quotient.mk (Finsupp.single z 1)))
    rw [Finsupp.mapDomain_single, twistReduceModule_generator, twistReduceModule_generator]
    change Submodule.Quotient.mk (p := twRel q i B)
        (Finsupp.single ((z.map f.hom).powDivisor h) 1) =
      Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map f.hom) (Finsupp.single (z.powDivisor h) 1))
    rw [Finsupp.mapDomain_single, Prim.powDivisor_map]

def twistRestrictScalars : Shv (ZMod Q) :=
  (sheafCompose Scheme.etaleTopology
    (ModuleCat.restrictScalars.{1, 1, 1} (twistCoefficientReduction h))).obj (tw q i)

private def twistReducePresheaf : Scheme.Γ ⋙ twF Q i ⟶ (twistRestrictScalars h i).obj :=
  Functor.whiskerLeft Scheme.Γ (twistReduceFunctor h i) ≫
    Functor.whiskerRight (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q i))
      (ModuleCat.restrictScalars.{1, 1, 1} (twistCoefficientReduction h))

def twistReduceSheaf : tw Q i ⟶ twistRestrictScalars h i :=
  ((sheafificationAdjunction Scheme.etaleTopology _).homEquiv _ _).symm (twistReducePresheaf h i)

theorem twistReduceSheaf_generator (U : Scheme.{0}) (z : Prim Q Γ(U, ⊤)) :
    Sec.map (twistReduceSheaf h i) (twGen i z) = (twGen i (z.powDivisor h) : Sec (twistRestrictScalars h i) U) := by
  have e : toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF Q i) ≫
      (twistReduceSheaf h i).hom = twistReducePresheaf h i :=
    ((sheafificationAdjunction Scheme.etaleTopology _).homEquiv _ _).apply_symm_apply _
  have hmap := congrArg (fun f => (f.app (op U)).hom (Submodule.Quotient.mk (Finsupp.single z 1))) e
  refine hmap.trans ?_
  change ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q i)).app (op U)).hom
      ((twistReduceModule h i _).hom (Submodule.Quotient.mk (Finsupp.single z 1))) = _
  rw [twistReduceModule_generator]
  rfl

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.twistReduceSheaf_generator
