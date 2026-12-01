import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GenericMultiplicityWeightGluing
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FiniteFlatGeometricWeights

/-! Under base change from a dense set mapping to component generic
points, a generic multiplicity weight agrees with the ordinary
multiplicity of the finite flat pullback. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem IsGenericMultiplicityWeight.baseChange_eq_multiplicity
    {Z S Z' S' : Scheme.{0}} {p : Z ⟶ S} {p' : Z' ⟶ S'} {v : Z' ⟶ Z} {g : S' ⟶ S}
    [IsFinite p] [IsFinite p'] [Flat p'] [LocallyOfFinitePresentation p'] {w : Wt Z}
    (hw : IsGenericMultiplicityWeight p w) (h : IsPullback v p' p g)
    (hd : Dense {s : S' | IsComponentGeneric (g s)}) :
    w.comap v = geometricFibreMultiplicity p' := by
  refine (isWt_baseChange hw.1 h).eq_of_agree_dense (isWt_geometricFibreMultiplicity p') hd ?_
  intro Ω _ _ z hz
  have he : (z ≫ v) ≫ p = (z ≫ p') ≫ g := by rw [Category.assoc, h.w, Category.assoc]
  have hg : IsComponentGeneric (pt ((z ≫ v) ≫ p)) := by rw [he, pt_comp]; exact hz
  rw [geometricFibreMultiplicity_baseChange h]
  exact hw.2 Ω (z ≫ v) hg

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.IsGenericMultiplicityWeight.baseChange_eq_multiplicity
