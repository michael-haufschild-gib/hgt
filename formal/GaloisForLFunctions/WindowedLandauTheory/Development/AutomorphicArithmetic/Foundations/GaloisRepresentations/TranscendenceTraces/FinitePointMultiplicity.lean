import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FiniteFlatGeometricWeights
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightPointInvariance
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField

/-! The multiplicity of a point of a finite morphism depends only on
its scheme point. Over the residue field of its image, finite fibre
multiplicity is a finite flat weight. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem geometricFibreMultiplicity_pointInvariant {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p]
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    {z : gp Ω ⟶ Z} {z' : gp Ω' ⟶ Z} (h : pt z = pt z') :
    geometricFibreMultiplicity p Ω z = geometricFibreMultiplicity p Ω' z' := by
  let s := p (pt z)
  let i := S.fromSpecResidueField s
  let r := pullback.snd p i
  let j := pullback.fst p i
  letI : IsFinite r := inferInstanceAs (IsFinite (pullback.snd p i))
  letI : Flat r := inferInstanceAs (Flat (pullback.snd p i))
  letI : LocallyOfFinitePresentation r := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd p i))
  obtain ⟨a, ha⟩ := geometricPoint_factor_residue (z ≫ p) (x := s) (pt_comp z p)
  obtain ⟨a', ha'⟩ := geometricPoint_factor_residue (z' ≫ p) (x := s) (by rw [pt_comp, ← h])
  let u := pullback.lift z (Spec.map a) ha
  let u' := pullback.lift z' (Spec.map a') ha'
  have hu : u ≫ j = z := pullback.lift_fst _ _ _
  have hu' : u' ≫ j = z' := pullback.lift_fst _ _ _
  have he : pt u = pt u' := by
    apply (IsPreimmersion.isEmbedding j).injective
    rw [← pt_comp u, ← pt_comp u', hu, hu', h]
  have hk := (isWt_geometricFibreMultiplicity r).pointInvariant he
  rw [geometricFibreMultiplicity_baseChange (IsPullback.of_hasPullback p i)] at hk
  change geometricFibreMultiplicity p Ω (u ≫ j) = geometricFibreMultiplicity p Ω' (u' ≫ j) at hk
  rwa [hu, hu'] at hk

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.geometricFibreMultiplicity_pointInvariant
