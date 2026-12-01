import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricFibreRank
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleClopenWeightCriterion

/-! For finite flat morphisms, clopen restrictions have locally
constant rank. Their ranks give the clopen sums of fibre multiplicities. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem isWt_geometricFibreMultiplicity {Z S : Scheme.{0}} (p : Z ⟶ S)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] :
    IsWt p (geometricFibreMultiplicity p) := by
  apply isWt_of_clopen_sums
  intro A D hD
  letI : IsFinite A.r := A.finite
  letI : Flat A.r := MorphismProperty.of_isPullback A.pb ‹Flat p›
  letI : LocallyOfFinitePresentation A.r := MorphismProperty.of_isPullback A.pb ‹LocallyOfFinitePresentation p›
  let O : A.V.Opens := ⟨D, hD.isOpen⟩
  letI : IsClosedImmersion O.ι :=
    IsClosedImmersion.of_isPreimmersion O.ι (by rw [O.range_ι]; exact hD.isClosed)
  let f := O.ι ≫ A.r
  refine ⟨fun y => (f.finrank y : ℤ), (Scheme.Hom.isLocallyConstant_finrank f).comp _, ?_⟩
  intro Ω _ _ x
  refine (sum_multiplicity_eq_finrank f x).symm.trans ?_
  refine finsum_mem_eq_of_bijOn (fun z => z ≫ O.ι) ⟨?_, ?_, ?_⟩ ?_
  · intro z hz
    refine ⟨?_, ?_⟩
    · change (z ≫ O.ι) ≫ A.r = x
      rw [Category.assoc]
      exact hz
    · change pt (z ≫ O.ι) ∈ D
      rw [pt_comp]
      exact (pt z).2
  · intro z _ z' _ h
    exact (cancel_mono O.ι).mp h
  · rintro z ⟨hz, hzD⟩
    have hr : Set.range z ⊆ Set.range O.ι := by
      rw [O.range_ι]
      rintro _ ⟨y, rfl⟩
      rw [pt_eq]
      exact hzD
    refine ⟨IsOpenImmersion.lift O.ι z hr, ?_, IsOpenImmersion.lift_fac _ _ _⟩
    change IsOpenImmersion.lift O.ι z hr ≫ O.ι ≫ A.r = x
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact hz
  · intro z _
    change geometricFibreMultiplicity (O.ι ≫ A.r) Ω z =
      geometricFibreMultiplicity p Ω ((z ≫ O.ι) ≫ A.v)
    rw [geometricFibreMultiplicity_open, geometricFibreMultiplicity_baseChange A.pb]
    rfl

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.isWt_geometricFibreMultiplicity
