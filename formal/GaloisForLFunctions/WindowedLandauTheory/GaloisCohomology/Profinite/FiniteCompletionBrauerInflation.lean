import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCompletionRanges
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisBrauerInflationInjective
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! The absolute local Brauer group is the increasing union of the
relative Brauer groups of the embedded finite-level completions. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology NumberField IsDedekindDomain GroundTheory.Global
open GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

noncomputable section

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield} (v : HeightOneSpectrum (𝓞 K.1))
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

local instance : CharZero (v.adicCompletion K.1) :=
  charZero_of_injective_algebraMap (algebraMap K.1 (v.adicCompletion K.1)).injective

abbrev finiteCompletionFieldRange (p : GLevel K) := (finiteLevelCompletionPair v ι p).2.fieldRange

private abbrev finiteCompletionFieldRangeEquiv (p : GLevel K) :=
  (finiteLevelCompletionPair v ι p).2.equivFieldRange

instance finiteDimensional_finiteCompletionFieldRange (p : GLevel K) :
    FiniteDimensional (v.adicCompletion K.1) (finiteCompletionFieldRange v ι p) :=
  let e := (finiteCompletionFieldRangeEquiv v ι p).symm
  FiniteDimensional.of_injective e.toLinearMap e.injective

instance normal_finiteCompletionFieldRange (p : GLevel K) :
    Normal (v.adicCompletion K.1) (finiteCompletionFieldRange v ι p) :=
  Normal.of_algEquiv (finiteCompletionFieldRangeEquiv v ι p)

private theorem exists_cofinal_brauerInflation_eq
    {F M I : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (P : I → IntermediateField F M) [∀ i, FiniteDimensional F (P i)] [∀ i, Normal F (P i)]
    (hP : ∀ E : FiniteGaloisIntermediateField F M, ∃ i, E.toIntermediateField ≤ P i)
    (x : galoisBrauerGroup F M) :
    ∃ (i : I) (y : groupCohomology (galUnits.{0} F (P i)) 2), (brauerInflation (P i)).hom y = x := by
  obtain ⟨E, z, hz⟩ := exists_brauerInflation_eq x
  obtain ⟨i, hi⟩ := hP E
  refine ⟨i, (unitsInflationOfLE hi 2).hom z, ?_⟩
  exact (congrArg (fun f => f.hom z) (unitsInflationOfLE_comp_unitsInflation hi 2)).trans hz

theorem exists_finiteLevel_brauerInflation_eq
    (x : galoisBrauerGroup (v.adicCompletion K.1) (AlgebraicClosure (v.adicCompletion K.1))) :
    ∃ (p : GLevel K) (y : groupCohomology
      (galUnits.{0} (v.adicCompletion K.1) (finiteCompletionFieldRange v ι p)) 2),
      (brauerInflation (finiteCompletionFieldRange v ι p)).hom y = x :=
  exists_cofinal_brauerInflation_eq (finiteCompletionFieldRange v ι)
    (fun E => exists_le_finiteLevelCompletionRange v ι E.toIntermediateField) x

theorem finiteLevel_brauerInflation_injective (p : GLevel K) :
    Function.Injective (brauerInflation (finiteCompletionFieldRange v ι p)).hom :=
  brauerInflation_injective _

end

end GroundTheory.ProfCoh
