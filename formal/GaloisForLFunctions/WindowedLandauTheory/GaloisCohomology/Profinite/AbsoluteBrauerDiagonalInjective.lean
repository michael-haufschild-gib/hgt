import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteBrauerDiagonal
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteIdeleCohomologyExactness

/-! Hilbert 90 for idele classes makes the diagonal map on Brauer groups
injective. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.Global

theorem absoluteBrauerDiagonal_injective (K : FiniteSubfield) :
    Function.Injective (absoluteBrauerDiagonal K) :=
  (absoluteIdeleBrauerIso K).toLinearEquiv.injective.comp
    ((injective_cohomologyMap_units_ideles K).comp
      (numberFieldUnitCohomologyAddEquiv K 2).symm.injective)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.absoluteBrauerDiagonal_injective
