import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceLevelToLocalCochains
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCompletionBrauerInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerCohomologyThroughCompletion

/-! Evaluation at a chosen finite completion identifies each relative
semilocal group with its image in the absolute local Brauer group. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GroundTheory.Global GlobalTheory.Reciprocity
open scoped GlobalTheory.Reciprocity.AdicLiesOver

variable {K : FiniteSubfield} (v : HeightOneSpectrum (𝓞 K.1))
  (ι : AlgebraicClosure ℚ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))

private abbrev baseCompletion (K : FiniteSubfield) (v : HeightOneSpectrum (𝓞 K.1)) :=
  v.adicCompletion K.1

local notation "Fᵥ" => baseCompletion K v
local notation "Ω" => AlgebraicClosure Fᵥ
local notation "P" => finiteLevelCompletionPair v ι

local instance : CharZero Fᵥ :=
  charZero_of_injective_algebraMap (algebraMap K.1 Fᵥ).injective

private def finiteRelativeCochains (p : GLevel K) :
    let w := (P p).1
    cochainsComplex (idelePlaceRep K.1 p.1.1 (.inr v)) ⟶
      cochainsComplex (galUnitsZ Fᵥ (w.val.adicCompletion p.1.1)) := by
  let w := (P p).1
  exact cochainsMapAlong (A := idelePlaceRep K.1 p.1.1 (.inr v))
    (finitePlaceGroupHom v w) (continuous_finitePlaceGroupHom v w) (finitePlaceEval v w)

private abbrev finiteRelativeEval (p : GLevel K) :=
  HomologicalComplex.homologyMap (finiteRelativeCochains v ι p) 2

def finitePlaceLevelBrauerEval (p : GLevel K) :
    cohomology (idelePlaceRep K.1 p.1.1 (.inr v)) 2 →+ galoisBrauerGroup Fᵥ Ω :=
  brauerThroughCompletion (F := Fᵥ) (finiteRelativeEval v ι p) (P p).2

private theorem isIso_finiteRelativeEval (p : GLevel K) :
    IsIso (finiteRelativeEval v ι p) :=
  isIso_finitePlaceCohomologyEval v (P p).1 2

theorem scalar_finitePlaceLevelBrauerEval (p : GLevel K)
    (x : cohomology (idelePlaceRep K.1 p.1.1 (.inr v)) 2) :
    continuousUnitCohomologyScalarAddEquiv (galUnitsHom Fᵥ Ω) 2 (finitePlaceLevelBrauerEval v ι p x) =
      (HomologicalComplex.homologyMap (finitePlaceLevelToLocalCochains v ι p) 2).hom x :=
  scalar_brauerThroughCompletion_homologyMap_comp (F := Fᵥ)
    (finiteRelativeCochains v ι p) (P p).2 x

theorem finitePlaceLevelBrauerEval_injective (p : GLevel K) :
    Function.Injective (finitePlaceLevelBrauerEval v ι p) :=
  injective_brauerThroughCompletion (F := Fᵥ) (finiteRelativeEval v ι p) (P p).2
    (isIso_finiteRelativeEval v ι p)

theorem exists_finitePlaceLevelBrauerEval_eq (z : galoisBrauerGroup Fᵥ Ω) :
    ∃ (p : GLevel K) (x : cohomology (idelePlaceRep K.1 p.1.1 (.inr v)) 2),
      finitePlaceLevelBrauerEval v ι p x = z := by
  obtain ⟨p, y, hy⟩ := exists_finiteLevel_brauerInflation_eq v ι z
  have hz : z ∈ Set.range (finitePlaceLevelBrauerEval v ι p) :=
    (range_brauerThroughCompletion (F := Fᵥ) (finiteRelativeEval v ι p) (P p).2
      (isIso_finiteRelativeEval v ι p)).symm ▸ ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hz
  exact ⟨p, x, hx⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.scalar_finitePlaceLevelBrauerEval
#print axioms GroundTheory.ProfCoh.finitePlaceLevelBrauerEval_injective
#print axioms GroundTheory.ProfCoh.exists_finitePlaceLevelBrauerEval_eq
