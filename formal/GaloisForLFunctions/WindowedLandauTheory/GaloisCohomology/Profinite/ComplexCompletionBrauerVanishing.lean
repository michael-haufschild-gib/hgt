import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-! A complex completion has trivial absolute Galois group, so its
positive-degree continuous unit cohomology vanishes. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField InfinitePlace InfinitePlace.Completion

theorem isZero_cohomology_succ_galUnits_of_isSepClosed
    (F L : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L] [IsSepClosed F]
    (n : ℕ) : Limits.IsZero (cohomology (galUnits.{0} F L) (n + 1)) := by
  have h := (IsSepClosed.algebraMap_bijective (k := F) (K := L)).2
  haveI : Subsingleton Gal(L/F) :=
    ⟨fun σ τ => AlgEquiv.ext fun x => by
      obtain ⟨a, rfl⟩ := h x
      rw [σ.commutes, τ.commutes]⟩
  letI : DiscreteTopology Gal(L/F) := Subsingleton.discreteTopology
  exact (isZero_groupCohomology_succ_of_subsingleton (galUnits.{0} F L) n).of_iso
    (cohomologyIsoGroupCohomology _ _)

theorem isZero_complexCompletionBrauerGroup
    {K : Type} [Field K] [NumberField K] {v : InfinitePlace K}
    (hv : v.IsComplex) (L : Type) [Field L] [Algebra v.Completion L]
    [IsSepClosure v.Completion L] :
    Limits.IsZero (cohomologicalBrauerGroup v.Completion L) := by
  haveI : IsAlgClosed v.Completion :=
    IsAlgClosed.of_ringEquiv ℂ v.Completion (ringEquivComplexOfIsComplex hv).symm
  exact isZero_cohomology_succ_galUnits_of_isSepClosed _ _ 1

end GroundTheory.ProfCoh
