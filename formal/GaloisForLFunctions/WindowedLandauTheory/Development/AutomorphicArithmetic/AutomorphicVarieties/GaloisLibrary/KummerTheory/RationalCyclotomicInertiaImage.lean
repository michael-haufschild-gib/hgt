import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalPrimePowerCyclotomicInertia
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicUnitReductionClosure

/-! At its own prime, the rational cyclotomic character maps
absolute inertia onto the p-adic unit group. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.PropA UpperTheory.V.FW

namespace UpperTheory.V.Kum

theorem exists_inertia_cycZ_rat
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω)
    (hA : A.valuation (l : Ω) < 1) (u : ℤ_[l]ˣ) :
    ∃ σ ∈ Ine (F := ℚ) A, cycZ ℚ Ω l σ = u := by
  let H := (Ine (F := ℚ) A).map (cycZ ℚ Ω l)
  have hH : IsClosed (H : Set ℤ_[l]ˣ) :=
    ((isClosed_Ine (F := ℚ) A).isCompact.image (continuous_cycZ ℚ Ω l)).isClosed
  exact mem_closed_subgroup_of_redU hH fun n => by
    obtain ⟨σ, hσ, he⟩ := exists_inertia_cycZ_reduction_rat Ω l A hA u n
    refine ⟨cycZ ℚ Ω l σ, ⟨σ, hσ, rfl⟩, Units.ext ?_⟩
    exact he

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_inertia_cycZ_rat
