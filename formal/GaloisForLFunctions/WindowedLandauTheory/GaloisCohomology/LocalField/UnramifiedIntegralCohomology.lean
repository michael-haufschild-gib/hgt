import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedIntegralTateGroups
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUnramifiedFrobenius
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCohomologyTateComparison

/-! The units of the valuation ring in an unramified extension have zero Galois cohomology in positive degrees. -/

noncomputable section

namespace GroundTheory.LocalField

open CategoryTheory GroundTheory.Global GroundTheory.GroupCoh ValuativeRel

variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem isZero_groupCohomology_integerUnits_of_unramified
    (he : ramificationIndex K L = 1) (n : ℕ) [NeZero n] :
    Limits.IsZero (groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ) n) := by
  letI : IsGalois K L := isGalois_of_unramified K L he
  letI : IsCyclic Gal(L/K) := isCyclic_of_unramified K L he
  letI : CommGroup Gal(L/K) := IsCyclic.commGroup
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  letI : Subsingleton (TateZero Gal(L/K) 𝒪[L]ˣ) :=
    subsingleton_tateZero_integerUnits_of_ramificationIndex_eq_one he
  letI : Subsingleton (TateNegOne Gal(L/K) 𝒪[L]ˣ) :=
    subsingleton_tateNegOne_integerUnits_of_ramificationIndex_eq_one he
  let A := Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ
  have h0 : Nat.card (CycTateZero A.ρ σ) = 1 :=
    (natCard_tateZero_eq (M := 𝒪[L]ˣ) hσ).symm.trans Nat.card_unique
  have h1 : Nat.card (CycTateNegOne A.ρ σ) = 1 :=
    (natCard_tateNegOne_eq (M := 𝒪[L]ˣ) hσ).symm.trans Nat.card_unique
  letI := (Nat.card_eq_one_iff_unique.mp h0).1
  letI := (Nat.card_eq_one_iff_unique.mp h1).1
  exact isZero_groupCohomology_of_cyclicTate A σ hσ n

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.isZero_groupCohomology_integerUnits_of_unramified
