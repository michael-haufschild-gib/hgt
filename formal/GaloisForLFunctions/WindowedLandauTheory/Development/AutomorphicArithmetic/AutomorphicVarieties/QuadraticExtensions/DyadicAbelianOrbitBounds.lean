import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.RationalCyclotomicInertia
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.DyadicFrobeniusIndex
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.NormalJoinIndexBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.RationalPlaceOrbitRepresentatives

/-! In the dyadic cyclotomic tower over an abelian base, the bounded
decomposition index controls the number of orbits of primes added
in the two quadratic steps. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameKummer
open UpperTheory.V.FW

namespace UpperTheory.V.Two

variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def dyadicCyclotomicSubgroup (A : AbF) : Subgroup (G ℚ Ω) :=
  abU Ω A ⊓ (cycZ ℚ Ω 2).ker

instance (A : AbF) : (dyadicCyclotomicSubgroup Ω A).Normal := by
  unfold dyadicCyclotomicSubgroup
  infer_instance

theorem dyadicCyclotomicSubgroup_withI (M : AbF) :
    dyadicCyclotomicSubgroup Ω (withI M) = dyadicCyclotomicSubgroup Ω M := by
  have hK : (cycZ ℚ Ω 2).ker ≤ (galChar Ω 4).ker := cycZ_ker_le_galChar_primePow_ker Ω 2 2
  unfold dyadicCyclotomicSubgroup withI
  rw [abU_sup, abU_cyc, inf_assoc, inf_eq_right.mpr hK]

theorem inertia_le_dyadicCyclotomicSubgroup (M : AbF) (p : ℕ) [Fact p.Prime]
    (hp : p.Coprime (2 * M.m)) (A : ValuationSubring Ω) (hA : A.valuation (p : Ω) < 1) :
    Ine (F := ℚ) A ≤ dyadicCyclotomicSubgroup Ω M := by
  have h₂ := hp.coprime_dvd_right (dvd_mul_right 2 M.m)
  have hM := hp.coprime_dvd_right (dvd_mul_left M.m 2)
  exact le_inf ((inertia_le_galChar_ker Ω M.m A
    (natCast_valuation_not_lt_one A hA hM)).trans (galChar_ker_le_abU Ω M))
    (inertia_le_cycZ_ker Ω 2 A (natCast_valuation_not_lt_one A hA h₂))

theorem placeOrbitBound_dyadicCyclotomicSubgroup (M : AbF) (p c : ℕ) [Fact p.Prime]
    (hpc : (p % 8 = 3 ∧ c = 2) ∨ (p % 16 = 7 ∧ c = 4)) :
    PlaceOrbitBound (dyadicCyclotomicSubgroup Ω M) p (c * M.deg) := by
  classical
  by_cases h : ∃ A : ValuationSubring Ω, A.valuation (p : Ω) < 1
  · obtain ⟨A, hA⟩ := h
    obtain ⟨h₀, hidx⟩ := dyadic_decomposition_index p c A hA hpc
    have hw : (abU Ω M).index ≠ 0 := by
      rw [abU_index]
      exact Subgroup.index_ne_zero_of_finite
    obtain ⟨h₁, hle⟩ := normal_inf_join_index_le (G ℚ Ω) (cycZ ℚ Ω 2).ker (abU Ω M) (Dec (F := ℚ) A) hw h₀
    obtain ⟨T, hT, hp, hcov⟩ := placeOrbitBound_of_decompositionIndex p
      (dyadicCyclotomicSubgroup Ω M) A hA h₁
    refine ⟨T, hT.trans (hle.trans ?_), hp, hcov⟩
    rw [abU_index, mul_comm c]
    exact Nat.mul_le_mul_left M.deg hidx
  · exact ⟨∅, by simp, by simp, fun A hA => (h ⟨A, hA⟩).elim⟩

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.placeOrbitBound_dyadicCyclotomicSubgroup
