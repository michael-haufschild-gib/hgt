import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.OddFerreroWashington
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.DyadicCyclotomicClassBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.PublishedTheorems.FerreroWashingtonStatement

/-! The odd and dyadic rational cyclotomic bounds give the uniform
class-group rank bound for cyclotomic towers of abelian number fields. -/

noncomputable section

open NumberField

namespace UpperTheory.V.FW

theorem ferreroWashington : Published.FerreroWashington := by
  intro l _ K _ _ _ _
  by_cases hl : l = 2
  · subst l
    obtain ⟨f, D, hf, hf₁, hemb⟩ :=
      exists_cyclotomicExtension_bounded_degree 2 K (UpperTheory.V.CF.kwHom K)
    obtain ⟨B, n₀, hB⟩ := cyc_two f hf hf₁
    refine ⟨D * 2 ^ n₀ * B, ?_⟩
    intro n K' _ _ _ _
    obtain ⟨m, L, iF, iN, iA, iC, hm, hdeg⟩ := hemb n n₀ K'
    letI := iF
    letI := iN
    letI := iA
    letI := iC
    obtain ⟨_, hidx⟩ := hB m hm L
    have hc : (powR (Cl K') 2).index ≤ D * 2 ^ n₀ * B :=
      (desc K' L 2).trans (Nat.mul_le_mul hdeg hidx)
    exact hc.trans (Nat.lt_pow_self (by decide : 1 < 2)).le
  · exact ferreroWashington_odd l hl K

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.ferreroWashington
