import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.OddCyclotomicClassBound
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.ClassFieldRamification.KroneckerWeberByFrobenius
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicExtensionBoundedDegree
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.ClassGroupNormIndex

/-! The uniform odd-prime bound descends from the rational cyclotomic
tower along extensions of bounded relative degree. -/

noncomputable section

open NumberField

namespace UpperTheory.V.FW

theorem ferreroWashington_odd (l : ℕ) [Fact l.Prime] (hl : l ≠ 2)
    (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ r : ℕ, ∀ (n : ℕ) (K' : Type) [Field K'] [NumberField K']
      [Algebra K K'] [IsCyclotomicExtension {l ^ n} K K'],
      Nat.card (ClassGroup (𝓞 K') ⧸ (powMonoidHom l : ClassGroup (𝓞 K') →* ClassGroup (𝓞 K')).range) ≤ l ^ r := by
  obtain ⟨f, D, hf, hf₁, hemb⟩ := exists_cyclotomicExtension_bounded_degree l K (UpperTheory.V.CF.kwHom K)
  obtain ⟨B, n₀, hB⟩ := cyc_odd l hl f hf hf₁
  refine ⟨D * l ^ n₀ * B, ?_⟩
  intro n K' _ _ _ _
  obtain ⟨m, L, iF, iN, iA, iC, hm, hdeg⟩ := hemb n n₀ K'
  letI := iF
  letI := iN
  letI := iA
  letI := iC
  obtain ⟨_, hidx⟩ := hB m hm L
  have hnorm := desc K' L l
  have hkey : (powR (Cl K') l).index ≤ D * l ^ n₀ * B :=
    hnorm.trans (Nat.mul_le_mul hdeg hidx)
  exact hkey.trans (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.ferreroWashington_odd
