import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.TwistedCokernelLength
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.PadicCyclotomicUnitReduction

/-! Reduction of a p-adic unit is trivial exactly up to the
valuation of its difference from one. -/

open UpperTheory.V.FW
open IsDiscreteValuationRing (addVal)

namespace UpperTheory.V.PropA

variable {l : ℕ} [Fact l.Prime]

theorem mem_ker_redU_iff (a : ℕ) (u : ℤ_[l]ˣ) :
    u ∈ (redU l a).ker ↔ (a : ℕ∞) ≤ vl l ((u : ℤ_[l]) - 1) := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  change PadicInt.toZModPow a (u : ℤ_[l]) = 1 ↔ _
  rw [← (PadicInt.toZModPow a).map_one, ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p]
  simp

theorem addVal_eq_of_mem_ker_redU {a : ℕ} {u : ℤ_[l]ˣ}
    (h : u ∈ (redU l a).ker) (h' : u ∉ (redU l (a + 1)).ker) :
    vl l ((u : ℤ_[l]) - 1) = a := by
  rw [mem_ker_redU_iff] at h h'
  apply le_antisymm _ h
  apply ENat.lt_coe_add_one_iff.mp
  simpa only [Nat.cast_add, Nat.cast_one] using lt_of_not_ge h'

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.addVal_eq_of_mem_ker_redU
