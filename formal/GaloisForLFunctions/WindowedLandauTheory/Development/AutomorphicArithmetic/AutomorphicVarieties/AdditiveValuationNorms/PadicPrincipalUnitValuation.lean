import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.DiscreteValuationLiftingExponent
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.TwistedCokernelLength

/-! At a valid congruence depth, the valuation of a principal-unit
power minus one is the depth plus the valuation of the exponent. -/

open IsDiscreteValuationRing (addVal)

namespace UpperTheory.V.PropA

variable {l : ℕ} [Fact l.Prime]

theorem addVal_power_sub_one {u : ℤ_[l]} {a : ℕ} (hu : IsLevel l u a) (d : ℕ) :
    vl l (u ^ d - 1) = (a : ℕ∞) + vl l (d : ℤ_[l]) := by
  have hp : l.Prime := Fact.out
  have hval : addVal ℤ_[l] (l : ℤ_[l]) = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
  obtain ⟨hv, ha, ha₂⟩ := hu
  have hlt : 1 < (l - 1) * a := by
    by_cases h : l = 2
    · simp only [h, Nat.reduceSub, one_mul]
      exact Nat.lt_of_succ_le (ha₂ h)
    · have hsub : 2 ≤ l - 1 := by have := hp.two_le; omega
      exact (show 1 < 2 * 1 by omega).trans_le (Nat.mul_le_mul hsub ha)
  have hc : addVal ℤ_[l] (l : ℤ_[l]) < ((l - 1 : ℕ) : ℕ∞) * addVal ℤ_[l] (u - 1) := by
    rw [hval, show addVal ℤ_[l] (u - 1) = a from hv]
    exact_mod_cast hlt
  have hd : (l : ℤ_[l]) ∣ u - 1 := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hval, show addVal ℤ_[l] (u - 1) = a from hv]
    exact_mod_cast ha
  have hmem : u - 1 ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact (PadicInt.norm_lt_one_iff_dvd _).2 hd
  have hlmem : (l : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] :=
    (IsLocalRing.mem_maximalIdeal _).2 PadicInt.irreducible_p.not_isUnit
  have h := addVal_one_add_pow hp hlmem d (u - 1) hmem hc
  rwa [show 1 + (u - 1) = u by abel, show addVal ℤ_[l] (u - 1) = a from hv] at h

theorem addVal_primePower_sub_one {u : ℤ_[l]} {a : ℕ} (hu : IsLevel l u a) (j : ℕ) :
    vl l (u ^ l ^ j - 1) = (a + j : ℕ) := by
  rw [addVal_power_sub_one hu, Nat.cast_pow, vl, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p, nsmul_one, Nat.cast_add]

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.addVal_primePower_sub_one
