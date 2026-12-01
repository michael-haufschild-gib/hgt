import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.ClosedDyadicPrincipalUnits
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalTameInertiaGenerator
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global

/-! A rational Frobenius acts cyclotomically by the residue prime.
Its square and its residue modulo the first congruence layer give the
dyadic decomposition-index bounds in the two required congruence classes. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.TameKummer

namespace UpperTheory.V.FW

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem dyadic_index_le_of_prime_congruence {H : Subgroup ℤ_[2]ˣ} (hH : IsClosed (H : Set ℤ_[2]ˣ))
    (u : ℤ_[2]ˣ) (hu : u ∈ H) (p c : ℕ) (hp : (u : ℤ_[2]) = p)
    (hpc : (p % 8 = 3 ∧ c = 2) ∨ (p % 16 = 7 ∧ c = 4)) :
    H.index ≠ 0 ∧ H.index ≤ c := by
  rcases hpc with ⟨hp8, rfl⟩ | ⟨hp16, rfl⟩
  · let k := p / 8
    have hk : p = 8 * k + 3 := by dsimp [k]; omega
    have e : (p : ℤ) ^ 2 - 1 = 16 * (4 * (k : ℤ) ^ 2 + 3 * k) + 8 := by
      rw [hk]
      push_cast
      ring
    have h₁ : (2 : ℤ) ^ 3 ∣ (p : ℤ) ^ 2 - 1 := by
      rw [e]
      exact ⟨2 * (4 * (k : ℤ) ^ 2 + 3 * k) + 1, by ring⟩
    have h₂ : ¬ (2 : ℤ) ^ (3 + 1) ∣ (p : ℤ) ^ 2 - 1 := by
      rw [e]
      generalize 4 * (k : ℤ) ^ 2 + 3 * k = m
      rintro ⟨j, hj⟩
      norm_num at hj
      omega
    have h₃ : ¬ (2 : ℤ) ^ 3 ∣ (p : ℤ) - 1 := by
      rw [hk]
      rintro ⟨j, hj⟩
      push_cast at hj
      norm_num at hj
      omega
    obtain ⟨h₀, hidx⟩ := dyadic_index_le_of_exact_congruence hH u hu p 3 hp (by omega) h₁ h₂ h₃
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ 3)] at hidx
    norm_num at hidx
    exact ⟨h₀, by omega⟩
  · let k := p / 16
    have hk : p = 16 * k + 7 := by dsimp [k]; omega
    have e : (p : ℤ) ^ 2 - 1 = 32 * (8 * (k : ℤ) ^ 2 + 7 * k + 1) + 16 := by
      rw [hk]
      push_cast
      ring
    have h₁ : (2 : ℤ) ^ 4 ∣ (p : ℤ) ^ 2 - 1 := by
      rw [e]
      exact ⟨2 * (8 * (k : ℤ) ^ 2 + 7 * k + 1) + 1, by ring⟩
    have h₂ : ¬ (2 : ℤ) ^ (4 + 1) ∣ (p : ℤ) ^ 2 - 1 := by
      rw [e]
      generalize 8 * (k : ℤ) ^ 2 + 7 * k + 1 = m
      rintro ⟨j, hj⟩
      norm_num at hj
      omega
    have h₃ : ¬ (2 : ℤ) ^ 4 ∣ (p : ℤ) - 1 := by
      rw [hk]
      rintro ⟨j, hj⟩
      push_cast at hj
      norm_num at hj
      omega
    obtain ⟨h₀, hidx⟩ := dyadic_index_le_of_exact_congruence hH u hu p 4 hp (by omega) h₁ h₂ h₃
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ 4)] at hidx
    norm_num at hidx
    exact ⟨h₀, by omega⟩

theorem dyadic_decomposition_index {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (p c : ℕ) [Fact p.Prime] (A : ValuationSubring Ω) (hp : A.valuation (p : Ω) < 1)
    (hpc : (p % 8 = 3 ∧ c = 2) ∨ (p % 16 = 7 ∧ c = 4)) :
    ((cycZ ℚ Ω 2).ker ⊔ Dec (F := ℚ) A).index ≠ 0 ∧
      ((cycZ ℚ Ω 2).ker ⊔ Dec (F := ℚ) A).index ≤ c := by
  have hv := isPlaceOver_rationalPrimePlace A p hp
  have h₂ : (2 : 𝓞 ℚ) ∉ (rationalPrimePlace p).asIdeal := by
    intro h
    change (2 : 𝓞 ℚ) ∈ Ideal.span {(p : 𝓞 ℚ)} at h
    have hd := map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp h)
    have he : (p : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa only [map_natCast, Nat.cast_ofNat, map_ofNat] using hd
    have hp₂ : p ∣ 2 := Int.natCast_dvd_natCast.mp he
    rcases (Nat.dvd_prime Nat.prime_two).mp hp₂ with e | e <;> subst p <;> omega
  obtain ⟨σ, hσ⟩ := exists_isFrob hv
  let χ := cycZ ℚ Ω 2
  let H := (Dec (F := ℚ) A).map χ
  have hH : IsClosed (H : Set ℤ_[2]ˣ) :=
    ((isClosed_Dec (F := ℚ) A).isCompact.image (continuous_cycZ ℚ Ω 2)).isClosed
  have hχ : (χ σ : ℤ_[2]) = p := by
    rw [show (χ σ : ℤ_[2]) = (normV (rationalPrimePlace p) : ℤ_[2]) from cycZ_of_isFrob h₂ hv hσ,
      normV_rationalPrimePlace]
  obtain ⟨h₀, hidx⟩ := dyadic_index_le_of_prime_congruence hH (χ σ)
    ⟨σ, hσ.1, rfl⟩ p c hχ hpc
  have he : χ.ker ⊔ Dec (F := ℚ) A = H.comap χ := by
    rw [show H = (Dec (F := ℚ) A).map χ from rfl, Subgroup.comap_map_eq, sup_comm]
  rw [he, Subgroup.index_comap]
  have hrel : H.relIndex ⊤ ≠ 0 := by rwa [Subgroup.relIndex_top_right]
  refine ⟨fun e => hrel (Subgroup.relIndex_eq_zero_of_le_right le_top e), ?_⟩
  exact (Subgroup.relIndex_le_of_le_right le_top hrel).trans (by rwa [Subgroup.relIndex_top_right])

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.dyadic_decomposition_index
