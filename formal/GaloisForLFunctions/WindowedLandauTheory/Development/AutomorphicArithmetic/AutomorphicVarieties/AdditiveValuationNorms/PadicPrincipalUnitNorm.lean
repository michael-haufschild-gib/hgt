import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicPrincipalUnitValuation

/-! Powers of a p-adic principal unit at a valid cyclotomic level
scale the distance between integer exponents by a fixed norm. -/

open IsDiscreteValuationRing (addVal)

namespace UpperTheory.V.PropA

variable {l : ℕ} [Fact l.Prime]

private theorem norm_le_of_dvd {x y : ℤ_[l]} (h : x ∣ y) : ‖y‖ ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one z)

private theorem norm_eq_of_addVal {x y : ℤ_[l]} (h : addVal ℤ_[l] x = addVal ℤ_[l] y) :
    ‖x‖ = ‖y‖ :=
  le_antisymm (norm_le_of_dvd (IsDiscreteValuationRing.addVal_le_iff_dvd.mp h.ge))
    (norm_le_of_dvd (IsDiscreteValuationRing.addVal_le_iff_dvd.mp h.le))

theorem lteNorm (l : ℕ) [Fact l.Prime] (u : ℤ_[l]) (c : ℕ) (hc : IsLevel l u c) :
    ‖u‖ = 1 ∧ (l : ℤ_[l]) ∣ u - 1 ∧
      ∀ j a b : ℕ, ‖(u ^ l ^ j) ^ a - (u ^ l ^ j) ^ b‖ =
        ((l : ℝ) ^ (j + c))⁻¹ * ‖(a : ℤ_[l]) - b‖ := by
  have hv := hc.1
  have hc₁ := hc.2.1
  have hval : addVal ℤ_[l] (l : ℤ_[l]) = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
  have hdvd : (l : ℤ_[l]) ∣ u - 1 := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hval]
    change 1 ≤ vl l (u - 1)
    rw [hv]
    exact_mod_cast hc₁
  have hn : ‖u - 1‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 hdvd
  have hu : ‖u‖ = 1 := by
    have h := PadicInt.norm_eq_of_norm_add_lt_right (z1 := u) (z2 := -1)
      (by simpa only [norm_neg, norm_one, ← sub_eq_add_neg] using hn)
    simpa only [norm_neg, norm_one] using h
  have hpower (j d : ℕ) : ‖(u ^ l ^ j) ^ d - 1‖ =
      ((l : ℝ) ^ (j + c))⁻¹ * ‖(d : ℤ_[l])‖ := by
    have hcal := addVal_power_sub_one hc (l ^ j * d)
    simp only [vl] at hcal
    rw [pow_mul u (l ^ j) d, Nat.cast_mul, Nat.cast_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_pow, hval, nsmul_one] at hcal
    have heq : addVal ℤ_[l] ((u ^ l ^ j) ^ d - 1) =
        addVal ℤ_[l] ((l : ℤ_[l]) ^ (j + c) * (d : ℤ_[l])) := by
      rw [hcal, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
        hval, nsmul_one, Nat.cast_add, ← add_assoc, add_comm (c : ℕ∞) (j : ℕ∞)]
    rw [norm_eq_of_addVal heq, norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
  have hordered (j a b : ℕ) (hab : b ≤ a) :
      ‖(u ^ l ^ j) ^ a - (u ^ l ^ j) ^ b‖ =
        ((l : ℝ) ^ (j + c))⁻¹ * ‖(a : ℤ_[l]) - b‖ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, ← mul_sub_one, norm_mul, norm_pow, norm_pow, hu, one_pow, one_pow,
      one_mul, hpower, Nat.cast_add, add_sub_cancel_left]
  refine ⟨hu, hdvd, fun j a b => ?_⟩
  rcases le_total b a with hab | hba
  · exact hordered j a b hab
  · rw [norm_sub_rev ((u ^ l ^ j) ^ a), norm_sub_rev (a : ℤ_[l])]
    exact hordered j b a hba

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.lteNorm
