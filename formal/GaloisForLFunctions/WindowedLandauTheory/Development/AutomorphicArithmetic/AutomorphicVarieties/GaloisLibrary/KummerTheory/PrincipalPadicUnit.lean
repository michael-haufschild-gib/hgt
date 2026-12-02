import Mathlib.NumberTheory.Padics.PadicIntegers

/-! One plus a positive power of the residue characteristic is a p-adic unit. -/

namespace UpperTheory.V.Kum

theorem exists_principalPadicUnit (l c : ℕ) [Fact l.Prime] (hc : 1 ≤ c) :
    ∃ u : ℤ_[l]ˣ, (u : ℤ_[l]) = 1 + (l : ℤ_[l]) ^ c := by
  have h : ‖(l : ℤ_[l]) ^ c‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_pow_self _ (by omega))
  have hnorm : ‖(1 : ℤ_[l]) + (l : ℤ_[l]) ^ c‖ = 1 := by
    have hne : ‖(1 : ℤ_[l])‖ ≠ ‖(l : ℤ_[l]) ^ c‖ := by
      rw [norm_one]
      exact h.ne'
    rw [PadicInt.norm_add_eq_max_of_ne hne, norm_one, max_eq_left h.le]
  exact ⟨(PadicInt.isUnit_iff.2 hnorm).unit, rfl⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_principalPadicUnit
