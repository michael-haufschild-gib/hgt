import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.PadicCyclotomicUnitReduction
import GaloisForLFunctions.RHTower.SelbergRamanujanZeroZero
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.Index

/-! If an integer unit differs from one to exact order `a ≥ 2`,
its powers generate every finite layer of the dyadic congruence subgroup
of depth `a`. -/

noncomputable section

namespace UpperTheory.V.FW

private theorem two_pow_pow_sub_one {x : ℤ} {a : ℕ} (ha : 2 ≤ a)
    (hx : (2 : ℤ) ^ a ∣ x - 1) (hx' : ¬ (2 : ℤ) ^ (a + 1) ∣ x - 1) (j : ℕ) :
    (2 : ℤ) ^ (a + j) ∣ x ^ 2 ^ j - 1 ∧
      ¬ (2 : ℤ) ^ (a + j + 1) ∣ x ^ 2 ^ j - 1 := by
  have h4 : (4 : ℤ) ∣ x - 1 := (pow_dvd_pow (2 : ℤ) ha).trans hx
  have h2 : (2 : ℤ) ∣ x - 1 := (show (2 : ℤ) ∣ 4 by exact ⟨2, rfl⟩).trans h4
  have hn : ¬ (2 : ℤ) ∣ x := by
    intro h
    have hn' : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h h2
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_unit (isUnit_iff_dvd_one.mpr hn')
  have hv : emultiplicity (2 : ℤ) (x - 1) = (a : ℕ∞) :=
    emultiplicity_eq_coe.mpr ⟨hx, hx'⟩
  have e := Int.two_pow_two_pow_sub_pow_two_pow (x := x) (y := 1) j h4 hn
  rw [one_pow, hv, ← Nat.cast_add] at e
  exact emultiplicity_eq_coe.mp e

theorem dyadic_unitsMap_ker_eq_zpowers {x : ℤ} {a n : ℕ} (ha : 2 ≤ a) (han : a ≤ n)
    (hx : (2 : ℤ) ^ a ∣ x - 1) (hx' : ¬ (2 : ℤ) ^ (a + 1) ∣ x - 1)
    (u : (ZMod (2 ^ n))ˣ) (hu : (u : ZMod (2 ^ n)) = (x : ZMod (2 ^ n))) :
    (ZMod.unitsMap (pow_dvd_pow 2 han)).ker = Subgroup.zpowers u := by
  obtain ⟨d, rfl⟩ : ∃ d, n = a + d := ⟨n - a, by omega⟩
  have hdvd : 2 ^ a ∣ 2 ^ (a + d) := pow_dvd_pow _ (Nat.le_add_right _ _)
  have hp (j : ℕ) : u ^ j = 1 ↔ (2 : ℤ) ^ (a + d) ∣ x ^ j - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hu, ← Int.cast_pow,
      ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have huord : orderOf u = 2 ^ d := by
    rcases d with _ | d
    · rw [pow_zero, orderOf_eq_one_iff]
      simpa only [pow_one] using (hp 1).mpr (by simpa only [pow_one, add_zero] using hx)
    · apply orderOf_eq_prime_pow
      · rw [hp, Nat.add_succ]
        exact (two_pow_pow_sub_one ha hx hx' d).2
      · rw [hp]
        exact (two_pow_pow_sub_one ha hx hx' (d + 1)).1
  let K := (ZMod.unitsMap hdvd).ker
  have hcard : Nat.card K = 2 ^ d := by
    have hc := GaloisForLFunctions.RHTower.SelbergRamanujanZeroZero.card_ker_unitsMap _ hdvd
    have htot : (2 ^ (a + d)).totient = 2 ^ d * (2 ^ a).totient := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ a + d),
        Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ a),
        show a + d - 1 = d + (a - 1) by omega, pow_add, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (pow_pos Nat.two_pos a)) (hc.trans htot)
  have huK : u ∈ K := by
    change ZMod.unitsMap hdvd u = 1
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, Units.val_one, MonoidHom.coe_coe, hu, map_intCast, ← sub_eq_zero,
      ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hx
  have hle : Subgroup.zpowers u ≤ K := Subgroup.zpowers_le.mpr huK
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, huord, hcard])).symm

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.dyadic_unitsMap_ker_eq_zpowers
