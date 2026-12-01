import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicUnitReductionClosure
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicPrincipalUnitValuation
import GaloisForLFunctions.RHTower.SelbergRamanujanZeroZero

/-! A principal unit of exact depth generates each finite congruence
quotient from that depth, and hence generates the closed subgroup. -/

open UpperTheory.V.FW
open IsDiscreteValuationRing (addVal)

namespace UpperTheory.V.PropA

variable {l : ℕ} [Fact l.Prime]

theorem natCard_unitsMap_primePower_ker (l : ℕ) [Fact l.Prime] {a : ℕ}
    (ha : 0 < a) (d : ℕ) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_right a d))).ker = l ^ d := by
  have hp : l.Prime := Fact.out
  letI : NeZero (l ^ (a + d)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc := GaloisForLFunctions.RHTower.SelbergRamanujanZeroZero.card_ker_unitsMap
    _ (pow_dvd_pow l (Nat.le_add_right a d))
  have ht : (l ^ (a + d)).totient = l ^ d * (l ^ a).totient := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < a + d),
      Nat.totient_prime_pow hp ha, show a + d - 1 = d + (a - 1) by omega,
      pow_add, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (pow_pos hp.pos a)) (hc.trans ht)

theorem finite_congruence_eq_zpowers {a : ℕ} {u : ℤ_[l]ˣ}
    (hu : IsLevel l (u : ℤ_[l]) a) (d : ℕ) :
    (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_right a d))).ker =
      Subgroup.zpowers (redU l (a + d) u) := by
  have hp : l.Prime := Fact.out
  letI : NeZero (l ^ (a + d)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set K := (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_right a d))).ker
  let w := redU l (a + d) u
  have hpow (j : ℕ) : w ^ l ^ j = 1 ↔ d ≤ j := by
    rw [← map_pow, ← MonoidHom.mem_ker, mem_ker_redU_iff, Units.val_pow_eq_pow_val,
      addVal_primePower_sub_one hu, Nat.cast_le]
    omega
  have hord : orderOf w = l ^ d := by
    cases d with
    | zero =>
      rw [pow_zero, orderOf_eq_one_iff]
      simpa only [pow_zero, pow_one] using (hpow 0).2 le_rfl
    | succ d =>
      exact orderOf_eq_prime_pow (fun h => Nat.not_succ_le_self _ ((hpow d).1 h))
        ((hpow (d + 1)).2 le_rfl)
  have hcard : Nat.card K = l ^ d := natCard_unitsMap_primePower_ker l hu.2.1 d
  have hmem : w ∈ K := by
    change ZMod.unitsMap _ (redU l (a + d) u) = 1
    rw [map_redU l (Nat.le_add_right a d), ← MonoidHom.mem_ker,
      mem_ker_redU_iff, hu.1]
  have hle : Subgroup.zpowers w ≤ K := Subgroup.zpowers_le.mpr hmem
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hord, hcard])).symm

theorem ker_redU_le_closed_of_exact_depth {H : Subgroup ℤ_[l]ˣ}
    (hH : IsClosed (H : Set ℤ_[l]ˣ)) {u : ℤ_[l]ˣ} (huH : u ∈ H) {a : ℕ}
    (hu : IsLevel l (u : ℤ_[l]) a) : (redU l a).ker ≤ H := by
  intro v hv
  apply mem_closed_subgroup_of_redU hH
  intro b
  have hv' : redU l (a + b) v ∈ (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_right a b))).ker := by
    rw [MonoidHom.mem_ker, map_redU l (Nat.le_add_right a b)]
    exact hv
  rw [finite_congruence_eq_zpowers hu] at hv'
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hv'
  have h := congrArg (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_left b a)))
    (show redU l (a + b) (u ^ i) = redU l (a + b) v by rwa [map_zpow])
  rw [map_redU l (Nat.le_add_left b a), map_redU l (Nat.le_add_left b a)] at h
  exact ⟨u ^ i, H.zpow_mem huH i, h⟩

end UpperTheory.V.PropA

#print axioms UpperTheory.V.PropA.ker_redU_le_closed_of_exact_depth
