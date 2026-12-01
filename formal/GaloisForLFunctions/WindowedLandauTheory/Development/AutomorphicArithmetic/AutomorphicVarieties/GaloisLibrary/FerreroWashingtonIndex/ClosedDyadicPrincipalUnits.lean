import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.DyadicPrincipalUnitPowers
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicUnitReductionSection
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! The finite layers determine a closed subgroup of the dyadic unit
group. Exact congruence depth of an integer generator therefore bounds
the index of a closed subgroup containing it. -/

noncomputable section

namespace UpperTheory.V.FW

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem mem_ker_redU_two_iff (a : ℕ) (u : ℤ_[2]ˣ) :
    u ∈ (redU 2 a).ker ↔ (2 : ℤ_[2]) ^ a ∣ (u : ℤ_[2]) - 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  change PadicInt.toZModPow a (u : ℤ_[2]) = 1 ↔ _
  rw [← (PadicInt.toZModPow a).map_one, ← sub_eq_zero, ← map_sub,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

private theorem exists_redU_ker_subset_two {S : Set ℤ_[2]ˣ} (hS : S ∈ nhds (1 : ℤ_[2]ˣ)) :
    ∃ a, ((redU 2 a).ker : Set ℤ_[2]ˣ) ⊆ S := by
  have h := Units.isOpenEmbedding_val.isOpenMap.image_mem_nhds hS
  simp only [Units.val_one] at h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨a, fun u hu => ?_⟩
  have hnorm : ‖(u : ℤ_[2]) - 1‖ ≤ (2 : ℝ) ^ (-a : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ a).mpr
      (Ideal.mem_span_singleton.mpr ((mem_ker_redU_two_iff a u).mp hu))
  have hm : (u : ℤ_[2]) ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine hnorm.trans_lt ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  obtain ⟨v, hv, he⟩ := hb hm
  rwa [← Units.val_injective he]

private theorem mem_closed_dyadic_subgroup_of_redU {H : Subgroup ℤ_[2]ˣ} (hH : IsClosed (H : Set ℤ_[2]ˣ))
    {u : ℤ_[2]ˣ} (hu : ∀ b, ∃ v ∈ H, redU 2 b v = redU 2 b u) : u ∈ H := by
  change u ∈ (H : Set ℤ_[2]ˣ)
  rw [← hH.closure_eq, mem_closure_iff_nhds]
  intro S hS
  have h : (fun x => u * x) ⁻¹' S ∈ nhds (1 : ℤ_[2]ˣ) := by
    have hc : Continuous (fun x : ℤ_[2]ˣ => u * x) := continuous_const.mul continuous_id
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [mul_one] using hS
  obtain ⟨b, hb⟩ := exists_redU_ker_subset_two h
  obtain ⟨v, hv, he⟩ := hu b
  have hker : u⁻¹ * v ∈ (redU 2 b).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  refine ⟨v, ?_, hv⟩
  have hmem : u * (u⁻¹ * v) ∈ S := hb hker
  rwa [mul_inv_cancel_left] at hmem

theorem ker_redU_two_le_closed_subgroup {H : Subgroup ℤ_[2]ˣ} (hH : IsClosed (H : Set ℤ_[2]ˣ))
    (u : ℤ_[2]ˣ) (hu : u ∈ H) {x : ℤ} (hux : (u : ℤ_[2]) = (x : ℤ_[2]))
    {a : ℕ} (ha : 2 ≤ a) (hx : (2 : ℤ) ^ a ∣ x - 1)
    (hx' : ¬ (2 : ℤ) ^ (a + 1) ∣ x - 1) :
    (redU 2 a).ker ≤ H := by
  intro v hv
  apply mem_closed_dyadic_subgroup_of_redU hH
  intro b
  let n := a + b
  let h : 2 ^ a ∣ 2 ^ n := pow_dvd_pow _ (Nat.le_add_right a b)
  have hvn : redU 2 n v ∈ (ZMod.unitsMap h).ker := by
    rw [MonoidHom.mem_ker, map_redU 2 (Nat.le_add_right a b) h]
    exact hv
  have hue : (redU 2 n u : ZMod (2 ^ n)) = (x : ZMod (2 ^ n)) := by
    change PadicInt.toZModPow n (u : ℤ_[2]) = _
    rw [hux, map_intCast]
  rw [dyadic_unitsMap_ker_eq_zpowers ha (Nat.le_add_right a b) hx hx' _ hue] at hvn
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hvn
  let hb : 2 ^ b ∣ 2 ^ n := pow_dvd_pow _ (Nat.le_add_left b a)
  have he := congrArg (ZMod.unitsMap hb) (show redU 2 n (u ^ j) = redU 2 n v by rwa [map_zpow])
  rw [map_redU 2 (Nat.le_add_left b a) hb, map_redU 2 (Nat.le_add_left b a) hb] at he
  exact ⟨u ^ j, H.zpow_mem hu j, he⟩

theorem dyadic_index_le_of_exact_congruence {H : Subgroup ℤ_[2]ˣ} (hH : IsClosed (H : Set ℤ_[2]ˣ))
    (u : ℤ_[2]ˣ) (hu : u ∈ H) (p a : ℕ) (hp : (u : ℤ_[2]) = p) (ha : 2 ≤ a)
    (h₁ : (2 : ℤ) ^ a ∣ (p : ℤ) ^ 2 - 1)
    (h₂ : ¬ (2 : ℤ) ^ (a + 1) ∣ (p : ℤ) ^ 2 - 1)
    (h₃ : ¬ (2 : ℤ) ^ a ∣ (p : ℤ) - 1) :
    H.index ≠ 0 ∧ 2 * H.index ≤ Nat.totient (2 ^ a) := by
  let K := (redU 2 a).ker
  have hu2 : ((u ^ 2 : ℤ_[2]ˣ) : ℤ_[2]) = (((p : ℤ) ^ 2 : ℤ) : ℤ_[2]) := by
    rw [Units.val_pow_eq_pow_val, hp, Int.cast_pow, Int.cast_natCast]
  have hKH : K ≤ H := ker_redU_two_le_closed_subgroup hH (u ^ 2) (H.pow_mem hu 2) hu2 ha h₁ h₂
  have hne : u ∉ K := by
    intro hmem
    apply h₃
    have hd := (mem_ker_redU_two_iff a u).mp hmem
    rw [hp] at hd
    have hm := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) ((p : ℤ_[2]) - 1) a).mpr
      (Ideal.mem_span_singleton.mpr hd)
    have hd' := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := (p : ℤ) - 1) (n := a)).mp (by exact_mod_cast hm)
    exact_mod_cast hd'
  have hKp : 0 < K.index := by
    change 0 < (redU 2 a).ker.index
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  have hKle : K.index ≤ (2 ^ a).totient := by
    change (redU 2 a).ker.index ≤ _
    rw [Subgroup.index_ker, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _
  have he := Subgroup.relIndex_mul_index hKH
  have hr₁ : K.relIndex H ≠ 1 := fun e => hne (Subgroup.relIndex_eq_one.mp e hu)
  have hr₀ : K.relIndex H ≠ 0 := by
    intro e
    rw [e, zero_mul] at he
    exact hKp.ne' he.symm
  refine ⟨?_, (Nat.mul_le_mul_right H.index (by omega : 2 ≤ K.relIndex H)).trans (he.trans_le hKle)⟩
  intro e
  rw [e, mul_zero] at he
  exact hKp.ne' he.symm

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.dyadic_index_le_of_exact_congruence
