import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic

/-! Taking a fixed power loses only its prime-power contribution to the order.
Prime-power orders in a subgroup give the corresponding divisor of its cardinality. -/

namespace GroundTheory.ProfCoh.CyclotomicLayer

theorem pow_dvd_orderOf_pow {G : Type*} [Group G] [Finite G] (x : G)
    {q : ℕ} (hq : q.Prime) {e c : ℕ} (hc : c ≠ 0)
    (h : q ^ (e + c.factorization q) ∣ orderOf x) : q ^ e ∣ orderOf (x ^ c) := by
  let b := orderOf (x ^ c)
  have hb : b ≠ 0 := (orderOf_pos (x ^ c)).ne'
  have hd : orderOf x ∣ c * b := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_mul]
    exact pow_orderOf_eq_one _
  have hle := (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc hb)).mp (h.trans hd)
  rw [Nat.factorization_mul hc hb, Finsupp.add_apply] at hle
  exact (hq.pow_dvd_iff_le_factorization hb).mpr (by omega)

theorem dvd_natCard_of_forall_pow_dvd_orderOf {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    {m : ℕ} (hm : m ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → ∃ y ∈ A, q ^ m.factorization q ∣ orderOf y) :
    m ∣ Nat.card A := by
  have hA : Nat.card A ≠ 0 := Nat.card_pos.ne'
  refine (Nat.factorization_prime_le_iff_dvd hm hA).1 fun q hq => ?_
  by_cases hqm : q ∣ m
  · obtain ⟨y, hy, hdvd⟩ := h q hq hqm
    have h1 : orderOf y ∣ Nat.card A := by
      have := orderOf_dvd_natCard (⟨y, hy⟩ : A)
      rwa [Subgroup.orderOf_mk] at this
    exact (hq.pow_dvd_iff_le_factorization hA).1 (hdvd.trans h1)
  · rw [Nat.factorization_eq_zero_of_not_dvd hqm]
    exact Nat.zero_le _

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.pow_dvd_orderOf_pow
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.dvd_natCard_of_forall_pow_dvd_orderOf
