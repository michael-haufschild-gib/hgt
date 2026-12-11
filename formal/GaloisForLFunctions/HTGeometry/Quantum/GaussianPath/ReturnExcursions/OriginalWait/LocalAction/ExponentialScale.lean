import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.SignCatalog
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Entropy

/-! # A doubly exponential integrated coupling budget misses most signs -/
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
noncomputable section

/-- At integrated coupling radius 2^P the full generator quarter-net
uses at most 24 bits per group of 64 energy lines. -/
theorem generator_entropy (n : ℕ) (hn : 64 ≤ n+2) :
    let K := n+2
    let P := nearHilbertContinuousCircuitBudget K
    let m := Fintype.card (PathLabel n)
    (1+8*(2:ℝ)^P*Real.sqrt m)^m ≤ (2:ℝ)^(24*(2^K/64)) := by
  intro K P m
  have hcount : m=(n+2)*3+(n+1)*(3*3) := by simp only [m,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hm : m ≤ 12*(K+1) := by dsimp only [K]; omega
  have hm₀ : 1 ≤ m := by omega
  have hbig := dimension_dominates_speed (n:=K) hn
  have hdeg : K+1 ≤ P := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*(K+1))).mpr
    simpa only [sq,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hbig
  have hlin : 1+8*m ≤ 2^P := calc
    _ ≤ 64*(K+1)^2 := by
      have hh : 2*(K+1) ≤ (K+1)^2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by change 2 ≤ n+2+1; omega)
      omega
    _ ≤ 2^K := hbig
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : Real.sqrt (m:ℝ) ≤ m := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    exact_mod_cast (show m ≤ m^2 by rw [sq]; exact Nat.le_mul_self _)
  have hbase : 1+8*((2:ℝ)^P)*Real.sqrt m ≤ (2:ℝ)^(2*P) := calc
    _ ≤ ((2:ℝ)^P)*(1+8*(m:ℝ)) := by
      have ha : 1 ≤ (2:ℝ)^P := one_le_pow₀ (by norm_num)
      linarith only [ha,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*(2:ℝ)^P)]
    _ ≤ (2:ℝ)^P*(2:ℝ)^P := mul_le_mul_of_nonneg_left (by exact_mod_cast hlin) (by positivity)
    _ = _ := by rw [←pow_add,two_mul]
  have hpay : P*(64*(K+1)) ≤ 2^K := Nat.div_mul_le_self ..
  have hp : P*(K+1) ≤ 2^K/64 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0<64)).mpr
    simpa only [Nat.mul_assoc,Nat.mul_comm 64] using hpay
  have he : 2*P*m ≤ 24*(2^K/64) := calc
    _ ≤ 2*P*(12*(K+1)) := Nat.mul_le_mul_left _ hm
    _ = 24*(P*(K+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
  have h := pow_le_pow_left₀ (by positivity) hbase m
  rw [←pow_mul] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)

/-- The bound on accessible signs is uniform in the energy basis and
the unitary from which the local generator starts. -/
theorem large_radius_card {n d : ℕ} (e : (Fin (n+2)→Bool)≃Fin (d+1)) (V W : unitary (Reg (n+2)))
    (hn : 64 ≤ n+2) :
    let K := n+2
    let P := nearHilbertContinuousCircuitBudget K
    (reachableSigns e V W ((2:ℝ)^P)).card ≤ 2^(2^K/2) := by
  intro K P
  have h := (reachableSigns_card e V W (B:=(2:ℝ)^P) (by positivity)).trans (generator_entropy n hn)
  have hsmall : 24*(2^K/64) ≤ 2^K/2 := by omega
  exact_mod_cast h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hsmall)

#print axioms large_radius_card
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
