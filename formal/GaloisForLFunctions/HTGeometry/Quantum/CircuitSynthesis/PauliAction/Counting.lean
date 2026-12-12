import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Correction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Scale

/-! # Counting the Pauli rotations retained at a given cutoff -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
variable {K : ℕ}

theorem sweep_bound (hk : 1 ≤ K) (L : ℕ) :
    sweepCost K L ≤ (K+1)*((K*3)^L*(2*L+1)) := by
  let f (k : ℕ) : ℝ := if k ≤ L then ((2*L+1:ℕ):ℝ) else 0
  have h (k : ℕ) : ((K.choose k * 3^k:ℕ):ℝ) * f k ≤
      (((K*3)^L * (2*L+1):ℕ):ℝ) := by
    unfold f
    split
    next h =>
      have hh : K.choose k * 3^k ≤ (K*3)^L := by
        apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<K*3) h)
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow K k)
      exact_mod_cast Nat.mul_le_mul_right (2*L+1) hh
    next => rw [mul_zero]; positivity
  have he : (sweepCost K L:ℝ) = ∑ P : Label K, f (pauliWeight P) := by
    simp only [sweepCost,Nat.cast_sum,price,f,apply_ite Nat.cast,Nat.cast_zero]
  rw [←Nat.cast_le (α:=ℝ),he,sum_pauliWeightFunction_eq_sum_choose_threePow]
  apply (sum_le_sum fun k _ => h k).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul,←Nat.cast_mul]

private theorem word_bound (K : ℕ) :
    (K*3)^cutoff K ≤ 2^(3*scale K) := by
  have h₀ : 1 ≤ bits K := Nat.succ_pos _
  have h : K*3 ≤ 2^(3*bits K) := by
    apply le_trans _ (Nat.pow_le_pow_right (by norm_num : 0<2) (by omega : bits K+2 ≤ 3*bits K))
    rw [pow_add]
    have := bit_price K
    omega
  apply (Nat.pow_le_pow_left h (cutoff K)).trans_eq
  rw [←pow_mul,scale,mul_assoc]

theorem price_bound (hk : 1 ≤ K) :
    rounds K * sweepCost K (cutoff K) ≤ 2^(12*scale K) := by
  let R := scale K
  have hR : 1 ≤ R := scale_pos K
  have hc := cutoff_le K
  have hl : cutoff K ≤ 2^R := hc.trans Nat.lt_two_pow_self.le
  have h₁ : rounds K ≤ 2^(5*R) := by
    calc
      _ ≤ 8*2^R*2^R := Nat.mul_le_mul (Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le) hl
      _ = 2^(3+R+R) := by rw [pow_add,pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : K+1 ≤ 2^R := (bit_price K).trans (Nat.pow_le_pow_right (by norm_num) (bits_le K))
  have h₃ : 2*cutoff K+1 ≤ 2^(3*R) := by
    apply le_trans _ (Nat.pow_le_pow_right (by norm_num : 0<2) (by omega : R+2 ≤ 3*R))
    rw [pow_add]
    have hi : 0 < 2^R := Nat.two_pow_pos _
    omega
  apply (Nat.mul_le_mul h₁ ((sweep_bound hk _).trans
    (Nat.mul_le_mul h₂ (Nat.mul_le_mul (word_bound K) h₃)))).trans_eq
  dsimp only [R]
  rw [←pow_add,←pow_add,←pow_add]
  congr 1
  ring

#print axioms price_bound

end
end GaloisForLFunctions.HTGeometry.PauliAction
