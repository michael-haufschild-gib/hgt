import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SeparablePhases.BooleanControl
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SingleCut.HalfBudget

/-! # Exponentially many phase bits below half the original crossing budget -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
open private polynomial_room from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SingleCut.HalfBudget

/-- Total cost of the two independent tables and the nine bond products. -/
def bondCost (m n q : ℕ) : ℕ := 3*2^m+3*2^n+9*(3*2^n+q*readoutCost m n)

/-- Use eight small-register wires per twenty-four physical wires. The full
interaction compiler can spend exponentially many bits on each angle. -/
theorem fractional_register_budget (K : ℕ) (hK : 768 ≤ K) :
    let h := K/24
    let m := 8*h
    2 * bondCost m (K-m) (2^(6*h)) ≤ nearHilbertContinuousCircuitBudget K := by
  intro h m
  let n := K-m
  let Q := 2^(6*h)
  let D := 2^n
  have hh : 32 ≤ h := by dsimp [h]; omega
  have hmn : 2*m ≤ n := by dsimp only [n,m,h]; omega
  have hb : 2^m ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
  have hb₂ : (2^m)^2 ≤ D := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq : 1 ≤ Q := Nat.one_le_pow (6*h) 2 (by decide)
  have hcost : readoutCost m n ≤ (143+12*m)*D := by
    calc
      _ ≤ 3*D+2*(35*D+m*(3*(D*2))+35*D) := by
        dsimp only [readoutCost,D]
        rw [pow_succ (2:ℕ) n]
        gcongr
      _ = _ := by ring
  have hwire : K+1 ≤ 24*(h+1) := by dsimp only [h]; omega
  have hcoeff : (1320+108*m)*(128*(K+1)) ≤ (2048*4096)*(h+2)^2 := by
    calc _ ≤ (1600*(h+2))*(128*(24*(h+1))) := by
            apply Nat.mul_le_mul (by dsimp only [m]; omega) (Nat.mul_le_mul_left 128 hwire)
         _ ≤ _ := by nlinarith only [Nat.zero_le (h^2),Nat.zero_le h]
  have h32 : 2048 ≤ 2^h := by
    calc _ = 2^11 := by norm_num
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hroom : (2048*4096)*(h+2)^2 ≤ 2^(2*h) := by
    calc _ = 2048*(4096*(h+2)^2) := by ring
         _ ≤ 2^h*2^h := Nat.mul_le_mul h32 (polynomial_room h hh)
         _ = _ := by rw [←pow_add]; congr 1; omega
  have hbase : bondCost m n Q ≤ (1320+108*m)*Q*D := by
    calc
      _ ≤ 3*D+3*D+9*(3*D+Q*((143+12*m)*D)) := by
        unfold bondCost; gcongr
      _ ≤ _ := by
        have hqd := Nat.mul_le_mul_right D hq
        nlinarith only [hqd]
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*(K+1))).mpr
  calc
    _ = bondCost m n Q*(128*(K+1)) := by dsimp only [n,Q]; ring
    _ ≤ ((1320+108*m)*Q*D)*(128*(K+1)) := Nat.mul_le_mul_right _ hbase
    _ = ((1320+108*m)*(128*(K+1)))*(Q*D) := by ring
    _ ≤ 2^(2*h)*(Q*D) := Nat.mul_le_mul_right _ (hcoeff.trans hroom)
    _ = 2^K := by
      dsimp only [Q,D]
      rw [←pow_add,←pow_add]
      congr 1
      dsimp only [n,m,h]; omega

#print axioms fractional_register_budget
end GaloisForLFunctions.HTGeometry.SeparablePhases
