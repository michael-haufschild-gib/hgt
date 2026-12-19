import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a count of separated phases to a gate budget

These are finite inequalities for the quarter net of all continuous
two-wire circuits. The first scale is logarithmic in the record length.
The second exploits a longer record to reach a quadratic gate budget.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

/-- The quarter net cardinal bound, in natural numbers. -/
def netBudget (n s : ℕ) := (s+1)*((n+1)^2*(1+16*s)^32)^s

/-- Cost in binary digits per gate for the first scale. -/
def bitsPerGate (n : ℕ) := 1 + 162*Nat.clog 2 (n+1)

private theorem budget_pow {n s b i j : ℕ} (hb : 2 ≤ b)
    (hi : n+1 ≤ b^i) (hj : 1+16*s ≤ b^j) :
    netBudget n s ≤ b^((1+2*i+32*j)*s) := by
  have hs : s+1 ≤ b^s := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  calc
    _ ≤ b^s*((b^i)^2*(b^j)^32)^s :=
      Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_left hi 2) (Nat.pow_le_pow_left hj 32)) s)
    _ = b^(s+(i*2+j*32)*s) := by rw [pow_add,pow_mul,pow_add,pow_mul,pow_mul]
    _ = _ := by congr 1; ring

private theorem binary_budget {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ (n+1)^2) :
    netBudget n s ≤ 2^(bitsPerGate n*s) := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have c : 17 ≤ (n+1)^3 := le_trans (by decide : 17 ≤ 3^3)
    (Nat.pow_le_pow_left (by omega) 3)
  have b : 1+16*s ≤ 2^(Nat.clog 2 (n+1)*5) := by
    have d : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ (n+1)^2*17 := by omega
      _ ≤ (n+1)^2*(n+1)^3 := Nat.mul_le_mul_left _ c
      _ = (n+1)^5 := (pow_add _ 2 3).symm
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left a _
  exact (budget_pow (by decide : 2 ≤ 2) a b).trans_eq
    (by unfold bitsPerGate; congr 1; ring)

/-- At q binary digits of sample length, this many gates cover at most
a fraction 2^(-floor(q/2)). -/
theorem first_budget {n q : ℕ} (h : 2 ≤ n) (e : q ≤ n.choose 2) :
    netBudget n (q/(2*bitsPerGate n)) * 2^(q/2) ≤ 2^q := by
  have l : q/(2*bitsPerGate n) ≤ (n+1)^2 :=
    (Nat.div_le_self _ _).trans (e.trans
      ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)))
  apply (Nat.mul_le_mul_right _ (binary_budget h l)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_div_le q (2*bitsPerGate n)
  rw [mul_assoc] at t
  omega

/-- Each part of the complete bipartite graph. -/
def side (d : ℕ) := 16*d^2

/-- A quarter of the available edges. -/
def quarter (d : ℕ) := 64*d^4

theorem side_sq (d : ℕ) : side d * side d = 4 * quarter d := by
  unfold side quarter
  ring

/-- Quantitative entropy estimate for the bipartite construction. -/
theorem quadratic_budget {d n s : ℕ} (h : 2 ≤ d) (hn : n < 8*side d)
    (hs : s ≤ side d * side d / 4096) :
    netBudget n s ≤ d^quarter d := by
  have e : n+1 ≤ d^9 := by
    apply le_trans hn
    rw [side,show (9:ℕ) = 7+2 by decide,pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 7)
  have f : 1+16*s ≤ d^17 := by
    have a : s ≤ side d * side d := hs.trans (Nat.div_le_self _ _)
    rw [side_sq,quarter] at a
    have c := Nat.one_le_pow 4 d (by omega)
    calc
      _ ≤ 8192*d^4 := by omega
      _ ≤ d^13*d^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 13)
      _ = _ := (pow_add d 13 4).symm
  apply (budget_pow h e f).trans
  apply Nat.pow_le_pow_right (by omega)
  rw [side_sq] at hs
  omega

#print axioms first_budget
#print axioms quadratic_budget

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
