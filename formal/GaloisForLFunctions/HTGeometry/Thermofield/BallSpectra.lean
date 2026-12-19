import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Two endpoint tests for an ultrametric

Let each point carry the list of its distances to all points.
Compare m+p copies of k with m copies of i and p copies of j.
Among all rows and the zero row, a largest difference is attained
at i or j. Consequently the two survival tests are just opposite
inequalities between two integers.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
noncomputable section

variable {ι : Type*} {d e : ι → ι → ℕ} {n m p N : ℕ} {i j k : ι}

/-- Zero distances between distinct labels are allowed. -/
def Ultra (d : ι → ι → ℕ) :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ ∀ i j k, d i k ≤ max (d i j) (d j k)

def score (d : ι → ι → ℕ) (k i j : ι) (m p : ℕ) (a : ι) : ℤ :=
  ↑((m+p) * d k a) - ↑(m * d i a) - ↑(p * d j a)

theorem swap (d : ι → ι → ℕ) (k i j : ι) (m p : ℕ) (a : ι) :
    score d k i j m p a = score d k j i p m a := by
  rw [score,score,add_comm m]
  omega

theorem Ultra.left (h : Ultra d) (k i j : ι) (m p : ℕ) :
    score d k i j m p i = ↑((m+p) * d k i) - ↑(p * d i j) := by
  rw [score,h.1,h.2.1 j i,mul_zero,Int.natCast_zero,sub_zero]

theorem Ultra.right (h : Ultra d) (k i j : ι) (m p : ℕ) :
    score d k i j m p j = ↑((m+p) * d k j) - ↑(m * d i j) := by
  rw [score,h.1,mul_zero,Int.natCast_zero,sub_zero]

theorem Ultra.nonnegative (h : Ultra d) (k i j : ι) (m p : ℕ) :
    0 ≤ max (score d k i j m p i) (score d k i j m p j) := by
  rw [h.left,h.right]
  have he := h.2.2 i k j
  rw [h.2.1 i k] at he
  rcases le_max_iff.mp he with a|a
  · have := Nat.mul_le_mul (Nat.le_add_left p m) a
    omega
  · have := Nat.mul_le_mul (Nat.le_add_right m p) a
    omega

theorem Ultra.one_side (h : Ultra d) (k i j : ι) (m p : ℕ) (a : ι)
    (he : d i j ≤ d j a) :
    score d k i j m p a ≤ max (score d k i j m p i) (score d k i j m p j) := by
  rcases le_max_iff.mp (h.2.2 k i a) with ha|ha
  · apply le_max_of_le_left
    rw [h.left,score]
    have := Nat.mul_le_mul_left (m+p) ha
    have := Nat.mul_le_mul_left p he
    omega
  refine le_trans ?_ (h.nonnegative k i j m p)
  have he' : d k a ≤ d j a :=
    ha.trans ((h.2.2 i j a).trans (max_le he le_rfl))
  rw [score,add_mul]
  have := Nat.mul_le_mul_left m ha
  have := Nat.mul_le_mul_left p he'
  omega

/-- The two endpoints determine the maximum over arbitrarily many rows. -/
theorem Ultra.maximum (h : Ultra d) (k i j : ι) (m p : ℕ) (a : ι) :
    score d k i j m p a ≤ max (score d k i j m p i) (score d k i j m p j) := by
  have he := h.2.2 i a j
  rw [h.2.1 a j] at he
  rcases le_max_iff.mp he with e|e
  · rw [swap,swap _ k i j _ _ i,swap _ k i j _ _ j,max_comm]
    exact h.one_side k j i p m a (by rwa [h.2.1 j i])
  exact h.one_side k i j m p a e

theorem Ultra.equal_blocks (h : Ultra d) (k i j : ι) :
    score d k i j 1 1 i ≤ score d k i j 1 1 j ↔ d k i ≤ d k j := by
  rw [h.left,h.right]
  omega

/-- A short edge is compared to the long edge by a ratio of copy counts. -/
theorem Ultra.ratio (h : Ultra d) (he : d k i < d k j) (m p : ℕ) :
    score d k i j m p i ≤ score d k i j m p j ↔ (m+p) * d k i ≤ 2 * p * d k j := by
  have h₁ := h.2.2 k i j
  have h₂ := h.2.2 i k j
  rw [h.2.1 i k] at h₂
  have hh : d i j = d k j := by omega
  rw [h.left,h.right,hh,add_mul m p (d k j),mul_assoc 2 p]
  omega

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tree
