import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.BestPair
import GaloisForLFunctions.HTGeometry.LinearExponentialSum

/-!
# The least possible largest sine at fixed phase sum

The angles are unrestricted. Reduce each modulo π before applying
the triangle inequality. The lower bound is sharp by distributing
the reduced sum equally and putting the excess turns in one angle.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real Finset _root_.HTGeometry

/-- A representative modulo π at smallest absolute value. -/
def reduced (x : ℝ) := x - (round (x / π) : ℝ) * π

private theorem realign (x : ℝ) (n : ℤ) :
    |x - n * π| = |x / π - n| * π := by
  calc
    _ = |(x / π - n) * π| := by rw [sub_mul,div_mul_cancel₀ _ pi_ne_zero]
    _ = _ := by rw [abs_mul,abs_of_pos pi_pos]

theorem reduced_le (x : ℝ) (n : ℤ) : |reduced x| ≤ |x - n * π| := by
  rw [reduced,realign,realign]
  exact mul_le_mul_of_nonneg_right (round_le _ _) pi_pos.le

theorem reduced_bound (x : ℝ) : |reduced x| ≤ π / 2 := by
  rw [reduced,realign]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round _) pi_pos.le).trans_eq (by ring)

theorem sin_reduced (x : ℝ) : |sin (reduced x)| = |sin x| := by
  rw [← abs_sin_add_int_mul_pi (reduced x) (round (x / π)),reduced,sub_add_cancel]

theorem positive_sine {x : ℝ} (b : |x| ≤ π / 2) : |sin x| = sin |x| := by
  have p := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg x) (b.trans (by linarith only [pi_pos]))
  rcases le_or_gt 0 x with a|a
  · rw [abs_of_nonneg a] at p ⊢
    exact abs_of_nonneg p
  rw [abs_of_neg a,sin_neg] at p ⊢
  exact abs_of_nonpos (by linarith only [p])

theorem abs_sin_sign {u : ℝ} (h : |u| = 1) (x : ℝ) : |sin (u*x)| = |sin x| := by
  rcases (abs_eq zero_le_one).mp h with e|e
  · rw [e,one_mul]
  rw [e,neg_mul,one_mul,sin_neg,abs_neg]

/-- The angular distance divided by the number of terms is attainable
after reducing the sum, regardless of how many times each term winds. -/
theorem large_sine {X : Type*} {S : Finset X} (h : S.Nonempty) (f : X → ℝ) :
    ∃ i ∈ S, sin (|reduced (∑ j ∈ S, f j)| / S.card) ≤ |sin (f i)| := by
  obtain ⟨i,a,b⟩ := exists_max_image S (fun j => |reduced (f j)|) h
  have bn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
  have e : |reduced (∑ j ∈ S, f j)| ≤ (∑ j ∈ S, |reduced (f j)|) := by
    refine (reduced_le _ (∑ j ∈ S, round (f j / π))).trans ?_
    rw [Int.cast_sum,sum_mul,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have l : |reduced (∑ j ∈ S, f j)| / S.card ≤ |reduced (f i)| := by
    apply (div_le_iff₀ bn).mpr
    refine e.trans ((sum_le_sum b).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨i,a,?_⟩
  rw [← sin_reduced (f i),positive_sine (reduced_bound _)]
  exact sin_le_sin_of_le_of_le_pi_div_two
    (neg_nonpos.mpr (by positivity) |>.trans (by positivity)) (reduced_bound _) l

/-- The exact lower bound for a term changing one row out of n+1. -/
def leastChange (n : ℕ) (θ : ℝ) := |sin θ| * sin (|reduced θ| / n)

theorem distributed (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    |sin (reduced θ / n)| = sin (|reduced θ| / n) := by
  have e : |reduced θ / n| = |reduced θ| / n := by
    rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have l : |reduced θ / n| ≤ π / 2 := by
    rw [e]
    exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr hn)).trans (reduced_bound _)
  rw [positive_sine l,e]

theorem least_nonnegative (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    0 ≤ leastChange n θ := by
  rw [leastChange,← distributed θ hn]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A zero at finite dimension is exactly an integral winding. -/
theorem least_zero (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    leastChange n θ = 0 ↔ ∃ k : ℤ, (k : ℝ) * π = θ := by
  rw [← sin_eq_zero_iff,leastChange]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with a|a
    · exact abs_eq_zero.mp a
    by_contra b
    have nz : reduced θ ≠ 0 := fun e => b (sin_eq_zero_iff.mpr
      ⟨_,(sub_eq_zero.mp e).symm⟩)
    have p := div_pos (abs_pos.mpr nz) (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    have l := (div_le_self (abs_nonneg (reduced θ))
      (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n)).trans (reduced_bound θ)
    exact (sin_pos_of_pos_of_lt_pi p (l.trans_lt (by linarith only [pi_pos]))).ne' a
  intro z
  rw [z,abs_zero,zero_mul]

#print axioms reduced_le
#print axioms large_sine
#print axioms distributed
#print axioms least_zero

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
