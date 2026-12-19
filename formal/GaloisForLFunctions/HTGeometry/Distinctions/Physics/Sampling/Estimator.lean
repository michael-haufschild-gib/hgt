import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Angles

/-!
# A stable numerical test for balanced energy differences

An explicit statistic in measured pair probabilities estimates the
squared detuning times the squared sampling time. Only pairs drawn
from nonzero entries of the contrast need satisfy the bandwidth and
accuracy conditions. The bound is uniform at exact resonances.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real Finset

variable {X : Type*} [Fintype X] {z : X → ℤ} {E : X → ℝ} {t ε : ℝ}

def size (z : X → ℤ) : ℝ := ∑ i, |(z i : ℝ)|

theorem size_eq (z : X → ℤ) : size z = ((∑ i, (z i).natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

private def form (z : X → ℤ) (g : X → X → ℝ) :=
  ∑ i, ∑ j, (z i : ℝ) * (z j : ℝ) * g i j

private theorem factor_form (z : X → ℤ) (a b : X → ℝ) :
    form z (fun i j => a i * b j) =
      (∑ i, (z i : ℝ) * a i) * ∑ j, (z j : ℝ) * b j := by
  rw [form,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Translation-invariant squared-distance identity. -/
private theorem distance_form (h : (∑ i, z i) = 0) (a : X → ℝ) :
    form z (fun i j => (a i - a j) ^ 2) = -2 * (∑ i, (z i : ℝ) * a i) ^ 2 := by
  have b : ∑ i, (z i : ℝ) = 0 := by rw [← Int.cast_sum,h,Int.cast_zero]
  calc
    _ = form z (fun i _ => (a i) ^ 2 * 1) + form z (fun _ j => 1 * (a j) ^ 2) -
        2 * form z (fun i j => a i * a j) := by
      simp only [form,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [factor_form z (fun i => (a i) ^ 2) (fun _ => 1),
        factor_form z (fun _ => 1) (fun i => (a i) ^ 2),factor_form z a a]
      simp only [mul_one,b,mul_zero,zero_mul]
      ring

/-- Reconstructed squared phase of a balanced signed contrast. -/
def estimate (z : X → ℤ) (p : X → X → ℝ) :=
  -(form z (fun i j => squaredAngle (p i j))) / 2

/-- The deterministic error radius. -/
def radius (z : X → ℤ) (ε : ℝ) := π ^ 2 * (size z) ^ 2 * ε / 2

private theorem form_error {p q : X → X → ℝ} {c : ℝ}
    (h : ∀ i j, z i ≠ 0 → z j ≠ 0 → |p i j - q i j| ≤ c) :
    |form z p - form z q| ≤ (size z) ^ 2 * c := by
  simp only [form,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [size,pow_two,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases a : z i = 0
  · simp [a]
  by_cases b : z j = 0
  · simp [b]
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j a b) (by positivity)

/-- A robust estimator that needs neither nonresonance assumptions
nor a lower bound on any other energy spacing. -/
theorem estimate_error (h : (∑ i, z i) = 0) (p : X → X → ℝ)
    (band : ∀ i j, z i ≠ 0 → z j ≠ 0 → |t * (E i - E j)| ≤ π / 2)
    (err : ∀ i j, z i ≠ 0 → z j ≠ 0 → |p i j - reading t E i j| ≤ ε) :
    |estimate z p - (t * ∑ i, (z i : ℝ) * E i) ^ 2| ≤ radius z ε := by
  let q := fun i j => (t * E i - t * E j) ^ 2
  have e : form z q = -2 * (t * ∑ i, (z i : ℝ) * E i) ^ 2 := by
    have a := distance_form h (fun i => t * E i)
    have b : (∑ i, (z i : ℝ) * (t * E i)) = t * ∑ i, (z i : ℝ) * E i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [b] at a
    exact a
  let r := fun i j => squaredAngle (p i j)
  have d : |form z r - form z q| ≤ (size z) ^ 2 * (π ^ 2 * ε) := by
    apply form_error
    intro i j a b
    unfold q r
    rw [← mul_sub]
    exact (squaredAngle_error _ (band i j a b)).trans
      (mul_le_mul_of_nonneg_left (err i j a b) (sq_nonneg _))
  have diff : estimate z p - (t * ∑ i, (z i : ℝ) * E i) ^ 2 =
      -(form z r - form z q) / 2 := by
    rw [estimate,e]
    unfold r
    ring
  rw [diff,abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2),radius]
  linarith only [d]

theorem exact_estimate (h : (∑ i, z i) = 0)
    (band : ∀ i j, z i ≠ 0 → z j ≠ 0 → |t * (E i - E j)| ≤ π / 2) :
    estimate z (reading t E) = (t * ∑ i, (z i : ℝ) * E i) ^ 2 := by
  have e := estimate_error h (reading t E) (ε := 0) band (fun _ _ _ _ => by simp)
  simpa [radius,sub_eq_zero] using e

/-- The acceptance threshold is the radius around zero. Outside
twice that radius the target is certainly detected. -/
theorem detect (h : (∑ i, z i) = 0) (p : X → X → ℝ)
    (band : ∀ i j, z i ≠ 0 → z j ≠ 0 → |t * (E i - E j)| ≤ π / 2)
    (err : ∀ i j, z i ≠ 0 → z j ≠ 0 → |p i j - reading t E i j| ≤ ε)
    (gap : (∑ i, (z i : ℝ) * E i) = 0 ∨
      2 * radius z ε < (t * ∑ i, (z i : ℝ) * E i) ^ 2) :
    estimate z p ≤ radius z ε ↔ (∑ i, (z i : ℝ) * E i) = 0 := by
  obtain ⟨a,b⟩ := abs_sub_le_iff.mp (estimate_error h p band err)
  constructor
  · intro q
    exact gap.resolve_right (fun n => by linarith only [q,n,b])
  intro e
  simpa only [e,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using a

#print axioms size_eq
#print axioms estimate_error
#print axioms exact_estimate
#print axioms detect

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
