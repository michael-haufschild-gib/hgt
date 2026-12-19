import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Packets

/-!
# Exact minimax loss against a flat spectrum

For any nonzero balanced contrast z and a required detuning at least
r times its total variation, some pair population loses sin²(tr) or more
before phase wrapping. Taking the two energy values ±r according to the
signs of z attains this bound against every normalized population.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} [Fintype X] {z : X → ℤ} {E : X → ℝ} {t r : ℝ}

/-- Subtracting the midpoint turns a diameter bound into a detuning bound. -/
private theorem diameter (h : (∑ i, z i) = 0) {l u : ℝ} (a : ∀ i, l ≤ E i)
    (b : ∀ i, E i ≤ u) :
    |∑ i, (z i : ℝ) * E i| ≤ size z * ((u - l) / 2) := by
  have zero : ∑ i, (z i : ℝ) = 0 := by rw [← Int.cast_sum,h,Int.cast_zero]
  have e : ∑ i, (z i : ℝ) * E i = ∑ i, (z i : ℝ) * (E i - (l + u) / 2) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,zero,zero_mul,sub_zero]
  rw [e,size,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [a i],by linarith only [b i]⟩

theorem extreme_loss [Nonempty X] (h : (∑ i, z i) = 0) (nz : 0 < size z) (p : 0 ≤ r)
    (band : ∀ i j, |t * (E i - E j)| ≤ π)
    (large : size z * r ≤ |∑ i, (z i : ℝ) * E i|) :
    ∃ i j, sin (t * r) ^ 2 ≤ 1 - reading t E i j := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ E univ_nonempty
  obtain ⟨j,_,lo⟩ := exists_min_image univ E univ_nonempty
  have d := diameter h (fun k => lo k (mem_univ _)) (fun k => hi k (mem_univ _))
  have c := le_of_mul_le_mul_left (large.trans d) nz
  have q : |2 * (t * r)| ≤ |t * (E i - E j)| := by
    rw [abs_mul,abs_two,abs_mul,abs_mul,abs_of_nonneg p,
      abs_of_nonneg (sub_nonneg.mpr (hi j (mem_univ _)))]
    have e : 2 * r ≤ E i - E j := by linarith only [c]
    exact (show 2 * (|t| * r) = |t| * (2 * r) by ring).trans_le
      (mul_le_mul_of_nonneg_left e (abs_nonneg _))
  have v := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (band i j) q
  rw [cos_abs,cos_abs] at v
  refine ⟨i,j,?_⟩
  have f := response_loss (2 * (t * r))
  rw [show 2 * (t * r) / 2 = t * r by ring] at f
  unfold reading response
  unfold response at f
  linarith only [v,f]

/-- Extremal two-level spectrum, assigning opposite signs to the
positive and negative parts of the tested contrast. -/
def bipolar (z : X → ℤ) (r : ℝ) (i : X) := if 0 ≤ z i then r else -r

theorem bipolar_sum (z : X → ℤ) (r : ℝ) :
    ∑ i, (z i : ℝ) * bipolar z r i = size z * r := by
  rw [size,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ z i
  · have p : (0 : ℝ) ≤ z i := by exact_mod_cast h
    rw [bipolar,if_pos h,abs_of_nonneg p]
  have p : (z i : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
  rw [bipolar,if_neg h,abs_of_neg p,mul_neg,neg_mul]

omit [Fintype X] in
theorem bipolar_bound (z : X → ℤ) (p : 0 ≤ r) (i : X) : |bipolar z r i| ≤ r := by
  unfold bipolar
  split <;> simp [abs_of_nonneg p]

omit [Fintype X] in
theorem bipolar_band (z : X → ℤ) (p : 0 ≤ r) (b : |t| * r ≤ π / 2) (i j : X) :
    |t * (bipolar z r i - bipolar z r j)| ≤ π := by
  rw [abs_mul]
  have h := (abs_sub (bipolar z r i) (bipolar z r j)).trans
    (add_le_add (bipolar_bound z p i) (bipolar_bound z p j))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans (by linarith only [b])

/-- Exact optimum. The first statement forces a large loss somewhere.
The second supplies an admissible table defending against every population. -/
theorem minimax [Nonempty X] [DecidableEq X] (h : (∑ i, z i) = 0) (nz : 0 < size z)
    (p : 0 ≤ r) (b : |t| * r ≤ π / 2) :
    (∀ E : X → ℝ, (∀ i j, |t * (E i - E j)| ≤ π) →
      size z * r ≤ |∑ i, (z i : ℝ) * E i| →
      ∃ i j, sin (t * r) ^ 2 ≤ 1 - survival (pair i j) E t) ∧
    (∃ E : X → ℝ, (∀ i j, |t * (E i - E j)| ≤ π) ∧
      (∑ i, (z i : ℝ) * E i) = size z * r ∧
      ∀ w : X → ℝ, Probability w → 1 - survival w E t ≤ sin (t * r) ^ 2) := by
  refine ⟨?_,bipolar z r,bipolar_band z p b,bipolar_sum z r,
    fun _ hw => loss_upper hw p b (bipolar_bound z p)⟩
  intro E band large
  obtain ⟨i,j,e⟩ := extreme_loss h nz p band large
  exact ⟨i,j,by rw [pair_survival]; exact e⟩

#print axioms extreme_loss
#print axioms bipolar_band
#print axioms minimax

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
