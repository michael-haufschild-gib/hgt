import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Packets

/-!
# An optimal preparation for detecting a binary perturbation

Adding a single interaction shifts all spectra answering yes by
the same amount. A balanced pair realizes the largest possible
probability change, including for arbitrary background energies
and arbitrary sampling times.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} {E w : X → ℝ} {t r M : ℝ}

/-- A constant shift on one answer class. -/
def perturb (E : X → ℝ) (A : X → Prop) [DecidablePred A] (r : ℝ) (i : X) :=
  E i + if A i then r else 0

private def spin (A : X → Prop) [DecidablePred A] (i : X) : ℝ := if A i then 1 else -1

variable {A : X → Prop} [DecidablePred A]

private theorem point_bound (h : ∀ i j,
    |reading t (perturb E A r) i j - reading t E i j| ≤ M) (i j : X) :
    |cos (t * (perturb E A r i - perturb E A r j)) - cos (t * (E i - E j))| ≤
      M * (1 - spin A i * spin A j) := by
  have e := h i j
  unfold reading response at e
  have b := abs_le.mp e
  by_cases a : A i <;> by_cases c : A j
  · simp [spin,perturb,a,c]
  · simp only [spin,if_pos a,if_neg c,one_mul]
    exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩
  · simp only [spin,if_neg a,if_pos c,mul_one]
    exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩
  simp [spin,perturb,a,c]

variable [Fintype X]

private theorem average_spin (A : X → Prop) [DecidablePred A] (M : ℝ)
    (hw : Probability w) :
    (∑ i, w i * ∑ j, w j * (M * (1 - spin A i * spin A j))) =
      M * (1 - (∑ i, w i * spin A i) ^ 2) := by
  let mean := ∑ i, w i * spin A i
  have row (u : ℝ) :
      (∑ j, w j * (M * (1 - u * spin A j))) = M * (1 - u * mean) := by
    calc
      _ = ∑ j, (M * w j - M * u * (w j * spin A j)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = M * (1 - u * mean) := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,hw.2]
        unfold mean
        ring
  simp only [row]
  rw [show (∑ i, w i * (M * (1 - spin A i * mean))) =
      ∑ i, w i * (M * (1 - mean * spin A i)) by
        exact sum_congr rfl fun i _ => by rw [mul_comm (spin A i) mean],row]
  unfold mean
  rw [pow_two]

theorem perturb_bound (hw : Probability w) (nonneg : 0 ≤ M)
    (h : ∀ i j, |reading t (perturb E A r) i j - reading t E i j| ≤ M) :
    |survival w (perturb E A r) t - survival w E t| ≤ M := by
  have upper : M * (1 - (∑ i, w i * spin A i) ^ 2) ≤ M := by
    have q := mul_le_mul_of_nonneg_left (sq_nonneg (∑ i, w i * spin A i)) nonneg
    linarith only [q]
  refine le_trans ?_ ((average_spin A M hw).trans_le upper)
  simp only [survival_sum,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hw.1 i)]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (hw.1 j)]
  exact mul_le_mul_of_nonneg_left (point_bound h i j) (hw.1 j)

/-- A balanced pair is optimal among all normalized populations. -/
theorem best_pair [Nonempty X] [DecidableEq X] (E : X → ℝ)
    (A : X → Prop) [DecidablePred A] (r t : ℝ) :
    ∃ i j, Probability (pair i j) ∧ ∀ w, Probability w →
      |survival w (perturb E A r) t - survival w E t| ≤
        |survival (pair i j) (perturb E A r) t - survival (pair i j) E t| := by
  let d := fun x : X × X => |reading t (perturb E A r) x.1 x.2 - reading t E x.1 x.2|
  obtain ⟨p,_,h⟩ := exists_max_image univ d univ_nonempty
  refine ⟨p.1,p.2,pair_probability _ _,fun w hw => ?_⟩
  rw [pair_survival,pair_survival]
  exact perturb_bound hw (abs_nonneg _) (fun i j => h (i,j) (mem_univ _))

#print axioms perturb_bound
#print axioms best_pair

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
