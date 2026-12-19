import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.BestPair

/-!
# Which pair can see a binary interaction?

The probability change factors as the sine of half the added phase
times the sine of the midpoint phase. Thus every normalized population
is bounded by the first factor. On a flat background the two factors
agree in magnitude.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} {w E : X → ℝ} {A : X → Prop} [DecidablePred A]
  {t r : ℝ} {i j : X}

theorem cross_change (a : A i) (b : ¬ A j) (E : X → ℝ) (r t : ℝ) :
    |reading t (perturb E A r) i j - reading t E i j| =
      |sin (t*r/2)| * |sin (t * (E i - E j) + t*r/2)| := by
  rw [reading,reading,perturb,perturb,if_pos a,if_neg b,add_zero]
  have d (x y : ℝ) : response x - response y =
      -(sin ((x+y)/2) * sin ((x-y)/2)) := by
    unfold response
    linarith only [cos_sub_cos x y]
  rw [d,abs_neg,abs_mul,show (t * (E i + r - E j) + t * (E i - E j))/2 =
      t * (E i - E j) + t*r/2 by ring,
    show (t * (E i + r - E j) - t * (E i - E j))/2 = t*r/2 by ring,mul_comm]

private theorem symmetric (t : ℝ) (E : X → ℝ) (i j : X) :
    reading t E i j = reading t E j i := by
  unfold reading response
  rw [show t * (E i - E j) = -(t * (E j - E i)) by ring,cos_neg]

/-- The cross pairs suffice to control even arbitrary populations. -/
theorem cross_bound [Fintype X] {M : ℝ} (hw : Probability w) (p : 0 ≤ M)
    (h : ∀ i j, A i → ¬ A j →
      |sin (t*r/2)| * |sin (t * (E i - E j) + t*r/2)| ≤ M) :
    |survival w (perturb E A r) t - survival w E t| ≤ M := by
  apply perturb_bound hw p
  intro i j
  by_cases a : A i <;> by_cases b : A j
  · simpa [reading,perturb,a,b] using p
  · rw [cross_change a b]
    exact h i j a b
  · rw [symmetric _ _ i j,symmetric _ E i j,cross_change b a]
    exact h j i b a
  simpa [reading,perturb,a,b] using p

theorem shift_bound [Fintype X] (hw : Probability w) (E : X → ℝ)
    (A : X → Prop) [DecidablePred A] (r t : ℝ) :
    |survival w (perturb E A r) t - survival w E t| ≤ |sin (t*r/2)| := by
  apply cross_bound hw (abs_nonneg _)
  intro i j _ _
  exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

theorem flat_shift_bound [Fintype X] (hw : Probability w)
    (A : X → Prop) [DecidablePred A] (r t : ℝ) :
    |survival w (perturb (fun _ => 0) A r) t - survival w (fun _ => 0) t| ≤
      |sin (t*r/2)| ^ 2 := by
  apply cross_bound hw (sq_nonneg _)
  intro i j _ _
  simp only [sub_self,mul_zero,zero_add,pow_two,le_refl]

#print axioms cross_change
#print axioms cross_bound
#print axioms shift_bound
#print axioms flat_shift_bound

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
