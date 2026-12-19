import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Estimator

/-!
# Survival probabilities and the best test against a flat spectrum

Pair populations read the cosine of an energy gap. For any normalized
population the probability is an average of the corresponding cosines.
When the phases lie within an arc of half-width at most π/2, no population
can beat the balanced pair at the endpoints.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Real Finset _root_.HTGeometry

variable {X : Type*} [Fintype X] {w E F : X → ℝ} {r t : ℝ}

def Probability (w : X → ℝ) := (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

def wave (w E : X → ℝ) (t : ℝ) := ∑ i, (w i : ℂ) * phaseClockValue t (E i)

def survival (w E : X → ℝ) (t : ℝ) := Complex.normSq (wave w E t)

theorem wave_re (w E : X → ℝ) (t : ℝ) :
    (wave w E t).re = ∑ i, w i * cos (t * E i) := by
  rw [wave,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    phaseClockValue,Complex.exp_ofReal_mul_I_re]

private theorem wave_im (w E : X → ℝ) (t : ℝ) :
    (wave w E t).im = ∑ i, w i * sin (t * E i) := by
  rw [wave,Complex.im_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    phaseClockValue,Complex.exp_ofReal_mul_I_im]

/-- Pair cosines determine every real-weight survival probability. -/
theorem survival_sum (w E : X → ℝ) (t : ℝ) :
    survival w E t = ∑ i, w i * ∑ j, w j * cos (t * (E i - E j)) := by
  rw [survival,Complex.normSq_apply,wave_re,wave_im,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub,cos_sub]
  ring

theorem survival_le_one (h : Probability w) (E : X → ℝ) (t : ℝ) : survival w E t ≤ 1 := by
  rw [survival_sum]
  refine (sum_le_sum ?_).trans_eq h.2
  intro i _
  calc
    _ ≤ w i * 1 := by
      apply mul_le_mul_of_nonneg_left _ (h.1 i)
      refine (sum_le_sum ?_).trans_eq h.2
      intro j _
      exact (mul_le_mul_of_nonneg_left (cos_le_one _) (h.1 j)).trans_eq (mul_one _)
    _ = w i := mul_one _

theorem flat_survival (h : Probability w) (a t : ℝ) : survival w (fun _ => a) t = 1 := by
  simp only [survival_sum,sub_self,mul_zero,cos_zero,mul_one,h.2]

theorem all_weights_of_pairs (h : ∀ x y, reading t E x y = reading t F x y) (w : X → ℝ) :
    survival w E t = survival w F t := by
  have e (x y : X) : cos (t * (E x - E y)) = cos (t * (F x - F y)) := by
    have a := h x y
    unfold reading response at a
    linarith only [a]
  simp only [survival_sum,e]

/-- Every preparation has at least cos²(tr) survival when the phases
are confined to the arc from −|tr| to |tr|. -/
theorem loss_upper (h : Probability w) (a : 0 ≤ r) (b : |t| * r ≤ π / 2)
    (bound : ∀ i, |E i| ≤ r) :
    1 - survival w E t ≤ sin (t * r) ^ 2 := by
  have d : |t * r| ≤ π / 2 := by rw [abs_mul,abs_of_nonneg a]; exact b
  have c := cos_nonneg_of_mem_Icc (abs_le.mp d)
  have p : cos (t * r) ≤ (wave w E t).re := by
    rw [wave_re]
    calc
      _ = ∑ i, w i * cos (t * r) := by rw [← sum_mul,h.2,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (h.1 i)
        have e : |t * E i| ≤ |t * r| := by
          rw [abs_mul,abs_mul,abs_of_nonneg a]
          exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
        have f := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show |t * r| ≤ π by
          linarith only [d,Real.pi_pos]) e
        simpa only [cos_abs] using f
  have q := mul_self_le_mul_self c p
  rw [survival,Complex.normSq_apply]
  linarith only [q,sq_nonneg (wave w E t).im,sin_sq_add_cos_sq (t * r)]

variable [DecidableEq X]

/-- The two labels can coincide, yielding a unit population there. -/
def pair (x y i : X) : ℝ := (if i = x then 1 / 2 else 0) + if i = y then 1 / 2 else 0

theorem pair_probability (x y : X) : Probability (pair x y) := by
  constructor
  · intro i
    unfold pair
    split_ifs <;> norm_num
  simp only [pair,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  norm_num

private theorem pair_sum (x y : X) (f : X → ℝ) :
    (∑ i, pair x y i * f i) = (f x + f y) / 2 := by
  simp only [pair,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem pair_survival (E : X → ℝ) (t : ℝ) (x y : X) :
    survival (pair x y) E t = reading t E x y := by
  rw [survival_sum,pair_sum,pair_sum,pair_sum]
  simp only [sub_self,mul_zero,cos_zero]
  rw [show t * (E y - E x) = -(t * (E x - E y)) by ring,cos_neg]
  unfold reading response
  ring

theorem pair_complete :
    (∀ w : X → ℝ, Probability w → survival w E t = survival w F t) ↔
      ∀ x y, reading t E x y = reading t F x y := by
  constructor
  · intro h x y
    rw [← pair_survival,← pair_survival,h _ (pair_probability x y)]
  exact fun h w _ => all_weights_of_pairs h w

#print axioms survival_sum
#print axioms pair_complete
#print axioms loss_upper
#print axioms pair_probability

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
