import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest.Columns

/-! # Direction and size of the change at a prime with unequal branch weights -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout

open EnergyTomography ModeCapacities PacketReadout PacketCalibration ScheduledOdds ExactMomentTest

/-- Orientation of increasing squared-amplitude exponent from its ordinary value one. -/
def side (c : ℝ) : ℝ := if c < 1 then -1 else 1

def orientation (t : Duration) : ℝ := if 0 < logOdds (firstPrime t) t then -1 else 1

theorem abs_side (c : ℝ) : |side c| = 1 := by unfold side; split <;> norm_num

theorem abs_orientation (t : Duration) : |orientation t| = 1 := by unfold orientation; split <;> norm_num

private def law (t : Duration) (c : ℝ) := PacketCalibration.probability (c * logOdds (firstPrime t) t)

private theorem oriented_mono (t : Duration) : Monotone fun c => orientation t * law t c := by
  intro c d h
  unfold orientation law
  split_ifs with pos
  · simp only [neg_one_mul,neg_le_neg_iff]
    exact probability_anti.antitone (mul_le_mul_of_nonneg_right h pos.le)
  · simp only [one_mul]
    exact probability_anti.antitone (mul_le_mul_of_nonpos_right h (le_of_not_gt pos))

private theorem prime_law (s : ℂ) (t : Duration) :
    (surviving (homogeneous s) t (primeState t)).val = law t (2*s.re) := by
  change reading (homogeneous s) (firstPrime t) t = _
  rw [reading_from_action,power_action]
  rfl

private theorem ordinary_law (t : Duration) : (ordinary t (primeState t)).val = law t 1 := by
  have h := prime_law ((1/2:ℝ):ℂ) t
  rw [ordinary_population] at h
  norm_num only [Complex.ofReal_re,show (2:ℝ)*(1/2)=1 by norm_num] at h
  exact h

private theorem side_diff {f : ℝ → ℝ} (hf : Monotone f) (c : ℝ) :
    side c * (f c-f 1) = |f c-f 1| := by
  unfold side
  split_ifs with h
  · rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr (hf h.le))]
  · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr (hf (le_of_not_gt h)))]

/-- Monotonicity extends a positive local difference quotient to a global truncated bound. -/
private theorem global_floor (f : ℝ → ℝ) (hf : Monotone f) (ε r : ℝ)
    (he : 0 < ε) (hr : 0 < r) (hr' : r ≤ 1/2)
    (localBound : ∀ c : ℝ, 0 < |c-1| → |c-1| < r → ε*|c-1| ≤ |f c-f 1|) (c : ℝ) :
    (ε*(r/2)) * min 1 |c-1| ≤ |f c-f 1| := by
  have hhalf : 0 < r/2 := half_pos hr
  have hsmall : r/2 < r := half_lt_self hr
  by_cases close : |c-1| < r
  · by_cases eq : c=1
    · simp [eq]
    have gain : ε*(r/2) ≤ ε := mul_le_of_le_one_right he.le (by linarith only [hr'])
    exact (mul_le_mul gain (min_le_right _ _) (le_min zero_le_one (abs_nonneg _)) he.le).trans
      (localBound c (abs_pos.mpr (sub_ne_zero.mpr eq)) close)
  · have far := le_of_not_gt close
    have one := mul_le_of_le_one_right (mul_pos he hhalf).le (min_le_left 1 |c-1|)
    apply one.trans
    by_cases left : c < 1
    · let x := 1-r/2
      have xlt : x < 1 := by dsimp [x]; linarith only [hhalf]
      have dx : |x-1| = r/2 := by rw [abs_of_neg (sub_neg.mpr xlt)]; dsimp [x]; ring
      have hx := localBound x (dx.symm ▸ hhalf) (dx.symm ▸ hsmall)
      rw [dx,abs_of_nonpos (sub_nonpos.mpr (hf xlt.le))] at hx
      rw [abs_of_neg (sub_neg.mpr left)] at far
      rw [abs_of_nonpos (sub_nonpos.mpr (hf left.le))]
      have cx : c ≤ x := by dsimp [x]; linarith only [far,hr]
      linarith only [hx,hf cx]
    · let x := 1+r/2
      have xgt : 1 < x := by dsimp [x]; linarith only [hhalf]
      have dx : |x-1| = r/2 := by rw [abs_of_pos (sub_pos.mpr xgt)]; dsimp [x]; ring
      have hx := localBound x (dx.symm ▸ hhalf) (dx.symm ▸ hsmall)
      rw [dx,abs_of_nonneg (sub_nonneg.mpr (hf xgt.le))] at hx
      have right := le_of_not_gt left
      rw [abs_of_nonneg (sub_nonneg.mpr right)] at far
      rw [abs_of_nonneg (sub_nonneg.mpr (hf right))]
      have xc : x ≤ c := by dsimp [x]; linarith only [far,hr]
      linarith only [hx,hf xc]

/-- The same prime distinguishes both sides at every distance, with linear sensitivity near one. -/
theorem prime_direction (t : Duration) : ∃ d : ℝ, 0 < d ∧ ∀ s : ℂ,
    d * min 1 |2*s.re-1| ≤ side (2*s.re) * orientation t *
      ((surviving (homogeneous s) t (primeState t)).val - (ordinary t (primeState t)).val) := by
  obtain ⟨ε,r,he,hr,hr',near⟩ := prime_lower t
  let f := fun c => orientation t * law t c
  have abs_diff (c : ℝ) : |f c-f 1| = |law t c-law t 1| := by
    dsimp only [f]
    rw [←mul_sub,abs_mul,abs_orientation,one_mul]
  have localBound (c : ℝ) (h₁ : 0 < |c-1|) (h₂ : |c-1| < r) : ε*|c-1| ≤ |f c-f 1| := by
    have hc : 2*((c/2:ℝ):ℂ).re=c := by rw [Complex.ofReal_re]; ring
    have h := near ((c/2:ℝ):ℂ) (hc.symm ▸ h₁) (hc.symm ▸ h₂)
    rw [prime_law,ordinary_law,hc] at h
    rwa [abs_diff]
  refine ⟨ε*(r/2),mul_pos he (half_pos hr),fun s => ?_⟩
  have h := global_floor f (oriented_mono t) ε r he hr hr' localBound (2*s.re)
  rw [←side_diff (oriented_mono t)] at h
  rw [prime_law,ordinary_law]
  simpa only [f,←mul_sub,←mul_assoc] using h

#print axioms prime_direction

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PolynomialReadout
