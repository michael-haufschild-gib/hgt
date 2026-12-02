import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration.Clock

/-! # Raw squared amplitudes from the odds of a normalized two-outcome measurement -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration

def contractive (A : ℝ → ℂ) := ∀ x ∈ Shares, ReferenceDuration.weight A x ≤ 1

def uniformError (A : ℝ → ℂ) := ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧
  ∀ x ∈ interior, referenceError (population A) x ≤ ε

theorem weight_positive {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) {x : ℝ} (hx : x∈Shares) :
    0 < ReferenceDuration.weight A x := pow_pos (norm_pos_iff.mpr (nonzero_on_shares seq half hx)) 2

theorem weight_mul {A : ℝ → ℂ} (seq : sequential A) {x y : ℝ} (hx : x∈Shares) (hy : y∈Shares) :
    ReferenceDuration.weight A (x*y)=ReferenceDuration.weight A x*ReferenceDuration.weight A y := by
  simp only [ReferenceDuration.weight,seq x hx y hy,norm_mul,mul_pow]

theorem weight_one {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) : ReferenceDuration.weight A 1=1 := by
  have h := seq 1 ⟨zero_lt_one,le_rfl⟩ (1/2) ⟨by norm_num,by norm_num⟩
  rw [one_mul] at h
  have unit := mul_right_cancel₀ half (h.symm.trans (one_mul _).symm)
  simp only [ReferenceDuration.weight,unit,norm_one,one_pow]

theorem pow_share {x : ℝ} (hx : x∈Shares) (n : ℕ) : x^n∈Shares :=
  ⟨pow_pos hx.1 n,pow_le_one₀ hx.1.le hx.2⟩

theorem weight_pow {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) {x : ℝ} (hx : x∈Shares) (n : ℕ) :
    ReferenceDuration.weight A (x^n)=(ReferenceDuration.weight A x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using weight_one seq half
  | succ n ih => rw [pow_succ,weight_mul seq (pow_share hx n) hx,ih,pow_succ]

theorem split_interior {y : ℝ} (hy : 0 < y) : 1/(1+y)∈interior := by
  have d := add_pos zero_lt_one hy
  exact ⟨one_div_pos.mpr d,(div_lt_one d).mpr (by linarith only [hy])⟩

/-- The two raw amplitudes share a common factor, so their normalized odds
measure the squared amplitude at the ratio of the smaller share to the larger. -/
theorem odds_reading {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) {y : ℝ} (hy : y∈Shares) :
    population A (1/(1+y))=1/(1+ReferenceDuration.weight A y) := by
  let v := 1/(1+y)
  have hv := split_interior hy.1
  have inV : v∈Shares := ⟨hv.1,hv.2.le⟩
  have complement : 1-v=y*v := by
    dsimp only [v]
    field_simp [(add_pos zero_lt_one hy.1).ne']
    ring
  change ReferenceDuration.weight A v/(ReferenceDuration.weight A v+ReferenceDuration.weight A (1-v))=_
  rw [complement,weight_mul seq hy inV,←one_add_mul]
  have pos := weight_positive seq half inV
  have den := add_pos zero_lt_one (weight_positive seq half hy)
  exact (div_eq_div_iff (mul_pos den pos).ne' den.ne').mpr (by ring)

#print axioms odds_reading

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
