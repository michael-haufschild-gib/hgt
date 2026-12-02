import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Threshold

/-! # Recovering a prime's amplitude modulus from noisy composition and one population -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration ModeCapacities

def timeBand (A : ℝ → ℂ) (p : Nat.Primes) := ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧ ∀ t, timeError A p t ≤ ε

theorem realizes_share (p : Nat.Primes) {x : ℝ} (hx : x∈interior) : ∃ t : Duration, survive t.val p.val=x := by
  have E := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt : (1:ℝ) < p.val)
  let t : Duration := ⟨-Real.log x/Real.log p.val,div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) E⟩
  refine ⟨t,?_⟩
  change Real.exp (-(-Real.log x/Real.log p.val)*Real.log p.val)=x
  rw [neg_div,neg_neg,div_mul_cancel₀ _ E.ne',Real.exp_log hx.1]

theorem timeBand_iff {A : ℝ → ℂ} (half : A (1/2)≠0) (p : Nat.Primes) :
    timeBand A p ↔ uniformError A := by
  constructor
  · rintro ⟨ε,nonneg,small,test⟩
    refine ⟨ε,nonneg,small,fun x hx => ?_⟩
    obtain ⟨t,hit⟩ := realizes_share p hx
    simpa only [time_error_eq half,hit] using test t
  · rintro ⟨ε,nonneg,small,test⟩
    refine ⟨ε,nonneg,small,fun t => ?_⟩
    rw [time_error_eq half]
    exact test _ ⟨survive_pos t.val p,sub_pos.mp (show 0 < 1-survive t.val p.val from emit_pos t.property p)⟩

theorem timeBand_iff_exponent {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (p : Nat.Primes) :
    timeBand A p ↔ ∃! a : ℝ, 0 ≤ a ∧ hasExponent A a :=
  (timeBand_iff half p).trans (uniform_iff_exponent seq half)

def doubled (p : Nat.Primes) := (reference p).val+(reference p).val

theorem reference_share (p : Nat.Primes) : survive (reference p).val p.val=1/2 := by
  have E := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt : (1:ℝ) < p.val)
  rw [survive,reference_time,neg_mul,div_mul_cancel₀ _ E.ne',Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ))]
  norm_num

theorem quarter_share (p : Nat.Primes) : survive (doubled p) p.val=1/4 := by
  change survive ((reference p).val+(reference p).val) p.val=_
  rw [←survive_mul,Pi.mul_apply,reference_share]
  norm_num

/-- The population at twice the fixed reference duration determines the exponent
through the strictly increasing real power of three. -/
theorem doubled_reading {A : ℝ → ℂ} {a : ℝ} (law : hasExponent A a) (p : Nat.Primes) :
    observed A p (doubled p)=1/(1+(3:ℝ)^a) := by
  rw [observed,quarter_share,population,law _ ⟨by norm_num,by norm_num⟩,
    law _ ⟨by norm_num,by norm_num⟩,show (1:ℝ)-1/4=3*(1/4) by norm_num,
    Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (by norm_num : 0 ≤ (1/4:ℝ)),←one_add_mul]
  have small := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/4) a
  have positive := add_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) a)
  exact (div_eq_div_iff (mul_pos positive small).ne' positive.ne').mpr (by ring)

/-- Coarse control of all half steps and one exact quarter-population reading
recover the Born law even when no raw gain bound is given. -/
theorem robust_born_iff (A : ℝ → ℂ) (p : Nat.Primes) :
    (sequential A ∧ A (1/2)≠0 ∧ timeBand A p ∧ observed A p (doubled p)=1/4) ↔ sequential A ∧ born A := by
  constructor
  · rintro ⟨seq,half,test,quarter⟩
    obtain ⟨a,⟨_,power⟩,_⟩ := (timeBand_iff_exponent seq half p).mp test
    rw [doubled_reading power] at quarter
    have pos := add_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) a)
    have eqn := (div_eq_div_iff pos.ne' (by norm_num : (4:ℝ)≠0)).mp quarter
    have ref : (3:ℝ)^a=(3:ℝ)^(1:ℝ) := by rw [Real.rpow_one]; linarith only [eqn]
    have one := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ) < 3)).injective ref
    exact ⟨seq,fun x hx => (power x hx).trans (by rw [one,Real.rpow_one])⟩
  · rintro ⟨seq,bornA⟩
    obtain ⟨_,half,test⟩ := (time_born_iff p A).mpr ⟨seq,bornA⟩
    have power : hasExponent A 1 := fun x hx => (bornA x hx).trans (Real.rpow_one x).symm
    refine ⟨seq,half,⟨0,le_rfl,by norm_num,fun t => (test t).le⟩,?_⟩
    rw [doubled_reading power,Real.rpow_one]
    norm_num

#print axioms timeBand_iff_exponent
#print axioms doubled_reading
#print axioms robust_born_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
