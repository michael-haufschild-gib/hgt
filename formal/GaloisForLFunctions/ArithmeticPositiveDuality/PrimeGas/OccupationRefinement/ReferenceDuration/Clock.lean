import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration.Calibration
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ModeCapacities.Partition

/-! # Testing the Born law by appending one fixed duration at a single prime -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration

open ModeCapacities UniversalResponse

private theorem energy_pos (p : Nat.Primes) : 0<Real.log p.val :=
  Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)

private def timeFor (p : Nat.Primes) (x : interior) : Duration :=
  ⟨-Real.log x.val/Real.log p.val,div_pos (neg_pos.mpr (Real.log_neg x.property.1 x.property.2)) (energy_pos p)⟩

private theorem realizes (p : Nat.Primes) (x : interior) : survive (timeFor p x).val p.val=x.val := by
  change Real.exp (-(-Real.log x.val/Real.log p.val)*Real.log p.val)=x.val
  rw [neg_div,neg_neg,div_mul_cancel₀ _ (energy_pos p).ne',Real.exp_log x.property.1]

def reference (p : Nat.Primes) : Duration := timeFor p ⟨1/2,by norm_num,by norm_num⟩

theorem reference_time (p : Nat.Primes) : (reference p).val=Real.log 2/Real.log p.val := by
  change -Real.log (1/2)/Real.log p.val=_
  rw [one_div,Real.log_inv,neg_neg]

private theorem half_share (p : Nat.Primes) : survive (reference p).val p.val=1/2 := realizes p _

def observed (A : ℝ → ℂ) (p : Nat.Primes) (t : ℝ) := population A (survive t p.val)

/-- Population error between one uninterrupted interval and two intervals,
the second always lasting $\log(2)/\log(p)$. -/
def timeError (A : ℝ → ℂ) (p : Nat.Primes) (t : Duration) :=
  |observed A p (t.val+(reference p).val)-observed A p t.val*observed A p (reference p).val|

private theorem at_balance {A : ℝ → ℂ} (half : A (1/2)≠0) : population A (1/2)=1/2 := by
  let w := weight A (1/2)
  have pos : 0<w := pow_pos (norm_pos_iff.mpr half) 2
  rw [population,show (1:ℝ)-1/2=1/2 by norm_num]
  change w/(w+w)=1/2
  exact (div_eq_iff (add_pos pos pos).ne').mpr (by ring)

theorem time_error_eq {A : ℝ → ℂ} (half : A (1/2)≠0) (p : Nat.Primes) (t : Duration) :
    timeError A p t=referenceError (population A) (survive t.val p.val) := by
  have h := congrFun (survive_mul t.val (reference p).val) p.val
  change survive t.val p.val * survive (reference p).val p.val=survive (t.val+(reference p).val) p.val at h
  rw [half_share] at h
  simp only [timeError,observed,←h,half_share,at_balance half,referenceError,mul_one_div]

private theorem inside (p : Nat.Primes) (t : Duration) : survive t.val p.val∈interior :=
  ⟨survive_pos t.val p,sub_pos.mp (show 0<1-survive t.val p.val from emit_pos t.property p)⟩

/-- The same prime and same appended duration suffice for all initial durations,
with a uniform factor two for errors in measured probabilities. -/
theorem observed_stability {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (p : Nat.Primes)
    {ε : ℝ} (nonneg : 0≤ε) (test : ∀ t, timeError A p t≤ε) (t : Duration) :
    |observed A p t.val-survive t.val p.val|≤2*ε := by
  apply population_stability seq half nonneg _ _ (inside p t)
  intro x hx
  have h := test (timeFor p ⟨x,hx⟩)
  rwa [time_error_eq half,realizes] at h

theorem time_born_iff (p : Nat.Primes) (A : ℝ → ℂ) :
    (sequential A ∧ A (1/2)≠0 ∧ ∀ t, timeError A p t=0) ↔ sequential A ∧ born A := by
  rw [←born_iff_reference A]
  constructor
  · rintro ⟨seq,half,test⟩
    refine ⟨seq,half,fun x hx => ?_⟩
    have h := test (timeFor p ⟨x,hx⟩)
    rwa [time_error_eq half,realizes] at h
  · rintro ⟨seq,half,test⟩
    exact ⟨seq,half,fun t => (time_error_eq half p t).trans (test _ (inside p t))⟩

#print axioms reference_time
#print axioms time_error_eq
#print axioms observed_stability
#print axioms time_born_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ReferenceDuration
