import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.LinearResponse
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Observation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Survival

/-! # Positive observation times and one-prime emission odds -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities PacketReadout

/-- Logarithm of the nominal emission-to-survival odds on one prime species. -/
def logOdds (p : Nat.Primes) (t : Duration) := Real.log (NormalizedTime.odds p t.val)

private theorem odds_exp (p : Nat.Primes) (t : ℝ) :
    NormalizedTime.odds p t=Real.exp (t*Real.log (p.val:ℝ))-1 := by
  change (1-survive t p.val)/survive t p.val=_
  rw [sub_div,div_self (survive_pos t p).ne',survive,neg_mul,Real.exp_neg,one_div,inv_inv]

theorem clock_strict (p : Nat.Primes) : StrictMono (logOdds p) := by
  intro a b hab
  apply Real.log_lt_log (NormalizedTime.odds_pos p a)
  rw [odds_exp,odds_exp]
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab
    (Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)))) _

theorem clock_onto (p : Nat.Primes) : Function.Surjective (logOdds p) := by
  intro e
  let E := Real.log (p.val:ℝ)
  have hE : 0<E := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)
  have large : 1<1+Real.exp e := lt_add_of_pos_right _ (Real.exp_pos _)
  let t : Duration := ⟨Real.log (1+Real.exp e)/E,div_pos (Real.log_pos large) hE⟩
  refine ⟨t,?_⟩
  rw [logOdds,odds_exp]
  change Real.log (Real.exp (Real.log (1+Real.exp e)/E*E)-1)=e
  rw [div_mul_cancel₀ _ hE.ne',Real.exp_log (zero_lt_one.trans large),add_sub_cancel_left,Real.log_exp]

/-- Actual survival probability of one particle, including the input normalization. -/
def reading (A : Response) (p : Nat.Primes) (t : Duration) :=
  stay A (emit t.val) (survive t.val) (SquareTest.rayState p 1)

abbrev Probability := Set.Ioo (0:ℝ) 1

/-- Survival expressed in log odds, and the log odds realizing a requested probability. -/
def probability (e : ℝ) := 1/(1+Real.exp e)

def target (r : Probability) := Real.log (1/r.val-1)

theorem probability_anti : StrictAnti probability := by
  intro x y xy
  exact one_div_lt_one_div_of_lt (add_pos zero_lt_one (Real.exp_pos x)) (add_lt_add_right (Real.exp_lt_exp.mpr xy) 1)

theorem probability_target (r : Probability) : probability (target r)=r.val := by
  have positive : 0<1/r.val-1 := sub_pos.mpr ((lt_div_iff₀ r.property.1).mpr (by simpa only [one_mul] using r.property.2))
  rw [probability,target,Real.exp_log positive,show 1+(1/r.val-1)=1/r.val by ring,one_div,one_div,inv_inv]

theorem reading_from_action (A : Response) (p : Nat.Primes) (t : Duration) :
    reading A p t=probability (logAction A (logOdds p t)) := by
  rw [reading,packet_reading A (emit_pos t.property) (survive_pos t.val),row_one]
  exact congrArg (fun x : ℝ => 1/(1+x)) (weight_from_action A (NormalizedTime.odds_pos p t))

theorem ordinary_reading (p : Nat.Primes) (t : Duration) :
    probability (logOdds p t)=survive t.val p.val := by
  rw [probability,logOdds,Real.exp_log (NormalizedTime.odds_pos p t),odds_exp,
    show 1+(Real.exp (t.val*Real.log (p.val:ℝ))-1)=Real.exp (t.val*Real.log (p.val:ℝ)) by ring,
    survive,neg_mul,Real.exp_neg,one_div]

#print axioms clock_strict
#print axioms clock_onto
#print axioms reading_from_action

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
