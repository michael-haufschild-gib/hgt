import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.FirstPrime

/-! # The signed error at state three and the slope at the balance of state two -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime

open ModeCapacities PacketReadout PacketCalibration ScheduledOdds Filter
open scoped Topology

/-- Survival error of one species with energy log p and squared-amplitude exponent c. -/
def primeError (c p t : ℝ) :=
  1 / (1 + Real.exp (c * Real.log (Real.exp (t * Real.log p) - 1))) - Real.exp (-t * Real.log p)

theorem prime_error_formula (s : ℂ) (p : Nat.Primes) (t : Duration) :
    reading (homogeneous s) p t - survive t.val p.val = primeError (2*s.re) p.val t.val := by
  rw [reading_from_action, power_action]
  have odds : NormalizedTime.odds p t.val = Real.exp (t.val * Real.log (p.val:ℝ)) - 1 := by
    change (1-survive t.val p.val)/survive t.val p.val=_
    rw [sub_div,div_self (survive_pos t.val p).ne',survive,neg_mul,Real.exp_neg,one_div,inv_inv]
  rw [logOdds, odds]
  rfl

def slopeTwo (c : ℝ) := (1-c)*Real.log 2/2

def errorThree (c : ℝ) := 1/(1+(2:ℝ)^c)-1/3

def displacement (c : ℝ) := errorThree c / slopeTwo c

theorem balanced (c : ℝ) : primeError c 2 1 = 0 := by
  simp only [primeError, one_mul, neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

theorem three_at_one (c : ℝ) : primeError c 3 1 = errorThree c := by
  rw [primeError,one_mul, Real.exp_log (by norm_num : (0:ℝ)<3), show (3:ℝ)-1=2 by norm_num,
    neg_one_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<3),errorThree,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm c]
  simp only [one_div]

theorem three_continuous (c : ℝ) : ContinuousAt (primeError c 3) 1 := by
  unfold primeError
  have pos : Real.exp ((1:ℝ)*Real.log 3)-1 ≠ 0 := by rw [one_mul,Real.exp_log (by norm_num : (0:ℝ)<3)]; norm_num
  have den : ∀ x : ℝ, 1+Real.exp x ≠ 0 := fun x => (add_pos zero_lt_one (Real.exp_pos x)).ne'
  fun_prop (disch := first | exact pos | apply den)

theorem two_derivative (c : ℝ) : HasDerivAt (primeError c 2) (slopeTwo c) 1 := by
  let L := Real.log 2
  have e : Real.exp (1*L) = 2 := by rw [one_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  have f := ((hasDerivAt_id (1:ℝ)).mul_const L).exp.sub_const 1
  have nz : Real.exp (1*L)-1 ≠ 0 := by rw [e]; norm_num
  have g := ((f.log nz).const_mul c).exp
  have den : 1 + Real.exp (c*Real.log (Real.exp (1*L)-1)) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have q := (hasDerivAt_const (1:ℝ) (1:ℝ)).div (g.const_add 1) den
  have h := q.sub (((hasDerivAt_id (1:ℝ)).neg.mul_const L).exp)
  change HasDerivAt (primeError c 2) _ 1 at h
  convert h using 1
  dsimp only [id, L] at *
  simp only [Pi.neg_apply, id_eq, show (2:ℝ)-1=1 by norm_num, Real.log_one, mul_zero, Real.exp_zero,
    zero_mul, zero_sub, one_mul, neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2),
    div_one]
  unfold slopeTwo
  ring

theorem displacement_pos {c : ℝ} (off : c ≠ 1) : 0 < displacement c := by
  have step := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases lt_or_gt_of_ne off with below | above
  · have lt : (2:ℝ)^c < 2 := (step below).trans_eq (Real.rpow_one 2)
    have pos : 0 < errorThree c := sub_pos.mpr (one_div_lt_one_div_of_lt
      (add_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c)) (by linarith only [lt]))
    exact div_pos pos (div_pos (mul_pos (sub_pos.mpr below) logpos) (by norm_num))
  · have lt : 2 < (2:ℝ)^c := (Real.rpow_one 2).symm.trans_lt (step above)
    have neg : errorThree c < 0 := sub_neg.mpr (one_div_lt_one_div_of_lt
      (by norm_num : (0:ℝ)<3) (by linarith only [lt]))
    exact div_pos_of_neg_of_neg neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr above) logpos) (by norm_num))

theorem slope_ne {c : ℝ} (off : c ≠ 1) : slopeTwo c ≠ 0 :=
  div_ne_zero (mul_ne_zero (sub_ne_zero.mpr off.symm) (Real.log_pos (by norm_num : (1:ℝ)<2)).ne') (by norm_num)

#print axioms prime_error_formula
#print axioms two_derivative
#print axioms displacement_pos

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime
