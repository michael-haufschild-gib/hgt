import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime.Crossings
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Gibbs weights and finite temperature differences above the first two prime states -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations

open Filter ModeCapacities PacketReadout NormalizedTrace MovingTime
open scoped Topology

abbrev label (k : ℕ) : ℕ+ := (k+3).succPNat

def fraction (p : ℝ) (k : ℕ) := p / ((label k).val : ℝ)

private theorem size (k : ℕ) : (4:ℝ) ≤ (label k).val := by
  exact_mod_cast (show 4 ≤ (k+3)+1 by omega)

theorem base_pos (p : ℝ) (hp : 0<p) (k : ℕ) : 0 < fraction p k :=
  div_pos hp (Nat.cast_pos.mpr (label k).pos)

theorem below_one {p : ℝ} (hp : p<4) (k : ℕ) : fraction p k < 1 :=
  (div_lt_one (Nat.cast_pos.mpr (label k).pos)).mpr (hp.trans_le (size k))

/-- The ordinary Gibbs weight of an integer relative to another integer state. -/
theorem weight_ratio (b : ℝ) (p n : ℕ+) :
    boltzmann b n / boltzmann b p = ((p.val:ℝ)/(n.val:ℝ))^b := by
  have hp : (0:ℝ)<p.val := Nat.cast_pos.mpr p.pos
  have hn : (0:ℝ)<n.val := Nat.cast_pos.mpr n.pos
  rw [boltzmann,boltzmann,←Real.exp_sub,Real.rpow_def_of_pos (div_pos hp hn),Real.log_div hp.ne' hn.ne']
  unfold energy
  congr 1
  ring

def clockRatio (x : ℝ) := (2/3:ℝ)^x

theorem clockRatio_pos (x : ℝ) : 0 < clockRatio x := Real.rpow_pos_of_pos (by norm_num) x

theorem clockRatio_lt {x : ℝ} (hx : 0<x) : clockRatio x < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hx

theorem scale_clock (b : TraceTemperature) : scale b = clockRatio b.val := scale_rpow b

/-- Gap-dependent factor in the measured finite difference. -/
def multiplier (h : Duration) (k : ℕ) :=
  (1-(fraction 2 k)^h.val)/(1-clockRatio h.val)

theorem multiplier_nonneg (h : Duration) (k : ℕ) : 0 ≤ multiplier h k := by
  exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (base_pos _ (by norm_num) _).le
    (below_one (by norm_num) _).le h.property.le)) (sub_pos.mpr (clockRatio_lt h.property)).le

private theorem geometric_bound (n : ℕ) : (n:ℝ)*(2/3:ℝ)^n ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have bounded := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2:ℝ)/3 ≤ 1) (n := n)
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,bounded]

/-- The bound is independent of the positive temperature spacing, including gaps shrinking to zero. -/
theorem multiplier_le (h : Duration) (k : ℕ) : multiplier h k ≤ (label k).val := by
  let n := (label k).val
  let x := clockRatio h.val
  have base : (2/3:ℝ)^n ≤ fraction 2 k :=
    (le_div_iff₀ (Nat.cast_pos.mpr (label k).pos)).mpr ((mul_comm _ _).trans_le (geometric_bound n))
  have lower : x^n ≤ (fraction 2 k)^h.val := by
    calc
      x^n = (2/3:ℝ)^(h.val*(n:ℝ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
      _ = ((2/3:ℝ)^n)^h.val := by rw [mul_comm h.val,Real.rpow_natCast_mul (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (by norm_num) _) base h.property.le
  have bernoulli := one_add_mul_sub_le_pow (show -1 ≤ x by linarith only [(clockRatio_pos h.val : 0 < x)]) n
  apply (div_le_iff₀ (sub_pos.mpr (clockRatio_lt h.property))).mpr
  change 1-(fraction 2 k)^h.val ≤ (n:ℝ)*(1-x)
  linarith only [bernoulli,lower]

theorem mode_product (k : ℕ) (x : ℝ) :
    clockRatio x * (fraction 3 k)^x = (fraction 2 k)^x := by
  rw [clockRatio,←Real.mul_rpow (by norm_num) (base_pos _ (by norm_num) _).le]
  congr 1
  unfold fraction
  ring

def later (b : TraceTemperature) (h : Duration) : TraceTemperature :=
  ⟨b.val+h.val,b.property.trans (lt_add_of_pos_right _ h.property)⟩

theorem clock_later (b : TraceTemperature) (h : Duration) :
    clockRatio (later b h).val = clockRatio b.val * clockRatio h.val :=
  Real.rpow_add (by norm_num) _ _

#print axioms multiplier_le
#print axioms weight_ratio

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations
