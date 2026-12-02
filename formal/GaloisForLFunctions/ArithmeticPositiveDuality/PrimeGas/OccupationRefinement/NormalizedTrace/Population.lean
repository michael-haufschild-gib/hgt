import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Minimum
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Instrument
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Ray

/-! # Probability of retaining the whole input after normalized emission -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open Finset ModeCapacities NormalizedTime LossChannel

private def relative (t : TraceTime) (n : ℕ+) (i : n.val.divisorsAntidiagonal) : ℝ :=
  let pair := divisorsAntidiagonalFactors n i
  oddsProduct t.val pair.1 pair.2

private theorem relative_ge (t : TraceTime) (n : ℕ+) (i : n.val.divisorsAntidiagonal) :
    1 ≤ relative t n i := odds_ge_one t _ _

private def denominator (a : ℝ) (t : TraceTime) (n : ℕ+) : ℝ :=
  ∑ i : n.val.divisorsAntidiagonal, (relative t n i)^a

private theorem denominator_pos (a : ℝ) (t : TraceTime) (n : ℕ+) : 0 < denominator a t n := by
  let i : n.val.divisorsAntidiagonal := ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  have pos (j) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (relative_ge t n j)) a
  exact (pos i).trans_le (single_le_sum (fun j _ => (pos j).le) (mem_univ i))

/-- Normalized probability that no prime of the input is emitted. -/
def population (a : ℝ) (t : TraceTime) (n : ℕ+) := 1 / denominator a t n

private theorem mass_formula (s : ℂ) (t : TraceTime) (n : ℕ+) :
    mass (raw s t.val) n = (Real.exp (-t.val*energy n))^(2*s.re) * denominator (2*s.re) t n := by
  have positive : 0 < t.val := (duration t).property
  rw [raw,BoundedDuality.column_moment s (emit_pos positive) (survive_pos t.val),
    denominator,mul_sum]
  apply sum_congr rfl
  intro i _
  let pair := divisorsAntidiagonalFactors n i
  have prod : pair.1*pair.2=n := PNat.coe_injective (divisorsAntidiagonalFactors_eq i)
  change (branch _ _ pair.1.val pair.2.val)^(2*s.re) = _ * (oddsProduct t.val pair.1 pair.2)^(2*s.re)
  rw [relative_branch positive,prod,Real.mul_rpow (Real.exp_pos _).le
    (zero_le_one.trans (odds_ge_one t _ _))]

/-- The scalar population is the squared diagonal entry of the measured no-emission operator. -/
theorem calibrated_population (s : ℂ) (t : TraceTime) (n : ℕ+) :
    ‖calibrated s (duration t) 1 n‖^2 = population (2*s.re) t n := by
  have num : ‖raw s t.val 1 n‖^2 = (Real.exp (-t.val*energy n))^(2*s.re) :=
    (kernel_norm s (emit_pos (duration t).property) (survive_pos t.val) 1 n).trans
      (congrArg (fun x : ℝ => x^(2*s.re)) (vacuum_probability t.val n))
  rw [calibrated,gained_probability (calibrated_isometric s (duration t)),one_mul]
  change ‖raw s t.val 1 n‖^2 / mass (raw s t.val) n = _
  rw [num,mass_formula,population]
  have pos := Real.rpow_pos_of_pos (Real.exp_pos (-t.val*energy n)) (2*s.re)
  exact (div_eq_div_iff (mul_pos pos (denominator_pos _ t n)).ne' (denominator_pos _ t n).ne').mpr
    (by rw [one_mul])

theorem population_pos (a : ℝ) (t : TraceTime) (n : ℕ+) : 0 < population a t n :=
  one_div_pos.mpr (denominator_pos a t n)

theorem population_le_one (a : ℝ) (t : TraceTime) (n : ℕ+) : population a t n ≤ 1 := by
  let i : n.val.divisorsAntidiagonal := ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩
  have odds : oddsProduct t.val 1 n = 1 := by
    have same := relative_branch (duration t).property 1 n
    rw [show (1:ℕ+).val=1 from rfl,one_mul,vacuum_probability] at same
    exact mul_left_cancel₀ (Real.exp_pos _).ne' (same.symm.trans (mul_one _).symm)
  have term : (relative t n i)^a = 1 := by
    change (oddsProduct t.val 1 n)^a=1
    rw [odds,Real.one_rpow]
  have bound : 1 ≤ denominator a t n := term ▸ single_le_sum
    (f:=fun j : n.val.divisorsAntidiagonal => (relative t n j)^a)
    (fun j _ => (Real.rpow_pos_of_pos (zero_lt_one.trans_le (relative_ge t n j)) a).le) (mem_univ i)
  exact (div_le_iff₀ (denominator_pos a t n)).mpr (by simpa only [one_mul] using bound)

theorem population_antitone (t : TraceTime) (n : ℕ+) : Antitone (fun a => population a t n) := by
  intro a b hab
  apply one_div_le_one_div_of_le (denominator_pos a t n)
  exact sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le (relative_ge t n i) hab

/-- Every nonvacuum input has a strictly decreasing probability of complete survival as
the real exponent increases. The strict term is complete emission. -/
theorem population_strict (t : TraceTime) (n : ℕ+) (hn : 1<n.val) : StrictAnti (fun a => population a t n) := by
  intro a b hab
  apply one_div_lt_one_div_of_lt (denominator_pos a t n)
  apply sum_lt_sum (fun i _ => Real.rpow_le_rpow_of_exponent_le (relative_ge t n i) hab.le)
  let i : n.val.divisorsAntidiagonal := ⟨(n.val,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,n.ne_zero⟩⟩
  exact ⟨i,mem_univ _,Real.strictMono_rpow_of_base_gt_one (show 1 < relative t n i from emission_strict t n hn) hab⟩

/-- On the critical line the normalized population recovers the energy weight of each input. -/
theorem population_one (t : TraceTime) (n : ℕ+) : population 1 t n = Real.exp (-t.val*energy n) := by
  let s : ℂ := ((1/2:ℝ):ℂ)
  have line : s.re=1/2 := rfl
  have exponent : 2*s.re=1 := by rw [line]; norm_num
  have positive : 0 < t.val := (duration t).property
  rw [←exponent,←calibrated_population,calibrated,raw]
  change ‖gained (gain (kernel s (emit t.val) (survive t.val))) (kernel s (emit t.val) (survive t.val)) 1 n‖^2 = _
  rw [gain_on_line s (emit_pos positive) (survive_pos t.val) line,
    kernel_norm s (emit_pos positive) (survive_pos t.val),exponent,Real.rpow_one]
  exact vacuum_probability t.val n

#print axioms calibrated_population
#print axioms population_strict
#print axioms population_one

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
