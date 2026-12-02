import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest.Columns
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest.Rescaling

/-! # A finite energy measurement separates the entire line with a linear lower bound -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest

open Finset Set ModeCapacities PacketCalibration EnergyTomography

/-- Absolute error of the kth energy reading against the ordinary zeta derivative. -/
def deviation (b : TraceTemperature) (t : Duration) (s : ℂ) (k : ℕ) :=
  ‖(-1:ℂ)^k * (measured (homogeneous s) t b k : ℂ) -
    iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ)‖

private theorem deviation_eq (b : TraceTemperature) (t : Duration) (s : ℂ) (k : ℕ) :
    deviation b t s k = |moment b (surviving (homogeneous s) t) k - moment b (ordinary t) k| := by
  rw [deviation,reference,measured_eq,←mul_sub,←Complex.ofReal_sub,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]

private theorem distance_eq (s : ℂ) : |2*s.re-1| = 2*|s.re-1/2| := by
  rw [show 2*s.re-1=2*(s.re-1/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- A single order cutoff detects every departure from the critical exponent, including
arbitrarily small ones. The witnessing order may depend on the exponent. -/
theorem finite_witness (b : TraceTemperature) (t : Duration) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ, ∃ k ≤ N,
      κ * min 1 |2*s.re-1| ≤ deviation b t s k := by
  obtain ⟨ε,r,hε,hr,small,prime⟩ := prime_lower t
  obtain ⟨M,γ,hγ,localTest⟩ := scaled_recovery b (primeState t) ⟨ε,hε⟩
  obtain ⟨L,η,hη,farTest⟩ := finite_critical b t ⟨r/2,half_pos hr⟩
  let κ := min γ η
  have hκ : 0 < κ := lt_min hγ hη
  refine ⟨max M L,κ,hκ,?_⟩
  intro s
  let d := |2*s.re-1|
  by_cases zero : d=0
  · refine ⟨0,Nat.zero_le _,?_⟩
    change κ * min 1 d ≤ _
    rw [zero,min_eq_right (by norm_num : (0:ℝ)≤1),mul_zero]
    exact norm_nonneg _
  have positive : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm zero)
  by_cases near : d < r
  · have hc : 1/2 ≤ 2*s.re := by
      obtain ⟨lower,_⟩ := abs_lt.mp (show |2*s.re-1| < 1/2 from near.trans_le small)
      linarith only [lower]
    obtain ⟨k,hk,reading⟩ := localTest (surviving (homogeneous s) t) (ordinary t) d positive
      (fun n => population_difference s t n hc) (prime s positive near)
    refine ⟨k,hk.trans (le_max_left _ _),?_⟩
    rw [deviation_eq]
    exact (mul_le_mul_of_nonneg_left (min_le_right 1 d) hκ.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left γ η) positive.le).trans reading)
  · have far : ¬ |s.re-1/2| < r/2 := by
      intro hit
      apply near
      dsimp only [d]
      rw [distance_eq]
      linarith only [hit]
    have detectable : ∃ k ≤ L, η < deviation b t s k := by
      by_contra! none
      exact far (farTest s none)
    obtain ⟨k,hk,reading⟩ := detectable
    exact ⟨k,hk.trans (le_max_right _ _),
      (mul_le_of_le_one_right hκ.le (min_le_left 1 d)).trans ((min_le_right γ η).trans reading.le)⟩

/-- Maximum discrepancy among the actual moment readings from zero through N. -/
def maxDeviation (b : TraceTemperature) (t : Duration) (s : ℂ) (N : ℕ) :=
  (range (N+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos N)⟩ (deviation b t s)

/-- The finite certificate gives a global lower bound and an exact simultaneous zero criterion. -/
theorem exact_finite_test (b : TraceTemperature) (t : Duration) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℂ,
      κ * min 1 |2*s.re-1| ≤ maxDeviation b t s N ∧
      ((∀ k ≤ N, (-1:ℂ)^k * (measured (homogeneous s) t b k : ℂ) =
        iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ)) ↔ s.re = 1/2) := by
  obtain ⟨N,κ,pos,test⟩ := finite_witness b t
  refine ⟨N,κ,pos,?_⟩
  intro s
  obtain ⟨k,hk,reading⟩ := test s
  refine ⟨reading.trans (le_sup' (deviation b t s) (mem_range.mpr (Nat.lt_succ_of_le hk))),?_⟩
  constructor
  · intro all
    rw [deviation,all k hk,sub_self,norm_zero] at reading
    by_contra off
    have nz : 2*s.re-1 ≠ 0 := fun h => off (by linarith only [h])
    exact (mul_pos pos (lt_min zero_lt_one (abs_pos.mpr nz))).not_ge reading
  · intro line j _
    exact (fixed_temperature_criterion s b t).mpr line j

/-- Global bound on each no-emission probability, linear in the exponent error near one. -/
theorem population_upper (s : ℂ) (t : Duration) (n : ℕ+) :
    |(surviving (homogeneous s) t n).val - (ordinary t n).val| ≤
      (2*(1+energy n)) * min 1 |2*s.re-1| := by
  have e : 0 ≤ energy n := Real.log_nonneg (by exact_mod_cast n.property)
  by_cases near : |2*s.re-1| < 1/2
  · have left := (abs_lt.mp near).1
    have hc : 1/2 ≤ 2*s.re := by linarith only [left]
    rw [min_eq_right (show |2*s.re-1| ≤ 1 by linarith only [near])]
    exact (population_difference s t n hc).trans
      (mul_le_mul_of_nonneg_right (by linarith : 2*energy n ≤ 2*(1+energy n)) (abs_nonneg _))
  · have one : |(surviving (homogeneous s) t n).val - (ordinary t n).val| ≤ 1 := by
      obtain ⟨hp,hq⟩ := (surviving (homogeneous s) t n).property
      obtain ⟨hu,hv⟩ := (ordinary t n).property
      exact abs_le.mpr ⟨by linarith only [hp,hv],by linarith only [hu,hq]⟩
    have lo : 1/2 ≤ min 1 |2*s.re-1| := le_min (by norm_num) (le_of_not_gt near)
    apply one.trans
    calc
      (1:ℝ) = 2*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [e]) lo (by norm_num) (by linarith only [e])

private theorem reading_upper (b : TraceTemperature) (t : Duration) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, deviation b t s k ≤ C * min 1 |2*s.re-1| := by
  let cap (n : ℕ+) := 2*(EnergyTomography.weight b k n + EnergyTomography.weight b (k+1) n)
  have summable : Summable cap := ((weight_summable b k).add (weight_summable b (k+1))).mul_left 2
  have nonneg : 0 ≤ ∑' n, cap n :=
    tsum_nonneg fun n => mul_nonneg (by norm_num) (add_nonneg (weight_nonneg b k n) (weight_nonneg b (k+1) n))
  refine ⟨1 + ∑' n, cap n,add_pos_of_pos_of_nonneg zero_lt_one nonneg,?_⟩
  intro s
  let u := surviving (homogeneous s) t
  let v := ordinary t
  let h := min 1 |2*s.re-1|
  have hpos : 0 ≤ h := le_min zero_le_one (abs_nonneg _)
  let f (n : ℕ+) := EnergyTomography.weight b k n * (u n).val - EnergyTomography.weight b k n * (v n).val
  have sum : Summable f := (moment_summable b u k).sub (moment_summable b v k)
  have bound (n : ℕ+) : ‖f n‖ ≤ cap n * h := by
    dsimp only [f]
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _ _)]
    apply (mul_le_mul_of_nonneg_left (population_upper s t n) (weight_nonneg b k n)).trans_eq
    dsimp only [cap,EnergyTomography.weight,h]
    rw [pow_succ]
    ring
  have expr : deviation b t s k = ‖∑' n, f n‖ := by
    rw [deviation_eq,Real.norm_eq_abs]
    exact congrArg abs ((moment_summable b u k).tsum_sub (moment_summable b v k)).symm
  rw [expr]
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm sum.norm
    _ ≤ ∑' n, cap n * h := sum.norm.tsum_le_tsum bound (summable.mul_right h)
    _ = (∑' n, cap n)*h := by rw [tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos

/-- The largest error in a fixed finite list is comparable, above and below, to the
truncated distance from the line, so even its order of vanishing is determined. -/
theorem two_sided (b : TraceTemperature) (t : Duration) : ∃ N : ℕ, ∃ κ C : ℝ,
    0 < κ ∧ 0 < C ∧ ∀ s : ℂ,
      κ * min 1 |2*s.re-1| ≤ maxDeviation b t s N ∧
      maxDeviation b t s N ≤ C * min 1 |2*s.re-1| := by
  obtain ⟨N,κ,pos,test⟩ := exact_finite_test b t
  choose C positive upper using reading_upper b t
  let S := range (N+1)
  have nonneg := sum_nonneg (s := S) (fun j _ => (positive j).le)
  refine ⟨N,κ,1+∑ j ∈ S, C j,pos,add_pos_of_pos_of_nonneg zero_lt_one nonneg,fun s => ⟨(test s).1,?_⟩⟩
  apply Finset.sup'_le
  intro j hj
  have le := single_le_sum (s := S) (f := C) (fun i _ => (positive i).le) (show j ∈ S from hj)
  exact (upper j s).trans (mul_le_mul_of_nonneg_right
    (le.trans (le_add_of_nonneg_left zero_le_one)) (le_min zero_le_one (abs_nonneg _)))

#print axioms two_sided
#print axioms finite_witness
#print axioms exact_finite_test

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest
