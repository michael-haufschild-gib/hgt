import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Factors
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ModeCapacities.Partition

/-! # At durations above one, complete survival has the smallest branch probability -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open Finset ModeCapacities

abbrev TraceTime := Set.Ioi (1:ℝ)

def duration (t : TraceTime) : Duration :=
  ⟨t.val,show 0<t.val from lt_trans (zero_lt_one : (0:ℝ)<1) t.property⟩

theorem odds_gt_one (t : TraceTime) (p : Nat.Primes) :
    1 < emit t.val p.val / survive t.val p.val := by
  have E := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt : (1:ℝ) < p.val)
  have smaller : survive t.val p.val < survive 1 p.val := by
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_pos_right (neg_lt_neg t.property) E
  have two : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  rw [one_time] at smaller
  have half := smaller.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) two)
  apply (one_lt_div (survive_pos t.val p)).mpr
  change survive t.val p.val < 1-survive t.val p.val
  linarith only [half]

private theorem multiplicity_ge_one (j k : ℕ) : (1:ℝ) ≤ (j+k).choose j := by
  exact Nat.one_le_cast.mpr (Nat.choose_pos (Nat.le_add_right j k))

private theorem factor_ge_one (t : TraceTime) (p : Nat.Primes) (j k : ℕ) : 1 ≤ factor t.val p.val j k :=
  one_le_mul_of_one_le_of_one_le (multiplicity_ge_one j k) (one_le_pow₀ (odds_gt_one t p).le)

theorem odds_ge_one (t : TraceTime) (a b : ℕ+) : 1 ≤ oddsProduct t.val a b :=
  Finset.one_le_prod fun p hp => factor_ge_one t ⟨p,Nat.prime_of_mem_primeFactors hp⟩ _ _

/-- Complete emission is strictly more likely than complete survival for every nonvacuum input. -/
theorem emission_strict (t : TraceTime) (n : ℕ+) (hn : 1 < n.val) : 1 < oddsProduct t.val n 1 := by
  unfold oddsProduct
  rw [mul_one]
  have strict (p : ℕ) (hp : p∈n.val.primeFactors) : 1 < factor t.val p (n.val.factorization p) ((1:ℕ+).val.factorization p) := by
    let q : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
    have member : p∈n.val.factorization.support := (Nat.support_factorization n.val).symm ▸ hp
    have nonzero := Finsupp.mem_support_iff.mp member
    have up := one_lt_pow₀ (odds_gt_one t q) nonzero
    exact up.trans_le (le_mul_of_one_le_left (zero_le_one.trans up.le) (multiplicity_ge_one _ _))
  simpa only [Finset.prod_const_one] using Finset.prod_lt_prod_of_nonempty
    (f:=fun _ : ℕ => (1:ℝ)) (fun _ _ => zero_lt_one) strict (Nat.nonempty_primeFactors.mpr hn)

#print axioms odds_ge_one
#print axioms emission_strict

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
