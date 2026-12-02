import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest.Entropy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Observation

/-! # Sensitivity of a no-emission probability to the squared-amplitude exponent -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest

open Finset Set Filter ModeCapacities PacketReadout PacketCalibration ScheduledOdds EnergyTomography
open scoped Topology

private abbrev Branches (n : ℕ+) := (n.val.divisorsAntidiagonal : Type)

private def vacuum (n : ℕ+) : Branches n :=
  ⟨(1,n.val),Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,n.ne_zero⟩⟩

private def logWeight (t : Duration) (n : ℕ+) (i : Branches n) :=
  Real.log (branch (emit t.val) (survive t.val) i.val.1 i.val.2)

private theorem power_weight (s : ℂ) (t : Duration) (a b : ℕ+) :
    W (homogeneous s) (branch (emit t.val) (survive t.val) a.val b.val) =
      Real.exp ((2*s.re)*Real.log (branch (emit t.val) (survive t.val) a.val b.val)) := by
  rw [weight_from_action _ (branch_pos (emit_pos t.property) (survive_pos t.val) a b),power_action]

private theorem shell (s : ℂ) (t : Duration) (n : ℕ+) :
    (surviving (homogeneous s) t n).val = share (logWeight t n) (2*s.re) (vacuum n) := by
  let A := homogeneous s
  have total : LossChannel.mass (UniversalResponse.routing A.val (emit t.val) (survive t.val)) n =
      ∑ i : Branches n, Real.exp ((2*s.re)*logWeight t n i) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [raw_weight A (emit_pos t.property) (survive_pos t.val)]
    exact power_weight s t _ _
  have h := device_probability A (emit_pos t.property) (survive_pos t.val) 1 n
  rw [one_mul,total,power_weight] at h
  exact h

private theorem count (n : ℕ+) : Fintype.card (Branches n) ≤ n.val := by
  rw [Fintype.card_coe,←Nat.map_div_right_divisors,Finset.card_map]
  exact Nat.card_divisors_le_self _

theorem ordinary_population (t : Duration) :
    surviving (homogeneous ((1/2:ℝ):ℂ)) t = ordinary t :=
  funext fun n => Subtype.ext (born_population _ ((homogeneous_born_iff _).mpr rfl) t n)

/-- Uniform in time and input label, including composite states with repeated prime factors. -/
theorem population_difference (s : ℂ) (t : Duration) (n : ℕ+) (hc : 1/2 ≤ 2*s.re) :
    |(surviving (homogeneous s) t n).val - (ordinary t n).val| ≤ 2*energy n * |2*s.re-1| := by
  letI : Nonempty (Branches n) := ⟨vacuum n⟩
  have h := share_difference (logWeight t n) (vacuum n) (2*s.re) hc
  have ordinary_eq := shell ((1/2:ℝ):ℂ) t n
  rw [ordinary_population] at ordinary_eq
  norm_num only [Complex.ofReal_re,show (2:ℝ)*(1/2)=1 by norm_num] at ordinary_eq
  rw [shell,ordinary_eq]
  apply h.trans
  have pos : (0:ℝ) < Fintype.card (Branches n) := Nat.cast_pos.mpr Fintype.card_pos
  have le : Real.log (Fintype.card (Branches n)) ≤ energy n :=
    Real.log_le_log pos (by exact_mod_cast count n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (abs_nonneg _)

def primeState (t : Duration) := SquareTest.rayState (firstPrime t) 1

private def primeLaw (t : Duration) (c : ℝ) := PacketCalibration.probability (c*logOdds (firstPrime t) t)

private theorem prime_value (s : ℂ) (t : Duration) :
    (surviving (homogeneous s) t (primeState t)).val = primeLaw t (2*s.re) := by
  change reading (homogeneous s) (firstPrime t) t = _
  rw [reading_from_action,power_action]
  rfl

/-- The first unbalanced prime retains a nonzero slope, even while all moment discrepancies vanish. -/
theorem prime_lower (t : Duration) : ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ r ≤ 1/2 ∧ ∀ s : ℂ,
    0 < |2*s.re-1| → |2*s.re-1| < r →
    ε*|2*s.re-1| ≤ |(surviving (homogeneous s) t (primeState t)).val - (ordinary t (primeState t)).val| := by
  let L := logOdds (firstPrime t) t
  let D := -(Real.exp L * L)/(1+Real.exp L)^2
  have den : 0 < 1+Real.exp L := add_pos zero_lt_one (Real.exp_pos _)
  have nz : D ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' (first_unbalanced t)))
    (pow_ne_zero _ den.ne')
  have deriv : HasDerivAt (primeLaw t) D 1 := by
    have h := (hasDerivAt_const (1:ℝ) (1:ℝ)).div
      ((((hasDerivAt_id (1:ℝ)).mul_const L).exp).const_add 1) (by simpa using den.ne')
    change HasDerivAt (primeLaw t) _ 1 at h
    simpa only [D,id_eq,one_mul,zero_mul,zero_sub] using h
  have near : {x : ℝ | |D|/2 < |slope (primeLaw t) 1 x|} ∈ 𝓝[≠] (1:ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp deriv).abs.eventually_const_lt (half_lt_self (abs_pos.mpr nz))
  obtain ⟨r,hr,cover⟩ := Metric.mem_nhdsWithin_iff.mp near
  refine ⟨|D|/2,min r (1/2),half_pos (abs_pos.mpr nz),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  intro s positive close
  let c := 2*s.re
  have h : |D|/2 < |slope (primeLaw t) 1 c| := cover
    ⟨(show |c-1| < r from close.trans_le (min_le_left _ _)),sub_ne_zero.mp (abs_pos.mp positive)⟩
  rw [slope_def_field,abs_div (primeLaw t c-primeLaw t 1) (c-1)] at h
  have atOne := prime_value ((1/2:ℝ):ℂ) t
  rw [ordinary_population] at atOne
  norm_num only [Complex.ofReal_re,show (2:ℝ)*(1/2)=1 by norm_num] at atOne
  rw [prime_value,atOne]
  exact (le_div_iff₀ positive).mp h.le

#print axioms population_difference
#print axioms prime_lower

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ExactMomentTest
