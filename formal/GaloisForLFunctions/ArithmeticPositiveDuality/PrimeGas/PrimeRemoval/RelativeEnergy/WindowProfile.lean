import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.EnergyWindow
import GaloisForLFunctions.RenormalizedArithmeticPotentialTheory.TheShellPairSumsAreRiemannSums

/-! # Continuum profile of a factor-removal window at any real exponent -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
open Set Filter Topology Finset GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.RenormalizedArithmeticPotentialTheory

/-- Rescale the accessible integers to the unit interval. -/
def profile (t : ℝ) (d N : ℕ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i ∈ Finset.Ico (N/d) N, (((i:ℝ)+1)/N)^t

theorem profile_eq (t : ℝ) (d N : ℕ) :
    profile t d N = (N:ℝ)⁻¹ * (window t d N / (N:ℝ)^t) := by
  simp only [profile,window,power,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Real.div_rpow (by positivity) (by positivity) _

private def clipped (t a x : ℝ) := (max x a)^t

private theorem continuous_clipped (t : ℝ) {a : ℝ} (ha : 0 < a) : Continuous (clipped t a) :=
  (continuous_id.max continuous_const).rpow_const fun x => Or.inl (lt_of_lt_of_le ha (le_max_right x a)).ne'

/-- Clipping below 1/d fills in the discarded prefix with a constant. Its length
is exactly the integer quotient, including cutoffs not divisible by d. -/
private theorem clipped_sum (t : ℝ) {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    (N:ℝ)⁻¹ * ∑ i ∈ range N, clipped t (1/d) (((i:ℝ)+1)/N) -
      ((N/d:ℕ):ℝ)/N * (1/(d:ℝ))^t = profile t d N := by
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let f (i : ℕ) := clipped t (1/d) (((i:ℝ)+1)/N)
  have lo : (∑ i ∈ range (N/d), f i) = ((N/d:ℕ):ℝ)*(1/(d:ℝ))^t := by
    calc
      _ = ∑ _i ∈ range (N/d), (1/(d:ℝ))^t := by
        apply sum_congr rfl
        intro i hi
        have h := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt (mem_range.mp hi))
        have a : ((i:ℝ)+1)/N ≤ 1/(d:ℝ) := by
          apply (div_le_div_iff₀ np dp).mpr
          rw [one_mul]
          exact_mod_cast h
        simp only [f,clipped,max_eq_right a]
      _ = _ := by simp
  have high : (∑ i ∈ Finset.Ico (N/d) N, f i) =
      ∑ i ∈ Finset.Ico (N/d) N, (((i:ℝ)+1)/N)^t := by
    apply sum_congr rfl
    intro i hi
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le (Finset.mem_Ico.mp hi).1)
    have a : 1/(d:ℝ) ≤ ((i:ℝ)+1)/N := by
      apply (div_le_div_iff₀ dp np).mpr
      rw [one_mul]
      exact_mod_cast h.le
    simp only [f,clipped,max_eq_left a]
  rw [sum_Ico_eq_sub f (Nat.div_le_self N d),lo] at high
  change (N:ℝ)⁻¹ * (∑ i ∈ range N, f i) - _ = _
  rw [profile,←high]
  ring

/-- The same Riemann-sum normalization works below, above, and at exponent -1. -/
theorem profile_limit (t : ℝ) {d : ℕ} (hd : 0 < d) :
    Tendsto (profile t d) atTop (𝓝 (∫ x in (1/(d:ℝ))..1, x^t)) := by
  let a := 1/(d:ℝ)
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ha : 0 < a := one_div_pos.mpr dp
  have h1 : a ≤ 1 := (div_le_one dp).mpr (by exact_mod_cast hd)
  have cont := continuous_clipped t ha
  have leftInt : (∫ x in (0:ℝ)..a, clipped t a x) = a*a^t := by
    calc
      _ = ∫ _x in (0:ℝ)..a, a^t := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le ha.le] at hx
        simp only [clipped,max_eq_right hx.2]
      _ = _ := by simp
  have rightInt : (∫ x in a..1, clipped t a x) = ∫ x in a..1, x^t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    simp only [clipped,max_eq_left hx.1]
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (a:=0) (b:=a) (c:=1)
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)
  rw [leftInt,rightInt] at split
  have limit := (tendsto_riemannSum_of_continuousOn cont.continuousOn).sub
    ((tendsto_natDiv_div_self hd).mul_const (a^t))
  have val : (∫ x in (0:ℝ)..1, clipped t a x) - a * a^t = ∫ x in a..1, x^t := by linarith only [split]
  change Tendsto _ atTop (𝓝 ((∫ x in (0:ℝ)..1, clipped t a x) - a*a^t)) at limit
  rw [val] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop 0] with N pos
  exact clipped_sum t hd pos

#print axioms profile_limit
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
