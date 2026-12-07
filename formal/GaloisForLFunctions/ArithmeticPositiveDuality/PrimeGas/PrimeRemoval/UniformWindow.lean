import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.EnergyWindow
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Uniform energy bounds across all accessible factors -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

/-- At the critical exponent the measured energy can fall short of log d by at most one,
uniformly over all factors that fit below the energy cutoff. -/
theorem log_le_window {d N : ℕ} (hd : 0<d) (hN : d≤N) :
    Real.log d ≤ window (-1) d N + 1 := by
  have m := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hN : 1*d≤N)
  have mp : 0 < ((N/d:ℕ):ℝ) := Nat.cast_pos.mpr m
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have np : 0 < N := hd.trans_le hN
  have prod : ((N/d:ℕ):ℝ)*(d:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have logs := Real.log_le_log (mul_pos mp dp) prod
  rw [Real.log_mul mp.ne' dp.ne'] at logs
  have top : Real.log (N:ℝ) ≤ (harmonic N : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr np) ?_).trans (log_add_one_le_harmonic N)
    exact_mod_cast Nat.le_succ N
  have bot := harmonic_le_one_add_log (N/d)
  have harm (n : ℕ) : mass (-1) n = (harmonic n:ℝ) := by
    simp [mass,power,harmonic,Real.rpow_neg_one]
  rw [window_eq,harm,harm]
  linarith only [logs,top,bot]

/-- Below the critical real part the measured energy dominates every positive multiple
of log d up to one constant independent of both the cutoff and the factor. -/
theorem dominates_log {t : ℝ} (ht : -1 < t) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, ∀ d N : ℕ, 0<d → d≤N → A * Real.log d ≤ window t d N + C := by
  have e : 0 < 1+t := by linarith only [ht]
  have grow := (tendsto_rpow_atTop e).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually_ge_atTop A)
  refine ⟨A + A*mass (-1) K,?_⟩
  intro d N hd hN
  let W := Ico (N/d) N
  have each (i : ℕ) : A*power (-1) i ≤ power t i +
      (if i<K then A*power (-1) i else 0) := by
    by_cases hi : i<K
    · rw [if_pos hi]
      linarith only [(power_pos t i).le]
    · rw [if_neg hi,add_zero]
      have weight : power t i = ((i:ℝ)+1)^(1+t) * power (-1) i := by
        unfold power
        rw [←Real.rpow_add (by positivity : 0<(i:ℝ)+1),show 1+t+(-1)=t by ring]
      rw [weight]
      exact mul_le_mul_of_nonneg_right (hK i (le_of_not_gt hi)) (power_pos _ _).le
  have remainder : (∑ i ∈ W, if i<K then A*power (-1) i else 0) ≤ A*mass (-1) K := by
    rw [←sum_filter,mass,mul_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i _ _
      exact mul_nonneg hA.le (power_pos _ _).le
  have summed := sum_le_sum (s:=W) (fun i _ => each i)
  rw [←mul_sum,sum_add_distrib] at summed
  have logBound := mul_le_mul_of_nonneg_left (log_le_window hd hN) hA.le
  change A*window (-1) d N ≤ window t d N + _ at summed
  linarith only [logBound,summed,remainder]

#print axioms log_le_window
#print axioms dominates_log
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
