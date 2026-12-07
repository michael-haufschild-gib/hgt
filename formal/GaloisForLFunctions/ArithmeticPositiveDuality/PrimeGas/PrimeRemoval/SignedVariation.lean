import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.MeasuredPartition
import GaloisForLFunctions.RHTower.HighBlockDualWeightVariation

/-! # Absolute variation of paired Boltzmann readings at a finite cutoff -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Finset

private abbrev state (i : ℕ) : ℕ+ := Equiv.pnatEquivNat.symm i

private theorem energy_order (s : ℂ) {N i j : ℕ} (hN : 0<N) (hij : i≤j) :
    reading s (state i) N ≤ reading s (state j) N := by
  rw [reading_eq s _ hN,reading_eq s _ hN]
  change (∑ k ∈ Ico (N/(i+1)) N, power _ k) ≤ ∑ k ∈ Ico (N/(j+1)) N, power _ k
  apply sum_le_sum_of_subset_of_nonneg _ fun k _ _ => (power_pos _ k).le
  apply Ico_subset_Ico _ le_rfl
  exact Nat.div_le_div_left (Nat.succ_le_succ hij) (Nat.succ_pos i)

private theorem exponential_power (z : ℂ) (x : ℝ) :
    ((Real.exp x : ℝ):ℂ)^(-z) = Complex.exp (-z*(x:ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ←Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,mul_comm]

private theorem exponential_real (β x : ℝ) :
    Real.exp x ^ (-β) = Real.exp (-β*x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]

private theorem exp_norm (z : ℂ) (x : ℝ) :
    ‖Complex.exp (-z*(x:ℂ))‖ = Real.exp (-z.re*x) := by
  simp [Complex.norm_exp,Complex.mul_re]

/-- Total variation of a complex Boltzmann curve is bounded by the decrease in its
absolute Boltzmann weight times the secant of the complex temperature's argument. -/
theorem coefficient_variation (s : ℂ) {z : ℂ} (hz : 0<z.re) (N : ℕ) {i j : ℕ} (ij : i≤j) :
    ‖coefficient s z N i - coefficient s z N j‖ ≤
      (‖z‖/z.re) * (‖coefficient s z N i‖-‖coefficient s z N j‖) := by
  by_cases hj : j<N
  · have hi := ij.trans_lt hj
    have e := energy_order s (by omega : 0<N) ij
    have curve := _root_.RHTower.norm_cpow_neg_sub_cpow_neg_le (w:=z) hz.ne'
      (Real.exp_pos _) (Real.exp_le_exp.mpr e)
    rw [norm_sub_rev] at curve
    simp only [exponential_power,exponential_real] at curve
    simp only [coefficient,if_pos hi,if_pos hj,exp_norm]
    exact curve.trans_eq (by ring)
  · simp only [coefficient,if_neg hj,sub_zero,norm_zero]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hz).mpr (Complex.re_le_norm z))

private theorem coefficient_decreases (s : ℂ) {z : ℂ} (hz : 0<z.re) (N : ℕ) {i j : ℕ} (ij : i≤j) :
    ‖coefficient s z N j‖ ≤ ‖coefficient s z N i‖ := by
  by_contra! h
  have pos : 0 < ‖z‖/z.re := div_pos (hz.trans_le (Complex.re_le_norm z)) hz
  exact (norm_nonneg _).not_gt ((coefficient_variation s hz N ij).trans_lt
    (mul_neg_of_pos_of_neg pos (sub_neg.mpr h)))

def signedPair (s z : ℂ) (N k : ℕ) := coefficient s z N (2*k) - coefficient s z N (2*k+1)

/-- Finite paired tails are uniformly controlled by their first Boltzmann weight,
including the last unpaired label at an odd cutoff. -/
theorem paired_tail (s : ℂ) {z : ℂ} (hz : 0<z.re) {K M : ℕ} (hKM : K≤M) (N : ℕ) :
    ‖∑ k ∈ Ico K M, signedPair s z N k‖ ≤ (‖z‖/z.re) * ‖coefficient s z N (2*K)‖ := by
  let W (k : ℕ) := ‖coefficient s z N (2*k)‖
  have c := div_nonneg (norm_nonneg z) hz.le
  have pair (k : ℕ) : ‖signedPair s z N k‖ ≤ (‖z‖/z.re)*(W k-W (k+1)) := by
    apply (coefficient_variation s hz N (Nat.le_succ (2*k))).trans
    apply mul_le_mul_of_nonneg_left _ c
    exact sub_le_sub_left (coefficient_decreases s hz N (show 2*k+1 ≤ 2*(k+1) by omega)) _
  have telescopes : (∑ k ∈ Ico K M, (W k - W (k+1))) = W K - W M := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -W k) hKM
  calc
    _ ≤ ∑ k ∈ Ico K M, ‖signedPair s z N k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Ico K M, (‖z‖/z.re)*(W k-W (k+1)) := sum_le_sum fun k _ => pair k
    _ = (‖z‖/z.re)*(W K-W M) := by rw [←mul_sum,telescopes]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) c

#print axioms coefficient_variation
#print axioms paired_tail
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
