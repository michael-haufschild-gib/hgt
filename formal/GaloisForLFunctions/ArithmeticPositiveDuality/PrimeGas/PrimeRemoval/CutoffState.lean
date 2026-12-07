import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.EnergyWindow
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DivisorSplitting
import GaloisForLFunctions.RHTower.PrimeCoShiftModel

/-! # Removing a factor from a normalized heat wave with finite energy cutoff -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Finset GaloisForLFunctions.HTGeometry _root_.RHTower.PrimeCoShift

private abbrev index := Equiv.pnatEquivNat

private theorem index_lt (n : ℕ+) (N : ℕ) : index n < N ↔ (n:ℕ) ≤ N := by
  have h := congrArg (fun z : ℕ+ => (z:ℕ)) (index.symm_apply_apply n)
  change index n + 1 = (n:ℕ) at h
  omega

/-- A finite collection of coefficients in the integer occupation basis. -/
private def finiteWave (S : Finset ℕ) (f : ℕ → ℂ) : Gas :=
  ⟨fun n => if index n ∈ S then f (index n) else 0, by
    apply memℓp_gen
    apply index.symm.summable_iff.mp
    apply summable_of_ne_finset_zero (s := S)
    intro i hi
    simp [Function.comp_apply,hi]⟩

private theorem finiteWave_sq (S : Finset ℕ) (f : ℕ → ℂ) :
    ‖finiteWave S f‖^2 = ∑ i ∈ S, ‖f i‖^2 := by
  rw [lp_norm_sq_eq_tsum,← index.symm.tsum_eq]
  rw [tsum_eq_sum (s:=S) fun i hi => by simp [finiteWave,hi]]
  exact sum_congr rfl fun i hi => by simp [finiteWave,hi]

private theorem heat_sq (s : ℂ) (i : ℕ) :
    ‖heat s (index.symm i)‖^2 = power (-2*s.re) i := by
  rw [norm_heat,sq,← Real.exp_add,power,Real.rpow_def_of_pos (by positivity)]
  change Real.exp (-s.re*Real.log ((i+1:ℕ):ℝ) + -s.re*Real.log ((i+1:ℕ):ℝ)) = _
  push_cast
  congr 1
  ring

theorem heat_factor_sq (s : ℂ) (d : ℕ+) :
    ‖heat s d‖^2 = ((d:ℕ):ℝ)^(-2*s.re) := by
  rw [norm_heat,sq,← Real.exp_add,Real.rpow_def_of_pos (by exact_mod_cast d.pos)]
  unfold energy
  congr 1
  ring

private def scale (s : ℂ) (N : ℕ) : ℂ := ((Real.sqrt (mass (-2*s.re) N) : ℂ))⁻¹

private theorem scale_sq (s : ℂ) {N : ℕ} (hN : 0<N) :
    ‖scale s N‖^2 = (mass (-2*s.re) N)⁻¹ := by
  rw [scale,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (mass_pos _ hN).le]

/-- Heat amplitudes on all positive integers up to N, normalized for N>0. -/
def packet (s : ℂ) (N : ℕ) : Gas :=
  finiteWave (range N) (fun i => scale s N * heat s (index.symm i))

theorem packet_apply (s : ℂ) (N : ℕ) (n : ℕ+) :
    packet s N n = if (n:ℕ) ≤ N then scale s N * heat s n else 0 := by
  change (if index n ∈ range N then _ else _) = _
  simp only [mem_range,index_lt,Equiv.symm_apply_apply]

theorem packet_unit (s : ℂ) {N : ℕ} (hN : 0<N) : ‖packet s N‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [packet,finiteWave_sq,norm_mul,mul_pow,heat_sq,← mul_sum,one_pow]
  exact (scale_sq s hN) ▸ inv_mul_cancel₀ (mass_pos _ hN).ne'

theorem vacuum_sq (s : ℂ) {N : ℕ} (hN : 0<N) :
    ‖packet s N 1‖^2 = (mass (-2*s.re) N)⁻¹ := by
  rw [packet_apply,if_pos (show ((1:ℕ+):ℕ)≤N from hN)]
  have one : heat s 1 = 1 := by simp [heat,energy]
  rw [one,mul_one,scale_sq s hN]

/-- Difference between removing d and multiplying the original wave by its predicted amplitude. -/
def errorWave (s : ℂ) (d : ℕ+) (N : ℕ) : Gas :=
  primeCoShift d (packet s N) - heat s d • packet s N

private theorem survives (d n : ℕ+) (N : ℕ) :
    ((d*n : ℕ+):ℕ) ≤ N ↔ (n:ℕ) ≤ N/(d:ℕ) := by
  rw [Nat.le_div_iff_mul_le d.pos,PNat.mul_coe,Nat.mul_comm]

private theorem error_eq (s : ℂ) (d : ℕ+) (N : ℕ) :
    errorWave s d N = finiteWave (Ico (N/(d:ℕ)) N)
      (fun i => -(heat s d * scale s N * heat s (index.symm i))) := by
  apply lp.ext
  funext n
  change packet s N (d*n) - heat s d * packet s N n =
    if index n ∈ Ico (N/(d:ℕ)) N then _ else 0
  simp only [packet_apply,survives,heat_mul,mem_Ico,index_lt,Equiv.symm_apply_apply]
  have hindex := index_lt n (N/(d:ℕ))
  by_cases h : (n:ℕ) ≤ N/(d:ℕ)
  · have hn := h.trans (Nat.div_le_self N (d:ℕ))
    have hi := not_le.mpr (hindex.mpr h)
    simp only [h,hn,if_true,hi,false_and,if_false]
    ring
  · have hi : N/(d:ℕ) ≤ index n := Nat.le_of_not_gt (fun lt => h (hindex.mp lt))
    simp only [h,if_false,hi,true_and,zero_sub]
    split <;> ring

/-- The squared error is exactly the heat weight of the omitted energy window times
the squared vacuum coefficient of the predicted wave. -/
theorem error_sq (s : ℂ) (d : ℕ+) {N : ℕ} (hN : 0<N) :
    ‖errorWave s d N‖^2 = (‖heat s d‖^2 * ‖packet s N 1‖^2) * window (-2*s.re) d N := by
  rw [error_eq,finiteWave_sq,vacuum_sq s hN,← scale_sq s hN]
  simp only [norm_neg,norm_mul,mul_pow,heat_sq,window,mul_sum]

/-- Relative to the actual vacuum reading, the removal error measures the energy window
even as the normalization of the whole packet tends to zero. -/
def reading (s : ℂ) (d : ℕ+) (N : ℕ) : ℝ :=
  ‖errorWave s d N‖^2 / (‖heat s d‖^2 * ‖packet s N 1‖^2)

theorem reading_eq (s : ℂ) (d : ℕ+) {N : ℕ} (hN : 0<N) :
    reading s d N = window (-2*s.re) d N := by
  rw [reading,error_sq s d hN,mul_div_cancel_left₀]
  rw [vacuum_sq s hN,norm_heat]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (inv_ne_zero (mass_pos _ hN).ne')

/-- Squared norm after removal equals the probability that the observed integer is a
multiple of d. The surviving input labels form the initial interval through ⌊N/d⌋. -/
theorem removed_sq (s : ℂ) (d : ℕ+) {N : ℕ} (hN : 0 < N) :
    ‖primeCoShift d (packet s N)‖^2 =
      ‖heat s d‖^2 * (mass (-2*s.re) (N/(d:ℕ)) / mass (-2*s.re) N) := by
  have v : primeCoShift d (packet s N) = finiteWave (range (N/(d:ℕ)))
      (fun i => heat s d * scale s N * heat s (index.symm i)) := by
    apply lp.ext
    funext n
    change packet s N (d*n) = if index n ∈ range (N/(d:ℕ)) then _ else 0
    simp only [packet_apply,survives,heat_mul,mem_range,index_lt,Equiv.symm_apply_apply]
    split <;> ring
  rw [v,finiteWave_sq]
  simp only [norm_mul,mul_pow,heat_sq,←mul_sum,scale_sq s hN]
  change _ * _ * mass _ _ = _
  ring

/-- Successful removal and the missing part of the predicted wave have disjoint support. -/
theorem removed_add_error (s : ℂ) (d : ℕ+) {N : ℕ} (hN : 0<N) :
    ‖primeCoShift d (packet s N)‖^2 + ‖errorWave s d N‖^2 = ‖heat s d‖^2 := by
  rw [removed_sq s d hN,error_sq s d hN,vacuum_sq s hN,window_eq]
  calc
    _ = ‖heat s d‖^2 * (mass (-2*s.re) N * (mass (-2*s.re) N)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (mass_pos _ hN).ne',mul_one]

#print axioms packet_unit
#print axioms error_sq
#print axioms reading_eq
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
