import GaloisForLFunctions.HTGeometry.PrimeSieveHarmonicInclusionExclusion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Power weights in a fixed-width energy interval -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset GaloisForLFunctions.HTGeometry

/-- Weight of the positive integer indexed by `i`, starting at one. -/
def power (t : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ t

def mass (t : ℝ) (N : ℕ) := ∑ i ∈ range N, power t i

/-- Weight between energies log(N/d) and log N, with the lower end excluded. -/
def window (t : ℝ) (d N : ℕ) := ∑ i ∈ Ico (N/d) N, power t i

theorem power_pos (t : ℝ) (i : ℕ) : 0 < power t i :=
  Real.rpow_pos_of_pos (by positivity) _

theorem mass_pos (t : ℝ) {N : ℕ} (hN : 0 < N) : 0 < mass t N := by
  apply sum_pos (fun i _ => power_pos t i)
  exact ⟨0,mem_range.mpr hN⟩

theorem window_nonneg (t : ℝ) (d N : ℕ) : 0 ≤ window t d N :=
  sum_nonneg fun i _ => (power_pos t i).le

theorem window_eq (t : ℝ) (d N : ℕ) : window t d N = mass t N - mass t (N/d) := by
  exact sum_Ico_eq_sub _ (Nat.div_le_self N d)

private theorem harmonic_mass (N : ℕ) : mass (-1) N = (harmonic N : ℝ) := by
  simp [mass,power,harmonic,Real.rpow_neg_one]

/-- At inverse temperature one the window reads its logarithmic energy width. -/
theorem harmonic_window {d : ℕ} (hd : 0 < d) :
    Tendsto (window (-1) d) atTop (𝓝 (Real.log d)) := by
  have h := Real.tendsto_harmonic_sub_log.sub (tendsto_harmonic_natDiv_sub_log hd)
  rw [show Real.eulerMascheroniConstant - (Real.eulerMascheroniConstant - Real.log d) = Real.log d by ring] at h
  exact h.congr fun N => by simp only [window_eq,harmonic_mass]; ring

private def lowerEnd (d N : ℕ) : ℝ := ((N/d : ℕ) : ℝ) + 1

private theorem lower_pos (d N : ℕ) : 0 < lowerEnd d N := by unfold lowerEnd; positivity

private theorem lower_tendsto {d : ℕ} (hd : 0 < d) : Tendsto (lowerEnd d) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (tendsto_natDiv_atTop hd)).atTop_add
    (tendsto_const_nhds (x := (1:ℝ)))

private theorem lower_le {d N i : ℕ} (hi : i ∈ Ico (N/d) N) : lowerEnd d N ≤ (i:ℝ)+1 :=
  add_le_add (Nat.cast_le.mpr (mem_Ico.mp hi).1) le_rfl

private theorem power_split (t : ℝ) (i : ℕ) : power t i = ((i:ℝ)+1)^(1+t) * power (-1) i := by
  unfold power
  rw [← Real.rpow_add (by positivity : 0 < (i:ℝ)+1),show 1+t+(-1)=t by ring]

/-- A negative excess exponent suppresses the entire moving energy window. -/
theorem window_zero {t : ℝ} (ht : t < -1) {d : ℕ} (hd : 0 < d) :
    Tendsto (window t d) atTop (𝓝 0) := by
  have e : 0 < -(1+t) := by linarith only [ht]
  have lim := ((tendsto_rpow_neg_atTop e).comp (lower_tendsto hd)).mul (harmonic_window hd)
  simp only [neg_neg,zero_mul,Function.comp_apply] at lim
  apply squeeze_zero (window_nonneg t d) _ lim
  intro N
  simp only [window,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [power_split t]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (lower_pos d N) (lower_le hi) (by linarith only [ht]))
    (power_pos (-1) i).le

/-- A positive excess exponent makes the window diverge even at fixed energy width. -/
theorem window_infinite {t : ℝ} (ht : -1 < t) {d : ℕ} (hd : 1 < d) :
    Tendsto (window t d) atTop atTop := by
  have e : 0 < 1+t := by linarith only [ht]
  have p := (tendsto_rpow_atTop e).comp (lower_tendsto (by omega : 0<d))
  have lim := p.atTop_mul_pos (Real.log_pos (by exact_mod_cast hd)) (harmonic_window (by omega : 0<d))
  apply tendsto_atTop_mono _ lim
  intro N
  change (lowerEnd d N) ^ (1+t) * window (-1) d N ≤ window t d N
  simp only [window,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [power_split t]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (lower_pos d N).le (lower_le hi) e.le) (power_pos (-1) i).le

#print axioms harmonic_window
#print axioms window_zero
#print axioms window_infinite
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
