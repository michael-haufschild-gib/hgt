import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CriticalEnergy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.UniformWindow
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.OccupationMass
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The partition function from measured factor-removal energies -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

private abbrev state (i : ℕ) : ℕ+ := Equiv.pnatEquivNat.symm i

/-- Each accessible integer contributes its Boltzmann weight at the measured energy. -/
def measuredPartition (s z : ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ range N, Complex.exp (-z * (reading s (state i) N : ℂ))

/-- Boltzmann coefficient of an accessible state, extended by zero above the cutoff. -/
def coefficient (s z : ℂ) (N i : ℕ) :=
  if i<N then Complex.exp (-z * (reading s (state i) N : ℂ)) else 0

private theorem term_sum (s z : ℂ) (N : ℕ) :
    (∑' i, coefficient s z N i) = measuredPartition s z N := by
  have outside (i : ℕ) (hi : i ∉ range N) : coefficient s z N i = 0 := if_neg (fun h => hi (mem_range.mpr h))
  rw [tsum_eq_sum outside]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

private theorem exp_norm (z : ℂ) (E : ℝ) :
    ‖Complex.exp (-z*(E:ℂ))‖ = Real.exp (-z.re*E) := by
  simp [Complex.norm_exp,Complex.mul_re]

private theorem bound {s z : ℂ} {B C : ℝ}
    (lower : ∀ i N : ℕ, i<N → B*energy (state i) ≤ z.re*reading s (state i) N + C) (N i : ℕ) :
    ‖coefficient s z N i‖ ≤ Real.exp C * power (-B) i := by
  by_cases hi : i<N
  · rw [coefficient,if_pos hi,exp_norm,power,Real.rpow_def_of_pos (by positivity),←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := lower i N hi
    change B*Real.log ((i+1:ℕ):ℝ) ≤ _ at h
    push_cast at h
    linarith only [h]
  · simp only [coefficient,if_neg hi,norm_zero]
    exact mul_nonneg (Real.exp_pos C).le (power_pos (-B) i).le

private theorem convergence {s z : ℂ} {B C : ℝ} (hB : 1<B)
    (lower : ∀ i N : ℕ, i<N → B*energy (state i) ≤ z.re*reading s (state i) N + C)
    {g : ℕ → ℂ} (localLimit : ∀ i, Tendsto (fun N => coefficient s z N i) atTop (𝓝 (g i))) :
    Tendsto (measuredPartition s z) atTop (𝓝 (∑' i,g i)) := by
  have hs := ((summable_power_iff (-B)).mpr (by linarith only [hB])).mul_left (Real.exp C)
  have h := tendsto_tsum_of_dominated_convergence hs localLimit
    (.of_forall fun N i => bound lower N i)
  exact h.congr (term_sum s z)

private theorem eventually_term (s z : ℂ) (i : ℕ) :
    (fun N => coefficient s z N i) =ᶠ[atTop] fun N => Complex.exp (-z*(reading s (state i) N:ℂ)) := by
  filter_upwards [eventually_gt_atTop i] with N hN
  exact if_pos hN

private theorem critical_lower {s z : ℂ} (hs : s.re=1/2) (hz : 0≤z.re) :
    ∀ i N : ℕ, i<N → z.re*energy (state i) ≤ z.re*reading s (state i) N + z.re := by
  intro i N hi
  rw [reading_eq s _ (by omega),show -2*s.re = -1 by rw [hs]; norm_num]
  have h := log_le_window (Nat.succ_pos i) (show i+1 ≤ N from hi)
  change z.re*Real.log ((i+1:ℕ):ℝ) ≤ z.re*window (-1) (i+1) N + z.re
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h hz

/-- A single power bound controls all accessible Boltzmann coefficients on the line. -/
theorem coefficient_bound {s z : ℂ} (hs : s.re=1/2) (hz : 0≤z.re) (N i : ℕ) :
    ‖coefficient s z N i‖ ≤ Real.exp z.re * power (-z.re) i :=
  bound (critical_lower hs hz) N i

theorem coefficient_limit {s : ℂ} (hs : s.re=1/2) (z : ℂ) (i : ℕ) :
    Tendsto (fun N => coefficient s z N i) atTop (𝓝 (heat z (state i))) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (reads_energy hs (state i))).const_mul (-z)
  exact (Complex.continuous_exp.continuousAt.tendsto.comp h).congr' (eventually_term s z i).symm

/-- At the critical line, the finite observed partition tends to the operator heat
trace of the original gas throughout its complex trace half-plane. -/
theorem measured_zeta {s z : ℂ} (hs : s.re=1/2) (hz : 1<z.re) :
    Tendsto (measuredPartition s z) atTop (𝓝 (riemannZeta z)) := by
  have sumHeat : (∑' i, heat z (state i)) = riemannZeta z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    apply tsum_congr
    intro i
    rw [heat_eq_cpow,Complex.cpow_neg,one_div]
    change (((i+1:ℕ):ℂ)^z)⁻¹ = _
    simp only [Nat.cast_add,Nat.cast_one]
  rw [←sumHeat]
  exact convergence hz (critical_lower hs (zero_le_one.trans hz.le)) (coefficient_limit hs z)

/-- To the left, every excited energy diverges. Uniform domination over all accessible
labels leaves only the vacuum at every complex inverse temperature with positive real part. -/
theorem measured_vacuum {s z : ℂ} (hs : s.re<1/2) (hz : 0<z.re) :
    Tendsto (measuredPartition s z) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := dominates_log (by linarith only [hs] : -1 < -2*s.re) (2/z.re) (div_pos (by norm_num) hz)
  let g : ℕ → ℂ := Pi.single 0 1
  have total : ∑' i, g i = 1 := by simp [g]
  rw [←total]
  apply convergence (B:=2) (C:=z.re*C) (by norm_num)
  · intro i N hi
    rw [reading_eq s _ (by omega)]
    have h := mul_le_mul_of_nonneg_left (hC (i+1) N (Nat.succ_pos _) hi) hz.le
    change 2 * Real.log ((i+1:ℕ):ℝ) ≤ z.re * window (-2*s.re) (i+1) N + z.re*C
    have coeff : z.re * (2/z.re) = 2 := by field_simp
    rwa [←mul_assoc,coeff,mul_add] at h
  · intro i
    apply Tendsto.congr' (eventually_term s z i).symm
    by_cases hi : i=0
    · subst i
      have zero : ∀ᶠ N in atTop, reading s (state 0) N = 0 := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [reading_eq s _ hN,window_eq]
        simp [state]
      apply tendsto_const_nhds.congr'
      filter_upwards [zero] with N hN
      simp [g,hN]
    · have exc : (1:ℕ+) < state i := by change 1 < i+1; omega
      have inf := (reads_infinity hs exc).const_mul_atTop hz
      have dec := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp inf)
      rw [show g i = 0 from Pi.single_eq_of_ne hi _]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply dec.congr
      intro N
      change Real.exp (-(z.re*reading s (state i) N)) = ‖Complex.exp (-z*(reading s (state i) N:ℂ))‖
      rw [exp_norm,neg_mul]

#print axioms measured_zeta
#print axioms measured_vacuum
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
