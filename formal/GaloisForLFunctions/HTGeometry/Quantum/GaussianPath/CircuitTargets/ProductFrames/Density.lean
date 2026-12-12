import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Fields
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli

/-! # How many local spin frames are poorly conditioned?

At each dyadic endpoint the expected fraction is controlled by a
degree-five polynomial. Markov's inequality and nested prefixes
suffice. The three-spin windows may overlap. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open MeasureTheory Filter

/-- Determinant at site i+1, using sites i through i+2. -/
def reading (ω : PathPauliDisorder) (i : ℕ) : ℝ :=
  (device (pathPauliDisorderShell ω (i+1)) (Fin.last i)).det

theorem reading_eq (ω : PathPauliDisorder) {n : ℕ} (i : Fin n) :
    reading ω i.val = (device (pathPauliDisorderShell ω n) i).det := rfl

def weak (i : ℕ) (r : ℝ) := {ω : PathPauliDisorder | |reading ω i| < r^5}

private theorem measurable_weak (i : ℕ) (r : ℝ) : MeasurableSet (weak i r) := by
  have h : Continuous (fun ω => reading ω i) := by
    unfold reading
    apply Continuous.matrix_det
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    fin_cases b <;>
      simp only [device,triad,columns,field,bond,Matrix.of_apply,Matrix.transpose_apply,
        Matrix.mulVec,dotProduct,pathPauliDisorderShell,WithLp.ofLp_toLp] <;> fun_prop
  exact measurableSet_lt h.measurable.abs measurable_const

def weakCount (N : ℕ) (r : ℝ) (ω : PathPauliDisorder) :=
  ∑ i ∈ range N, (weak i r).indicator (1 : PathPauliDisorder → ℝ) ω

theorem weakCount_mono {N M : ℕ} (h : N ≤ M) (r : ℝ) (ω : PathPauliDisorder) :
    weakCount N r ω ≤ weakCount M r ω := by
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Set.indicator_nonneg (fun _ _ =>
    zero_le_one) _

private theorem weak_tail {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (N : ℕ) (x : ℝ) :
    x*pathPauliDisorderLaw.real {ω | x ≤ weakCount N r ω} ≤ (N:ℝ)*(10*r) := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hint (i : ℕ) (_ : i ∈ range N) :
      Integrable ((weak i r).indicator (1 : PathPauliDisorder → ℝ)) pathPauliDisorderLaw :=
    (integrable_const (1:ℝ)).indicator (measurable_weak i r)
  have h0 : 0 ≤ᵐ[pathPauliDisorderLaw] weakCount N r := by
    filter_upwards with ω
    exact sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  apply (mul_meas_ge_le_integral_of_nonneg h0 (integrable_finsetSum _ hint) x).trans
  change (∫ ω, ∑ i ∈ range N, (weak i r).indicator (1 : PathPauliDisorder → ℝ) ω ∂pathPauliDisorderLaw) ≤ _
  rw [integral_finsetSum _ hint]
  have h (i : ℕ) :
      ∫ ω, (weak i r).indicator (1 : PathPauliDisorder → ℝ) ω ∂pathPauliDisorderLaw ≤ 10*r := by
    rw [integral_indicator_one (measurable_weak _ _)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (device_small (Fin.last i) hr hr')
  apply (sum_le_sum fun i _ => h i).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]

def logScale (j : ℕ) : ℝ := (j:ℝ)+1

theorem logScale_ge (j : ℕ) : 1 ≤ logScale j := le_add_of_nonneg_left (by positivity)
theorem logScale_pos (j : ℕ) : 0 < logScale j := zero_lt_one.trans_le (logScale_ge j)

def cut (j : ℕ) := 1 / logScale j^6

theorem cut_pos (j : ℕ) : 0 < cut j := one_div_pos.mpr (pow_pos (logScale_pos j) _)

private theorem dyadic :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop,
      weakCount (2^(j+1)) (cut j) ω < (2:ℝ)^(j+1)/logScale j^4 := by
  let A j := {ω | (2:ℝ)^(j+1)/logScale j^4 ≤ weakCount (2^(j+1)) (cut j) ω}
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hp (j : ℕ) : pathPauliDisorderLaw (A j) ≤ ENNReal.ofReal (10*(1/logScale j^2)) := by
    have h := logScale_pos j
    apply (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans
    apply ENNReal.ofReal_le_ofReal
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(j+1)/logScale j^4 by positivity)
    apply (weak_tail (cut_pos j) (div_le_self zero_le_one (one_le_pow₀ (logScale_ge j))) _ _).trans_eq
    rw [Nat.cast_pow,Nat.cast_ofNat,cut]
    field_simp
  have hs : Summable (fun j => 10*(1/logScale j^2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa only [logScale,Nat.cast_add,Nat.cast_one] using h.mul_left 10
  have ha : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j in atTop, ω ∉ A j :=
    ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hp))
  filter_upwards [ha] with ω hw
  filter_upwards [hw] with j hj using lt_of_not_ge hj

theorem binary_tendsto : Tendsto (fun K : ℕ => Nat.log 2 K) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (2^j)] with K h using Nat.le_log_of_pow_le (by norm_num) h

/-- At all sufficiently long prefixes the number of discarded triads
is at most twice the register length divided by a fourth logarithmic power. -/
theorem few_weak :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, let j := Nat.log 2 (n+2)
      weakCount n (cut j) ω ≤ 2*((n+2:ℕ):ℝ)/logScale j^4 := by
  filter_upwards [dyadic] with ω hw
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (binary_tendsto.eventually hw)] with n hn j
  have h : n ≤ 2^(j+1) :=
    (Nat.le_add_right n 2).trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
  apply (weakCount_mono h _ ω).trans (hn.le.trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2≠0)) (by norm_num)

#print axioms few_weak

end
end GaloisForLFunctions.HTGeometry.ProductFrames
