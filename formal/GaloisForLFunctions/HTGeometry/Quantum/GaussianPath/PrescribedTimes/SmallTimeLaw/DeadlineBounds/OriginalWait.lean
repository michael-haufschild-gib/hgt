import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.Threshold
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.PrefixProbability

/-! # Short-deadline estimates of the original fixed-error first wait -/

open MeasureTheory ProbabilityTheory Set Filter Real Topology
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
open ShortWindows
noncomputable section

/-- Probability that an `s`-gate fit at error `1/10` occurs within the stated
elapsed time after the first near-Hilbert-budget crossing at `9/80`. -/
def firstWaitCDF (k s : ℕ) (t : ℝ) : ℝ :=
  let P := nearHilbertContinuousCircuitBudget (k+3)
  pathPauliDisorderLaw.real {ω | crossingWait (k+1) P s (prefixPoint k ω)≤t}

/-- A finite sum of ordinary passage probabilities at deadlines at most
`a` for `a > 0` and `T ≥ 1`. The number of terms is above the radial
resolution threshold. -/
def earlyEstimate (m : ℕ) (p : ℝ → ℝ) (a T : ℝ) : ℝ :=
  binomialSum ⌈exp ((m:ℝ)*(T^2-1))⌉₊ (fun j => p (a*T/scale T j)/(scale T j)^m)

/-- The error in recovering the physical first-wait probability is
exponentially small in the number of independent couplings, uniformly
over gate budgets and all deadline ratios at least two. -/
theorem gaussian_first_wait_estimate :
    ∃ q∈Ioo (0:ℝ) 1, ∀ (k s : ℕ) (a T : ℝ), 0<a → 2≤T →
      let m := Fintype.card (ChainLabel (k+3))
      (∀ j, a*T/scale T j∈Ioc 0 a) ∧
        firstWaitCDF k s (a*T)-earlyEstimate m (firstWaitCDF k s) a T ∈ Icc 0 (q^m) := by
  obtain ⟨_,_,q,hq,hsharp⟩ := resolution_threshold (b:=1/2) (c:=2) (by constructor <;> norm_num) (by norm_num)
  refine ⟨q,hq,?_⟩
  intro k s a T ha hT m
  let P := nearHilbertContinuousCircuitBudget (k+3)
  let F := crossingWait (k+1) P s
  let μ := law (PrefixIndex (k+1))
  have hp (t : ℝ) : μ.real {x | F x≤t}=firstWaitCDF k s t :=
    ((gaussian_pauli_prefix_coordinates_law (k+1)).measureReal_preimage
      (measurableSet_le (measurable_crossingWait (k+1) P s) (measurable_const (a:=t))).nullMeasurableSet).symm
  have hT' : 1≤T := by linarith only [hT]
  have hbound := (deadline_bounds F (measurable_crossingWait ..)
    (fun _ hb x => smul_crossingWait (k+1) P s hb x) a T hT').1
  let r := ⌈exp ((m:ℝ)*(T^2-1))⌉₊
  have hr : 0<r := Nat.ceil_pos.mpr (exp_pos _)
  have hw := (hsharp m T hT r hr).2 (by
    rw [show 2*(m:ℝ)*(T^2-1)/2=(m:ℝ)*(T^2-1) by ring]
    exact Nat.le_ceil _)
  have hh : firstWaitCDF k s (a*T)-earlyEstimate m (firstWaitCDF k s) a T∈Icc 0 (width m T r) := by
    let p (t : ℝ) := μ.real {x | F x≤t}
    have he : p=firstWaitCDF k s := funext hp
    have hb : p (a*T)-binomialSum r (fun j => p (a*T/scale T j)/(scale T j)^m) ∈
        Icc 0 (width m T r) := by
      simpa only [PrefixIndex,Fintype.card_fin,m] using hbound r
    rw [he] at hb
    exact hb
  refine ⟨fun j => ?_,hh.1,hh.2.trans hw⟩
  have hj := (scale_bounds hT' j).1
  have hpos := zero_lt_one.trans_le hT'
  exact ⟨div_pos (mul_pos ha hpos) (hpos.trans_le hj),
    (div_le_iff₀ (hpos.trans_le hj)).mpr (mul_le_mul_of_nonneg_left hj ha.le)⟩

private theorem prefix_dimension (k : ℕ) : k≤Fintype.card (ChainLabel (k+3)) := by
  rw [←Fintype.card_congr (pathLabelEquiv (k+1))]
  simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

/-- At the doubly exponential deadline `2^(2^K)`, the difference between
the exact early-return probability and the statistic using deadlines at
most one is summable on the sequence of physical prefixes, for every
choice of return budgets. In particular their vanishing in probability
and their summability are equivalent. -/
theorem gaussian_double_exponential_wait_criterion (s : ℕ → ℕ) :
    let T (k : ℕ) : ℝ := 2^(2^(k+3):ℕ)
    let p (k : ℕ) := firstWaitCDF k (s k) (T k)
    let b (k : ℕ) := earlyEstimate (Fintype.card (ChainLabel (k+3))) (firstWaitCDF k (s k)) 1 (T k)
    Summable (fun k => p k-b k) ∧ (Summable p ↔ Summable b) ∧
      (Tendsto p atTop (𝓝 0) ↔ Tendsto b atTop (𝓝 0)) := by
  intro T p b
  obtain ⟨q,hq,h⟩ := gaussian_first_wait_estimate
  have herr : Summable (fun k => p k-b k) := by
    apply (summable_geometric_of_lt_one hq.1.le hq.2).of_norm_bounded_eventually_nat
    filter_upwards with k
    have hT : 2≤T k := by
      change (2:ℝ)≤2^(2^(k+3):ℕ)
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
        (show 1≤2^(k+3) from Nat.two_pow_pos _)
    have hk := (h k (s k) 1 (T k) zero_lt_one hT).2
    rw [one_mul] at hk
    rw [Real.norm_of_nonneg hk.1]
    exact hk.2.trans (pow_le_pow_of_le_one hq.1.le hq.2.le (prefix_dimension k))
  refine ⟨herr,⟨fun hp => ?_,fun hb => ?_⟩,⟨fun hp => ?_,fun hb => ?_⟩⟩
  · simpa only [sub_sub_cancel] using hp.sub herr
  · simpa only [sub_add_cancel] using herr.add hb
  · simpa only [sub_sub_cancel,sub_zero] using hp.sub herr.tendsto_atTop_zero
  · simpa only [sub_add_cancel,zero_add] using herr.tendsto_atTop_zero.add hb

#print axioms gaussian_first_wait_estimate
#print axioms gaussian_double_exponential_wait_criterion
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
