import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.WeightedTail
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-! # Integer-turn profile at inverse-square-root observation time -/
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped Topology
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
open SpectralGapMass.Bulk
open private gap_second_moment_le from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.LimitLaw.MeanGap
noncomputable section

/-- At a fixed scaled gap x, only completed positive turns count. -/
def turns (c x : ℝ) : ℕ := ⌊c*max 0 x⌋₊

private theorem jump {c : ℝ} (hc : 0<c) (x : ℝ) (j : ℕ) :
    ((j:ℝ)+1)/c ≤ x ↔ j < turns c x := by
  rw [div_le_iff₀ hc,turns,Nat.lt_iff_add_one_le,Nat.le_floor_iff (mul_nonneg hc.le (le_max_left ..)),
    Nat.cast_succ,mul_comm c]
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx),zero_mul]
    have hn : x*c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hc.le
    constructor <;> intro hh <;> linarith only [hh,hn,Nat.cast_nonneg (α:=ℝ) j]

private theorem list_tail {I : Type*} [Fintype I] [Nonempty I] (E : I→ℝ) {c : ℝ} (hc : 0<c) (j : ℕ) :
    (listLaw E : Measure ℝ).real (Ici (((j:ℝ)+1)/c)) =
      (Fintype.card I:ℝ)⁻¹*∑ i, if j<turns c (E i) then (1:ℝ) else 0 := by
  classical
  rw [←setIntegral_one,←integral_indicator measurableSet_Ici,integral_listLaw]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Set.indicator,mem_Ici,jump hc]

/-- Summing the tails over completed turns is exact for every finite spectrum. -/
theorem list_turns_eq_tails {I : Type*} [Fintype I] [Nonempty I] (E : I→ℝ) {c : ℝ} (hc : 0<c) :
    (∫ x, (turns c x:ℝ) ∂(listLaw E : Measure ℝ)) =
      ∑' j : ℕ, (listLaw E : Measure ℝ).real (Ici (((j:ℝ)+1)/c)) := by
  classical
  let N := univ.sup (fun i => turns c (E i))
  have hN (i : I) : turns c (E i) ≤ N := le_sup (f:=fun i => turns c (E i)) (mem_univ i)
  simp_rw [list_tail E hc]
  rw [tsum_eq_sum (s:=range N) (fun j hj => ?_),←mul_sum,integral_listLaw]
  · congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_boole]
    have he : (range N).filter (fun j => j<turns c (E i))=range (turns c (E i)) := by
      ext j; simp only [mem_filter,mem_range]; exact and_iff_right_of_imp (fun h => h.trans_le (hN i))
    rw [he,card_range]
  · have hn : N ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
    have hnone (i : I) : ¬j<turns c (E i) := not_lt_of_ge ((hN i).trans hn)
    simp [hnone]

private theorem list_tail_bound {I : Type*} [Fintype I] [Nonempty I] (E : I→ℝ) {c : ℝ}
    (hc : 0<c) (h : (∫ x, x^2 ∂(listLaw E : Measure ℝ)) ≤ 52) (j : ℕ) :
    (listLaw E : Measure ℝ).real (Ici (((j:ℝ)+1)/c)) ≤ 52*c^2/((j:ℝ)+1)^2 := by
  classical
  have hj : 0<(j:ℝ)+1 := by positivity
  have hx (x : ℝ) : (if j<turns c x then (1:ℝ) else 0)*((j:ℝ)+1)^2 ≤ c^2*x^2 := by
    split_ifs with hf
    · have hpos := (div_le_iff₀ hc).mp ((jump hc x j).mpr hf)
      rw [one_mul,←mul_pow,mul_comm c x]
      exact pow_le_pow_left₀ hj.le hpos _
    · rw [zero_mul]; positivity
  rw [list_tail E hc]
  apply (le_div_iff₀ (pow_pos hj _)).mpr
  rw [mul_assoc, sum_mul]
  calc _ ≤ (Fintype.card I:ℝ)⁻¹*∑ i,c^2*(E i)^2 := mul_le_mul_of_nonneg_left
              (sum_le_sum (fun i _ => hx _)) (by positivity)
       _ = (∫ x, x^2 ∂(listLaw E : Measure ℝ))*c^2 := by rw [integral_listLaw,←mul_sum]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg c)

/-- The mean integer-turn count converges to the Gaussian upper-tail series.
The second spectral moment controls the summable j⁻² tail uniformly in size. -/
theorem gaussian_turn_profile :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ c>0, Tendsto (fun n =>
      ∫ x, (turns c x:ℝ) ∂(listLaw (scaledGap (pathPauliDisorderShell ω n)) : Measure ℝ)) atTop
        (𝓝 (∑' j : ℕ, (gaussianReal 0 24).real (Ici (((j:ℝ)+1)/c)))) := by
  filter_upwards [gaussian_energy_and_gap_laws,gaussian_variance_per_site] with ω hw hv
  intro c hc
  let μ (n : ℕ) := listLaw (scaledGap (pathPauliDisorderShell ω n))
  have hsum : Summable (fun j : ℕ => 52*c^2/((j:ℝ)+1)^2) := by
    have hh := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    simpa only [Real.rpow_two,sq_abs,mul_one_div] using hh.mul_left (52*c^2)
  have hlim (j : ℕ) := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw.2
    (E:=Ici (((j:ℝ)+1)/c)) (by
      change gaussianReal 0 24 (frontier (Ici _))=0
      rw [frontier_Ici]
      exact gaussianReal_absolutelyContinuous 0 (by norm_num : (24:NNReal)≠0) (measure_singleton _))
  have ht := tendsto_tsum_of_dominated_convergence hsum
    (fun j => (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (hlim j)) (by
      filter_upwards [hv.eventually_lt_const (by norm_num : (12:ℝ)<13)] with n hn j
      change ‖(μ n : Measure ℝ).real (Ici _)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      apply list_tail_bound _ hc
      exact (gap_second_moment_le _).trans (by linarith only [hn]))
  exact ht.congr (fun n => (list_turns_eq_tails _ hc).symm)

#print axioms gaussian_turn_profile
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions.MovingWindows
