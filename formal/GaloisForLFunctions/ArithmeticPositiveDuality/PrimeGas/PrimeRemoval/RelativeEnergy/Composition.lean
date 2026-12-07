import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy.PowerRatio
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CriticalEnergy

/-! # The composition of two equal factors calibrates the exponent -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
open Filter Metric Set Topology

private theorem continuous_limit : Continuous ratioLimit := by
  unfold ratioLimit
  fun_prop (disch := norm_num)

private theorem near_right {t a : ℝ} (h : a < ratioLimit t) : ∃ u > t, a < ratioLimit u := by
  have near := continuous_limit.continuousAt.tendsto.eventually_const_lt h
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨t+ε/2,by linarith only [hε],ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,show t+ε/2-t=ε/2 by ring,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private theorem near_left {t b : ℝ} (h : ratioLimit t < b) : ∃ u < t, ratioLimit u < b := by
  have near := continuous_limit.continuousAt.tendsto.eventually_lt_const h
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨t-ε/2,by linarith only [hε],ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,show t-ε/2-t=-(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

/-- The two measured windows determine any finite limiting exponent, even if
nothing about the original sequence of exponents is assumed. -/
theorem ratio_iff_exponent (T : ℕ → ℝ) (t : ℝ) :
    Tendsto (fun N => ratio (T N) N) atTop (𝓝 (ratioLimit t)) ↔ Tendsto T atTop (𝓝 t) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨m,below,above⟩ := exists_between (strictAnti_limit hb)
      filter_upwards [h.eventually_lt_const below,(fixed_ratio b).eventually_const_lt above,
        eventually_gt_atTop 0] with N observed fixed hN
      by_contra! wrong
      exact (antitone_ratio hN wrong).not_gt (observed.trans fixed)
    · intro b hb
      obtain ⟨m,below,above⟩ := exists_between (strictAnti_limit hb)
      filter_upwards [h.eventually_const_lt above,(fixed_ratio b).eventually_lt_const below,
        eventually_gt_atTop 0] with N observed fixed hN
      by_contra! wrong
      exact (antitone_ratio hN wrong).not_gt (fixed.trans observed)
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨u,hu,good⟩ := near_right hb
      filter_upwards [h.eventually_lt_const hu,(fixed_ratio u).eventually_const_lt good,
        eventually_gt_atTop 0] with N exponent bound hN
      exact bound.trans_le (antitone_ratio hN exponent.le)
    · intro b hb
      obtain ⟨u,hu,good⟩ := near_left hb
      filter_upwards [h.eventually_const_lt hu,(fixed_ratio u).eventually_lt_const good,
        eventually_gt_atTop 0] with N exponent bound hN
      exact (antitone_ratio hN exponent.le).trans_lt bound

/-- The ratio at the prime square determines every finite limiting real setting. -/
theorem reading_ratio_iff (S : ℕ → ℂ) (σ : ℝ) :
    Tendsto (fun N => reading (S N) 4 N / reading (S N) 2 N) atTop (𝓝 (ratioLimit (-2*σ))) ↔
      Tendsto (fun N => (S N).re) atTop (𝓝 σ) := by
  have eqn : (fun N => reading (S N) 4 N / reading (S N) 2 N) =ᶠ[atTop]
      fun N => ratio (-2*(S N).re) N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    change _ = window (-2*(S N).re) 4 N / window (-2*(S N).re) 2 N
    rw [reading_eq _ (4:ℕ+) hN,reading_eq _ (2:ℕ+) hN]
    rfl
  rw [tendsto_congr' eqn,ratio_iff_exponent]
  constructor
  · intro h
    have undo (v : ℝ) : -(1/2:ℝ)*(-2*v) = v := by ring
    simpa only [undo] using h.const_mul (-(1/2):ℝ)
  · exact fun h => h.const_mul (-2)

/-- Removing four costs twice as much as removing two exactly when the setting
approaches the isometry line. A common positive gain at each cutoff cancels. -/
theorem square_additivity_iff (S : ℕ → ℂ) :
    Tendsto (fun N => reading (S N) 4 N / reading (S N) 2 N) atTop (𝓝 2) ↔
      Tendsto (fun N => (S N).re) atTop (𝓝 (1/2)) := by
  have value : ratioLimit (-2*(1/2:ℝ)) = 2 := by
    rw [show -2*(1/2:ℝ) = -1 by norm_num]
    norm_num [ratioLimit,Real.rpow_neg_one]
  simpa only [value] using reading_ratio_iff S (1/2)

#print axioms ratio_iff_exponent
#print axioms square_additivity_iff
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
