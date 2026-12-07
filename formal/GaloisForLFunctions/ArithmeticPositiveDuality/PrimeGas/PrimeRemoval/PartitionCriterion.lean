import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.MeasuredPartition

/-! # A single reading of the full partition detects critical composition -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

private abbrev state (i : ℕ) : ℕ+ := Equiv.pnatEquivNat.symm i

private def boltzmann (s : ℂ) (β : ℝ) (N i : ℕ) :=
  Real.exp (-β*reading s (state i) N)

private theorem real_sum (s : ℂ) (β : ℝ) (N : ℕ) :
    (measuredPartition s (β:ℂ) N).re = ∑ i ∈ range N, boltzmann s β N i := by
  have h : ((∑ i ∈ range N, boltzmann s β N i : ℝ):ℂ) = measuredPartition s (β:ℂ) N := by
    simp only [measuredPartition,boltzmann,Complex.ofReal_sum,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg]
  exact (congrArg Complex.re h).symm

/-- Every fixed finite prefix eventually passes any bound attained by the divergent
limiting partial sums. This uses positivity, without monotonicity in the cutoff. -/
private theorem divergence {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (pos : ∀ N i, 0≤f N i)
    (localLimit : ∀ i, Tendsto (fun N => f N i) atTop (𝓝 (g i)))
    (total : Tendsto (fun M => ∑ i ∈ range M, g i) atTop atTop) :
    Tendsto (fun N => ∑ i ∈ range N, f N i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  obtain ⟨M,hM⟩ := (total.eventually_gt_atTop L).exists
  have initialSum := tendsto_finsetSum (range M) (fun i _ => localLimit i)
  filter_upwards [initialSum.eventually_const_lt hM,eventually_ge_atTop M] with N hn hm
  exact hn.le.trans (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => pos N i))

theorem measured_diverges_right {s : ℂ} (hs : 1/2<s.re) (β : ℝ) :
    Tendsto (fun N => (measuredPartition s (β:ℂ) N).re) atTop atTop := by
  simp only [real_sum]
  apply divergence (g:=fun _ => 1) (fun N i => (Real.exp_pos _).le)
  · intro i
    simpa only [Function.comp_def,boltzmann,mul_zero,Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp ((reads_zero hs (state i)).const_mul (-β))
  · simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem critical_weight {s : ℂ} (hs : s.re=1/2) (β : ℝ) (i : ℕ) :
    Tendsto (fun N => boltzmann s β N i) atTop (𝓝 (power (-β) i)) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp ((reads_energy hs (state i)).const_mul (-β))
  have id : Real.exp (-β*energy (state i)) = power (-β) i := by
    rw [power,Real.rpow_def_of_pos (by positivity)]
    change Real.exp (-β*Real.log ((i+1:ℕ):ℝ)) = _
    push_cast
    rw [mul_comm]
  rwa [id] at h

theorem measured_diverges_on_line {s : ℂ} (hs : s.re=1/2) {β : ℝ} (hβ : β≤1) :
    Tendsto (fun N => (measuredPartition s (β:ℂ) N).re) atTop atTop := by
  simp only [real_sum]
  exact divergence (fun N i => (Real.exp_pos _).le) (critical_weight hs β)
    (mass_diverges (by linarith only [hβ] : -1 ≤ -β))

/-- At a physical trace temperature the limiting zeta value strictly exceeds the
vacuum contribution, already on the first two accessible states. -/
private theorem zeta_above_vacuum {β : ℝ} (hβ : 1<β) : 1 < (riemannZeta (β:ℂ)).re := by
  let c : ℂ := 1/2
  have hc : c.re=1/2 := by norm_num [c]
  have lim := Complex.continuous_re.continuousAt.tendsto.comp
    (measured_zeta hc (z:=(β:ℂ)) (by exact hβ))
  have pair := tendsto_finsetSum (range 2) (fun i _ => critical_weight hc β i)
  have le : (∑ i ∈ range 2, power (-β) i) ≤ (riemannZeta (β:ℂ)).re := by
    apply le_of_tendsto_of_tendsto pair lim
    filter_upwards [eventually_ge_atTop 2] with N hN
    change _ ≤ (measuredPartition c (β:ℂ) N).re
    rw [real_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun i _ _ => (Real.exp_pos _).le)
  have exc := power_pos (-β) 1
  simp only [sum_range_succ,sum_range_zero,zero_add,show power (-β) 0=1 by simp [power]] at le
  linarith only [exc,le]

/-- A single real trace temperature distinguishes the isometry line: the limiting
partition is zeta on it, vacuum to its left, and divergent to its right. -/
theorem partition_iff_isometry (s : ℂ) {β : ℝ} (hβ : 1<β) :
    Tendsto (measuredPartition s (β:ℂ)) atTop (𝓝 (riemannZeta (β:ℂ))) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = split s f x := by
  rw [split_isometric_iff]
  constructor
  · intro h
    rcases lt_trichotomy s.re (1/2) with l | line | r
    · have eqn := tendsto_nhds_unique h (measured_vacuum l (z:=(β:ℂ)) (by exact zero_lt_one.trans hβ))
      exact ((zeta_above_vacuum hβ).ne' (congrArg Complex.re eqn)).elim
    · exact line
    · exact ((not_tendsto_atTop_of_tendsto_nhds (Complex.continuous_re.continuousAt.tendsto.comp h))
        (measured_diverges_right r β)).elim
  · intro line
    exact measured_zeta line (by exact hβ)

#print axioms measured_diverges_right
#print axioms measured_diverges_on_line
#print axioms partition_iff_isometry
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
