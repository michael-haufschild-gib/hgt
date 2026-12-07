import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.PrimeCutoff

/-! # Which measured signed traces can converge to zero -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
open Filter Topology Finset

private theorem vanishing_excitation {s z : ℂ} (hs : s.re < 1/2) (hz : 0 < z.re) {i : ℕ} (hi : 0 < i) :
    Tendsto (fun N => coefficient s z N i) atTop (𝓝 0) := by
  let d := Equiv.pnatEquivNat.symm i
  have hd : (1:ℕ+) < d := by change 1 < i+1; omega
  have inf := (reads_infinity hs hd).const_mul_atTop hz
  have dec := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp inf)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply dec.congr'
  filter_upwards [eventually_gt_atTop i] with N hN
  simp only [coefficient,if_pos hN,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,mul_zero,sub_zero,neg_mul]
  rfl

/-- To the left, the first excited coefficient controls the whole alternating tail by
variation. The only limiting contribution is the vacuum. -/
theorem signed_vacuum {s z : ℂ} (hs : s.re < 1/2) (hz : 0 < z.re) :
    Tendsto (signedPartition s z) atTop (𝓝 1) := by
  have vac : Tendsto (fun N => coefficient s z N 0) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN using (vacuum_coefficient s z hN).symm
  have head : Tendsto (fun N => signedPair s z N 0) atTop (𝓝 1) := by
    simpa only [signedPair,mul_zero,zero_add,sub_zero] using
      vac.sub (vanishing_excitation hs hz (by decide : 0 < 1))
  have bound := (vanishing_excitation hs hz (by decide : 0 < 2)).norm.const_mul (‖z‖/z.re)
  simp only [norm_zero,mul_zero] at bound
  have small : Tendsto (fun N => signedPartition s z N-signedPair s z N 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ bound
    filter_upwards [eventually_ge_atTop 1] with N hN
    have tail := paired_tail s hz hN N
    rw [sum_Ico_eq_sub _ hN,sum_range_one,←signed_pairs] at tail
    exact tail
  have both := small.add head
  simpa only [sub_add_cancel,zero_add] using both

/-- The measurement parameter and the trace variable are independent. Vanishing of
the limiting signed readout forces isometry in the former and a zeta zero in the latter. -/
theorem signed_zero_iff (s : ℂ) (z : OpenStrip) :
    Tendsto (signedPartition s z.val) atTop (𝓝 0) ↔ s.re=1/2 ∧ riemannZeta z.val=0 := by
  constructor
  · intro h
    rcases lt_trichotomy s.re (1/2) with l | line | r
    · exact (one_ne_zero (tendsto_nhds_unique (signed_vacuum l z.2.1) h)).elim
    · exact ⟨line,(measured_zero_on_line line z).mp h⟩
    · exact (no_signed_limit_right r z.val 0 h).elim
  · rintro ⟨line,zero⟩
    exact (measured_zero_on_line line z).mpr zero

/-- RH is equivalent to preserving each zero reading when the measurement setting
is changed from one half to the trace variable itself. -/
theorem rh_iff_diagonal_reading :
    RiemannHypothesis ↔ ∀ z : OpenStrip,
      Tendsto (signedPartition (1/2) z.val) atTop (𝓝 0) →
      Tendsto (signedPartition z.val z.val) atTop (𝓝 0) := by
  rw [rh_iff_trace_zero_forces_isometry]
  have half : (1/2 : ℂ).re = 1/2 := by norm_num
  constructor
  · intro conserve z measured
    have hz := (measured_zero_on_line half z).mp measured
    have iso := conserve z ((adjacentTrace_zero_iff z).mpr hz)
    exact (signed_zero_iff z.val z).mpr ⟨(split_isometric_iff _).mp iso,hz⟩
  · intro preserve z zero
    have calibrated := (measured_zero_on_line half z).mpr ((adjacentTrace_zero_iff z).mp zero)
    exact (split_isometric_iff _).mpr (((signed_zero_iff z.val z).mp (preserve z calibrated)).1)

#print axioms signed_vacuum
#print axioms signed_zero_iff
#print axioms rh_iff_diagonal_reading
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval
