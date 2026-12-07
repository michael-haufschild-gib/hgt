import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow.Calibration
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros.LocalLimits

/-! # The energy scale selected by one factor determines the limiting signed trace -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
open Filter Finset Topology

private theorem energy_limit {S : ℕ → ℂ} {c : ℝ} (h : Tendsto (drift S) atTop (𝓝 c)) (d : ℕ+) :
    Tendsto (fun N => reading (S N) d N) atTop (𝓝 (Real.exp c * energy d)) := by
  by_cases hd : 1 < d
  · exact (energy_iff_drift S hd c).mpr h
  · have one : d = 1 := by
      apply Subtype.ext
      change (d:ℕ) = 1
      change ¬ 1 < (d:ℕ) at hd
      have := d.pos
      omega
    subst d
    rw [show energy 1 = 0 by simp [energy],mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [reading_eq _ _ hN,window_eq]
    simp

private theorem weight_limit {S : ℕ → ℂ} {c : ℝ} (h : Tendsto (drift S) atTop (𝓝 c))
    (z : ℂ) (i : ℕ) : Tendsto (fun N => coefficient (S N) z N i) atTop
      (𝓝 (heat ((Real.exp c : ℂ)*z) i.succPNat)) := by
  have energyLim := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (energy_limit h i.succPNat)).const_mul (-z)
  have massLim := Complex.continuous_exp.continuousAt.tendsto.comp energyLim
  have eqn : -z*((Real.exp c * energy i.succPNat : ℝ):ℂ) =
      -((Real.exp c : ℂ)*z)*(energy i.succPNat:ℂ) := by push_cast; ring
  rw [eqn] at massLim
  apply massLim.congr'
  filter_upwards [eventually_gt_atTop i] with N hN
  exact (if_pos hN).symm

private theorem scaled_positive {z : ℂ} (hz : 0 < z.re) (c : ℝ) :
    0 < ((Real.exp c : ℂ)*z).re := by
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    mul_pos (Real.exp_pos c) hz

private theorem heat_tail {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun k : ℕ => ‖heat w (2*k).succPNat‖) atTop (𝓝 0) := by
  have doubles : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => by change k ≤ 2*k; omega) tendsto_id
  have growing : Tendsto (fun k : ℕ => ((2*k:ℕ):ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp doubles).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  apply ((tendsto_rpow_neg_atTop hw).comp growing).congr
  intro k
  simp only [Function.comp_apply,norm_heat]
  rw [Real.rpow_def_of_pos (by positivity : 0 < ((2*k:ℕ):ℝ)+1)]
  change Real.exp _ = Real.exp (-w.re * Real.log (((2*k+1:ℕ):ℝ)))
  push_cast
  congr 1
  ring

/-- Convergence of every individual weight determines the signed trace at every
cutoff, provided the trace variables stay in a sector of the right half-plane. -/
theorem eta_of_weight_limits {S Z : ℕ → ℂ} {w : ℂ} (hw : 0 < w.re) {C : ℝ}
    (sector : ∀ᶠ N in atTop, 0 < (Z N).re ∧ ‖Z N‖/(Z N).re ≤ C)
    (weights : ∀ i : ℕ, Tendsto (fun N => coefficient (S N) (Z N) N i) atTop (𝓝 (heat w i.succPNat))) :
    Tendsto (fun N => signedPartition (S N) (Z N) N) atTop (𝓝 (RiemannGaussian.pairedEtaCore w)) := by
  have pair (k : ℕ) : Tendsto (fun N => signedPair (S N) (Z N) N k) atTop
      (𝓝 (RiemannGaussian.pairedEtaCoreSummand w k)) := by
    rw [←adjacentDifference_eq,adjacentDifference,overlap_eq_heat,overlap_eq_heat]
    exact (weights (2*k)).sub (weights (2*k+1))
  have ideal := (RiemannGaussian.summable_pairedEtaCoreSummand hw).hasSum.tendsto_sum_nat
  have tailDecay := (heat_tail hw).const_mul C
  rw [mul_zero] at tailDecay
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by linarith only [hε]
  obtain ⟨K,hIdeal,hK⟩ := ((Metric.tendsto_nhds.mp ideal _ h3).and
    (tailDecay.eventually_lt_const h3)).exists
  have initialSum := tendsto_finsetSum (range K) (fun k _ => pair k)
  have tailBound := (weights (2*K)).norm.const_mul C
  filter_upwards [Metric.tendsto_nhds.mp initialSum _ h3,tailBound.eventually_lt_const hK,
    eventually_ge_atTop K,sector] with N head weight large angle
  let A := ∑ k ∈ range K, signedPair (S N) (Z N) N k
  let B := ∑ k ∈ range K, RiemannGaussian.pairedEtaCoreSummand w k
  have close : dist (signedPartition (S N) (Z N) N) A < ε/3 := by
    rw [dist_eq_norm,signed_pairs]
    dsimp only [A]
    rw [←sum_Ico_eq_sub _ large]
    exact (paired_tail (S N) angle.1 large N).trans_lt
      ((mul_le_mul_of_nonneg_right angle.2 (norm_nonneg _)).trans_lt weight)
  have h1 := dist_triangle (signedPartition (S N) (Z N) N) A (RiemannGaussian.pairedEtaCore w)
  have h2 := dist_triangle A B (RiemannGaussian.pairedEtaCore w)
  change dist A B < ε/3 at head
  change dist B (RiemannGaussian.pairedEtaCore w) < ε/3 at hIdeal
  change dist (signedPartition (S N) (Z N) N) (RiemannGaussian.pairedEtaCore w) < ε
  linarith only [h1,h2,close,head,hIdeal]

/-- The common log-energy scale multiplies the argument of eta by exp(c). -/
theorem measured_scaled_eta {S : ℕ → ℂ} {c : ℝ} (h : Tendsto (drift S) atTop (𝓝 c))
    {z : ℂ} (hz : 0 < z.re) : Tendsto (fun N => signedPartition (S N) z N) atTop
      (𝓝 (RiemannGaussian.pairedEtaCore ((Real.exp c : ℂ)*z))) :=
  eta_of_weight_limits (scaled_positive hz c) (.of_forall fun _ => ⟨hz,le_rfl⟩) (weight_limit h z)

theorem locally_uniform_scaled {S : ℕ → ℂ} {c : ℝ} (h : Tendsto (drift S) atTop (𝓝 c)) :
    TendstoLocallyUniformlyOn (fun N => FiniteZeros.trace (S N) N)
      (fun z => RiemannGaussian.pairedEtaCore ((Real.exp c : ℂ)*z)) atTop FiniteZeros.halfPlane := by
  apply FiniteZeros.locally_uniform _ (fun _ hz => measured_scaled_eta h hz)
  have dg : Differentiable ℂ (fun z : ℂ => (Real.exp c : ℂ)*z) := by fun_prop
  exact RiemannGaussian.analyticOnNhd_pairedEtaCore.differentiableOn.comp dg.differentiableOn
    (fun _ hz => scaled_positive hz _)

/-- The original energy of any one nontrivial factor calibrates the limiting trace
on the entire positive half-plane. -/
theorem calibrated_trace {S : ℕ → ℂ} {d : ℕ+} (hd : 1 < d)
    (h : Tendsto (fun N => reading (S N) d N) atTop (𝓝 (energy d))) :
    TendstoLocallyUniformlyOn (fun N => FiniteZeros.trace (S N) N)
      RiemannGaussian.pairedEtaCore atTop FiniteZeros.halfPlane := by
  simpa only [Real.exp_zero,Complex.ofReal_one,one_mul] using
    locally_uniform_scaled ((exact_energy_iff S hd).mp h)

#print axioms measured_scaled_eta
#print axioms calibrated_trace
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow
