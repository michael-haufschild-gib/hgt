import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.SignedZeros
import GaloisForLFunctions.HTGeometry.VitaliConvergence
import Mathlib.Analysis.Complex.Convex

/-! # Local uniformity of measured signed partitions -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
open Complex Filter Finset Metric Set Topology GaloisForLFunctions.HTGeometry

abbrev halfPlane := {z : ℂ | 0 < z.re}

abbrev trace (s : ℂ) (N : ℕ) (z : ℂ) := signedPartition s z N

/-- Each finite measurement is an entire exponential sum in the trace variable. -/
theorem holomorphic (s : ℂ) (N : ℕ) : Differentiable ℂ (trace s N) := by
  apply Differentiable.fun_sum
  intro i hi
  have hiN := Finset.mem_range.mp hi
  simp only [coefficient,if_pos hiN]
  fun_prop

/-- Variation telescopes all the way to the vacuum. The resulting bound is independent
of both the cutoff and the measurement setting. -/
theorem vacuum_bound (s : ℂ) (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖trace s N z‖ ≤ ‖z‖ / z.re := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa only [trace,signedPartition,Finset.range_zero,Finset.sum_empty,norm_zero] using
      div_nonneg (norm_nonneg z) hz.le
  · have h := paired_tail s hz (Nat.zero_le N) N
    simpa only [Nat.Ico_zero_eq_range,←signed_pairs,mul_zero,vacuum_coefficient s z hN,norm_one,mul_one] using h

private theorem open_half : IsOpen halfPlane := isOpen_lt continuous_const Complex.continuous_re

/-- Pointwise convergence of signed measurements to a holomorphic limit on the positive
half-plane is locally uniform, even if the setting changes with the cutoff. -/
theorem locally_uniform {S : ℕ → ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g halfPlane)
    (point : ∀ z ∈ halfPlane, Tendsto (fun N => trace (S N) N z) atTop (𝓝 (g z))) :
    TendstoLocallyUniformlyOn (fun N => trace (S N) N) g atTop halfPlane := by
  have h1 : (1:ℂ) ∈ halfPlane := by change 0 < (1:ℂ).re; norm_num
  have nearOne : ∀ᶠ w in 𝓝 (1 : ℂ), w ∈ halfPlane := open_half.mem_nhds h1
  apply tendstoLocallyUniformlyOn_of_pointwise_on_uniquenessSet open_half
    (convex_halfSpace_re_gt 0).isPreconnected (fun N => (holomorphic (S N) N).differentiableOn)
    _ hg (Subset.rfl : halfPlane ⊆ halfPlane) h1
    ((nearOne.filter_mono nhdsWithin_le_nhds).frequently) point
  intro z hz
  let B := ‖z‖/z.re+1
  have bound : ∀ᶠ w in 𝓝 z, ‖w‖/w.re < B :=
    (continuous_norm.continuousAt.div Complex.continuous_re.continuousAt
      (show z.re ≠ 0 from ne_of_gt hz)).tendsto.eventually_lt_const (by dsimp [B]; linarith)
  have nearZ : ∀ᶠ w in 𝓝 z, w ∈ halfPlane := open_half.mem_nhds hz
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (nearZ.and bound)
  refine ⟨R,hR,fun w hw => (hball hw).1,B,?_⟩
  intro N w hw
  exact (vacuum_bound (S N) N (hball hw).1).trans (hball hw).2.le

theorem critical_uniform {s : ℂ} (hs : s.re = 1/2) :
    TendstoLocallyUniformlyOn (trace s) RiemannGaussian.pairedEtaCore atTop halfPlane :=
  locally_uniform RiemannGaussian.analyticOnNhd_pairedEtaCore.differentiableOn
    (fun _ hz => measured_eta hs hz)

theorem left_uniform {s : ℂ} (hs : s.re < 1/2) :
    TendstoLocallyUniformlyOn (trace s) (fun _ => 1) atTop halfPlane :=
  locally_uniform (differentiableOn_const 1) (fun _ hz => signed_vacuum hs hz)

#print axioms vacuum_bound
#print axioms critical_uniform
#print axioms left_uniform
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
