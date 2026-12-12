import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius.SublinearGaussianMobiusAndStage3Equivalence

/-!
# Right-Strip Deep Gaussian Dual Shift, Pre-Truncation Sublinear Möbius Sieve, and Full-Direct-Collapse Dual-Triangle Duality

This module establishes the direct-annihilating right-strip complement to
`HamburgerConductorRigidityAndSubdiagonalMobiusGaussianDuality` Part 4 (which expanded at scale
`d x₀` with weight `μ(d) d^{-(1 - s)}` on `Re s < 1 / 2` to annihilate dual modes while leaving a
sub-diagonal direct sum) and eliminates post-truncation `‖Q_{M,μ}(w)‖ ≤ M` amplification:

1. **Uniform right-strip `zetaChi` bound and deep `-2r` Gaussian dual shift across
   `1 / 2 ≤ Re w ≤ σ_max < 1` (`exists_norm_zetaChi_rightStrip_le`,
   `smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip`,
   `exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le`)**:
   `‖zetaChi z‖` is uniformly bounded across `1 / 2 ≤ Re z ≤ σ_max < 1`, shifting
   `smoothAFEZetaDualCoefficientGeneral w x n` directly to `Re u = -2r` on the right critical
   strip without reflecting through `1 - conj w`, with tail bound
   `K_dual x^{-2r} (1 + |Im w|)^{2r} L^{Re w - 2r}` for all `L ≥ 1`.

2. **Contracting-scale pre-truncation Gaussian Möbius sieve and `o(U)` total-work high-ordinate
   power saving (`smoothAFEZetaShiftedPoleResidue_div_scale`, `convolvedGaussianAFECarrier`,
   `exists_sublinear_preTruncated_gaussian_moebius_bound_on_right_strip`,
   `moebius_powerSaving_preTruncated_sublinear_gaussian_margin`)**:
   convolving `c(d) d^{-w}` (`1 ≤ d ≤ M`, `|c(d)| ≤ 1`) against
   `riemannZeta_eq_two_tsum_smoothAFE_general` at contracting divisor scale `x_d = x₀ / d` reduces
   the pole sum to `(∑_{d=1}^M c(d) / d) · PoleResidue(w, x₀)` and annihilates every direct mode
   `2 ≤ n ≤ M` identically for `c = moebiusReal`. At `x₀ = √(M |Im w|)`,
   `X = max M ⌈x₀ |Im w|^η⌉₊`, and `L_dual(d) = max 1 ⌈d |Im w|^{1/2 + η} / √M⌉₊`, the carrier
   approximates `Q_{M,c}(w) ζ(w)` directly within `E |Im w|^{-B}` for every `B : ℝ` (zero
   `‖Q_{M,μ}(w)‖ ≤ M` factor), achieving uniform high-ordinate Möbius power saving at strictly
   sublinear direct budget `X ≤ U^{5/8 + η} + 2 = o(U)` and strictly sublinear total dual work
   `∑_{d=1}^M L_dual(d) ≤ U^{7/8 + η} + 2 U^{1/4} = o(U)`.

3. **Full-direct-collapse dual-triangle duality and antipodal zero forcing
   (`rightStripDualMobiusTriangle`, `exists_fullDirectCollapse_dualTriangle_duality_on_right_strip`,
   `dualMobiusTriangle_forced_above_antipodal_amplification_of_zeta_eq_zero`)**:
   at over-horizon scale `x₀ = |Im w|^{1 + η}` and full direct horizon
   `M = X = max 2 ⌈|Im w|^{1 + 2η}⌉₊` with triangular dual cutoffs `L_dual(d) = d`, every finite
   direct mode `2 ≤ n ≤ X` vanishes identically, `Φ(1 / x₀) = 1 + O(|Im w|^{-B})`, and all low
   divisors `1 ≤ d < max 1 ⌊|Im w|^{η / 2}⌋₊` vanish rapidly, concentrating `Q_{X,μ}(w) ζ(w)` onto
   `1 - χ(w) · rightStripDualMobiusTriangle η w` up to `O(|Im w|^{-B})` and forcing
   `‖rightStripDualMobiusTriangle η w‖ ≥ (1 / 2) (|Im w| / 7)^{Re w - 1/2} > 1 / 2` at any high
   right-strip zero `ζ(w) = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open _root_.RHTower
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Uniform Right-Strip `zetaChi` Bound and Deep `-2r` Gaussian Dual Shift -/

/-- Across every compact-ceiling right strip `1 / 2 ≤ Re z ≤ σ_max < 1`, `‖zetaChi z‖` is globally
bounded by an explicit constant `C₀ > 0` independent of `z`. -/
theorem exists_norm_zetaChi_rightStrip_le {σ_max : ℝ}
    (_ : 1 / 2 ≤ σ_max) (h_lt1 : σ_max < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ σ_max → ‖zetaChi z‖ ≤ C₀ := by
  set K_box : Set ℂ := Icc (1 / 2 : ℝ) σ_max ×ℂ Icc (-184 : ℝ) 184
  have hK_comp : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
  have hχ_cont : ContinuousOn zetaChi K_box := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    refine (zetaChi_analyticAt ?_).continuousAt.continuousWithinAt
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    rw [Complex.sub_re, Complex.one_re]; linarith [hz.1.2]
  obtain ⟨M_box, hM_box⟩ := hK_comp.exists_bound_of_continuousOn hχ_cont
  refine ⟨max M_box 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hlo hhi => ?_⟩
  rcases le_or_gt |z.im| 184 with him_le | him_gt
  · have hmem : z ∈ K_box := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hlo, hhi⟩, abs_le.mp him_le⟩
    exact (hM_box z hmem).trans (le_max_left _ _)
  · rcases lt_or_eq_of_le hlo with hgt_half | heq_half
    · set s : ℂ := 1 - conj z
      have hs0 : 0 < s.re := by
        simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
      have hs_half : s.re < 1 / 2 := by
        simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
      have hs_im : |s.im| = |z.im| := by
        simp only [s, Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
      have h1cs : 1 - conj s = z := by
        simp only [s, map_sub, map_one, Complex.conj_conj, sub_sub_cancel]
      obtain ⟨-, h2, h3, h4⟩ :=
        norm_zetaChi_reflected_le_rpow_above_oneHundredEightyFour hs0 hs_half
          (by rw [hs_im]; exact him_gt)
      rw [h1cs] at h2
      exact (h2.trans (h3.trans h4).le).trans (le_max_right _ _)
    · have hz_re : z.re = 1 / 2 := heq_half.symm
      have hconj_half : (1 - z) / 2 = conj (z / 2) := by
        rw [show (1 - z) / 2 = (1 - z) * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          show z / 2 = z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, map_mul, Complex.conj_ofReal]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
            Complex.ofReal_re, Complex.ofReal_im, hz_re]
          ring
        · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
      have hΓ_ne : Complex.Gamma (z / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by
          rw [show z / 2 = z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz_re]
          norm_num)
      have hnorm1 : ‖zetaChi z‖ = 1 := by
        rw [norm_zetaChi_eq, hz_re, sub_self, Real.rpow_zero, one_mul,
          hconj_half, Complex.Gamma_conj, Complex.norm_conj,
          div_self (norm_ne_zero_iff.mpr hΓ_ne)]
      rw [hnorm1]
      exact le_max_right _ _

private lemma exists_norm_zetaChi_deep_even_rightStrip_le {σ_max : ℝ}
    (h_half : 1 / 2 ≤ σ_max) (h_lt1 : σ_max < 1) (r : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (w : ℂ) (v : ℝ), 1 / 2 ≤ w.re → w.re ≤ σ_max →
      ‖zetaChi (w + (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I))‖ ≤
        C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_zetaChi_rightStrip_le h_half h_lt1
  set K_lin : ℝ := ((2 * r + 1 : ℕ) : ℝ) ^ (2 * r)
  set K_pi : ℝ := (1 / (4 * Real.pi ^ 2)) ^ r
  refine ⟨K_pi * K_lin * C₀ + 1, by positivity, fun w v hlo hhi => ?_⟩
  set z : ℂ := w + (v : ℂ) * Complex.I
  have hz_re : z.re = w.re := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = w.im + v := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hz0 : 0 < z.re := by linarith
  have hz1 : z.re < 1 := by linarith
  have hshift : w + (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) = z - ((2 * r : ℕ) : ℂ) := by
    dsimp only [z]; push_cast; ring
  rw [hshift, zetaChi_sub_two_mul hz0 hz1 r, norm_mul, norm_mul]
  have hnorm_pref : ‖(-1 : ℂ) ^ r / (4 * (Real.pi : ℂ) ^ 2) ^ r‖ = K_pi := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    dsimp only [K_pi]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, div_pow, one_pow]
  have hprod_le : ‖∏ j ∈ Finset.range (2 * r), (z - ((j + 1 : ℕ) : ℂ))‖ ≤
      K_lin * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by
    rw [norm_prod]
    have hfac : ∀ j ∈ Finset.range (2 * r),
        ‖z - ((j + 1 : ℕ) : ℂ)‖ ≤
          ((2 * r + 1 : ℕ) : ℝ) * (1 + |w.im|) * (1 + |v|) := by
      intro j hj
      have hj_lt : j < 2 * r := Finset.mem_range.mp hj
      have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((j + 1 : ℕ) : ℂ))
      have hre_j : |(z - ((j + 1 : ℕ) : ℂ)).re| ≤ ((2 * r + 1 : ℕ) : ℝ) := by
        rw [Complex.sub_re, hz_re, Complex.natCast_re, abs_le]
        have hj_le : (j + 1 : ℝ) ≤ (2 * r : ℝ) := by exact_mod_cast hj_lt
        constructor <;> push_cast <;> linarith
      have him_j : |(z - ((j + 1 : ℕ) : ℂ)).im| ≤ |w.im| + |v| := by
        rw [Complex.sub_im, hz_im, Complex.natCast_im, sub_zero]
        exact abs_add_le _ _
      have hM1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos (2 * r))
      have hmul_iv : 0 ≤ |w.im| * |v| := mul_nonneg (abs_nonneg w.im) (abs_nonneg v)
      have hexp1 : (1 : ℝ) + |w.im| + |v| ≤ (1 + |w.im|) * (1 + |v|) := by linarith
      calc ‖z - ((j + 1 : ℕ) : ℂ)‖
          ≤ ((2 * r + 1 : ℕ) : ℝ) + (|w.im| + |v|) :=
            h1.trans (add_le_add hre_j him_j)
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * (1 + |w.im| + |v|) := by
            have hsum_nn : 0 ≤ |w.im| + |v| := add_nonneg (abs_nonneg w.im) (abs_nonneg v)
            have := mul_le_mul_of_nonneg_right hM1 hsum_nn
            linarith
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * ((1 + |w.im|) * (1 + |v|)) :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (1 + |w.im|) * (1 + |v|) := (mul_assoc _ _ _).symm
    calc (∏ j ∈ Finset.range (2 * r), ‖z - ((j + 1 : ℕ) : ℂ)‖)
        ≤ ∏ _j ∈ Finset.range (2 * r), (((2 * r + 1 : ℕ) : ℝ) * (1 + |w.im|) * (1 + |v|)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = K_lin * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by
          rw [Finset.prod_const, Finset.card_range, mul_pow, mul_pow]
  have hchi_le : ‖zetaChi z‖ ≤ C₀ := hC₀ z (by linarith) (by linarith)
  rw [hnorm_pref]
  calc K_pi * ‖∏ j ∈ Finset.range (2 * r), (z - ((j + 1 : ℕ) : ℂ))‖ * ‖zetaChi z‖
      ≤ K_pi * (K_lin * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) * C₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hchi_le
          (norm_nonneg _) (by positivity)
    _ ≤ (K_pi * K_lin * C₀ + 1) * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by
        have hnn : 0 ≤ (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by positivity
        have hrew : K_pi * (K_lin * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) * C₀ =
            (K_pi * K_lin * C₀) * ((1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) := by ring
        rw [hrew, mul_assoc, add_mul, one_mul]
        linarith

private lemma differentiableOn_smoothAFEZetaReflectedTerm_leftStrip
    {c : ℝ} {x : ℝ} (hx : 0 < x) {w : ℂ} (hhi : w.re < 1) (n : ℕ) :
    DifferentiableOn ℂ (smoothAFEZetaReflectedTerm w x n)
      (GaloisForLFunctions.HTGeometry.verticalStrip c (-1)) := by
  have hG_eq : smoothAFEZetaReflectedTerm w x n = fun u =>
      zetaChi (w + u) * (n + 1 : ℂ) ^ (w + u - 1) * (x : ℂ) ^ u * smoothAFEGaussianKernel u := by
    funext u; exact smoothAFEZetaReflectedTerm_eq_cpow w x n u
  intro u hu
  rw [GaloisForLFunctions.HTGeometry.mem_verticalStrip] at hu
  have hu_ne0 : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hn_ne0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  letI : NeZero (n + 1 : ℂ) := ⟨hn_ne0⟩
  have hG_re : 0 < (1 - (w + u)).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re]; linarith [hu.2, hhi]
  have hd_chi : DifferentiableAt ℂ (fun z => zetaChi (w + z)) u :=
    (zetaChi_analyticAt (Complex.Gammaℝ_ne_zero_of_re_pos hG_re)).differentiableAt.comp u
      (differentiableAt_const w |>.add differentiableAt_id)
  have hd_n : DifferentiableAt ℂ (fun z => (n + 1 : ℂ) ^ (w + z - 1)) u :=
    (differentiable_const_cpow_of_neZero (n + 1 : ℂ)).differentiableAt.comp u
      ((differentiableAt_const w |>.add differentiableAt_id).sub_const 1)
  have hd_x : DifferentiableAt ℂ (fun z => (x : ℂ) ^ z) u :=
    (differentiable_const_cpow_of_neZero (x : ℂ)).differentiableAt
  have hd_ker : DifferentiableAt ℂ smoothAFEGaussianKernel u := by
    unfold smoothAFEGaussianKernel
    exact ((Complex.differentiable_exp.comp (differentiable_pow 2)).differentiableAt).div
      differentiableAt_id hu_ne0
  rw [hG_eq]
  exact (((hd_chi.mul hd_n).mul hd_x).mul hd_ker).differentiableWithinAt

private lemma integrable_smoothAFEZetaReflectedTerm_deep_even_rightStrip
    {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hlo : 1 / 2 ≤ w.re) (hhi : w.re < 1) (n : ℕ) :
    Integrable (fun v : ℝ => smoothAFEZetaReflectedTerm w x n
      (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I)) := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = -2 * (r : ℝ) := ⟨_, rfl⟩
  rw [← hc_def]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hc_le : c ≤ -1 := by rw [hc_def]; linarith
  have hc_ne : c ≠ 0 := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_zetaChi_deep_even_rightStrip_le hlo hhi r
  obtain ⟨D_c, hDc_def⟩ : ∃ D_c : ℝ, D_c = C₁ * (1 + |w.im|) ^ (2 * r) *
      (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c * (Real.exp (c ^ 2) / |c|) := ⟨_, rfl⟩
  have hG_eq : smoothAFEZetaReflectedTerm w x n = fun u =>
      zetaChi (w + u) * (n + 1 : ℂ) ^ (w + u - 1) * (x : ℂ) ^ u * smoothAFEGaussianKernel u := by
    funext u; exact smoothAFEZetaReflectedTerm_eq_cpow w x n u
  refine Integrable.mono'
    ((integrable_shifted_pow_mul_exp_neg_sq 1 (2 * r)).const_mul D_c) ?_ ?_
  · haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
    have hn_ne0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    letI : NeZero (n + 1 : ℂ) := ⟨hn_ne0⟩
    have hu : Continuous (fun v : ℝ => (c : ℂ) + (v : ℂ) * Complex.I) := by
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hchi : Continuous (fun v : ℝ => zetaChi (w + ((c : ℂ) + (v : ℂ) * Complex.I))) := by
      rw [continuous_iff_continuousAt]; intro v
      refine (zetaChi_analyticAt ?_).continuousAt.comp (continuous_const.add hu).continuousAt
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith
    have hker : Continuous (fun v : ℝ => smoothAFEGaussianKernel ((c : ℂ) + (v : ℂ) * Complex.I)) := by
      unfold smoothAFEGaussianKernel
      exact (Complex.continuous_exp.comp (hu.pow 2)).div hu fun v h0u => by
        have hre0 := congrArg Complex.re h0u
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re] at hre0
        exact hc_ne (by linarith)
    have hn_cont : Continuous (fun v : ℝ => (n + 1 : ℂ) ^ (w + ((c : ℂ) + (v : ℂ) * Complex.I) - 1)) :=
      (continuous_const_cpow (n + 1 : ℂ)).comp ((continuous_const.add hu).sub continuous_const)
    have hx_cont : Continuous (fun v : ℝ => (x : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I)) :=
      (continuous_const_cpow (x : ℂ)).comp hu
    have hcont : Continuous (fun v : ℝ =>
        smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * Complex.I)) := by
      rw [hG_eq]
      exact ((hchi.mul hn_cont).mul hx_cont).mul hker
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
    have hchi_v := hC₁ w v hlo le_rfl
    rw [← hc_def] at hchi_v
    have hker_v := norm_smoothAFEGaussianKernel_vertical_le_of_ne (σ := c) hc_ne v
    rw [smoothAFEZetaReflectedTerm_eq_cpow, norm_mul, norm_mul, norm_mul,
      show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre_n : (w + ((c : ℂ) + (v : ℂ) * Complex.I) - 1).re = w.re + c - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have hre_x : (((c : ℂ) + (v : ℂ) * Complex.I).re) = c := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre_n, hre_x]
    calc ‖zetaChi (w + ((c : ℂ) + (v : ℂ) * Complex.I))‖ *
          (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c *
          ‖smoothAFEGaussianKernel ((c : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) *
            (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c *
            ((Real.exp (c ^ 2) / |c|) * Real.exp (-(v ^ 2))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hchi_v (Real.rpow_nonneg hn_pos.le _))
              (Real.rpow_nonneg hx.le _))
            hker_v (norm_nonneg _) (by positivity)
      _ = D_c * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by rw [hDc_def]; ring

private lemma tendsto_horiz_smoothAFEZetaReflectedTerm_leftStrip
    {c : ℝ} (hcd : c ≤ -1) {x : ℝ} (hx : 0 < x) {w : ℂ} (hhi : w.re < 1) (n : ℕ)
    {ε : ℝ} (hε : |ε| = 1) :
    Tendsto (fun T : ℝ =>
      ∫ u : ℝ in c..(-1 : ℝ),
        smoothAFEZetaReflectedTerm w x n ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨T₀_s, N_s, C_s, hCs_pos, hchi_strip⟩ :=
    hasStripPolyGrowthOffReal_zetaChi (w.re + c) (w.re - 1)
  obtain ⟨X_bd, hXbd_def⟩ : ∃ X_bd : ℝ, X_bd = max (x ^ c) (x ^ (-1 : ℝ)) := ⟨_, rfl⟩
  have hXbd_nn : 0 ≤ X_bd := by rw [hXbd_def]; exact le_max_of_le_left (by positivity)
  obtain ⟨K_sh, hKsh_def⟩ : ∃ K_sh : ℝ, K_sh = C_s * X_bd * Real.exp (c ^ 2) := ⟨_, rfl⟩
  refine GaloisForLFunctions.HTGeometry.tendsto_intervalIntegral_of_tendsto_bound
    (M := fun T => K_sh * (((1 + |w.im|) + T) ^ N_s * Real.exp (-(T ^ (2 : ℕ)))))
    (hgt := fun T => ε * T) ?_
    (by simpa only [mul_zero] using (tendsto_shifted_pow_mul_exp_neg_sq (1 + |w.im|) N_s).const_mul K_sh)
  filter_upwards [eventually_ge_atTop (max 1 (|T₀_s| + |w.im| + 2))] with T hT u hu
  rw [Set.uIoc_of_le hcd] at hu
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT_big : |T₀_s| + |w.im| + 2 ≤ T := (le_max_right _ _).trans hT
  have habsv : |ε * T| = T := by rw [abs_mul, hε, one_mul, abs_of_pos (zero_lt_one.trans_le hT1)]
  obtain ⟨z, hz_def⟩ : ∃ z : ℂ, z = (u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hz_def]
  have hz_re : z.re = u := by
    rw [hz_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = ε * T := by
    rw [hz_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hsw_re1 : w.re + c ≤ (w + z).re := by rw [Complex.add_re, hz_re]; linarith [hu.1.le]
  have hsw_re2 : (w + z).re ≤ w.re - 1 := by rw [Complex.add_re, hz_re]; linarith [hu.2]
  have hsw_im_ge : T₀_s ≤ |(w + z).im| := by
    rw [Complex.add_im, hz_im]
    have htri : |ε * T| - |w.im| ≤ |w.im + ε * T| := by
      have h := abs_sub_abs_le_abs_sub (ε * T) (-w.im)
      rwa [abs_neg, sub_neg_eq_add, add_comm (ε * T) w.im] at h
    linarith [le_abs_self T₀_s]
  have hsw_im_le : 1 + |(w + z).im| ≤ (1 + |w.im|) + T := by
    calc 1 + |(w + z).im|
        = 1 + |w.im + ε * T| := by rw [Complex.add_im, hz_im]
      _ ≤ 1 + (|w.im| + |ε * T|) := by linarith [abs_add_le w.im (ε * T)]
      _ = (1 + |w.im|) + T := by rw [habsv]; ring
  have hchi_bd : ‖zetaChi (w + z)‖ ≤ C_s * ((1 + |w.im|) + T) ^ N_s :=
    (hchi_strip (w + z) hsw_re1 hsw_re2 hsw_im_ge).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsw_im_le N_s) hCs_pos)
  have hn_le1 : ‖(n + 1 : ℂ) ^ (w + z - 1)‖ ≤ 1 := by
    have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by rw [Complex.sub_re, Complex.add_re, hz_re, Complex.one_re]; linarith [hu.2, hhi])
  have hx_le : ‖(x : ℂ) ^ z‖ ≤ X_bd := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hz_re, hXbd_def]
    rcases le_total 1 x with h1x | h1x
    · exact (Real.rpow_le_rpow_of_exponent_le h1x hu.2).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx h1x hu.1.le).trans (le_max_left _ _)
  have hker_le : ‖smoothAFEGaussianKernel z‖ ≤ Real.exp (c ^ 2) * Real.exp (-(T ^ (2 : ℕ))) := by
    rw [smoothAFEGaussianKernel, norm_div, Complex.norm_exp]
    have hz_re_sq : (z ^ 2).re = u ^ 2 - T ^ (2 : ℕ) := by
      have hε2 : ε * ε = 1 := by
        have h1 := sq_abs ε
        rw [hε, one_pow, sq] at h1
        exact h1.symm
      rw [hz_def]
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination -(T * T) * hε2
    have hu2 : u ^ 2 ≤ c ^ 2 := by
      have hsub : c - u ≤ 0 := by linarith [hu.1.le]
      have hadd : c + u ≤ 0 := by linarith [hu.2]
      have hprod : 0 ≤ (c - u) * (c + u) := mul_nonneg_of_nonpos_of_nonpos hsub hadd
      have hid : c ^ 2 - u ^ 2 = (c - u) * (c + u) := by ring
      linarith
    have hznorm1 : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) ≤ T := hT1
        _ = |z.im| := by rw [hz_im, habsv]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [hz_re_sq]
    exact (div_le_self (Real.exp_nonneg _) hznorm1).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
  rw [smoothAFEZetaReflectedTerm_eq_cpow, hKsh_def, norm_mul, norm_mul, norm_mul]
  calc ‖zetaChi (w + z)‖ * ‖(n + 1 : ℂ) ^ (w + z - 1)‖ * ‖(x : ℂ) ^ z‖ * ‖smoothAFEGaussianKernel z‖
      ≤ (C_s * ((1 + |w.im|) + T) ^ N_s) * 1 * X_bd *
          (Real.exp (c ^ 2) * Real.exp (-(T ^ (2 : ℕ)))) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hchi_bd hn_le1 (norm_nonneg _) (by positivity))
            hx_le (norm_nonneg _) (by positivity))
          hker_le (norm_nonneg _) (by positivity)
    _ = (C_s * X_bd * Real.exp (c ^ 2)) *
          (((1 + |w.im|) + T) ^ N_s * Real.exp (-(T ^ (2 : ℕ)))) := by ring

/-- **Deep negative-line contour shift for `smoothAFEZetaDualCoefficientGeneral` across the right
critical strip `1 / 2 ≤ Re w < 1`:** for every `r ≥ 1`, `x > 0`, `1 / 2 ≤ Re w < 1`, and `n : ℕ`,
`smoothAFEZetaReflectedTerm w x n` shifts from `Re u = -1` to `Re u = -2r` without residues. -/
theorem smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip
    {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hlo : 1 / 2 ≤ w.re) (hhi : w.re < 1) (n : ℕ) :
    smoothAFEZetaDualCoefficientGeneral w x n =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n
          (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
  have hw0 : 0 < w.re := by linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hcd : -2 * (r : ℝ) ≤ -1 := by linarith
  have heq_m1 : smoothAFEZetaDualCoefficientGeneral w x n =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n (((-1 : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    unfold smoothAFEZetaDualCoefficientGeneral smoothAFEZetaDualCutoffGeneral
    rw [Complex.real_smul, show (((-1 : ℝ) : ℂ)) = (-1 : ℂ) by norm_num]
    calc (zetaChi w * (n + 1 : ℂ) ^ (w - 1)) *
          ((((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ∫ v : ℝ, smoothAFEDualRatioIntegrand w (1 / ((n + 1 : ℝ) * x))
              ((-1 : ℂ) + (v : ℂ) * Complex.I))
        = (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ((zetaChi w * (n + 1 : ℂ) ^ (w - 1)) *
              ∫ v : ℝ, smoothAFEDualRatioIntegrand w (1 / ((n + 1 : ℝ) * x))
                ((-1 : ℂ) + (v : ℂ) * Complex.I)) := by ring
      _ = (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((-1 : ℂ) + (v : ℂ) * Complex.I) := by
          rw [integral_smoothAFEZetaReflectedTerm_general_left_one_eq hx hw0 hhi]
  rw [heq_m1]
  congr 1
  have hbot : Tendsto (fun T : ℝ =>
      ∫ u : ℝ in (-2 * (r : ℝ))..(-1 : ℝ),
        smoothAFEZetaReflectedTerm w x n ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      tendsto_horiz_smoothAFEZetaReflectedTerm_leftStrip hcd hx hhi n (ε := -1) (by norm_num)
  have htop : Tendsto (fun T : ℝ =>
      ∫ u : ℝ in (-2 * (r : ℝ))..(-1 : ℝ),
        smoothAFEZetaReflectedTerm w x n ((u : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [one_mul] using
      tendsto_horiz_smoothAFEZetaReflectedTerm_leftStrip hcd hx hhi n (ε := 1) (by norm_num)
  exact GaloisForLFunctions.HTGeometry.integral_vertical_line_eq_of_horizontal_tendsto
    hcd
    (differentiableOn_smoothAFEZetaReflectedTerm_leftStrip hx hhi n)
    (integrable_smoothAFEZetaReflectedTerm_deep_even_rightStrip hr hx hlo hhi n)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      smoothAFEZetaReflectedTerm_general_left_one_integrable hx hw0 hhi n)
    hbot htop

/-- **Uniform factored right-strip deep coefficient and tail bound on
`smoothAFEZetaDualCoefficientGeneral` (`1 / 2 ≤ Re w ≤ σ_max < 1`):**
for every `1 / 2 ≤ σ_max < 1` and `r ≥ 1`, there exists `K_dual > 0` depending only on
`(σ_max, r)` bounding both the `n`-th dual coefficient and the tail sum past `L ≥ 1` across
all `1 / 2 ≤ Re w ≤ σ_max` and `x > 0`. -/
theorem exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
    {σ_max : ℝ} (h_half : 1 / 2 ≤ σ_max) (h_lt1 : σ_max < 1) {r : ℕ} (hr : 1 ≤ r) :
    ∃ K_dual : ℝ, 0 < K_dual ∧
      ∀ (w : ℂ) (x : ℝ), 1 / 2 ≤ w.re → w.re ≤ σ_max → 0 < x →
        (∀ n : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x n‖ ≤
          K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ∧
        (∀ L : ℕ, 1 ≤ L →
          ∑' j : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x (j + L)‖ ≤
            K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
              (L : ℝ) ^ (w.re - 2 * (r : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_zetaChi_deep_even_rightStrip_le h_half h_lt1 r
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = -2 * (r : ℝ) := ⟨_, rfl⟩
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hc_ne : c ≠ 0 := by rw [hc_def]; linarith
  have hgauss_int : Integrable (fun v : ℝ => (1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) :=
    integrable_shifted_pow_mul_exp_neg_sq 1 (2 * r)
  obtain ⟨G_int, hG_def⟩ : ∃ G_int : ℝ,
      G_int = ∫ v : ℝ, (1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2)) := ⟨_, rfl⟩
  have hG_nn : 0 ≤ G_int := by rw [hG_def]; exact integral_nonneg fun _ => by positivity
  obtain ⟨K_dual, hKd_def⟩ : ∃ K_dual : ℝ,
      K_dual = (1 / (2 * Real.pi)) * C₁ * (Real.exp (c ^ 2) / |c|) * G_int + 1 := ⟨_, rfl⟩
  have hKd_pos : 0 < K_dual := by rw [hKd_def]; positivity
  refine ⟨K_dual, hKd_pos, fun w x hlo hhi hx => ?_⟩
  have hw_lt1 : w.re < 1 := lt_of_le_of_lt hhi h_lt1
  have hcoeff : ∀ n : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x n‖ ≤
      K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
        (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
    intro n
    have hc_int : (((-2 * (r : ℝ) : ℝ) : ℂ)) = (c : ℂ) := by rw [hc_def]
    rw [smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip hr hx hlo hw_lt1 n,
      hc_int, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    obtain ⟨D_n, hDn_def⟩ : ∃ D_n : ℝ, D_n = C₁ * (1 + |w.im|) ^ (2 * r) *
      (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) * (Real.exp (c ^ 2) / |c|) :=
      ⟨_, rfl⟩
    have hpt : ∀ v : ℝ,
        ‖smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          D_n * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by
      intro v
      have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
      have hchi_v := hC₁ w v hlo hhi
      rw [← hc_def] at hchi_v
      have hker_v := norm_smoothAFEGaussianKernel_vertical_le_of_ne (σ := c) hc_ne v
      rw [smoothAFEZetaReflectedTerm_eq_cpow, norm_mul, norm_mul, norm_mul,
        show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_n : (w + ((c : ℂ) + (v : ℂ) * Complex.I) - 1).re = -(2 * (r : ℝ) + 1 - w.re) := by
        rw [hc_def]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
        ring
      have hre_x : (((c : ℂ) + (v : ℂ) * Complex.I).re) = -2 * (r : ℝ) := by
        rw [hc_def]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre_n, hre_x]
      calc ‖zetaChi (w + ((c : ℂ) + (v : ℂ) * Complex.I))‖ *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) *
            ‖smoothAFEGaussianKernel ((c : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ (C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) *
              (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) *
              ((Real.exp (c ^ 2) / |c|) * Real.exp (-(v ^ 2))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hchi_v (Real.rpow_nonneg hn_pos.le _))
                (Real.rpow_nonneg hx.le _))
              hker_v (norm_nonneg _) (by positivity)
        _ = D_n * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by rw [hDn_def]; ring
    have hint_le : ‖∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        D_n * G_int := by
      have h0 := norm_integral_le_of_norm_le (hgauss_int.const_mul D_n) (Filter.Eventually.of_forall hpt)
      rwa [MeasureTheory.integral_const_mul, ← hG_def] at h0
    calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (1 / (2 * Real.pi)) * (D_n * G_int) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((1 / (2 * Real.pi)) * C₁ * (Real.exp (c ^ 2) / |c|) * G_int) *
            x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by rw [hDn_def]; ring
      _ ≤ K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
          have hK_le : (1 / (2 * Real.pi)) * C₁ * (Real.exp (c ^ 2) / |c|) * G_int ≤ K_dual := by
            rw [hKd_def]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hx.le _))
              (by positivity))
            (by positivity)
  refine ⟨hcoeff, fun L hL => ?_⟩
  obtain ⟨P_w, hPw_def⟩ : ∃ P_w : ℝ, P_w = 2 * (r : ℝ) + 1 - w.re := ⟨_, rfl⟩
  have hP1 : 1 < P_w := by rw [hPw_def]; linarith
  obtain ⟨A_pre, hApre_def⟩ : ∃ A_pre : ℝ,
      A_pre = K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A_pre := by rw [hApre_def]; positivity
  have hmaj : Summable (fun j : ℕ => A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w))) := by
    refine Summable.mul_left _ ?_
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-P_w)) := by
      rw [Real.summable_nat_rpow]; linarith
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-P_w)) (L + 1)).mpr hbase).congr
      fun j => by push_cast; congr 1; ring
  have hterm_le : ∀ j : ℕ,
      ‖smoothAFEZetaDualCoefficientGeneral w x (j + L)‖ ≤
        A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := fun j => by
    have hj := hcoeff (j + L)
    rw [← hApre_def, ← hPw_def] at hj
    simpa only [Nat.cast_add, Nat.cast_one] using hj
  have hsum_j := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj
  have hden_ge1 : 1 ≤ P_w - 1 := by rw [hPw_def]; linarith
  calc (∑' j : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x (j + L)‖)
      ≤ ∑' j : ℕ, A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := hsum_j.tsum_le_tsum hterm_le hmaj
    _ = A_pre * ∑' j : ℕ, (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := tsum_mul_left
    _ ≤ A_pre * ((L : ℝ) ^ (1 - P_w) / (P_w - 1)) :=
        mul_le_mul_of_nonneg_left (Sieve.tsum_tail_rpow_neg_le hP1 hL) hA_nn
    _ ≤ A_pre * (L : ℝ) ^ (1 - P_w) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg L) _) hden_ge1) hA_nn
    _ = K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
          (L : ℝ) ^ (w.re - 2 * (r : ℝ)) := by
        rw [hApre_def, hPw_def, show 1 - (2 * (r : ℝ) + 1 - w.re) = w.re - 2 * (r : ℝ) by ring]

/-! ### Part 2: Contracting-Scale Pre-Truncation Gaussian Möbius Sieve and `o(U)` Total-Work Power Saving -/

/-- Elementary polynomial-vs-Gaussian domination: for every `M : ℝ`, `τ ^ M * exp (-τ ^ 2 / 4)` is
uniformly bounded across all `τ ≥ 1`. -/
lemma exists_rpow_mul_exp_neg_quarter_sq_le (M : ℝ) :
    ∃ K_exp : ℝ, 0 < K_exp ∧ ∀ {τ : ℝ}, 1 ≤ τ →
      τ ^ M * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := by
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.ceil (max M 0) := ⟨_, rfl⟩
  have hMN : M ≤ (2 * N : ℕ) := by
    have h1 : M ≤ (N : ℝ) := by rw [hN_def]; exact (le_max_left M 0).trans (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left N two_pos)
    exact h1.trans h2
  obtain ⟨c_N, hcN_def⟩ : ∃ c_N : ℝ, c_N = 4 * ((N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hcN_pos : 0 < c_N := by rw [hcN_def]; positivity
  refine ⟨c_N ^ N + 1, by positivity, fun {τ} hτ1 => ?_⟩
  have hrp : τ ^ M ≤ τ ^ (2 * N) :=
    (Real.rpow_le_rpow_of_exponent_le hτ1 hMN).trans_eq (Real.rpow_natCast τ (2 * N))
  have hu_exp : τ ^ (2 : ℕ) / c_N ≤ Real.exp (τ ^ (2 : ℕ) / c_N) := by
    linarith [Real.add_one_le_exp (τ ^ (2 : ℕ) / c_N)]
  have hpow_exp : (τ ^ (2 : ℕ) / c_N) ^ N ≤ Real.exp (τ ^ (2 : ℕ) / 4) := by
    calc (τ ^ (2 : ℕ) / c_N) ^ N
        ≤ (Real.exp (τ ^ (2 : ℕ) / c_N)) ^ N := pow_le_pow_left₀ (by positivity) hu_exp N
      _ = Real.exp ((N : ℝ) * (τ ^ (2 : ℕ) / c_N)) := (Real.exp_nat_mul _ N).symm
      _ ≤ Real.exp (τ ^ (2 : ℕ) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hcN_def, show (N : ℝ) * (τ ^ (2 : ℕ) / (4 * ((N + 1 : ℕ) : ℝ))) =
            (τ ^ (2 : ℕ) / 4) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) by ring]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [div_le_one (by positivity)]
          exact Nat.cast_le.mpr (Nat.le_succ N)
  have hmul_le : τ ^ (2 * N) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ c_N ^ N := by
    have hrew : τ ^ (2 * N) = c_N ^ N * (τ ^ (2 : ℕ) / c_N) ^ N := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero N hcN_pos.ne'), ← pow_mul]
    rw [hrew, mul_assoc]
    refine mul_le_of_le_one_right (pow_nonneg hcN_pos.le N) ?_
    calc (τ ^ (2 : ℕ) / c_N) ^ N * Real.exp (-τ ^ (2 : ℕ) / 4)
        ≤ Real.exp (τ ^ (2 : ℕ) / 4) * Real.exp (-τ ^ (2 : ℕ) / 4) :=
          mul_le_mul_of_nonneg_right hpow_exp (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc τ ^ M * Real.exp (-τ ^ (2 : ℕ) / 4)
      ≤ τ ^ (2 * N) * Real.exp (-τ ^ (2 : ℕ) / 4) :=
        mul_le_mul_of_nonneg_right hrp (Real.exp_nonneg _)
    _ ≤ c_N ^ N := hmul_le
    _ ≤ c_N ^ N + 1 := by linarith only []

/-- Exact scale covariance of `smoothAFEZetaShiftedPoleResidue`: multiplying `x` by `d ≥ 1` and
weighting by `d^{-(1 - s)}` leaves `smoothAFEZetaShiftedPoleResidue s x` invariant. -/
theorem smoothAFEZetaShiftedPoleResidue_mul_scale
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (d : ℂ) ^ (-(1 - s)) * smoothAFEZetaShiftedPoleResidue s ((d : ℝ) * x) =
      smoothAFEZetaShiftedPoleResidue s x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : d ≠ 0)
  unfold smoothAFEZetaShiftedPoleResidue
  have hmul_pow : (((d : ℝ) * x : ℝ) : ℂ) ^ (1 - s) =
      (d : ℂ) ^ (1 - s) * (x : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hd_pos.le hx.le (1 - s),
      Complex.ofReal_natCast]
  have hcancel : (d : ℂ) ^ (-(1 - s)) * (d : ℂ) ^ (1 - s) = 1 := by
    rw [← Complex.cpow_add _ _ hd_ne0, neg_add_cancel, Complex.cpow_zero]
  rw [hmul_pow]
  calc (d : ℂ) ^ (-(1 - s)) *
        (((d : ℂ) ^ (1 - s) * (x : ℂ) ^ (1 - s)) * Complex.exp ((1 - s) ^ 2) / (1 - s))
      = ((d : ℂ) ^ (-(1 - s)) * (d : ℂ) ^ (1 - s)) *
          ((x : ℂ) ^ (1 - s) * Complex.exp ((1 - s) ^ 2) / (1 - s)) := by ring
    _ = (x : ℂ) ^ (1 - s) * Complex.exp ((1 - s) ^ 2) / (1 - s) := by rw [hcancel, one_mul]

/-- **Contracting-scale covariance of `smoothAFEZetaShiftedPoleResidue`:** dividing `x` by `d ≥ 1`
and weighting by `d^{-w}` cancels all `w`-dependence into `(1 / d) · smoothAFEZetaShiftedPoleResidue w x`. -/
theorem smoothAFEZetaShiftedPoleResidue_div_scale
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (d : ℂ) ^ (-w) * smoothAFEZetaShiftedPoleResidue w (x / (d : ℝ)) =
      ((d : ℂ)⁻¹) * smoothAFEZetaShiftedPoleResidue w x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hxd_pos : 0 < x / (d : ℝ) := div_pos hx hd_pos
  have hmul := smoothAFEZetaShiftedPoleResidue_mul_scale hd hxd_pos w
  rw [mul_div_cancel₀ x hd_pos.ne'] at hmul
  have hd_ne0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [← hmul, ← mul_assoc, ← Complex.cpow_add _ _ hd_ne0,
    show -w + -(1 - w) = (-1 : ℂ) by ring, Complex.cpow_neg_one]

/-- Asymmetric pre-truncation scale-matched cross-height Gaussian AFE carrier:
combines the single scale-matched direct sum `convolvedGaussianDirectSum M c x₀ X w` (which
annihilates all `2 ≤ n ≤ M` identically for `c = moebiusReal`) with divisor-scaled reflected
dual sums truncated at `L_dual d` (`1 ≤ d ≤ M`). -/
def convolvedGaussianAFECarrier
    (M : ℕ) (c : ℕ → ℝ) (x₀ : ℝ) (X : ℕ) (L_dual : ℕ → ℕ) (w : ℂ) : ℂ :=
  convolvedGaussianDirectSum M c x₀ X w -
    ∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑ m ∈ Finset.range (L_dual d),
          smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m

private lemma div_two_mul_le_nat_div {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
  have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by rwa [one_mul])
  have hlt : X < 2 * d * (X / d) := by
    have hdiv := Nat.div_add_mod X d
    have hmod : X % d < d := Nat.mod_lt X hd1
    have hd_le : d ≤ d * (X / d) := Nat.le_mul_of_pos_right d hq1
    rw [mul_assoc, two_mul]
    linarith
  have hle_r : (X : ℝ) ≤ (2 * (d : ℝ)) * ((X / d : ℕ) : ℝ) := by exact_mod_cast hlt.le
  have h2d_pos : 0 < 2 * (d : ℝ) := by positivity
  exact (div_le_iff₀ h2d_pos).mpr (by linarith)

lemma norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip
    {w : ℂ} (hlo : 1 / 2 ≤ w.re) (hhi : w.re < 1) (him : 184 < |w.im|)
    {x₀ : ℝ} (hx1 : 1 ≤ x₀) :
    ‖smoothAFEZetaShiftedPoleResidue w x₀‖ ≤ x₀ * Real.exp (1 - |w.im| ^ (2 : ℕ)) := by
  have hx_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx1
  unfold smoothAFEZetaShiftedPoleResidue
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.norm_exp]
  have h1w_norm : 1 ≤ ‖(1 : ℂ) - w‖ := by
    calc (1 : ℝ) ≤ |w.im| := by linarith
      _ = |(1 - w).im| := by simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
      _ ≤ ‖(1 : ℂ) - w‖ := Complex.abs_im_le_norm _
  have hx_pow : x₀ ^ ((1 - w).re) ≤ x₀ := by
    calc x₀ ^ ((1 - w).re) ≤ x₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by rw [Complex.sub_re, Complex.one_re]; linarith)
      _ = x₀ := Real.rpow_one x₀
  have hre_sq : ((1 - w) ^ (2 : ℕ)).re ≤ 1 - |w.im| ^ (2 : ℕ) := by
    have hsq : ((1 - w) ^ (2 : ℕ)).re = (1 - w.re) ^ (2 : ℕ) - w.im ^ (2 : ℕ) := by
      simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [hsq, sq_abs]
    have : (1 - w.re) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  exact (div_le_self (by positivity) h1w_norm).trans
    (mul_le_mul hx_pow (Real.exp_le_exp.mpr hre_sq) (Real.exp_nonneg _) hx_pos.le)

private lemma riemannZeta_eq_two_tsum_dualCoeff_general
    {x : ℝ} (hx : 0 < x) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    riemannZeta w =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) * smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x)) -
      (∑' m : ℕ, smoothAFEZetaDualCoefficientGeneral w x m) -
      smoothAFEZetaShiftedPoleResidue w x := by
  have hw_ne1 : w ≠ 1 := fun h => h1.ne (by rw [h, Complex.one_re])
  have h := riemannZeta_eq_two_tsum_smoothAFE_general hx hw_ne1 h0 h1
  simpa only [Nat.cast_add, Nat.cast_one, smoothAFEZetaDualCoefficientGeneral] using h

private lemma decomp_term_algebra {α z a₁ a₂ b₁ b₂ p₁ p₂ : ℂ}
    (hz : z = (a₁ + a₂) - (b₁ + b₂) - p₁) (hp : α * p₁ = p₂) :
    α * z = (α * a₁ + α * a₂) - (α * b₁ + α * b₂) - p₂ := by
  rw [hz]; linear_combination -hp

private lemma sum_decomp_algebra {ι : Type*} (s : Finset ι)
    (A₁ A₂ B₁ B₂ C : ι → ℂ) (P : ℂ) :
    (∑ d ∈ s, ((A₁ d + A₂ d) - (B₁ d + B₂ d) - C d * P)) -
      ((∑ d ∈ s, A₁ d) - (∑ d ∈ s, B₁ d)) =
    (∑ d ∈ s, A₂ d) - (∑ d ∈ s, B₂ d) - (∑ d ∈ s, C d) * P := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

lemma convolvedGaussianAFECarrier_error_decomp
    (M : ℕ) (c : ℕ → ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (X : ℕ) (L_dual : ℕ → ℕ)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    dirichletSurgPoly M c w * riemannZeta w -
        convolvedGaussianAFECarrier M c x₀ X L_dual w =
      (∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
      (∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)) -
      (∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
        smoothAFEZetaShiftedPoleResidue w x₀ := by
  unfold dirichletSurgPoly convolvedGaussianAFECarrier convolvedGaussianDirectSum
  rw [Finset.sum_mul]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) * riemannZeta w =
        ((c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑ q ∈ Finset.Icc 1 (X / d),
            (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / (d : ℝ))) +
         (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
        ((c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑ m ∈ Finset.range (L_dual d),
            smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m +
         (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)) -
        ((c d : ℂ) * ((d : ℂ)⁻¹)) * smoothAFEZetaShiftedPoleResidue w x₀ := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀ hd_pos
    have hz := riemannZeta_eq_two_tsum_dualCoeff_general hxd_pos h0 h1
    have hsum_dir := summable_smoothAFE_direct (A := 2) (by norm_num) hxd_pos (by linarith)
    have hsum_dual : Summable (fun m : ℕ =>
        smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m) := by
      obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos h0 h1
      exact Summable.of_norm_bounded
        ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
    rw [← hsum_dir.sum_add_tsum_nat_add (X / d), ← hsum_dual.sum_add_tsum_nat_add (L_dual d)] at hz
    have hrange_eq :
        (∑ n ∈ Finset.range (X / d),
          (((n + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) =
        ∑ q ∈ Finset.Icc 1 (X / d),
          (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / (d : ℝ))) := by
      refine Finset.sum_nbij' (fun n => n + 1) (fun q => q - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro q hq; obtain ⟨h1q, h2q⟩ := Finset.mem_Icc.mp hq; exact Finset.mem_range.mpr (by omega)
      · intro n _; omega
      · intro q hq; have := (Finset.mem_Icc.mp hq).1; omega
      · intro n _; rfl
    rw [hrange_eq] at hz
    have hpole : ((c d : ℂ) * (d : ℂ) ^ (-w)) *
        smoothAFEZetaShiftedPoleResidue w (x₀ / (d : ℝ)) =
        ((c d : ℂ) * ((d : ℂ)⁻¹)) * smoothAFEZetaShiftedPoleResidue w x₀ := by
      rw [mul_assoc, smoothAFEZetaShiftedPoleResidue_div_scale hd1 hx₀ w, ← mul_assoc]
    exact decomp_term_algebra hz hpole
  rw [Finset.sum_congr rfl hterm]
  exact sum_decomp_algebra (Finset.Icc 1 M) _ _ _ _ _ _

private lemma abs_moebiusReal_le_one (d : ℕ) : |moebiusReal d| ≤ 1 := by
  unfold moebiusReal
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
      Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
    exact zero_le_one

private lemma norm_sub_sub_le_of_bounds {u v w : ℂ} {a b c : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ c) :
    ‖u - v - w‖ ≤ a + b + c := by
  have h1 := norm_sub_le (u - v) w
  have h2 := norm_sub_le u v
  linarith only [h1, h2, hu, hv, hw]

private lemma norm_add_sub_sub_sub_le_of_bounds {u₁ u₂ u₃ u₄ u₅ : ℂ} {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h1 : ‖u₁‖ ≤ a₁) (h2 : ‖u₂‖ ≤ a₂) (h3 : ‖u₃‖ ≤ a₃) (h4 : ‖u₄‖ ≤ a₄) (h5 : ‖u₅‖ ≤ a₅) :
    ‖u₁ + u₂ - u₃ - u₄ - u₅‖ ≤ a₁ + a₂ + a₃ + a₄ + a₅ := by
  have ht1 := norm_sub_le (u₁ + u₂ - u₃ - u₄) u₅
  have ht2 := norm_sub_le (u₁ + u₂ - u₃) u₄
  have ht3 := norm_sub_le (u₁ + u₂) u₃
  have ht4 := norm_add_le u₁ u₂
  linarith only [ht1, ht2, ht3, ht4, h1, h2, h3, h4, h5]

private lemma exists_convolved_direct_tail_term_le {A : ℕ} (hA2 : 2 ≤ A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (w : ℂ) (x₀ : ℝ) (X d : ℕ) (cd : ℝ),
        0 < w.re → w.re < 1 → 0 < x₀ → 1 ≤ d → d ≤ X → |cd| ≤ 1 →
        ‖(cd : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
          C₁ * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = (2 : ℝ) ^ (A + 1) * C_dir + 1 := ⟨_, rfl⟩
  refine ⟨C₁, by rw [hC₁_def]; positivity,
    fun w x₀ X d cd hw0 hw1 hx₀ hd1 hdX hcd => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀ hd_pos
  have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by rwa [one_mul])
  have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
  have hwA : 1 < w.re + (A : ℝ) := by linarith
  have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by linarith
  have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
  have hsh_d : Summable (fun j : ℕ =>
      ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
        smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) :=
    (summable_nat_add_iff
      (f := fun n : ℕ =>
        ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
          smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) (X / d)).mpr hsum_d.norm
  have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
    ((hC_dir w (x₀ / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
      (mul_le_mul_of_nonneg_left
        (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1)
        (mul_nonneg hC_dir0 (Real.rpow_nonneg hxd_pos.le _))))
  have hcd_le : ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) hcd
  have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
  have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hd1.trans hdX)
  have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
      ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hXr_pos (by positivity))
      (div_two_mul_le_nat_div hd1 hdX) hexp_neg
  have halg_d : (d : ℝ) ^ (-w.re) *
      (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
        ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
      C₁ * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
    rw [Real.div_rpow hx₀.le hd_pos.le,
      Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * (d : ℝ)),
      Real.mul_rpow zero_le_two hd_pos.le]
    have hd_comb : (d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ *
        ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ = (d : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_neg hd_pos.le (A : ℝ),
        ← Real.rpow_neg hd_pos.le (1 - (w.re + (A : ℝ))),
        ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
      congr 1; ring
    have hd_le1 : (d : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by norm_num)
    have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
      rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
      exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
    have hrew : (d : ℝ) ^ (-w.re) *
        (C_dir * (x₀ ^ (A : ℝ) / (d : ℝ) ^ (A : ℝ)) *
          ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
            ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) * (d : ℝ) ^ (1 - (w.re + (A : ℝ)))))) =
        ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (A : ℝ))⁻¹ * ((d : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹) *
          ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
          (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew, hd_comb]
    have hfac_pos : 0 ≤ x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) := by positivity
    have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir ≤ C₁ := by
      have hm : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
        simpa only [one_mul] using mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
      have hmc := mul_le_mul_of_nonneg_right hm hC_dir0
      rw [hC₁_def]; linarith only [hmc]
    exact mul_le_mul_of_nonneg_right h12 hfac_pos
  rw [norm_mul]
  exact (mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)).trans halg_d)

private lemma exists_convolved_dual_tail_term_le {r : ℕ} (hr1 : 1 ≤ r) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (w : ℂ) (x₀ : ℝ) (d L : ℕ) (cd : ℝ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 1 ≤ |w.im| →
        0 < x₀ → 1 ≤ d → 1 ≤ L → |cd| ≤ 1 →
        ‖(cd : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L)‖ ≤
          C₂ * ((d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) *
            |w.im| ^ (2 * (r : ℝ)) * (L : ℝ) ^ (w.re - 2 * (r : ℝ))) := by
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ, C₂ = (2 : ℝ) ^ (2 * r) * K_dual := ⟨_, rfl⟩
  refine ⟨C₂, by rw [hC₂_def]; positivity,
    fun w x₀ d L cd hlo hhi him1 hx₀ hd1 hL1 hcd => ?_⟩
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀ hd_pos
  have hsum_du : Summable (fun j : ℕ =>
      ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L)‖) := by
    obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos hw0 hw1
    have hb0 := Summable.of_norm_bounded
      ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
    exact (summable_nat_add_iff
      (f := fun m : ℕ => ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖) L).mpr hb0.norm
  have htail0 := (norm_tsum_le_tsum_norm hsum_du).trans
    ((hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).2 L hL1)
  have hcd_le : ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) hcd
  have h1τ_le : (1 + |w.im|) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * |w.im| ^ (2 * (r : ℝ)) := by
    calc (1 + |w.im|) ^ (2 * r) ≤ (2 * |w.im|) ^ (2 * r) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
      _ = (2 : ℝ) ^ (2 * r) * |w.im| ^ (2 * (r : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast |w.im| (2 * r)]; push_cast; rfl
  have hd_alg : (d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) =
      (d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) := by
    rw [Real.div_rpow hx₀.le hd_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hd_pos.le (-2 * (r : ℝ)),
      mul_comm (x₀ ^ (-2 * (r : ℝ))), ← mul_assoc, ← Real.rpow_add hd_pos]
    congr 2; ring
  rw [norm_mul]
  calc ‖(cd : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
      ≤ (d : ℝ) ^ (-w.re) *
          (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (L : ℝ) ^ (w.re - 2 * (r : ℝ))) :=
        mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
    _ ≤ (d : ℝ) ^ (-w.re) *
          (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
            ((2 : ℝ) ^ (2 * r) * |w.im| ^ (2 * (r : ℝ))) *
            (L : ℝ) ^ (w.re - 2 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1τ_le (by positivity)) (by positivity))
          (by positivity)
    _ = C₂ * (((d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ))) *
          |w.im| ^ (2 * (r : ℝ)) * (L : ℝ) ^ (w.re - 2 * (r : ℝ))) := by
        rw [hC₂_def]; ring
    _ = C₂ * ((d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) *
          |w.im| ^ (2 * (r : ℝ)) * (L : ℝ) ^ (w.re - 2 * (r : ℝ))) := by
        rw [hd_alg, mul_assoc (d ^ _ : ℝ), ← mul_assoc ((d : ℝ) ^ _)]

private lemma exists_convolved_pole_sum_le (P : ℝ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (w : ℂ) (M : ℕ) (c : ℕ → ℝ) (x₀ : ℝ),
        1 / 2 ≤ w.re → w.re < 1 → 184 < |w.im| → 1 ≤ x₀ → (∀ d : ℕ, |c d| ≤ 1) →
        ‖(∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
            smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
          C₃ * ((M : ℝ) * x₀ * |w.im| ^ (-P)) := by
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ := exists_rpow_mul_exp_neg_quarter_sq_le P
  obtain ⟨C₃, hC₃_def⟩ : ∃ C₃ : ℝ, C₃ = Real.exp 1 * K_exp := ⟨_, rfl⟩
  refine ⟨C₃, by rw [hC₃_def]; positivity,
    fun w M c x₀ hlo hhi him hx1 hc => ?_⟩
  have hτ1 : 1 ≤ |w.im| := by linarith
  have hτ_pos : 0 < |w.im| := lt_of_lt_of_le zero_lt_one hτ1
  have hsum_c : ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ ≤ (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * ((d : ℂ)⁻¹)‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
          exact mul_le_one₀ (hc d) (by positivity) (inv_le_one_of_one_le₀ hd1)
      _ = (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hhi him hx1
  have hexp_dom : |w.im| ^ P * Real.exp (-|w.im| ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
  have hexp_le : Real.exp (1 - |w.im| ^ (2 : ℕ)) ≤ C₃ * |w.im| ^ (-P) := by
    have hτ2 : 0 ≤ |w.im| ^ (2 : ℕ) := pow_nonneg hτ_pos.le 2
    have h1 : Real.exp (1 - |w.im| ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-|w.im| ^ (2 : ℕ) / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-|w.im| ^ (2 : ℕ) / 4) ≤ K_exp * |w.im| ^ (-P) := by
      have hid : Real.exp (-|w.im| ^ (2 : ℕ) / 4) =
          (|w.im| ^ P * Real.exp (-|w.im| ^ (2 : ℕ) / 4)) * |w.im| ^ (-P) := by
        rw [mul_comm (|w.im| ^ P), mul_assoc, ← Real.rpow_add hτ_pos, add_neg_cancel,
          Real.rpow_zero, mul_one]
      rw [hid]
      exact mul_le_mul_of_nonneg_right hexp_dom (Real.rpow_nonneg hτ_pos.le _)
    calc Real.exp (1 - |w.im| ^ (2 : ℕ))
        ≤ Real.exp 1 * (K_exp * |w.im| ^ (-P)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg 1))
      _ = C₃ * |w.im| ^ (-P) := by rw [hC₃_def, mul_assoc]
  rw [norm_mul]
  calc ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ * ‖smoothAFEZetaShiftedPoleResidue w x₀‖
      ≤ (M : ℝ) * (x₀ * (C₃ * |w.im| ^ (-P))) :=
        mul_le_mul hsum_c
          (hpole.trans (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hx1)))
          (norm_nonneg _) (Nat.cast_nonneg M)
    _ = C₃ * ((M : ℝ) * x₀ * |w.im| ^ (-P)) := by ring

/-- **Pre-truncated sublinear cross-height Gaussian Möbius rapid-decay bound on the right strip
(`1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`):**
for every `0 < η < 1 / 2` and `B : ℝ`, there exists `E > 0` such that for every `1 ≤ M` with
`(M : ℝ) ≤ |Im w|` and every `|c(d)| ≤ 1`, setting `x₀ = √(M |Im w|)`,
`X = max M ⌈x₀ |Im w|^η⌉₊`, and `L_dual(d) = max 1 ⌈d |Im w|^{1/2 + η} / √M⌉₊` approximates
`dirichletSurgPoly M c w * riemannZeta w` directly within `E |Im w|^{-B}` (with zero `‖Q‖` loss). -/
theorem exists_sublinear_preTruncated_gaussian_moebius_bound_on_right_strip
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ (w : ℂ) (M : ℕ) (c : ℕ → ℝ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        1 ≤ M → (M : ℝ) ≤ |w.im| → (∀ d : ℕ, |c d| ≤ 1) →
        let x₀ : ℝ := Real.sqrt ((M : ℝ) * |w.im|)
        let X : ℕ := max M (Nat.ceil (x₀ * |w.im| ^ η))
        let L_dual : ℕ → ℕ := fun d =>
          max 1 (Nat.ceil ((d : ℝ) * |w.im| ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
        ‖dirichletSurgPoly M c w * riemannZeta w -
            convolvedGaussianAFECarrier M c x₀ X L_dual w‖ ≤
          E * |w.im| ^ (-B) := by
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : ℝ, B₀ = max 0 B := ⟨_, rfl⟩
  have hB_le : B ≤ B₀ := by rw [hB₀_def]; exact le_max_right 0 B
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = max 2 (Nat.ceil ((B₀ + 3) / η)) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hA_def]; exact le_max_left _ _
  have hA_η : B₀ + 3 ≤ (A : ℝ) * η := by
    have hcA : (B₀ + 3) / η ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hA_def]; exact Nat.cast_le.mpr (le_max_right 2 _))
    exact (div_le_iff₀ hη0).mp hcA
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = max 1 (Nat.ceil ((B₀ + 3) / (2 * η))) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr_η : B₀ + 3 ≤ 2 * (r : ℝ) * η := by
    have hcr : (B₀ + 3) / (2 * η) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hr_def]; exact Nat.cast_le.mpr (le_max_right 1 _))
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * η)).mp hcr
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_convolved_direct_tail_term_le hA2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_convolved_dual_tail_term_le hr1
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_convolved_pole_sum_le (B₀ + 2)
  refine ⟨C₁ + C₂ + C₃, by positivity, fun w M c hlo hhi him hM1 hM_im hc => ?_⟩
  dsimp only
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = |w.im| := ⟨_, rfl⟩
  rw [← hτ_def] at hM_im ⊢
  have hτ1 : 1 ≤ τ := by rw [hτ_def]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = Real.sqrt ((M : ℝ) * τ) := ⟨_, rfl⟩
  rw [← hx₀_def]
  have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.sqrt_pos.mpr (mul_pos hMr_pos hτ_pos)
  have hx₀_ge1 : 1 ≤ x₀ := by
    rw [hx₀_def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hMr1 hτ1)
  have hx₀_le_τ : x₀ ≤ τ := by
    rw [hx₀_def]
    exact (Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hM_im hτ_pos.le)).trans_eq
      (Real.sqrt_sq hτ_pos.le)
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = max M (Nat.ceil (x₀ * τ ^ η)) := ⟨_, rfl⟩
  rw [← hX_def]
  have hMX : M ≤ X := by rw [hX_def]; exact le_max_left _ _
  have hX_ge : x₀ * τ ^ η ≤ (X : ℝ) := by
    rw [hX_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right M _))
  obtain ⟨L_dual, hLd_def⟩ : ∃ L_dual : ℕ → ℕ,
      L_dual = fun d : ℕ => max 1 (Nat.ceil ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ))) := ⟨_, rfl⟩
  rw [← hLd_def]
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  rw [convolvedGaussianAFECarrier_error_decomp M c hx₀_pos X L_dual hw0 hw1]
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hbd_dir : ‖∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤ C₁ * τ ^ (-B) := by
    have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - 1) := by
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
          ≤ x₀ ^ (A : ℝ) * (x₀ * τ ^ η) ^ (1 - (w.re + (A : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg)
              (by positivity)
        _ = x₀ ^ (1 - w.re) * τ ^ (η * (1 - (w.re + (A : ℝ)))) := by
            rw [Real.mul_rpow hx₀_pos.le (by positivity), ← mul_assoc,
              ← Real.rpow_add hx₀_pos, ← Real.rpow_mul hτ_pos.le]; congr 2; ring
        _ ≤ τ ^ (1 : ℝ) * τ ^ (η * (1 - (w.re + (A : ℝ)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.rpow_le_rpow_of_exponent_le hx₀_ge1 (by linarith)).trans
              ((Real.rpow_one x₀).trans_le (hx₀_le_τ.trans_eq (Real.rpow_one τ).symm))
        _ = τ ^ (1 + η * (1 - (w.re + (A : ℝ)))) := (Real.rpow_add hτ_pos _ _).symm
        _ ≤ τ ^ (-B - 1) := by
            refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
            have hw_nn : 0 ≤ η * w.re := mul_nonneg hη0.le hw0.le
            have hid : η * (1 - (w.re + (A : ℝ))) = -((A : ℝ) * η) + η - η * w.re := by ring
            linarith
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (C₁ * τ ^ (-B - 1)) :=
          Finset.sum_le_sum fun d hd => by
            obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
            exact (hC₁ w x₀ X d (c d) hw0 hw1 hx₀_pos hd1 (hdM.trans hMX) (hc d)).trans
              (mul_le_mul_of_nonneg_left hX_pow hC₁_pos.le)
      _ = C₁ * ((M : ℝ) * τ ^ (-B - 1)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ C₁ * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₁_pos.le
          calc (M : ℝ) * τ ^ (-B - 1) ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_dual : ‖∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)‖ ≤
      C₂ * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, (C₂ * τ ^ (-B - 1)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hLd1 : 1 ≤ L_dual d := by rw [hLd_def]; exact le_max_left _ _
          have hLd_ge : (d : ℝ) * (τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ≤ (L_dual d : ℝ) := by
            rw [← mul_div_assoc, hLd_def]
            exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
          have hexp_neg : w.re - 2 * (r : ℝ) ≤ 0 := by linarith
          have h0 := hC₂ w x₀ d (L_dual d) (c d) hlo hhi (by rw [← hτ_def]; exact hτ1)
            hx₀_pos hd1 hLd1 (hc d)
          rw [← hτ_def] at h0
          refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC₂_pos.le)
          have hLd_pow : (L_dual d : ℝ) ^ (w.re - 2 * (r : ℝ)) ≤
              (d : ℝ) ^ (w.re - 2 * (r : ℝ)) *
                (τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)) := by
            rw [← Real.mul_rpow hd_pos.le (by positivity)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hLd_ge hexp_neg
          have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr_pos
          have hx₀_pow : x₀ ^ (-2 * (r : ℝ)) =
              (Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (-(r : ℝ)) := by
            rw [hx₀_def, Real.sqrt_mul hMr_pos.le τ, Real.mul_rpow hsqrtM_pos.le (Real.sqrt_nonneg τ),
              Real.sqrt_eq_rpow τ, ← Real.rpow_mul hτ_pos.le]
            congr 2; ring
          calc (d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                (L_dual d : ℝ) ^ (w.re - 2 * (r : ℝ))
              ≤ (d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                  ((d : ℝ) ^ (w.re - 2 * (r : ℝ)) *
                    (τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_left hLd_pow (by positivity)
            _ = ((d : ℝ) ^ (2 * (r : ℝ) - w.re) * (d : ℝ) ^ (w.re - 2 * (r : ℝ))) *
                  ((Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) *
                    ((Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)))⁻¹) *
                  (τ ^ (-(r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                    (τ ^ (1 / 2 + η)) ^ (w.re - 2 * (r : ℝ))) := by
                rw [hx₀_pow, Real.div_rpow (by positivity) hsqrtM_pos.le, div_eq_mul_inv]; ring
            _ = (Real.sqrt (M : ℝ)) ^ (-w.re) *
                  τ ^ ((1 / 2 + η) * w.re - 2 * (r : ℝ) * η) := by
                have hd1_eq : (d : ℝ) ^ (2 * (r : ℝ) - w.re) * (d : ℝ) ^ (w.re - 2 * (r : ℝ)) = 1 := by
                  rw [← Real.rpow_add hd_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
                have hM_eq : (Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) *
                    ((Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)))⁻¹ =
                    (Real.sqrt (M : ℝ)) ^ (-w.re) := by
                  rw [← Real.rpow_neg hsqrtM_pos.le, ← Real.rpow_add hsqrtM_pos]; congr 1; ring
                have hτ_eq : τ ^ (-(r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                    (τ ^ (1 / 2 + η)) ^ (w.re - 2 * (r : ℝ)) =
                    τ ^ ((1 / 2 + η) * w.re - 2 * (r : ℝ) * η) := by
                  rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]
                  congr 1; ring
                rw [hd1_eq, one_mul, hM_eq, hτ_eq]
            _ ≤ 1 * τ ^ (-B - 1) := by
                refine mul_le_mul
                  (Real.rpow_le_one_of_one_le_of_nonpos
                    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMr1) (by linarith))
                  (Real.rpow_le_rpow_of_exponent_le hτ1 ?_) (by positivity) zero_le_one
                have : (1 / 2 + η) * w.re ≤ 1 := mul_le_one₀ (by linarith) hw0.le hw1.le
                linarith
            _ = τ ^ (-B - 1) := one_mul _
      _ = C₂ * ((M : ℝ) * τ ^ (-B - 1)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ C₂ * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₂_pos.le
          calc (M : ℝ) * τ ^ (-B - 1) ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hbd_pole : ‖(∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
      smoothAFEZetaShiftedPoleResidue w x₀‖ ≤ C₃ * τ ^ (-B) := by
    have hp := hC₃ w M c x₀ hlo hw1 him hx₀_ge1 hc
    rw [← hτ_def] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hC₃_pos.le)
    calc (M : ℝ) * x₀ * τ ^ (-(B₀ + 2))
        ≤ τ ^ (1 : ℝ) * τ ^ (1 : ℝ) * τ ^ (-(B₀ + 2)) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hM_im hx₀_le_τ hx₀_pos.le hτ_pos.le) (by positivity)
      _ = τ ^ (-B₀) := by
          rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; ring
      _ ≤ τ ^ (-B) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
  rw [add_mul, add_mul]
  exact norm_sub_sub_le_of_bounds hbd_dir hbd_dual hbd_pole

private lemma preTruncated_pointwise_bounds
    {η E_pre σ U t : ℝ} {M : ℕ}
    (hη0 : 0 < η) (hσ : 1 / 2 < σ) (hσ_hi : σ ≤ 69993 / 80000)
    (hU_big : 10000 ≤ U) (hU_E : 40 * E_pre ≤ U)
    (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ))
    (ht_lo : U / 4 < t) (ht_hi : t < U / 2)
    (hpre : ∀ (w : ℂ) (M : ℕ) (c : ℕ → ℝ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
      1 ≤ M → (M : ℝ) ≤ |w.im| → (∀ d : ℕ, |c d| ≤ 1) →
      let x₀ : ℝ := Real.sqrt ((M : ℝ) * |w.im|)
      let X : ℕ := max M (Nat.ceil (x₀ * |w.im| ^ η))
      let L_dual : ℕ → ℕ := fun d =>
        max 1 (Nat.ceil ((d : ℝ) * |w.im| ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
      ‖dirichletSurgPoly M c w * riemannZeta w -
          convolvedGaussianAFECarrier M c x₀ X L_dual w‖ ≤
        E_pre * |w.im| ^ (-1 : ℝ)) :
    ((max M (Nat.ceil (Real.sqrt ((M : ℝ) * t) * t ^ η)) : ℕ) : ℝ) ≤ U ^ (5 / 8 + η) + 2 ∧
    ((∑ d ∈ Finset.Icc 1 M,
        max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))) : ℕ) : ℝ) ≤
      U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) ∧
    E_pre * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
    ‖dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) *
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) -
      convolvedGaussianAFECarrier M moebiusReal
        (Real.sqrt ((M : ℝ) * t))
        (max M (Nat.ceil (Real.sqrt ((M : ℝ) * t) * t ^ η)))
        (fun d => max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))))
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      E_pre * t ^ (-1 : ℝ) := by
  have ht_pos : 0 < t := by linarith only [hU_big, ht_lo]
  have hU_pos : 0 < U := by linarith only [hU_big]
  have hU1 : (1 : ℝ) ≤ U := by linarith only [hU_big]
  obtain ⟨w, hw_def⟩ : ∃ w : ℂ, w = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
  have hw_re : w.re = σ := by
    rw [hw_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hw_im : |w.im| = t := by
    have him : w.im = t := by
      rw [hw_def]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    rw [him, abs_of_pos ht_pos]
  have hM_le_t : (M : ℝ) ≤ t := by
    have hU_34 : (4 : ℝ) ≤ U ^ (3 / 4 : ℝ) := by
      calc (4 : ℝ) ≤ (10000 : ℝ) ^ (3 / 4 : ℝ) := by
            rw [show (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast 10 4, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ U ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hU_big (by norm_num)
    have h4 : 4 * U ^ (1 / 4 : ℝ) ≤ U := by
      calc 4 * U ^ (1 / 4 : ℝ) ≤ U ^ (3 / 4 : ℝ) * U ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hU_34 (by positivity)
        _ = U := by rw [← Real.rpow_add hU_pos]; norm_num
    linarith only [hM_le, h4, ht_lo]
  have hX_bd : ((max M (Nat.ceil (Real.sqrt ((M : ℝ) * t) * t ^ η)) : ℕ) : ℝ) ≤
      U ^ (5 / 8 + η) + 2 := by
    have hx₀_le : Real.sqrt ((M : ℝ) * t) * t ^ η ≤ U ^ (5 / 8 + η) := by
      have h1 : Real.sqrt ((M : ℝ) * t) ≤ U ^ (5 / 8 : ℝ) := by
        calc Real.sqrt ((M : ℝ) * t)
            ≤ Real.sqrt (U ^ (1 / 4 : ℝ) * U) :=
              Real.sqrt_le_sqrt (mul_le_mul hM_le (by linarith only [ht_hi, hU_pos])
                ht_pos.le (by positivity))
          _ = (U ^ (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]; congr 1
              nth_rw 2 [← Real.rpow_one U]
              rw [← Real.rpow_add hU_pos]; norm_num
          _ = U ^ (5 / 8 : ℝ) := by rw [← Real.rpow_mul hU_pos.le]; norm_num
      calc Real.sqrt ((M : ℝ) * t) * t ^ η ≤ U ^ (5 / 8 : ℝ) * U ^ η :=
            mul_le_mul h1 (Real.rpow_le_rpow ht_pos.le (by linarith only [ht_hi, hU_pos]) hη0.le)
              (by positivity) (by positivity)
        _ = U ^ (5 / 8 + η) := (Real.rpow_add hU_pos _ _).symm
    have hceil_le : (Nat.ceil (Real.sqrt ((M : ℝ) * t) * t ^ η) : ℝ) ≤ U ^ (5 / 8 + η) + 1 :=
      ((Nat.ceil_lt_add_one (by positivity)).le).trans (by linarith only [hx₀_le])
    have hM_58 : (M : ℝ) ≤ U ^ (5 / 8 + η) :=
      hM_le.trans (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith only [hη0]))
    rw [Nat.cast_max]
    exact max_le (by linarith only [hM_58]) (by linarith only [hceil_le])
  have hLsum_bd : ((∑ d ∈ Finset.Icc 1 M,
      max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))) : ℕ) : ℝ) ≤
      U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) := by
    rw [Nat.cast_sum]
    have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hpt_L : ∀ d ∈ Finset.Icc 1 M,
        ((max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))) : ℕ) : ℝ) ≤
          ((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) + 2 := fun d _ => by
      rw [Nat.cast_max, Nat.cast_one]
      have hc := (Nat.ceil_lt_add_one (a := (d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))
        (by positivity)).le
      refine max_le ?_ (by rw [div_mul_eq_mul_div]; linarith only [hc])
      have hnn : 0 ≤ ((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) := by positivity
      linarith only [hnn]
    have hsum_d : (∑ d ∈ Finset.Icc 1 M, (d : ℝ)) ≤ (M : ℝ) ^ 2 := by
      calc (∑ d ∈ Finset.Icc 1 M, (d : ℝ))
          ≤ ∑ _d ∈ Finset.Icc 1 M, (M : ℝ) :=
            Finset.sum_le_sum fun d hd => Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2
        _ = (M : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard, sq]
    have hM32 : (M : ℝ) ^ 2 / Real.sqrt (M : ℝ) ≤ U ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hMr_pos.le,
        ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hMr_pos]
      calc (M : ℝ) ^ (((2 : ℕ) : ℝ) + -(1 / 2 : ℝ))
          = (M : ℝ) ^ (3 / 2 : ℝ) := by push_cast; norm_num
        _ ≤ (U ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hMr_pos.le hM_le (by norm_num)
        _ = U ^ (3 / 8 : ℝ) := by rw [← Real.rpow_mul hU_pos.le]; norm_num
    calc (∑ d ∈ Finset.Icc 1 M,
            ((max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))) : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 M, (((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) + 2) :=
          Finset.sum_le_sum hpt_L
      _ = (∑ d ∈ Finset.Icc 1 M, (d : ℝ)) / Real.sqrt (M : ℝ) * t ^ (1 / 2 + η) + 2 * (M : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
            Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ((M : ℝ) ^ 2 / Real.sqrt (M : ℝ)) * U ^ (1 / 2 + η) + 2 * U ^ (1 / 4 : ℝ) := by
          refine add_le_add ?_ (by linarith only [hM_le])
          exact mul_le_mul (div_le_div_of_nonneg_right hsum_d (Real.sqrt_nonneg _))
            (Real.rpow_le_rpow ht_pos.le (by linarith only [ht_hi, hU_pos])
              (by linarith only [hη0]))
            (by positivity) (by positivity)
      _ ≤ U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) := by
          refine add_le_add ?_ le_rfl
          calc ((M : ℝ) ^ 2 / Real.sqrt (M : ℝ)) * U ^ (1 / 2 + η)
              ≤ U ^ (3 / 8 : ℝ) * U ^ (1 / 2 + η) :=
                mul_le_mul_of_nonneg_right hM32 (by positivity)
            _ = U ^ (7 / 8 + η) := by rw [← Real.rpow_add hU_pos]; congr 1; ring
  have hthr_le : E_pre * t ^ (-1 : ℝ) ≤ 1 / 10 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos (by norm_num)]
    linarith only [hU_E, ht_lo]
  have hbd0 := hpre w M moebiusReal (by rw [hw_re]; linarith only [hσ])
    (by rw [hw_re]; linarith only [hσ_hi]) (by rw [hw_im]; linarith only [hU_big, ht_lo]) hM1
    (by rw [hw_im]; exact hM_le_t) abs_moebiusReal_le_one
  dsimp only at hbd0
  have hLd_eq :
      (fun d : ℕ => max 1 (Nat.ceil ((d : ℝ) * |w.im| ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))) =
      (fun d : ℕ => max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))) := by
    funext d; rw [hw_im]
  rw [hLd_eq, hw_im, hw_def] at hbd0
  exact ⟨hX_bd, hLsum_bd, hthr_le, hbd0⟩

/-- **Pre-truncated `o(U)` total-work high-ordinate Möbius power-saving margin:**
for every `0 < η < 1 / 8`, there exist `B_mob > 0`, `E_pre > 0`, and `U₀ ≥ exp 100` such that
across `1 / 2 < σ ≤ 69993 / 80000`, `U ≥ U₀`, `M = ⌊U^{1/4}⌋₊`, and `[T₁, T₂] ⊂ (U/4, U/2)`:
1. all sub-horizon direct integers `2 ≤ n ≤ M` are annihilated identically before truncation,
2. both the direct length `X(t) ≤ U^{5/8 + η} + 2 = o(U)` and the **total dual work across all
   `1 ≤ d ≤ M`**, `∑_{d=1}^M L_dual(t, d) ≤ U^{7/8 + η} + 2 U^{1/4} = o(U)`, are strictly
   sublinear in `U`,
3. at any zero `ζ(w) = 0`, `‖convolvedGaussianAFECarrier ...‖ ≤ E_pre t⁻¹ ≤ 1 / 10` (with **no**
   factor of `M`), and
4. outside `badSet`, `E_pre t⁻¹ + 3 / 10 ≤ 2 / 5 ≤ ‖convolvedGaussianAFECarrier ...‖`. -/
theorem moebius_powerSaving_preTruncated_sublinear_gaussian_margin
    {η : ℝ} (hη0 : 0 < η) (hη_eighth : η < 1 / 8) :
    ∃ B_mob E_pre U₀ : ℝ, 0 < B_mob ∧ 0 < E_pre ∧ Real.exp 100 ≤ U₀ ∧
      ∀ {σ U T₁ T₂ : ℝ}, 1 / 2 < σ → σ ≤ 69993 / 80000 → U₀ ≤ U →
        U / 4 < T₁ → T₁ ≤ T₂ → T₂ < U / 2 →
        let M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
        let badSet : Set ℝ := {t ∈ Icc T₁ T₂ |
          (1 / 2 : ℝ) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
            dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖}
        MeasurableSet badSet ∧
        (volume badSet).toReal ≤
          4 * B_mob * (Real.log U + 2) ^ 5 * U ^ (1 - (σ - 1 / 2) / 5) ∧
        (∀ t ∈ Icc T₁ T₂,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let x₀ : ℝ := Real.sqrt ((M : ℝ) * t)
          let X : ℕ := max M (Nat.ceil (x₀ * t ^ η))
          let L_dual : ℕ → ℕ := fun d =>
            max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
          (X : ℝ) ≤ U ^ (5 / 8 + η) + 2 ∧
          ((∑ d ∈ Finset.Icc 1 M, L_dual d : ℕ) : ℝ) ≤
            U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) ∧
          E_pre * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
          (riemannZeta w = 0 →
            ‖convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w‖ ≤
              E_pre * t ^ (-1 : ℝ))) ∧
        (∀ t ∈ Icc T₁ T₂ \ badSet,
          let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
          let x₀ : ℝ := Real.sqrt ((M : ℝ) * t)
          let X : ℕ := max M (Nat.ceil (x₀ * t ^ η))
          let L_dual : ℕ → ℕ := fun d =>
            max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
          (2 / 5 : ℝ) ≤ ‖convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w‖ ∧
          E_pre * t ^ (-1 : ℝ) + 3 / 10 ≤
            ‖convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w‖) := by
  obtain ⟨B_mob, hB_pos, hmob⟩ := moebius_mollifier_powerSaving_highOrdinate_margin
  obtain ⟨E_pre, hE_pos, hpre⟩ :=
    exists_sublinear_preTruncated_gaussian_moebius_bound_on_right_strip
      hη0 (by linarith : η < 1 / 2) (1 : ℝ)
  set U₀ : ℝ := max (Real.exp 100) (40 * E_pre)
  refine ⟨B_mob, E_pre, U₀, hB_pos, hE_pos, le_max_left _ _,
    fun {σ U T₁ T₂} hσ hσ_hi hU hT₁ hT hT₂ => ?_⟩
  have hU_exp : Real.exp 100 ≤ U := (le_max_left _ _).trans hU
  have hU_E : 40 * E_pre ≤ U := (le_max_right _ _).trans hU
  obtain ⟨-, hmeas, hvol, _⟩ := hmob hσ (by linarith) hU_exp hT₁ hT hT₂
  set M : ℕ := ⌊U ^ (1 / 4 : ℝ)⌋₊
  have hU_big : (10000 : ℝ) ≤ U := by
    have he20 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have hp5 : (21 : ℝ) ^ 5 ≤ (Real.exp 20) ^ 5 := pow_le_pow_left₀ (by norm_num) he20 5
    rw [← Real.exp_nat_mul] at hp5
    have he100 : Real.exp ((5 : ℕ) * 20) ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    have h21 : (10000 : ℝ) ≤ (21 : ℝ) ^ 5 := by norm_num
    linarith only [hp5, he100, h21, hU_exp]
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ U ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hU_big]) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h1)
  have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith only [hU_big]) _)
  refine ⟨hmeas, hvol, fun t ht => ?_, fun t ht => ?_⟩
  · dsimp only
    obtain ⟨hX_bd, hLsum_bd, hthr_le, hbd_pre⟩ :=
      preTruncated_pointwise_bounds hη0 hσ hσ_hi hU_big hU_E hM1 hM_le
        (lt_of_lt_of_le hT₁ ht.1) (lt_of_le_of_lt ht.2 hT₂) hpre
    refine ⟨hX_bd, hLsum_bd, hthr_le, fun hζ => ?_⟩
    simpa only [hζ, mul_zero, zero_sub, norm_neg] using hbd_pre
  · obtain ⟨-, -, hthr_le, hbd_pre⟩ :=
      preTruncated_pointwise_bounds hη0 hσ hσ_hi hU_big hU_E hM1 hM_le
        (lt_of_lt_of_le hT₁ ht.1.1) (lt_of_le_of_lt ht.1.2 hT₂) hpre
    have hnot_bad : ¬ ((1 / 2 : ℝ) <
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) *
          dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖) := fun hgt =>
      ht.2 ⟨ht.1, hgt⟩
    dsimp only
    obtain ⟨qz, hqz_def⟩ : ∃ qz : ℂ,
        qz = dirichletSurgPoly M moebiusReal ((σ : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
    obtain ⟨car, hcar_def⟩ : ∃ car : ℂ,
        car = convolvedGaussianAFECarrier M moebiusReal
          (Real.sqrt ((M : ℝ) * t))
          (max M (Nat.ceil (Real.sqrt ((M : ℝ) * t) * t ^ η)))
          (fun d => max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ))))
          ((σ : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
    rw [← hqz_def, ← hcar_def] at hbd_pre
    rw [← hcar_def]
    have hmol_close : ‖qz - 1‖ ≤ 1 / 2 := by
      rw [hqz_def, mul_comm]; exact not_lt.mp hnot_bad
    have hmol_ge : (1 / 2 : ℝ) ≤ ‖qz‖ := by
      have h := norm_sub_norm_le (1 : ℂ) qz
      rw [norm_sub_rev, norm_one] at h
      linarith only [h, hmol_close]
    have hcarrier_ge : (2 / 5 : ℝ) ≤ ‖car‖ := by
      have h := norm_sub_norm_le qz car
      linarith only [h, hmol_ge, hbd_pre, hthr_le]
    exact ⟨hcarrier_ge, by linarith only [hthr_le, hcarrier_ge]⟩

/-! ### Part 3: Full-Direct-Collapse Dual-Triangle Duality and Antipodal Zero Forcing -/

/-- Un-multiplied reflected dual Möbius triangle on the right critical strip at over-horizon scale
`x₀ = |Im w|^{1 + η}` (`max 1 ⌊|Im w|^{η / 2}⌋₊ ≤ d ≤ max 2 ⌈|Im w|^{1 + 2η}⌉₊`, `0 ≤ m < d`). -/
def rightStripDualMobiusTriangle (η : ℝ) (w : ℂ) : ℂ :=
  let τ : ℝ := |w.im|
  let x₀ : ℝ := τ ^ (1 + η)
  let X : ℕ := max 2 (Nat.ceil (τ ^ (1 + 2 * η)))
  let D_low : ℕ := max 1 ⌊τ ^ (η / 2)⌋₊
  ∑ d ∈ Finset.Icc D_low X,
    (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
      ∑ m ∈ Finset.range d,
        ((m + 1 : ℕ) : ℂ) ^ (w - 1) *
          smoothAFEZetaDualCutoffGeneral w (1 / (((m + 1 : ℕ) : ℝ) * (x₀ / (d : ℝ))))

private lemma full_collapse_diff_algebra {qz c u₂ u₃ p t cut lo : ℂ}
    (hd : qz - c = u₂ - u₃ - p)
    (hc : c = cut - (lo + t)) :
    qz - (1 - t) = (cut - 1) + u₂ - u₃ - lo - p := by
  linear_combination hd + hc

private lemma exists_fullCollapse_low_divisors_sum_le
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) (B : ℝ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        ‖∑ d ∈ Finset.Ico 1 (max 1 ⌊|w.im| ^ (η / 2)⌋₊),
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑ m ∈ Finset.range d,
                smoothAFEZetaDualCoefficientGeneral w (|w.im| ^ (1 + η) / (d : ℝ)) m‖ ≤
          C₄ * |w.im| ^ (-B) := by
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : ℝ, B₀ = max 1 B := ⟨_, rfl⟩
  have hB_le : B ≤ B₀ := by rw [hB₀_def]; exact le_max_right 1 B
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = max 1 (Nat.ceil ((B₀ + 2) / η)) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr_η : B₀ + 2 ≤ (r : ℝ) * η := by
    have hcr : (B₀ + 2) / η ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hr_def]; exact Nat.cast_le.mpr (le_max_right 1 _))
    exact (div_le_iff₀ hη0).mp hcr
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 1).mpr h
  obtain ⟨S_p2, hSp2_def⟩ : ∃ S_p2 : ℝ,
      S_p2 = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := ⟨_, rfl⟩
  have hSp2_nn : 0 ≤ S_p2 := by rw [hSp2_def]; exact tsum_nonneg fun _ => by positivity
  obtain ⟨C₄, hC₄_def⟩ : ∃ C₄ : ℝ, C₄ = (2 : ℝ) ^ (2 * r) * K_dual * S_p2 + 1 := ⟨_, rfl⟩
  refine ⟨C₄, by rw [hC₄_def]; positivity, fun w hlo hhi him => ?_⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = |w.im| := ⟨_, rfl⟩
  rw [← hτ_def]
  have hτ1 : 1 ≤ τ := by rw [hτ_def]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = τ ^ (1 + η) := ⟨_, rfl⟩
  rw [← hx₀_def]
  have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.rpow_pos_of_pos hτ_pos _
  obtain ⟨D_low, hD_def⟩ : ∃ D_low : ℕ, D_low = max 1 ⌊τ ^ (η / 2)⌋₊ := ⟨_, rfl⟩
  rw [← hD_def]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ d ∈ Finset.Ico 1 D_low,
      ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑ m ∈ Finset.range d,
            smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ ≤
        C₄ * τ ^ (-B - 1) := by
    intro d hd
    obtain ⟨hd1, hd_lt⟩ := Finset.mem_Ico.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
    have hd_le_η2 : (d : ℝ) ≤ τ ^ (η / 2) := by
      have hlt_fl : d < ⌊τ ^ (η / 2)⌋₊ := by
        rcases le_or_gt ⌊τ ^ (η / 2)⌋₊ 1 with hfl1 | hfl1
        · have : D_low = 1 := by rw [hD_def]; exact max_eq_left hfl1
          omega
        · have : D_low = ⌊τ ^ (η / 2)⌋₊ := by rw [hD_def]; exact max_eq_right hfl1.le
          omega
      exact ((Nat.cast_lt.mpr hlt_fl).trans_le (Nat.floor_le (by positivity))).le
    have hxd_ge : τ ^ (1 + η / 2) ≤ x₀ / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      calc τ ^ (1 + η / 2) * (d : ℝ) ≤ τ ^ (1 + η / 2) * τ ^ (η / 2) :=
            mul_le_mul_of_nonneg_left hd_le_η2 (by positivity)
        _ = x₀ := by rw [hx₀_def, ← Real.rpow_add hτ_pos]; congr 1; ring
    have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
      exact mul_le_one₀ (abs_moebiusReal_le_one d) (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
    have hcoeff_d := (hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).1
    have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
      calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
        _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
    have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
    have hsum_m : (∑ m ∈ Finset.range d, ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤ S_p2 := by
      rw [hSp2_def]
      exact (Finset.sum_le_sum fun m _ =>
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.succ_pos m)) (by linarith)).trans
        (hsum_p2.sum_le_tsum (Finset.range d) fun _ _ => by positivity)
    have hscale_low : (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) ≤ τ ^ (-B - 1) := by
      calc (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))
          ≤ (τ ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge (by linarith)) (by positivity)
        _ = τ ^ (-(r : ℝ) * η) := by
            rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]; congr 1; ring
        _ ≤ τ ^ (-B - 1) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    rw [norm_mul]
    calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ *
            ‖∑ m ∈ Finset.range d, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖
        ≤ 1 * ∑ m ∈ Finset.range d, ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ :=
          mul_le_mul hcd_le (norm_sum_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
            ∑ m ∈ Finset.range d, ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
          rw [one_mul, Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => by
            have hcm := hcoeff_d m; rw [← hτ_def] at hcm
            simpa only [Nat.cast_add, Nat.cast_one] using hcm
      _ ≤ K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
            ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ))) * S_p2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1τ_le (by positivity))
            hsum_m (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
            ((x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by ring
      _ ≤ C₄ * τ ^ (-B - 1) := by
          have h1 : (2 : ℝ) ^ (2 * r) * K_dual * S_p2 ≤ C₄ := by rw [hC₄_def]; linarith
          exact mul_le_mul h1 hscale_low (by positivity) (by rw [hC₄_def]; positivity)
  have hcard_low : ((Finset.Ico 1 D_low).card : ℝ) ≤ τ := by
    rw [Nat.card_Ico]
    rcases le_or_gt ⌊τ ^ (η / 2)⌋₊ 1 with hfl1 | hfl1
    · have : D_low = 1 := by rw [hD_def]; exact max_eq_left hfl1
      rw [this, Nat.sub_self, Nat.cast_zero]; linarith
    · have : D_low = ⌊τ ^ (η / 2)⌋₊ := by rw [hD_def]; exact max_eq_right hfl1.le
      rw [this]
      exact (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans ((Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith : η / 2 ≤ 1)).trans_eq (Real.rpow_one τ)))
  calc (∑ d ∈ Finset.Ico 1 D_low, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑ m ∈ Finset.range d, _‖)
      ≤ ∑ _d ∈ Finset.Ico 1 D_low, (C₄ * τ ^ (-B - 1)) := Finset.sum_le_sum hpt
    _ = C₄ * (((Finset.Ico 1 D_low).card : ℝ) * τ ^ (-B - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C₄ * τ ^ (-B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by rw [hC₄_def]; positivity)
        calc ((Finset.Ico 1 D_low).card : ℝ) * τ ^ (-B - 1)
            ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hcard_low (by positivity)
          _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring

/-- **Full-direct-collapse dual-triangle duality across `1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`:**
at over-horizon scale `x₀ = |Im w|^{1 + η}` and full direct horizon `M = X = max 2 ⌈|Im w|^{1 + 2η}⌉₊`,
every finite direct mode `2 ≤ n ≤ X` vanishes identically, `Φ(1 / x₀) = 1 + O(|Im w|^{-B})`, and
all low divisors `1 ≤ d < max 1 ⌊|Im w|^{η / 2}⌋₊` vanish rapidly, concentrating
`Q_{X,μ}(w) ζ(w)` onto `1 - zetaChi w * rightStripDualMobiusTriangle η w` within `E |Im w|^{-B}`
for every `B : ℝ`. -/
theorem exists_fullDirectCollapse_dualTriangle_duality_on_right_strip
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        let X : ℕ := max 2 (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖dirichletSurgPoly X moebiusReal w * riemannZeta w -
            (1 - zetaChi w * rightStripDualMobiusTriangle η w)‖ ≤
          E * |w.im| ^ (-B) := by
  obtain ⟨B₀, hB₀_def⟩ : ∃ B₀ : ℝ, B₀ = max 1 B := ⟨_, rfl⟩
  have hB_le : B ≤ B₀ := by rw [hB₀_def]; exact le_max_right 1 B
  have hB₀_pos : 0 < B₀ := by rw [hB₀_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = max 2 (Nat.ceil ((B₀ + 4) / η)) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hA_def]; exact le_max_left _ _
  have hA_η : B₀ + 4 ≤ (A : ℝ) * η := by
    have hcA : (B₀ + 4) / η ≤ (A : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hA_def]; exact Nat.cast_le.mpr (le_max_right 2 _))
    exact (div_le_iff₀ hη0).mp hcA
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = max 1 (Nat.ceil ((B₀ + 4) / η)) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr_η : B₀ + 4 ≤ (r : ℝ) * η := by
    have hcr : (B₀ + 4) / η ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hr_def]; exact Nat.cast_le.mpr (le_max_right 1 _))
    exact (div_le_iff₀ hη0).mp hcr
  obtain ⟨K_cut, hK_cut0, hK_cut⟩ := exists_norm_smoothAFECutoff_sub_one_le_rpow hB₀_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_convolved_direct_tail_term_le hA2
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_convolved_dual_tail_term_le hr1
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_fullCollapse_low_divisors_sum_le hη0 hη_half B
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_convolved_pole_sum_le (B₀ + 4)
  refine ⟨(K_cut + 1) + 3 * C₁ + 3 * C₂ + C₄ + 3 * C₃, by positivity,
    fun w hlo hhi him => ?_⟩
  dsimp only
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = |w.im| := ⟨_, rfl⟩
  have hτ1 : 1 ≤ τ := by rw [hτ_def]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = τ ^ (1 + η) := ⟨_, rfl⟩
  have hx₀_pos : 0 < x₀ := by rw [hx₀_def]; exact Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := by rw [hx₀_def]; exact Real.one_le_rpow hτ1 (by linarith)
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = max 2 (Nat.ceil (τ ^ (1 + 2 * η))) := ⟨_, rfl⟩
  rw [← hτ_def, ← hX_def]
  have hX1 : 1 ≤ X := by rw [hX_def]; exact (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) := by
    rw [hX_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hX_le : (X : ℝ) ≤ 3 * τ ^ (2 : ℝ) := by
    have h1 : τ ^ (1 + 2 * η) ≤ τ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have h2 : (1 : ℝ) ≤ τ ^ (2 : ℝ) := Real.one_le_rpow hτ1 (by norm_num)
    have hc : (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) ≤ τ ^ (1 + 2 * η) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (X : ℝ) = max (2 : ℝ) (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) := by
      rw [hX_def]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith only [h2]) (by linarith only [h1, h2, hc])
  obtain ⟨D_low, hD_def⟩ : ∃ D_low : ℕ, D_low = max 1 ⌊τ ^ (η / 2)⌋₊ := ⟨_, rfl⟩
  have hDX : D_low ≤ X := by
    rw [hD_def]
    have hfl : (⌊τ ^ (η / 2)⌋₊ : ℝ) ≤ τ ^ (1 + 2 * η) :=
      (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith))
    have hX2_le : Nat.ceil (τ ^ (1 + 2 * η)) ≤ X := by rw [hX_def]; exact le_max_right 2 _
    exact max_le hX1 ((Nat.cast_le.mp (hfl.trans (Nat.le_ceil _))).trans hX2_le)
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hdecomp := convolvedGaussianAFECarrier_error_decomp X moebiusReal hx₀_pos X (fun d => d) hw0 hw1
  have hsplit_Icc : Finset.Icc 1 X = Finset.Ico 1 D_low ∪ Finset.Icc D_low X := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj_Icc : Disjoint (Finset.Ico 1 D_low) (Finset.Icc D_low X) := by
    rw [Finset.disjoint_left]
    intro d h1 h2; have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have htri_hi_eq :
      (∑ d ∈ Finset.Icc D_low X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑ m ∈ Finset.range d, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m) =
      zetaChi w * rightStripDualMobiusTriangle η w := by
    unfold rightStripDualMobiusTriangle; dsimp only
    rw [← hτ_def, ← hx₀_def, ← hX_def, ← hD_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold smoothAFEZetaDualCoefficientGeneral
    push_cast; ring
  have hcarrier_eq :
      convolvedGaussianAFECarrier X moebiusReal x₀ X (fun d => d) w =
        smoothAFECutoff (1 / x₀) -
          ((∑ d ∈ Finset.Ico 1 D_low,
              (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
                ∑ m ∈ Finset.range d,
                  smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m) +
            zetaChi w * rightStripDualMobiusTriangle η w) := by
    unfold convolvedGaussianAFECarrier
    rw [convolvedGaussianDirectSum_fullMoebius_eq hX1 x₀ w,
      hsplit_Icc, Finset.sum_union hdisj_Icc, htri_hi_eq]
  rw [full_collapse_diff_algebra hdecomp hcarrier_eq]
  have hcardX : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hb_cut : ‖smoothAFECutoff (1 / x₀) - 1‖ ≤ (K_cut + 1) * τ ^ (-B) := by
    have hηB₀ : 0 ≤ η * B₀ := mul_nonneg hη0.le hB₀_pos.le
    calc ‖smoothAFECutoff (1 / x₀) - 1‖
        ≤ K_cut * (1 / x₀) ^ B₀ := hK_cut (one_div_pos.mpr hx₀_pos)
      _ = K_cut * τ ^ (-(1 + η) * B₀) := by
          rw [one_div, Real.inv_rpow hx₀_pos.le, ← Real.rpow_neg hx₀_pos.le, hx₀_def,
            ← Real.rpow_mul hτ_pos.le]; congr 2; ring
      _ ≤ (K_cut + 1) * τ ^ (-B) := by
          refine mul_le_mul (by linarith only [])
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity) (by positivity)
  have hb_dir : ‖∑ d ∈ Finset.Icc 1 X,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
      (3 * C₁) * τ ^ (-B) := by
    have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - 2) := by
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
          ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) := by
            rw [hx₀_def]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg) (by positivity)
        _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
            rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
        _ ≤ τ ^ (-B - 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
            have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
            have hle1 : (1 + 2 * η) * (1 - w.re) ≤ 1 := by
              calc (1 + 2 * η) * (1 - w.re) ≤ 2 * (1 / 2) :=
                    mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_two
                _ = 1 := by norm_num
            linarith
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 X, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 X, (C₁ * τ ^ (-B - 2)) :=
          Finset.sum_le_sum fun d hd => by
            obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.mp hd
            exact (hC₁ w x₀ X d (moebiusReal d) hw0 hw1 hx₀_pos hd1 hdX (abs_moebiusReal_le_one d)).trans
              (mul_le_mul_of_nonneg_left hX_pow hC₁_pos.le)
      _ = C₁ * ((X : ℝ) * τ ^ (-B - 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcardX]; ring
      _ ≤ (3 * C₁) * τ ^ (-B) := by
          have hmul : (X : ℝ) * τ ^ (-B - 2) ≤ 3 * τ ^ (-B) := by
            calc (X : ℝ) * τ ^ (-B - 2) ≤ (3 * τ ^ (2 : ℝ)) * τ ^ (-B - 2) :=
                  mul_le_mul_of_nonneg_right hX_le (by positivity)
              _ = 3 * (τ ^ (2 : ℝ) * τ ^ (-B - 2)) := by ring
              _ = 3 * τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 2; ring
          calc C₁ * ((X : ℝ) * τ ^ (-B - 2)) ≤ C₁ * (3 * τ ^ (-B)) :=
                mul_le_mul_of_nonneg_left hmul hC₁_pos.le
            _ = (3 * C₁) * τ ^ (-B) := by ring
  have hb_dual : ‖∑ d ∈ Finset.Icc 1 X,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)‖ ≤
      (3 * C₂) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 X, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 X, (C₂ * τ ^ (-B - 2)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have h0 := hC₂ w x₀ d d (moebiusReal d) hlo hhi (by rw [← hτ_def]; exact hτ1)
            hx₀_pos hd1 hd1 (abs_moebiusReal_le_one d)
          rw [← hτ_def] at h0
          refine h0.trans (mul_le_mul_of_nonneg_left ?_ hC₂_pos.le)
          have hd1_eq : (d : ℝ) ^ (2 * (r : ℝ) - w.re) * (d : ℝ) ^ (w.re - 2 * (r : ℝ)) = 1 := by
            rw [← Real.rpow_add hd_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
          calc (d : ℝ) ^ (2 * (r : ℝ) - w.re) * x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                (d : ℝ) ^ (w.re - 2 * (r : ℝ))
              = ((d : ℝ) ^ (2 * (r : ℝ) - w.re) * (d : ℝ) ^ (w.re - 2 * (r : ℝ))) *
                  (x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by ring
            _ = τ ^ (-2 * ((r : ℝ) * η)) := by
                rw [hd1_eq, one_mul, hx₀_def, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
                congr 1; ring
            _ ≤ τ ^ (-B - 2) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      _ = C₂ * ((X : ℝ) * τ ^ (-B - 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcardX]; ring
      _ ≤ (3 * C₂) * τ ^ (-B) := by
          have hmul : (X : ℝ) * τ ^ (-B - 2) ≤ 3 * τ ^ (-B) := by
            calc (X : ℝ) * τ ^ (-B - 2) ≤ (3 * τ ^ (2 : ℝ)) * τ ^ (-B - 2) :=
                  mul_le_mul_of_nonneg_right hX_le (by positivity)
              _ = 3 * (τ ^ (2 : ℝ) * τ ^ (-B - 2)) := by ring
              _ = 3 * τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 2; ring
          calc C₂ * ((X : ℝ) * τ ^ (-B - 2)) ≤ C₂ * (3 * τ ^ (-B)) :=
                mul_le_mul_of_nonneg_left hmul hC₂_pos.le
            _ = (3 * C₂) * τ ^ (-B) := by ring
  have hb_low : ‖∑ d ∈ Finset.Ico 1 D_low,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑ m ∈ Finset.range d,
          smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ ≤ C₄ * τ ^ (-B) := by
    have hl := hC₄ w hlo hhi him
    rwa [← hτ_def, ← hx₀_def, ← hD_def] at hl
  have hb_pole : ‖(∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
      smoothAFEZetaShiftedPoleResidue w x₀‖ ≤ (3 * C₃) * τ ^ (-B) := by
    have hp := hC₃ w X moebiusReal x₀ hlo hw1 him hx₀_ge1 abs_moebiusReal_le_one
    rw [← hτ_def] at hp
    have hx₀_le2 : x₀ ≤ τ ^ (2 : ℝ) := by
      rw [hx₀_def]; exact Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    calc ‖(∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
            smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ C₃ * ((X : ℝ) * x₀ * τ ^ (-(B₀ + 4))) := hp
      _ ≤ C₃ * ((3 * τ ^ (2 : ℝ)) * τ ^ (2 : ℝ) * τ ^ (-(B₀ + 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hX_le hx₀_le2 hx₀_pos.le (by positivity)) (by positivity)) hC₃_pos.le
      _ = (3 * C₃) * τ ^ (-B₀) := by
          have : τ ^ (2 : ℝ) * (τ ^ (2 : ℝ) * τ ^ (-(B₀ + 4))) = τ ^ (-B₀) := by
            rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; ring
          calc C₃ * ((3 * τ ^ (2 : ℝ)) * τ ^ (2 : ℝ) * τ ^ (-(B₀ + 4)))
              = (3 * C₃) * (τ ^ (2 : ℝ) * (τ ^ (2 : ℝ) * τ ^ (-(B₀ + 4)))) := by ring
            _ = (3 * C₃) * τ ^ (-B₀) := by rw [this]
      _ ≤ (3 * C₃) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith))
            (by positivity)
  rw [add_mul, add_mul, add_mul, add_mul]
  exact norm_add_sub_sub_sub_le_of_bounds hb_cut hb_dir hb_dual hb_low hb_pole

/-- **Antipodal dual-triangle lower bound at right-strip zeros:**
for every `0 < η < 1 / 2`, there exists `T₀ > 184` such that at every zero `ζ(w) = 0` on
`1 / 2 < Re w ≤ 69993 / 80000` with `T₀ ≤ |Im w|`, contraction of `‖zetaChi w‖` forces
`‖rightStripDualMobiusTriangle η w‖ ≥ (1 / 2) (|Im w| / 7)^{Re w - 1 / 2} > 1 / 2`. -/
theorem dualMobiusTriangle_forced_above_antipodal_amplification_of_zeta_eq_zero
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ T₀ : ℝ, 184 < T₀ ∧
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → T₀ ≤ |w.im| →
        riemannZeta w = 0 →
        (1 / 2 : ℝ) * (|w.im| / 7) ^ (w.re - 1 / 2) ≤
          ‖rightStripDualMobiusTriangle η w‖ ∧
        (1 / 2 : ℝ) < ‖rightStripDualMobiusTriangle η w‖ := by
  obtain ⟨E, -, hdu⟩ :=
    exists_fullDirectCollapse_dualTriangle_duality_on_right_strip hη0 hη_half (1 : ℝ)
  set T₀ : ℝ := max 185 (2 * E)
  refine ⟨T₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun w hlo hhi hT₀ hζ => ?_⟩
  have him : 184 < |w.im| := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hT₀
  have h2E : 2 * E ≤ |w.im| := (le_max_right _ _).trans hT₀
  have hbd := hdu w hlo.le (by linarith) him
  dsimp only at hbd
  rw [hζ, mul_zero, zero_sub, norm_neg] at hbd
  have herr_half : E * |w.im| ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) two_pos]
    linarith
  have hprod_ge : (1 / 2 : ℝ) ≤ ‖zetaChi w * rightStripDualMobiusTriangle η w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (zetaChi w * rightStripDualMobiusTriangle η w)
    rw [norm_one] at htri
    linarith
  rw [norm_mul] at hprod_ge
  set s : ℂ := 1 - conj w
  have hs0 : 0 < s.re := by
    simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  have hs_half : s.re < 1 / 2 := by
    simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  have hs_im : |s.im| = |w.im| := by
    simp only [s, Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  have h1cs : 1 - conj s = w := by
    simp only [s, map_sub, map_one, Complex.conj_conj, sub_sub_cancel]
  have hs_re : s.re = 1 - w.re := by
    simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]
  obtain ⟨-, hchi_le, -, -⟩ :=
    norm_zetaChi_reflected_le_rpow_above_oneHundredEightyFour hs0 hs_half
      (by rw [hs_im]; exact him)
  rw [h1cs, hs_im, hs_re, show 1 / 2 - (1 - w.re) = w.re - 1 / 2 by ring] at hchi_le
  have hrp_gt1 : 1 < (|w.im| / 7) ^ (w.re - 1 / 2) :=
    Real.one_lt_rpow (by linarith) (by linarith)
  have hmul_ge : (1 / 2 : ℝ) ≤
      (|w.im| / 7) ^ (-(w.re - 1 / 2)) * ‖rightStripDualMobiusTriangle η w‖ :=
    hprod_ge.trans (mul_le_mul_of_nonneg_right hchi_le (norm_nonneg _))
  have hamp : (1 / 2 : ℝ) * (|w.im| / 7) ^ (w.re - 1 / 2) ≤
      ‖rightStripDualMobiusTriangle η w‖ := by
    have hpos : 0 < (|w.im| / 7) ^ (w.re - 1 / 2) := by linarith
    have hm := mul_le_mul_of_nonneg_right hmul_ge hpos.le
    have hcancel : (|w.im| / 7) ^ (-(w.re - 1 / 2)) * ‖rightStripDualMobiusTriangle η w‖ *
        (|w.im| / 7) ^ (w.re - 1 / 2) = ‖rightStripDualMobiusTriangle η w‖ := by
      calc (|w.im| / 7) ^ (-(w.re - 1 / 2)) * ‖rightStripDualMobiusTriangle η w‖ *
            (|w.im| / 7) ^ (w.re - 1 / 2)
          = ((|w.im| / 7) ^ (-(w.re - 1 / 2)) * (|w.im| / 7) ^ (w.re - 1 / 2)) *
              ‖rightStripDualMobiusTriangle η w‖ := by ring
        _ = ‖rightStripDualMobiusTriangle η w‖ := by
            rw [← Real.rpow_add (by linarith : 0 < |w.im| / 7), neg_add_cancel,
              Real.rpow_zero, one_mul]
    rwa [hcancel] at hm
  have hlt_half : (1 / 2 : ℝ) < (1 / 2 : ℝ) * (|w.im| / 7) ^ (w.re - 1 / 2) := by linarith
  exact ⟨hamp, hlt_half.trans_le hamp⟩

#print axioms exists_norm_zetaChi_rightStrip_le
#print axioms smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip
#print axioms exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
#print axioms smoothAFEZetaShiftedPoleResidue_div_scale
#print axioms exists_sublinear_preTruncated_gaussian_moebius_bound_on_right_strip
#print axioms moebius_powerSaving_preTruncated_sublinear_gaussian_margin
#print axioms exists_fullDirectCollapse_dualTriangle_duality_on_right_strip
#print axioms dualMobiusTriangle_forced_above_antipodal_amplification_of_zeta_eq_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
