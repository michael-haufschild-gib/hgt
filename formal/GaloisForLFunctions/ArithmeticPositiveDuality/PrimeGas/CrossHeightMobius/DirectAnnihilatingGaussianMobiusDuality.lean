import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius.SublinearGaussianMobiusAndStage3Equivalence
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SmoothReflectedMobiusVaughanTypeIAnnihilation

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
    (h_half : 1 / 2 ≤ σ_max) (h_lt1 : σ_max < 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ σ_max → ‖zetaChi z‖ ≤ C₀ := by
  set K_box : Set ℂ := Icc (1 / 2 : ℝ) σ_max ×ℂ Icc (-184 : ℝ) 184
  have hK_comp : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
  have hχ_cont : ContinuousOn zetaChi K_box := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    refine (zetaChi_analyticAt ?_).continuousAt.continuousWithinAt
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp; linarith [hz.1.2]
  obtain ⟨M_box, hM_box⟩ := hK_comp.exists_bound_of_continuousOn hχ_cont
  refine ⟨max M_box 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hlo hhi => ?_⟩
  rcases le_or_gt |z.im| 184 with him_le | him_gt
  · have hmem : z ∈ K_box := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hlo, hhi⟩, abs_le.mp him_le⟩
    exact (hM_box z hmem).trans (le_max_left _ _)
  · rcases lt_or_eq_of_le hlo with hgt_half | heq_half
    · set s : ℂ := 1 - conj z
      have hs0 : 0 < s.re := by simp [s]; linarith
      have hs_half : s.re < 1 / 2 := by simp [s]; linarith
      have hs_im : |s.im| = |z.im| := by simp [s]
      have h1cs : 1 - conj s = z := by simp [s]
      obtain ⟨-, -, -, hlt1⟩ :=
        norm_zetaChi_reflected_le_rpow_above_oneHundredEightyFour hs0 hs_half
          (by rw [hs_im]; exact him_gt)
      rw [h1cs] at hlt1
      exact hlt1.le.trans (le_max_right _ _)
    · have hz_re : z.re = 1 / 2 := heq_half.symm
      have hconj_half : (1 - z) / 2 = conj (z / 2) := by
        apply Complex.ext <;> simp [hz_re] <;> ring
      have hΓ_ne : Complex.Gamma (z / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp [hz_re])
      have hnorm1 : ‖zetaChi z‖ = 1 := by
        rw [norm_zetaChi_eq, hz_re, sub_self, Real.rpow_zero, one_mul,
          hconj_half, Complex.Gamma_conj, Complex.norm_conj,
          div_self (norm_ne_zero_iff.mpr hΓ_ne)]
      rw [hnorm1]
      exact le_max_right _ _

private lemma exists_norm_zetaChi_deep_even_rightStrip_le {σ_max : ℝ}
    (h_half : 1 / 2 ≤ σ_max) (h_lt1 : σ_max < 1) (r : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (w : ℂ) (v : ℝ), 1 / 2 ≤ w.re → w.re ≤ σ_max →
      ‖zetaChi (w + (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
        C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_zetaChi_rightStrip_le h_half h_lt1
  set K_lin : ℝ := ((2 * r + 1 : ℕ) : ℝ) ^ (2 * r)
  set K_pi : ℝ := (1 / (4 * Real.pi ^ 2)) ^ r
  refine ⟨K_pi * K_lin * C₀ + 1, by positivity, fun w v hlo hhi => ?_⟩
  set z : ℂ := w + (v : ℂ) * I
  have hz_re : z.re = w.re := by simp [z]
  have hz_im : z.im = w.im + v := by simp [z]
  have hz0 : 0 < z.re := by linarith
  have hz1 : z.re < 1 := by linarith
  have hshift : w + (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * I) = z - ((2 * r : ℕ) : ℂ) := by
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
      have hM1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * r)
      nlinarith [abs_nonneg w.im, abs_nonneg v, mul_nonneg (abs_nonneg w.im) (abs_nonneg v)]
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
        nlinarith

/-- **Deep negative-line contour shift for `smoothAFEZetaDualCoefficientGeneral` across the right
critical strip `1 / 2 ≤ Re w < 1`:** for every `r ≥ 1`, `x > 0`, `1 / 2 ≤ Re w < 1`, and `n : ℕ`,
`smoothAFEZetaReflectedTerm w x n` shifts from `Re u = -1` to `Re u = -2r` without residues. -/
theorem smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip
    {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x)
    {w : ℂ} (hlo : 1 / 2 ≤ w.re) (hhi : w.re < 1) (n : ℕ) :
    smoothAFEZetaDualCoefficientGeneral w x n =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n
          (((-2 * (r : ℝ) : ℝ) : ℂ) + (v : ℂ) * I) := by
  have hw0 : 0 < w.re := by linarith
  set c : ℝ := -2 * (r : ℝ)
  have hcd : c ≤ -1 := by
    dsimp only [c]; have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr; linarith
  have hc_ne : c ≠ 0 := by linarith
  have heq_m1 : smoothAFEZetaDualCoefficientGeneral w x n =
      (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n (((-1 : ℝ) : ℂ) + (v : ℂ) * I) := by
    unfold smoothAFEZetaDualCoefficientGeneral smoothAFEZetaDualCutoffGeneral
    rw [Complex.real_smul, show (((-1 : ℝ) : ℂ)) = (-1 : ℂ) by norm_num]
    calc (zetaChi w * (n + 1 : ℂ) ^ (w - 1)) *
          ((((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ∫ v : ℝ, smoothAFEDualRatioIntegrand w (1 / ((n + 1 : ℝ) * x)) ((-1 : ℂ) + (v : ℂ) * I))
        = (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ((zetaChi w * (n + 1 : ℂ) ^ (w - 1)) *
              ∫ v : ℝ, smoothAFEDualRatioIntegrand w (1 / ((n + 1 : ℝ) * x)) ((-1 : ℂ) + (v : ℂ) * I)) := by ring
      _ = (((1 / (2 * Real.pi) : ℝ) : ℂ)) *
            ∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((-1 : ℂ) + (v : ℂ) * I) := by
          rw [integral_smoothAFEZetaReflectedTerm_general_left_one_eq hx hw0 hhi]
  rw [heq_m1]
  congr 1
  set G : ℂ → ℂ := smoothAFEZetaReflectedTerm w x n
  have hG_eq : G = fun u =>
      zetaChi (w + u) * (n + 1 : ℂ) ^ (w + u - 1) * (x : ℂ) ^ u * smoothAFEGaussianKernel u := by
    funext u; exact smoothAFEZetaReflectedTerm_eq_cpow w x n u
  have hdiff : DifferentiableOn ℂ G (GaloisForLFunctions.HTGeometry.verticalStrip c (-1)) := by
    intro u hu
    rw [GaloisForLFunctions.HTGeometry.mem_verticalStrip] at hu
    have hu_ne0 : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
    haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
    have hn_ne0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    letI : NeZero (n + 1 : ℂ) := ⟨hn_ne0⟩
    have hG_re : 0 < (1 - (w + u)).re := by simp; linarith [hu.2]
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
      exact ((differentiable_exp.comp (differentiable_pow 2)).differentiableAt).div
        differentiableAt_id hu_ne0
    rw [hG_eq]
    exact (((hd_chi.mul hd_n).mul hd_x).mul hd_ker).differentiableWithinAt
  obtain ⟨C₁, -, hC₁⟩ := exists_norm_zetaChi_deep_even_rightStrip_le hlo hhi r
  have hc_int : Integrable (fun v : ℝ => G ((c : ℂ) + (v : ℂ) * I)) := by
    set D_c : ℝ := C₁ * (1 + |w.im|) ^ (2 * r) *
      (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c * (Real.exp (c ^ 2) / |c|)
    refine Integrable.mono'
      ((integrable_shifted_pow_mul_exp_neg_sq 1 (2 * r)).const_mul D_c) ?_ ?_
    · haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
      have hn_ne0 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      letI : NeZero (n + 1 : ℂ) := ⟨hn_ne0⟩
      let u : ℝ → ℂ := fun v => (c : ℂ) + (v : ℂ) * I
      have hu : Continuous u := by dsimp only [u]; fun_prop
      have hchi : Continuous (fun v : ℝ => zetaChi (w + u v)) := by
        rw [continuous_iff_continuousAt]; intro v
        refine (zetaChi_analyticAt ?_).continuousAt.comp (by dsimp only [u]; fun_prop)
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        dsimp only [u]; simp; linarith
      have hker : Continuous (fun v : ℝ => smoothAFEGaussianKernel (u v)) := by
        unfold smoothAFEGaussianKernel
        exact (Complex.continuous_exp.comp (hu.pow 2)).div hu fun v h0u => by
          have := congrArg Complex.re h0u; dsimp only [u] at this; simp at this; exact hc_ne this
      have hcont : Continuous (fun v : ℝ => G ((c : ℂ) + (v : ℂ) * I)) := by
        rw [hG_eq]
        exact (((hchi.mul ((continuous_const_cpow (n + 1 : ℂ)).comp (by fun_prop))).mul
          ((continuous_const_cpow (x : ℂ)).comp hu)).mul hker)
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
      have hchi_v := hC₁ w v hlo le_rfl
      have hker_v := norm_smoothAFEGaussianKernel_vertical_le_of_ne (σ := c) hc_ne v
      rw [hG_eq]
      dsimp only
      rw [norm_mul, norm_mul, norm_mul,
        show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_n : (w + ((c : ℂ) + (v : ℂ) * I) - 1).re = w.re + c - 1 := by simp
      have hre_x : (((c : ℂ) + (v : ℂ) * I).re) = c := by simp
      rw [hre_n, hre_x]
      calc ‖zetaChi (w + ((c : ℂ) + (v : ℂ) * I))‖ *
            (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c *
            ‖smoothAFEGaussianKernel ((c : ℂ) + (v : ℂ) * I)‖
          ≤ (C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) *
              (n + 1 : ℝ) ^ (w.re + c - 1) * x ^ c *
              ((Real.exp (c ^ 2) / |c|) * Real.exp (-(v ^ 2))) := by gcongr
        _ = D_c * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by dsimp only [D_c]; ring
  have hd_int : Integrable (fun v : ℝ => G (((-1 : ℝ) : ℂ) + (v : ℂ) * I)) := by
    simpa [G] using smoothAFEZetaReflectedTerm_general_left_one_integrable hx hw0 hhi n
  obtain ⟨T₀_s, N_s, C_s, hCs_pos, hchi_strip⟩ :=
    hasStripPolyGrowthOffReal_zetaChi (w.re + c) (w.re - 1)
  have hhoriz_shift : ∀ ε : ℝ, |ε| = 1 →
      Tendsto (fun T : ℝ => ∫ u : ℝ in c..(-1 : ℝ), G ((u : ℂ) + ((ε * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro ε hε
    set X_bd : ℝ := max (x ^ c) (x ^ (-1 : ℝ))
    set K_sh : ℝ := C_s * X_bd * Real.exp (c ^ 2)
    refine GaloisForLFunctions.HTGeometry.tendsto_intervalIntegral_of_tendsto_bound
      (M := fun T => K_sh * (((1 + |w.im|) + T) ^ N_s * Real.exp (-(T ^ (2 : ℕ)))))
      (hgt := fun T => ε * T) ?_
      (by simpa using (tendsto_shifted_pow_mul_exp_neg_sq (1 + |w.im|) N_s).const_mul K_sh)
    filter_upwards [eventually_ge_atTop (max 1 (|T₀_s| + |w.im| + 2))] with T hT u hu
    rw [Set.uIoc_of_le hcd] at hu
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hT_big : |T₀_s| + |w.im| + 2 ≤ T := (le_max_right _ _).trans hT
    have habsv : |ε * T| = T := by rw [abs_mul, hε, one_mul, abs_of_pos (zero_lt_one.trans_le hT1)]
    set z : ℂ := (u : ℂ) + ((ε * T : ℝ) : ℂ) * I
    have hsw_re1 : w.re + c ≤ (w + z).re := by simp [z]; linarith [hu.1.le]
    have hsw_re2 : (w + z).re ≤ w.re - 1 := by simp [z]; linarith [hu.2]
    have hsw_im_ge : T₀_s ≤ |(w + z).im| := by
      rw [Complex.add_im, show z.im = ε * T by simp [z]]
      have htri : |ε * T| - |w.im| ≤ |w.im + ε * T| := by
        have h := abs_sub_abs_le_abs_sub (ε * T) (-w.im)
        simpa [abs_neg, sub_neg_eq_add, add_comm] using h
      linarith [le_abs_self T₀_s]
    have hsw_im_le : 1 + |(w + z).im| ≤ (1 + |w.im|) + T := by
      calc 1 + |(w + z).im|
          = 1 + |w.im + ε * T| := by rw [Complex.add_im, show z.im = ε * T by simp [z]]
        _ ≤ 1 + (|w.im| + |ε * T|) := by linarith [abs_add_le w.im (ε * T)]
        _ = (1 + |w.im|) + T := by rw [habsv]; ring
    have hchi_bd : ‖zetaChi (w + z)‖ ≤ C_s * ((1 + |w.im|) + T) ^ N_s :=
      (hchi_strip (w + z) hsw_re1 hsw_re2 hsw_im_ge).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsw_im_le N_s) hCs_pos)
    have hn_le1 : ‖(n + 1 : ℂ) ^ (w + z - 1)‖ ≤ 1 := by
      have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos n)
        (by simp [z]; linarith [hu.2])
    have hx_le : ‖(x : ℂ) ^ z‖ ≤ X_bd := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show z.re = u by simp [z]]
      rcases le_total 1 x with h1x | h1x
      · exact (Real.rpow_le_rpow_of_exponent_le h1x hu.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx h1x hu.1.le).trans (le_max_left _ _)
    have hker_le : ‖smoothAFEGaussianKernel z‖ ≤ Real.exp (c ^ 2) * Real.exp (-(T ^ (2 : ℕ))) := by
      rw [smoothAFEGaussianKernel, norm_div, Complex.norm_exp]
      have hz_re_sq : (z ^ 2).re = u ^ 2 - T ^ (2 : ℕ) := by
        dsimp only [z]
        simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have hε2 : ε * ε = 1 := by have := sq_abs ε; rw [hε] at this; nlinarith
        nlinarith
      have hu2 : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1.le, hu.2]
      have hznorm1 : 1 ≤ ‖z‖ := by
        calc (1 : ℝ) ≤ T := hT1
          _ = |z.im| := by simp [z, habsv]
          _ ≤ ‖z‖ := Complex.abs_im_le_norm z
      rw [hz_re_sq]
      exact (div_le_self (Real.exp_nonneg _) hznorm1).trans
        (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
    rw [hG_eq]
    dsimp only [K_sh]
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖zetaChi (w + z)‖ * ‖(n + 1 : ℂ) ^ (w + z - 1)‖ * ‖(x : ℂ) ^ z‖ * ‖smoothAFEGaussianKernel z‖
        ≤ (C_s * ((1 + |w.im|) + T) ^ N_s) * 1 * X_bd * (Real.exp (c ^ 2) * Real.exp (-(T ^ (2 : ℕ)))) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hchi_bd hn_le1 (norm_nonneg _) (by positivity))
            hx_le (norm_nonneg _) (by positivity)) hker_le (norm_nonneg _) (by positivity)
      _ = (C_s * X_bd * Real.exp (c ^ 2)) * (((1 + |w.im|) + T) ^ N_s * Real.exp (-(T ^ (2 : ℕ)))) := by ring
  have hbot_sh : Tendsto (fun T : ℝ => ∫ u : ℝ in c..(-1 : ℝ), G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhoriz_shift (-1) (by norm_num)
  have htop_sh : Tendsto (fun T : ℝ => ∫ u : ℝ in c..(-1 : ℝ), G ((u : ℂ) + ((T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz_shift 1 (by norm_num)
  exact GaloisForLFunctions.HTGeometry.integral_vertical_line_eq_of_horizontal_tendsto
    hcd hdiff hc_int hd_int hbot_sh htop_sh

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
  set c : ℝ := -2 * (r : ℝ)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc_ne : c ≠ 0 := by dsimp only [c]; linarith
  have hgauss_int : Integrable (fun v : ℝ => (1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) :=
    integrable_shifted_pow_mul_exp_neg_sq 1 (2 * r)
  set G_int : ℝ := ∫ v : ℝ, (1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))
  have hG_nn : 0 ≤ G_int := integral_nonneg fun _ => by positivity
  set K_dual : ℝ := (1 / (2 * Real.pi)) * C₁ * (Real.exp (c ^ 2) / |c|) * G_int + 1
  refine ⟨K_dual, by positivity, fun w x hlo hhi hx => ?_⟩
  have hw_lt1 : w.re < 1 := lt_of_le_of_lt hhi h_lt1
  have hcoeff : ∀ n : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x n‖ ≤
      K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
        (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
    intro n
    rw [smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip hr hx hlo hw_lt1 n,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    set D_n : ℝ := C₁ * (1 + |w.im|) ^ (2 * r) *
      (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) * (Real.exp (c ^ 2) / |c|)
    have hpt : ∀ v : ℝ,
        ‖smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * I)‖ ≤
          D_n * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by
      intro v
      have hn_pos : (0 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_pos n
      have hchi_v := hC₁ w v hlo hhi
      have hker_v := norm_smoothAFEGaussianKernel_vertical_le_of_ne (σ := c) hc_ne v
      rw [smoothAFEZetaReflectedTerm_eq_cpow, norm_mul, norm_mul, norm_mul,
        show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_n : (w + ((c : ℂ) + (v : ℂ) * I) - 1).re = -(2 * (r : ℝ) + 1 - w.re) := by
        dsimp only [c]; simp; ring
      have hre_x : (((c : ℂ) + (v : ℂ) * I).re) = -2 * (r : ℝ) := by dsimp only [c]; simp
      rw [hre_n, hre_x]
      calc ‖zetaChi (w + ((c : ℂ) + (v : ℂ) * I))‖ *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) *
            ‖smoothAFEGaussianKernel ((c : ℂ) + (v : ℂ) * I)‖
          ≤ (C₁ * (1 + |w.im|) ^ (2 * r) * (1 + |v|) ^ (2 * r)) *
              (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) * x ^ (-2 * (r : ℝ)) *
              ((Real.exp (c ^ 2) / |c|) * Real.exp (-(v ^ 2))) := by gcongr
        _ = D_n * ((1 + |v|) ^ (2 * r) * Real.exp (-(v ^ 2))) := by dsimp only [D_n]; ring
    have hint_le : ‖∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * I)‖ ≤
        D_n * G_int := by
      have h0 := norm_integral_le_of_norm_le (hgauss_int.const_mul D_n) (Filter.Eventually.of_forall hpt)
      rwa [MeasureTheory.integral_const_mul] at h0
    calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, smoothAFEZetaReflectedTerm w x n ((c : ℂ) + (v : ℂ) * I)‖
        ≤ (1 / (2 * Real.pi)) * (D_n * G_int) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((1 / (2 * Real.pi)) * C₁ * (Real.exp (c ^ 2) / |c|) * G_int) *
            x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by dsimp only [D_n]; ring
      _ ≤ K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
            (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
          have hfac_nn : 0 ≤ x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
              (n + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by positivity
          dsimp only [K_dual]; nlinarith
  refine ⟨hcoeff, fun L hL => ?_⟩
  set P_w : ℝ := 2 * (r : ℝ) + 1 - w.re
  have hP1 : 1 < P_w := by dsimp only [P_w]; linarith
  set A_pre : ℝ := K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)
  have hA_nn : 0 ≤ A_pre := by dsimp only [A_pre]; positivity
  have hmaj : Summable (fun j : ℕ => A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w))) := by
    refine Summable.mul_left _ ?_
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-P_w)) := by
      rw [Real.summable_nat_rpow]; linarith
    exact ((summable_nat_add_iff (L + 1)).mpr hbase).congr fun j => by
      push_cast; congr 1; ring
  have hterm_le : ∀ j : ℕ,
      ‖smoothAFEZetaDualCoefficientGeneral w x (j + L)‖ ≤
        A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := fun j => by
    simpa only [A_pre, P_w, Nat.cast_add, Nat.cast_one] using hcoeff (j + L)
  have hsum_j := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj
  have hden_ge1 : 1 ≤ P_w - 1 := by dsimp only [P_w]; linarith
  calc (∑' j : ℕ, ‖smoothAFEZetaDualCoefficientGeneral w x (j + L)‖)
      ≤ ∑' j : ℕ, A_pre * (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := hsum_j.tsum_le_tsum hterm_le hmaj
    _ = A_pre * ∑' j : ℕ, (((j + L + 1 : ℕ) : ℝ) ^ (-P_w)) := tsum_mul_left
    _ ≤ A_pre * ((L : ℝ) ^ (1 - P_w) / (P_w - 1)) :=
        mul_le_mul_of_nonneg_left (Sieve.tsum_tail_rpow_neg_le hP1 hL) hA_nn
    _ ≤ A_pre * (L : ℝ) ^ (1 - P_w) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg L) _) hden_ge1) hA_nn
    _ = K_dual * x ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r) *
          (L : ℝ) ^ (w.re - 2 * (r : ℝ)) := by
        dsimp only [A_pre, P_w]
        rw [show 1 - (2 * (r : ℝ) + 1 - w.re) = w.re - 2 * (r : ℝ) by ring]

/-! ### Part 2: Contracting-Scale Pre-Truncation Gaussian Möbius Sieve and `o(U)` Total-Work Power Saving -/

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
  have hpow : (d : ℂ) ^ (-w) = (d : ℂ)⁻¹ * (d : ℂ) ^ (-(1 - w)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hd_ne0]
    congr 1; ring
  rw [hpow, mul_assoc, hmul]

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
  have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
  have hlt : X < 2 * d * (X / d) := by
    have hdiv := Nat.div_add_mod X d
    have hmod : X % d < d := Nat.mod_lt X hd1
    have hd_le : d ≤ d * (X / d) := Nat.le_mul_of_pos_right d hq1
    omega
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
      _ = |(1 - w).im| := by simp
      _ ≤ ‖(1 : ℂ) - w‖ := Complex.abs_im_le_norm _
  have hx_pow : x₀ ^ ((1 - w).re) ≤ x₀ := by
    calc x₀ ^ ((1 - w).re) ≤ x₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by simp; linarith)
      _ = x₀ := Real.rpow_one x₀
  have hre_sq : ((1 - w) ^ (2 : ℕ)).re ≤ 1 - |w.im| ^ (2 : ℕ) := by
    have hsq : ((1 - w) ^ (2 : ℕ)).re = (1 - w.re) ^ (2 : ℕ) - w.im ^ (2 : ℕ) := by
      simp [pow_two]; ring
    rw [hsq, sq_abs]
    have : (1 - w.re) ^ (2 : ℕ) ≤ 1 := by nlinarith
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
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀ hd_pos
    rw [riemannZeta_eq_two_tsum_dualCoeff_general hxd_pos h0 h1]
    have hsum_dir := summable_smoothAFE_direct (A := 2) (by norm_num) hxd_pos (by linarith)
    have hsum_dual : Summable (fun m : ℕ =>
        smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m) := by
      obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos h0 h1
      exact Summable.of_norm_bounded
        ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
    rw [← hsum_dir.sum_add_tsum_nat_add (X / d), ← hsum_dual.sum_add_tsum_nat_add (L_dual d)]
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
    rw [hrange_eq]
    have hpole : (c d : ℂ) * (d : ℂ) ^ (-w) *
        smoothAFEZetaShiftedPoleResidue w (x₀ / (d : ℝ)) =
        ((c d : ℂ) * ((d : ℂ)⁻¹)) * smoothAFEZetaShiftedPoleResidue w x₀ := by
      rw [mul_assoc, smoothAFEZetaShiftedPoleResidue_div_scale hd1 hx₀ w, ← mul_assoc]
    simp only [Nat.add_assoc, Nat.add_comm (X / d) 1]
    linear_combination hpole
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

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
  set B₀ : ℝ := max 0 B
  have hB_le : B ≤ B₀ := le_max_right 0 B
  set A : ℕ := max 2 (Nat.ceil ((B₀ + 3) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : B₀ + 3 ≤ (A : ℝ) * η := by
    have hc : (B₀ + 3) / η ≤ (Nat.ceil ((B₀ + 3) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 3) / η) : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_le_iff₀ hη0).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((B₀ + 3) / (2 * η)))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : B₀ + 3 ≤ 2 * (r : ℝ) * η := by
    have hc : (B₀ + 3) / (2 * η) ≤ (Nat.ceil ((B₀ + 3) / (2 * η)) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 3) / (2 * η)) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
    exact (div_le_iff₀ (by positivity : 0 < 2 * η)).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ := exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 2)
  set E : ℝ := (2 : ℝ) ^ (A + 1) * C_dir + (2 : ℝ) ^ (2 * r) * K_dual +
    Real.exp 1 * K_exp + 1
  refine ⟨E, by dsimp only [E]; positivity,
    fun w M c hlo hhi him hM1 hM_im hc => ?_⟩
  dsimp only
  set τ : ℝ := |w.im|
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMr1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set x₀ : ℝ := Real.sqrt ((M : ℝ) * τ)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (mul_pos hMr_pos hτ_pos)
  have hx₀_ge1 : 1 ≤ x₀ := by
    dsimp only [x₀]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hMr1 hτ1)
  have hx₀_le_τ : x₀ ≤ τ := by
    dsimp only [x₀]
    have hmul : (M : ℝ) * τ ≤ τ ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq hτ_pos.le)
  set X : ℕ := max M (Nat.ceil (x₀ * τ ^ η))
  have hMX : M ≤ X := le_max_left _ _
  have hX_ge : x₀ * τ ^ η ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right M _)
  set L_dual : ℕ → ℕ := fun d =>
    max 1 (Nat.ceil ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  rw [convolvedGaussianAFECarrier_error_decomp M c hx₀_pos X L_dual hw0 hw1]
  have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  -- 1. Direct tail bound:
  have hbd_dir :
      ‖∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
        ((2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 M,
        ‖(c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
          (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 1) := by
      intro d hd
      obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
      have hdX : d ≤ X := hdM.trans hMX
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
      have hwA : 1 < w.re + (A : ℝ) := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
      have hsh_d : Summable (fun j : ℕ =>
          ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) :=
        (summable_nat_add_iff
          (f := fun n : ℕ =>
            ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) (X / d)).mpr
          hsum_d.norm
      have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
        ((hC_dir w (x₀ / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
          (mul_le_mul_of_nonneg_left
            (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
      have hcd_le : ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (hc d)
      have hq_ge : (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) :=
        div_two_mul_le_nat_div hd1 hdX
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
      have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
          ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by exact_mod_cast (hd1.trans hdX)) (by positivity))
          hq_ge hexp_neg
      have halg_d : (d : ℝ) ^ (-w.re) *
          (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
            ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
          (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
        have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (hd1.trans hdX)
        rw [Real.div_rpow hx₀_pos.le hd_pos.le,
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
        have hfac_pos : 0 ≤ C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
          by positivity
        have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤
            1 * (2 : ℝ) ^ (A + 1) :=
          mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
        nlinarith
      have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - 1) := by
        have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            (x₀ * τ ^ η) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ x₀ ^ (A : ℝ) * (x₀ * τ ^ η) ^ (1 - (w.re + (A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = x₀ ^ (1 - w.re) * τ ^ (η * (1 - (w.re + (A : ℝ)))) := by
              rw [Real.mul_rpow hx₀_pos.le (by positivity), ← mul_assoc,
                ← Real.rpow_add hx₀_pos, ← Real.rpow_mul hτ_pos.le]
              congr 2; ring
          _ ≤ τ ^ (1 : ℝ) * τ ^ (η * (1 - (w.re + (A : ℝ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc x₀ ^ (1 - w.re) ≤ x₀ ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hx₀_ge1 (by linarith)
                _ = x₀ := Real.rpow_one x₀
                _ ≤ τ := hx₀_le_τ
                _ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
          _ = τ ^ (1 + η * (1 - (w.re + (A : ℝ)))) := (Real.rpow_add hτ_pos _ _).symm
          _ ≤ τ ^ (-B - 1) := by
              refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
              have : η * (1 - (w.re + (A : ℝ))) ≤ -((A : ℝ) * η) + η := by nlinarith
              linarith
      rw [norm_mul]
      calc ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            halg_d
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 1) :=
            mul_le_mul_of_nonneg_left hX_pow (by positivity)
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 1)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (A + 1) * C_dir * ((M : ℝ) * τ ^ (-B - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (M : ℝ) * τ ^ (-B - 1) ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  -- 2. Dual tail bound:
  have hbd_dual :
      ‖∑ d ∈ Finset.Icc 1 M,
          (c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)‖ ≤
        ((2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 M,
        ‖(c d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)‖ ≤
          (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hLd1 : 1 ≤ L_dual d := le_max_left _ _
      have hLd_ge : (d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ) ≤ (L_dual d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have hsum_du : Summable (fun j : ℕ =>
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)‖) := by
        obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos hw0 hw1
        have hb0 := Summable.of_norm_bounded
          ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
        exact (summable_nat_add_iff
          (f := fun m : ℕ => ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖) (L_dual d)).mpr
          hb0.norm
      have htail0 := (norm_tsum_le_tsum_norm hsum_du).trans
        ((hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).2 (L_dual d) hLd1)
      have hcd_le : ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (hc d)
      have hexp_neg : w.re - 2 * (r : ℝ) ≤ 0 := by
        have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have hLd_pow : (L_dual d : ℝ) ^ (w.re - 2 * (r : ℝ)) ≤
          ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hLd_ge hexp_neg
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        have h2τ : 1 + τ ≤ 2 * τ := by linarith
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) h2τ (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hcomb : (d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
          τ ^ (2 * (r : ℝ)) *
          ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)) ≤
          τ ^ (-B - 1) := by
        have hx₀_eq : x₀ = Real.sqrt (M : ℝ) * Real.sqrt τ := Real.sqrt_mul hMr_pos.le τ
        have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr_pos
        have hsqrtτ_eq : Real.sqrt τ = τ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow τ
        rw [Real.div_rpow hx₀_pos.le hd_pos.le,
          Real.div_rpow (by positivity) hsqrtM_pos.le,
          Real.mul_rpow hd_pos.le (by positivity),
          hx₀_eq, Real.mul_rpow hsqrtM_pos.le (Real.sqrt_nonneg τ), hsqrtτ_eq]
        have hd_one : (d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (-2 * (r : ℝ)))⁻¹ *
            (d : ℝ) ^ (w.re - 2 * (r : ℝ)) = 1 := by
          rw [← Real.rpow_neg hd_pos.le (-2 * (r : ℝ)), ← Real.rpow_add hd_pos,
            ← Real.rpow_add hd_pos]
          have : -w.re + -(-2 * (r : ℝ)) + (w.re - 2 * (r : ℝ)) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hM_cancel : (Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) *
            ((Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)))⁻¹ =
            (Real.sqrt (M : ℝ)) ^ (-w.re) := by
          rw [← Real.rpow_neg hsqrtM_pos.le, ← Real.rpow_add hsqrtM_pos]
          congr 1; ring
        have hM_le1 : (Real.sqrt (M : ℝ)) ^ (-w.re) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMr1) (by linarith)
        have hτ_comb : (τ ^ (1 / 2 : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
            (τ ^ (1 / 2 + η)) ^ (w.re - 2 * (r : ℝ)) =
            τ ^ ((1 / 2 : ℝ) * (-2 * (r : ℝ)) + 2 * (r : ℝ) +
              (1 / 2 + η) * (w.re - 2 * (r : ℝ))) := by
          rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le,
            ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]
        have hrew : (d : ℝ) ^ (-w.re) *
            ((Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) * (τ ^ (1 / 2 : ℝ)) ^ (-2 * (r : ℝ)) /
              (d : ℝ) ^ (-2 * (r : ℝ))) * τ ^ (2 * (r : ℝ)) *
            ((d : ℝ) ^ (w.re - 2 * (r : ℝ)) * (τ ^ (1 / 2 + η)) ^ (w.re - 2 * (r : ℝ)) /
              (Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ))) =
            ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (-2 * (r : ℝ)))⁻¹ * (d : ℝ) ^ (w.re - 2 * (r : ℝ))) *
              ((Real.sqrt (M : ℝ)) ^ (-2 * (r : ℝ)) * ((Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ)))⁻¹) *
              ((τ ^ (1 / 2 : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                (τ ^ (1 / 2 + η)) ^ (w.re - 2 * (r : ℝ))) := by
          simp only [div_eq_mul_inv]; ring
        rw [hrew, hd_one, one_mul, hM_cancel, hτ_comb]
        calc (Real.sqrt (M : ℝ)) ^ (-w.re) *
              τ ^ ((1 / 2 : ℝ) * (-2 * (r : ℝ)) + 2 * (r : ℝ) +
                (1 / 2 + η) * (w.re - 2 * (r : ℝ)))
            ≤ 1 * τ ^ (-B - 1) := by
              refine mul_le_mul hM_le1 (Real.rpow_le_rpow_of_exponent_le hτ1 ?_)
                (by positivity) zero_le_one
              have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              have h1 : (1 / 2 : ℝ) * (-2 * (r : ℝ)) + 2 * (r : ℝ) +
                  (1 / 2 + η) * (w.re - 2 * (r : ℝ)) =
                  (1 / 2 + η) * w.re - 2 * (r : ℝ) * η := by ring
              rw [h1]
              have h2 : (1 / 2 + η) * w.re ≤ 1 := by nlinarith
              linarith
          _ = τ ^ (-B - 1) := one_mul _
      rw [norm_mul]
      calc ‖(c d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-w.re) *
              (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
                (L_dual d : ℝ) ^ (w.re - 2 * (r : ℝ))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-w.re) *
              (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
                ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ))) *
                ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left h1τ_le (by positivity))
              hLd_pow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * r) * K_dual *
              ((d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) *
                ((d : ℝ) * τ ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) ^ (w.re - 2 * (r : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
    calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 M, ((2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (2 * r) * K_dual * ((M : ℝ) * τ ^ (-B - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (M : ℝ) * τ ^ (-B - 1) ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hM_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  -- 3. Pole sum bound:
  have hbd_pole :
      ‖(∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
        (Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ ≤ (M : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 M, ‖(c d : ℂ) * ((d : ℂ)⁻¹)‖)
          ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            exact mul_le_one₀ (hc d) (by positivity) (inv_le_one_of_one_le₀ hd1)
        _ = (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    have hexp_dom : τ ^ (B₀ + 2) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)‖ * ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ (M : ℝ) * (x₀ * Real.exp (1 - τ ^ (2 : ℕ))) :=
          mul_le_mul hsum_c hpole (norm_nonneg _) (Nat.cast_nonneg M)
      _ ≤ τ * (τ * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))) := by
          refine mul_le_mul hM_im (mul_le_mul hx₀_le_τ hexp_le (Real.exp_nonneg _) hτ_pos.le)
            (by positivity) hτ_pos.le
      _ = Real.exp 1 * (τ ^ (B₀ + 2) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have h1 : τ ^ (B₀ + 2) * τ ^ (-B₀) = τ * τ := by
            rw [← Real.rpow_add hτ_pos, show B₀ + 2 + -B₀ = ((2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, sq]
          calc τ * (τ * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)))
              = Real.exp 1 * ((τ * τ) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by ring
            _ = Real.exp 1 * ((τ ^ (B₀ + 2) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by rw [h1]
            _ = Real.exp 1 * (τ ^ (B₀ + 2) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B₀) := by
          have := mul_le_mul_of_nonneg_left hexp_dom (Real.exp_nonneg 1)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  have htri1 := norm_sub_le
    ((∑ d ∈ Finset.Icc 1 M,
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
     (∑ d ∈ Finset.Icc 1 M,
        (c d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d)))
    ((∑ d ∈ Finset.Icc 1 M, (c d : ℂ) * ((d : ℂ)⁻¹)) * smoothAFEZetaShiftedPoleResidue w x₀)
  have htri2 := norm_sub_le
    (∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ)))))
    (∑ d ∈ Finset.Icc 1 M,
      (c d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + L_dual d))
  have hτ_nn : 0 ≤ τ ^ (-B) := Real.rpow_nonneg hτ_pos.le _
  dsimp only [E]
  nlinarith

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
    linarith
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ U ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast h1)
  have hM_le : (M : ℝ) ≤ U ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hpt : ∀ t ∈ Icc T₁ T₂,
      let w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      let x₀ : ℝ := Real.sqrt ((M : ℝ) * t)
      let X : ℕ := max M (Nat.ceil (x₀ * t ^ η))
      let L_dual : ℕ → ℕ := fun d =>
        max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
      (X : ℝ) ≤ U ^ (5 / 8 + η) + 2 ∧
      ((∑ d ∈ Finset.Icc 1 M, L_dual d : ℕ) : ℝ) ≤
        U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) ∧
      E_pre * t ^ (-1 : ℝ) ≤ 1 / 10 ∧
      ‖dirichletSurgPoly M moebiusReal w * riemannZeta w -
          convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w‖ ≤
        E_pre * t ^ (-1 : ℝ) := by
    intro t ht
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have ht_lo : U / 4 < t := lt_of_lt_of_le hT₁ ht.1
    have ht_hi : t < U / 2 := lt_of_le_of_lt ht.2 hT₂
    have ht_pos : 0 < t := by linarith
    have hw_re : w.re = σ := by simp [w]
    have hw_im : |w.im| = t := by
      have him : w.im = t := by simp [w]
      rw [him, abs_of_pos ht_pos]
    set x₀ : ℝ := Real.sqrt ((M : ℝ) * t)
    set X : ℕ := max M (Nat.ceil (x₀ * t ^ η))
    set L_dual : ℕ → ℕ := fun d =>
      max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
    have hU1 : (1 : ℝ) ≤ U := by linarith
    have hM_le_t : (M : ℝ) ≤ t := by
      have hU_34 : (4 : ℝ) ≤ U ^ (3 / 4 : ℝ) := by
        calc (4 : ℝ) ≤ (10000 : ℝ) ^ (3 / 4 : ℝ) := by
              have : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
              rw [this, ← Real.rpow_natCast 10 4, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ U ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hU_big (by norm_num)
      have hprod : U ^ (1 / 4 : ℝ) * U ^ (3 / 4 : ℝ) = U := by
        rw [← Real.rpow_add (by linarith : 0 < U)]; norm_num
      have h4 : 4 * U ^ (1 / 4 : ℝ) ≤ U := by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ U) (1 / 4 : ℝ)]
      linarith
    have hX_bd : (X : ℝ) ≤ U ^ (5 / 8 + η) + 2 := by
      have hx₀_le : x₀ * t ^ η ≤ U ^ (5 / 8 + η) := by
        have h1 : x₀ ≤ U ^ (5 / 8 : ℝ) := by
          dsimp only [x₀]
          calc Real.sqrt ((M : ℝ) * t)
              ≤ Real.sqrt (U ^ (1 / 4 : ℝ) * U) :=
                Real.sqrt_le_sqrt (mul_le_mul hM_le (by linarith) ht_pos.le (by positivity))
            _ = (U ^ (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow]
                congr 1
                nth_rw 2 [← Real.rpow_one U]
                rw [← Real.rpow_add (by linarith : 0 < U)]
                norm_num
            _ = U ^ (5 / 8 : ℝ) := by rw [← Real.rpow_mul (by linarith : 0 ≤ U)]; norm_num
        calc x₀ * t ^ η ≤ U ^ (5 / 8 : ℝ) * U ^ η :=
              mul_le_mul h1 (Real.rpow_le_rpow ht_pos.le (by linarith) hη0.le)
                (by positivity) (by positivity)
          _ = U ^ (5 / 8 + η) := (Real.rpow_add (by linarith : 0 < U) _ _).symm
      have hceil_le : (Nat.ceil (x₀ * t ^ η) : ℝ) ≤ U ^ (5 / 8 + η) + 1 :=
        ((Nat.ceil_lt_add_one (by positivity)).le).trans (by linarith)
      have hM_58 : (M : ℝ) ≤ U ^ (5 / 8 + η) :=
        hM_le.trans (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith))
      have hmax : (X : ℝ) = max (M : ℝ) (Nat.ceil (x₀ * t ^ η) : ℝ) := by
        dsimp only [X]; push_cast; rfl
      rw [hmax]
      exact max_le (by linarith) (by linarith)
    have hLsum_bd : ((∑ d ∈ Finset.Icc 1 M, L_dual d : ℕ) : ℝ) ≤
        U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_sum]
      have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hpt_L : ∀ d ∈ Finset.Icc 1 M,
          (L_dual d : ℝ) ≤
            ((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) + 2 := by
        intro d _
        have hmax : (L_dual d : ℝ) =
            max (1 : ℝ) (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) : ℝ) := by
          dsimp only [L_dual]; push_cast; rfl
        have hc : (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)) : ℝ) ≤
            (d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        rw [hmax]
        refine max_le ?_ ?_
        · have : 0 ≤ ((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) := by positivity
          linarith
        · rw [div_mul_eq_mul_div]; linarith
      have hsum_d : (∑ d ∈ Finset.Icc 1 M, (d : ℝ)) ≤ (M : ℝ) ^ 2 := by
        have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
        calc (∑ d ∈ Finset.Icc 1 M, (d : ℝ))
            ≤ ∑ _d ∈ Finset.Icc 1 M, (M : ℝ) :=
              Finset.sum_le_sum fun d hd => by exact_mod_cast (Finset.mem_Icc.mp hd).2
          _ = (M : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard, sq]
      have hcard : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc (∑ d ∈ Finset.Icc 1 M, (L_dual d : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 M, (((d : ℝ) / Real.sqrt (M : ℝ)) * t ^ (1 / 2 + η) + 2) :=
            Finset.sum_le_sum hpt_L
        _ = (∑ d ∈ Finset.Icc 1 M, (d : ℝ)) / Real.sqrt (M : ℝ) * t ^ (1 / 2 + η) +
              2 * (M : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
              Finset.sum_const, nsmul_eq_mul, hcard]
            ring
        _ ≤ ((M : ℝ) ^ 2 / Real.sqrt (M : ℝ)) * U ^ (1 / 2 + η) + 2 * U ^ (1 / 4 : ℝ) := by
            refine add_le_add ?_ (by linarith)
            exact mul_le_mul
              (div_le_div_of_nonneg_right hsum_d (Real.sqrt_nonneg _))
              (Real.rpow_le_rpow ht_pos.le (by linarith) (by linarith))
              (by positivity) (by positivity)
        _ ≤ U ^ (7 / 8 + η) + 2 * U ^ (1 / 4 : ℝ) := by
            refine add_le_add_right ?_ _
            have hM32 : (M : ℝ) ^ 2 / Real.sqrt (M : ℝ) ≤ U ^ (3 / 8 : ℝ) := by
              rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hMr_pos.le,
                ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_add hMr_pos]
              calc (M : ℝ) ^ (((2 : ℕ) : ℝ) + -(1 / 2 : ℝ))
                  = (M : ℝ) ^ (3 / 2 : ℝ) := by push_cast; norm_num
                _ ≤ (U ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
                    Real.rpow_le_rpow hMr_pos.le hM_le (by norm_num)
                _ = U ^ (3 / 8 : ℝ) := by rw [← Real.rpow_mul (by linarith : 0 ≤ U)]; norm_num
            calc ((M : ℝ) ^ 2 / Real.sqrt (M : ℝ)) * U ^ (1 / 2 + η)
                ≤ U ^ (3 / 8 : ℝ) * U ^ (1 / 2 + η) :=
                  mul_le_mul_of_nonneg_right hM32 (by positivity)
              _ = U ^ (7 / 8 + η) := by
                  rw [← Real.rpow_add (by linarith : 0 < U)]; congr 1; ring
    have hthr_le : E_pre * t ^ (-1 : ℝ) ≤ 1 / 10 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ ht_pos (by norm_num)]
      linarith
    have hbd_pre := hpre w M moebiusReal (by rw [hw_re]; linarith)
      (by rw [hw_re]; linarith) (by rw [hw_im]; linarith) hM1
      (by rw [hw_im]; exact hM_le_t) habs_mob
    dsimp only at hbd_pre
    rw [hw_im] at hbd_pre
    exact ⟨hX_bd, hLsum_bd, hthr_le, hbd_pre⟩
  refine ⟨hmeas, hvol, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hX_bd, hLsum_bd, hthr_le, hbd_pre⟩ := hpt t ht
    refine ⟨hX_bd, hLsum_bd, hthr_le, fun hζ => ?_⟩
    simpa only [hζ, mul_zero, zero_sub, norm_neg] using hbd_pre
  · obtain ⟨-, -, hthr_le, hbd_pre⟩ := hpt t ht.1
    dsimp only
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set x₀ : ℝ := Real.sqrt ((M : ℝ) * t)
    set X : ℕ := max M (Nat.ceil (x₀ * t ^ η))
    set L_dual : ℕ → ℕ := fun d =>
      max 1 (Nat.ceil ((d : ℝ) * t ^ (1 / 2 + η) / Real.sqrt (M : ℝ)))
    have hnot_bad : ¬ ((1 / 2 : ℝ) <
        ‖riemannZeta w * dirichletSurgPoly M moebiusReal w - 1‖) := fun hgt =>
      ht.2 ⟨ht.1, hgt⟩
    have hmol_close : ‖dirichletSurgPoly M moebiusReal w * riemannZeta w - 1‖ ≤ 1 / 2 := by
      rw [mul_comm]; exact not_lt.mp hnot_bad
    have hmol_ge : (1 / 2 : ℝ) ≤ ‖dirichletSurgPoly M moebiusReal w * riemannZeta w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (dirichletSurgPoly M moebiusReal w * riemannZeta w)
      rw [norm_sub_rev, norm_one] at h; linarith
    have hcarrier_ge : (2 / 5 : ℝ) ≤
        ‖convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w‖ := by
      have h := norm_sub_norm_le
        (dirichletSurgPoly M moebiusReal w * riemannZeta w)
        (convolvedGaussianAFECarrier M moebiusReal x₀ X L_dual w)
      linarith
    exact ⟨hcarrier_ge, by linarith⟩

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
  set B₀ : ℝ := max 1 B
  have hB_le : B ≤ B₀ := le_max_right 1 B
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  set A : ℕ := max 2 (Nat.ceil ((B₀ + 4) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : B₀ + 4 ≤ (A : ℝ) * η := by
    have hc : (B₀ + 4) / η ≤ (Nat.ceil ((B₀ + 4) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 4) / η) : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 2 _
    exact (div_le_iff₀ hη0).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((B₀ + 4) / η))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : B₀ + 4 ≤ (r : ℝ) * η := by
    have hc : (B₀ + 4) / η ≤ (Nat.ceil ((B₀ + 4) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 4) / η) : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
    exact (div_le_iff₀ hη0).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨K_cut, hK_cut0, hK_cut⟩ := exists_norm_smoothAFECutoff_sub_one_le_rpow hB₀_pos
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ := exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 6)
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  set S_p2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hSp2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ => by positivity
  set E : ℝ := K_cut + 3 * (2 : ℝ) ^ (A + 1) * C_dir + 3 * (2 : ℝ) ^ (2 * r) * K_dual +
    (2 : ℝ) ^ (2 * r) * K_dual * S_p2 + 3 * Real.exp 1 * K_exp + 1
  refine ⟨E, by dsimp only [E]; positivity, fun w hlo hhi him => ?_⟩
  dsimp only
  set τ : ℝ := |w.im|
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  set x₀ : ℝ := τ ^ (1 + η)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := Real.one_le_rpow hτ1 (by linarith)
  set X : ℕ := max 2 (Nat.ceil (τ ^ (1 + 2 * η)))
  have hX1 : 1 ≤ X := (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hX_le : (X : ℝ) ≤ 3 * τ ^ (2 : ℝ) := by
    have h1 : τ ^ (1 + 2 * η) ≤ τ ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have h2 : (1 : ℝ) ≤ τ ^ (2 : ℝ) := Real.one_le_rpow hτ1 (by norm_num)
    have hc : (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) ≤ τ ^ (1 + 2 * η) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (X : ℝ) = max (2 : ℝ) (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) := by
      dsimp only [X]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  set D_low : ℕ := max 1 ⌊τ ^ (η / 2)⌋₊
  have hD1 : 1 ≤ D_low := le_max_left _ _
  have hDX : D_low ≤ X := by
    have hfl : (⌊τ ^ (η / 2)⌋₊ : ℝ) ≤ τ ^ (1 + 2 * η) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith))
    exact max_le hX1 ((Nat.le_ceil.mpr hfl).trans (le_max_right 2 _))
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hdecomp := convolvedGaussianAFECarrier_error_decomp X moebiusReal hx₀_pos X id hw0 hw1
  -- Express `convolvedGaussianAFECarrier X moebiusReal x₀ X id w` via full direct collapse + low/high dual split:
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
    unfold rightStripDualMobiusTriangle
    dsimp only [τ, x₀, X, D_low]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold smoothAFEZetaDualCoefficientGeneral
    push_cast; ring
  have hcarrier_eq :
      convolvedGaussianAFECarrier X moebiusReal x₀ X id w =
        (1 - zetaChi w * rightStripDualMobiusTriangle η w) +
          (smoothAFECutoff (1 / x₀) - 1) -
          ∑ d ∈ Finset.Ico 1 D_low,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑ m ∈ Finset.range d,
                smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m := by
    unfold convolvedGaussianAFECarrier
    rw [convolvedGaussianDirectSum_fullMoebius_eq hX1 x₀ w]
    change smoothAFECutoff (1 / x₀) -
        ∑ d ∈ Finset.Icc 1 X,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑ m ∈ Finset.range d, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m = _
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc, htri_hi_eq]
    ring
  have hfull_diff :
      dirichletSurgPoly X moebiusReal w * riemannZeta w -
          (1 - zetaChi w * rightStripDualMobiusTriangle η w) =
        (smoothAFECutoff (1 / x₀) - 1) +
        (∑ d ∈ Finset.Icc 1 X,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ,
                (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
        (∑ d ∈ Finset.Icc 1 X,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)) -
        (∑ d ∈ Finset.Ico 1 D_low,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
              ∑ m ∈ Finset.range d,
                smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m) -
        (∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀ := by
    have hd' : dirichletSurgPoly X moebiusReal w * riemannZeta w =
        convolvedGaussianAFECarrier X moebiusReal x₀ X id w +
          (dirichletSurgPoly X moebiusReal w * riemannZeta w -
            convolvedGaussianAFECarrier X moebiusReal x₀ X id w) := by ring
    rw [hd', hcarrier_eq, hdecomp]
    dsimp only [id]
    ring
  rw [hfull_diff]
  have hcardX : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  -- Bound A: `‖smoothAFECutoff (1 / x₀) - 1‖ ≤ K_cut * τ^{-B}`
  have hb_cut : ‖smoothAFECutoff (1 / x₀) - 1‖ ≤ K_cut * τ ^ (-B) := by
    have h0 := hK_cut (one_div_pos.mpr hx₀_pos)
    calc ‖smoothAFECutoff (1 / x₀) - 1‖
        ≤ K_cut * (1 / x₀) ^ B₀ := h0
      _ = K_cut * τ ^ (-(1 + η) * B₀) := by
          rw [one_div, Real.inv_rpow hx₀_pos.le, ← Real.rpow_neg hx₀_pos.le]
          dsimp only [x₀]
          rw [← Real.rpow_mul hτ_pos.le]
          congr 2; ring
      _ ≤ K_cut * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by nlinarith)) hK_cut0
  -- Bound B: Direct tails `q > ⌊X / d⌋`
  have hb_dir :
      ‖∑ d ∈ Finset.Icc 1 X,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
        (3 * (2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 X,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ,
              (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖ ≤
          (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 2) := by
      intro d hd
      obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hq1 : 1 ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by simpa using hdX)
      have hwA : 1 < w.re + (A : ℝ) := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
      have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
      have hsh_d : Summable (fun j : ℕ =>
          ‖(((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) :=
        (summable_nat_add_iff
          (f := fun n : ℕ =>
            ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))‖) (X / d)).mpr
          hsum_d.norm
      have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2; linarith
      have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
        ((hC_dir w (x₀ / (d : ℝ)) hxd_pos hwA (X / d) hq1).trans
          (mul_le_mul_of_nonneg_left
            (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
      have hq_pow : ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
          ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by exact_mod_cast hX1) (by positivity))
          (div_two_mul_le_nat_div hd1 hdX) hexp_neg
      have halg_d : (d : ℝ) ^ (-w.re) *
          (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
            ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
          (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
        have hXr_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
        rw [Real.div_rpow hx₀_pos.le hd_pos.le,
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
        have hfac_pos : 0 ≤ C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
          by positivity
        have h12 : (d : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤
            1 * (2 : ℝ) ^ (A + 1) :=
          mul_le_mul hd_le1 h2_pow (by positivity) zero_le_one
        nlinarith
      have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B - 2) := by
        have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le,
                ← Real.rpow_add hτ_pos]
          _ ≤ τ ^ (-B - 2) := by
              refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
              have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                  -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
              have hle1 : (1 + 2 * η) * (1 - w.re) ≤ 1 := by nlinarith
              linarith
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X / d : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-w.re) *
              (C_dir * (x₀ / (d : ℝ)) ^ (A : ℝ) *
                ((X : ℝ) / (2 * (d : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            halg_d
        _ ≤ (2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 2) :=
            mul_le_mul_of_nonneg_left hX_pow (by positivity)
    calc (∑ d ∈ Finset.Icc 1 X, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 X, ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B - 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (A + 1) * C_dir * ((X : ℝ) * τ ^ (-B - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardX]; ring
      _ ≤ (3 * (2 : ℝ) ^ (A + 1) * C_dir) * τ ^ (-B) := by
          have hmul : (X : ℝ) * τ ^ (-B - 2) ≤ 3 * τ ^ (-B) := by
            calc (X : ℝ) * τ ^ (-B - 2) ≤ (3 * τ ^ (2 : ℝ)) * τ ^ (-B - 2) :=
                  mul_le_mul_of_nonneg_right hX_le (by positivity)
              _ = 3 * (τ ^ (2 : ℝ) * τ ^ (-B - 2)) := by ring
              _ = 3 * τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 2; ring
          have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) ^ (A + 1) * C_dir)
          linarith
  -- Bound C: Dual tails `m ≥ d` (`1 ≤ d ≤ X`)
  have hb_dual :
      ‖∑ d ∈ Finset.Icc 1 X,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)‖ ≤
        (3 * (2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 X,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)‖ ≤
          (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 2) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hsum_du : Summable (fun j : ℕ =>
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)‖) := by
        obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos hw0 hw1
        have hb0 := Summable.of_norm_bounded
          ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
        exact (summable_nat_add_iff
          (f := fun m : ℕ => ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖) d).mpr
          hb0.norm
      have htail0 := (norm_tsum_le_tsum_norm hsum_du).trans
        ((hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).2 d hd1)
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ (d : ℝ) ^ (-w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        have h2τ : 1 + τ ≤ 2 * τ := by linarith
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) h2τ (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hcomb : (d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
          τ ^ (2 * (r : ℝ)) * (d : ℝ) ^ (w.re - 2 * (r : ℝ)) ≤ τ ^ (-B - 2) := by
        rw [Real.div_rpow hx₀_pos.le hd_pos.le]
        have hd_one : (d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (-2 * (r : ℝ)))⁻¹ *
            (d : ℝ) ^ (w.re - 2 * (r : ℝ)) = 1 := by
          rw [← Real.rpow_neg hd_pos.le (-2 * (r : ℝ)), ← Real.rpow_add hd_pos,
            ← Real.rpow_add hd_pos]
          have : -w.re + -(-2 * (r : ℝ)) + (w.re - 2 * (r : ℝ)) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hrew : (d : ℝ) ^ (-w.re) * (x₀ ^ (-2 * (r : ℝ)) / (d : ℝ) ^ (-2 * (r : ℝ))) *
            τ ^ (2 * (r : ℝ)) * (d : ℝ) ^ (w.re - 2 * (r : ℝ)) =
            ((d : ℝ) ^ (-w.re) * ((d : ℝ) ^ (-2 * (r : ℝ)))⁻¹ * (d : ℝ) ^ (w.re - 2 * (r : ℝ))) *
              (x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by
          simp only [div_eq_mul_inv]; ring
        rw [hrew, hd_one, one_mul]
        dsimp only [x₀]
        rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
        refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
        have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-w.re) *
              (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
                (d : ℝ) ^ (w.re - 2 * (r : ℝ))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-w.re) *
              (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
                ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ))) *
                (d : ℝ) ^ (w.re - 2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1τ_le (by positivity)) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^ (2 * r) * K_dual *
              ((d : ℝ) ^ (-w.re) * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
                τ ^ (2 * (r : ℝ)) * (d : ℝ) ^ (w.re - 2 * (r : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 2) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
    calc (∑ d ∈ Finset.Icc 1 X, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 X, ((2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (2 * r) * K_dual * ((X : ℝ) * τ ^ (-B - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardX]; ring
      _ ≤ (3 * (2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
          have hmul : (X : ℝ) * τ ^ (-B - 2) ≤ 3 * τ ^ (-B) := by
            calc (X : ℝ) * τ ^ (-B - 2) ≤ (3 * τ ^ (2 : ℝ)) * τ ^ (-B - 2) :=
                  mul_le_mul_of_nonneg_right hX_le (by positivity)
              _ = 3 * (τ ^ (2 : ℝ) * τ ^ (-B - 2)) := by ring
              _ = 3 * τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 2; ring
          have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) ^ (2 * r) * K_dual)
          linarith
  -- Bound D: Low divisors `1 ≤ d < D_low` (`0 ≤ m < d`)
  have hb_low :
      ‖∑ d ∈ Finset.Ico 1 D_low,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑ m ∈ Finset.range d,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ ≤
        ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Ico 1 D_low,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
            ∑ m ∈ Finset.range d,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ ≤
          ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - 1) := by
      intro d hd
      obtain ⟨hd1, hd_lt⟩ := Finset.mem_Ico.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hxd_pos : 0 < x₀ / (d : ℝ) := div_pos hx₀_pos hd_pos
      have hd_le_η2 : (d : ℝ) ≤ τ ^ (η / 2) := by
        have hlt_fl : d < ⌊τ ^ (η / 2)⌋₊ := by
          rcases le_or_gt ⌊τ ^ (η / 2)⌋₊ 1 with hfl1 | hfl1
          · have : D_low = 1 := max_eq_left hfl1; omega
          · have : D_low = ⌊τ ^ (η / 2)⌋₊ := max_eq_right hfl1.le; omega
        exact ((Nat.cast_lt.mpr hlt_fl).trans_le (Nat.floor_le (by positivity))).le
      have hxd_ge : τ ^ (1 + η / 2) ≤ x₀ / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        calc τ ^ (1 + η / 2) * (d : ℝ)
            ≤ τ ^ (1 + η / 2) * τ ^ (η / 2) :=
              mul_le_mul_of_nonneg_left hd_le_η2 (by positivity)
          _ = x₀ := by
              dsimp only [x₀]
              rw [← Real.rpow_add hτ_pos]; congr 1; ring
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        exact mul_le_one₀ (habs_mob d) (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
      have hcoeff_d := (hK_dual w (x₀ / (d : ℝ)) hlo hhi hxd_pos).1
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        have h2τ : 1 + τ ≤ 2 * τ := by linarith
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) h2τ (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hsum_m : (∑ m ∈ Finset.range d, ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤
          S_p2 := by
        have hle_p2 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) ≤
            ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun m => by
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos m) (by linarith)
        exact (Finset.sum_le_sum fun m _ => hle_p2 m).trans
          (hsum_p2.sum_le_tsum (Finset.range d) fun _ _ => by positivity)
      have hscale_low : (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) ≤ τ ^ (-B - 1) := by
        have hexp_neg : -2 * (r : ℝ) ≤ 0 := by
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1; linarith
        calc (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))
            ≤ (τ ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge hexp_neg) (by positivity)
          _ = τ ^ (-(r : ℝ) * η) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]; congr 1; ring
          _ ≤ τ ^ (-B - 1) :=
              Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w)‖ *
              ‖∑ m ∈ Finset.range d, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖
          ≤ 1 * ∑ m ∈ Finset.range d, ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m‖ :=
            mul_le_mul hcd_le (norm_sum_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ ∑ m ∈ Finset.range d,
              (K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
                ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) := by
            rw [one_mul]; exact Finset.sum_le_sum fun m _ => by
              simpa only [Nat.cast_add, Nat.cast_one] using hcoeff_d m
        _ = K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
              ∑ m ∈ Finset.range d, ((m + 1 : ℕ) : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re)) := by
            rw [← Finset.mul_sum]
        _ ≤ K_dual * (x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) *
              ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ))) * S_p2 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left h1τ_le (by positivity))
              hsum_m (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
              ((x₀ / (d : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - 1) :=
            mul_le_mul_of_nonneg_left hscale_low (by positivity)
    have hcard_low : ((Finset.Ico 1 D_low).card : ℝ) ≤ τ := by
      rw [Nat.card_Ico]
      rcases le_or_gt ⌊τ ^ (η / 2)⌋₊ 1 with hfl1 | hfl1
      · have : D_low = 1 := max_eq_left hfl1; rw [this]; simp; linarith
      · have : D_low = ⌊τ ^ (η / 2)⌋₊ := max_eq_right hfl1.le
        rw [this]
        have h1 : ((⌊τ ^ (η / 2)⌋₊ - 1 : ℕ) : ℝ) ≤ (⌊τ ^ (η / 2)⌋₊ : ℝ) :=
          by exact_mod_cast Nat.sub_le _ 1
        exact h1.trans ((Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith : η / 2 ≤ 1)).trans_eq
            (Real.rpow_one τ)))
    calc (∑ d ∈ Finset.Ico 1 D_low, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-w) * ∑ m ∈ Finset.range d, _‖)
        ≤ ∑ _d ∈ Finset.Ico 1 D_low, (((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - 1)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * (((Finset.Ico 1 D_low).card : ℝ) * τ ^ (-B - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ((Finset.Ico 1 D_low).card : ℝ) * τ ^ (-B - 1)
              ≤ τ ^ (1 : ℝ) * τ ^ (-B - 1) := by
                rw [Real.rpow_one]
                exact mul_le_mul_of_nonneg_right hcard_low (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  -- Bound E: Pole sum
  have hb_pole :
      ‖(∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
        (3 * Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)‖ ≤ (X : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 X, ‖(moebiusReal d : ℂ) * ((d : ℂ)⁻¹)‖)
          ≤ ∑ _d ∈ Finset.Icc 1 X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            exact mul_le_one₀ (habs_mob d) (by positivity) (inv_le_one_of_one_le₀ hd1)
        _ = (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardX]
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    have hx₀_le2 : x₀ ≤ τ ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have hexp_dom : τ ^ (B₀ + 6) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc ‖∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)‖ *
            ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ (X : ℝ) * (x₀ * Real.exp (1 - τ ^ (2 : ℕ))) :=
          mul_le_mul hsum_c hpole (norm_nonneg _) (Nat.cast_nonneg X)
      _ ≤ (3 * τ ^ (2 : ℝ)) * (τ ^ (2 : ℝ) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))) :=
          mul_le_mul hX_le (mul_le_mul hx₀_le2 hexp_le (Real.exp_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ ≤ (3 * τ ^ (2 : ℝ)) * (τ ^ (4 : ℝ) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hτ1 (by norm_num)) (by positivity))
            (by positivity)
      _ = 3 * Real.exp 1 * (τ ^ (B₀ + 6) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have : τ ^ (B₀ + 6) * τ ^ (-B₀) = τ ^ (2 : ℝ) * τ ^ (4 : ℝ) := by
            rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; ring
          calc (3 * τ ^ (2 : ℝ)) * (τ ^ (4 : ℝ) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)))
              = 3 * Real.exp 1 * ((τ ^ (2 : ℝ) * τ ^ (4 : ℝ)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by ring
            _ = 3 * Real.exp 1 * ((τ ^ (B₀ + 6) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by rw [this]
            _ = 3 * Real.exp 1 * (τ ^ (B₀ + 6) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (3 * Real.exp 1 * K_exp) * τ ^ (-B₀) := by
          have := mul_le_mul_of_nonneg_left hexp_dom (by positivity : 0 ≤ 3 * Real.exp 1)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (3 * Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  have ht1 := norm_sub_le
    ((smoothAFECutoff (1 / x₀) - 1) +
      (∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
      (∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)) -
      (∑ d ∈ Finset.Ico 1 D_low,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑ m ∈ Finset.range d,
            smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m))
    ((∑ d ∈ Finset.Icc 1 X, (moebiusReal d : ℂ) * ((d : ℂ)⁻¹)) *
      smoothAFEZetaShiftedPoleResidue w x₀)
  have ht2 := norm_sub_le
    ((smoothAFECutoff (1 / x₀) - 1) +
      (∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))) -
      (∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d)))
    (∑ d ∈ Finset.Ico 1 D_low,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑ m ∈ Finset.range d,
          smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) m)
  have ht3 := norm_sub_le
    ((smoothAFECutoff (1 / x₀) - 1) +
      (∑ d ∈ Finset.Icc 1 X,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
          ∑' j : ℕ,
            (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ))))))
    (∑ d ∈ Finset.Icc 1 X,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / (d : ℝ)) (j + d))
  have ht4 := norm_add_le
    (smoothAFECutoff (1 / x₀) - 1)
    (∑ d ∈ Finset.Icc 1 X,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-w) *
        ∑' j : ℕ,
          (((j + (X / d) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((j + (X / d) + 1 : ℕ) : ℝ) / (x₀ / (d : ℝ)))))
  have hτ_nn : 0 ≤ τ ^ (-B) := Real.rpow_nonneg hτ_pos.le _
  dsimp only [E]
  nlinarith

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
  have hs0 : 0 < s.re := by simp [s]; linarith
  have hs_half : s.re < 1 / 2 := by simp [s]; linarith
  have hs_im : |s.im| = |w.im| := by simp [s]
  have h1cs : 1 - conj s = w := by simp [s]
  have hs_re : s.re = 1 - w.re := by simp [s]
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
  exact ⟨hamp, by nlinarith⟩

#print axioms exists_norm_zetaChi_rightStrip_le
#print axioms smoothAFEZetaDualCoefficientGeneral_eq_deep_even_rightStrip
#print axioms exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
#print axioms smoothAFEZetaShiftedPoleResidue_div_scale
#print axioms exists_sublinear_preTruncated_gaussian_moebius_bound_on_right_strip
#print axioms moebius_powerSaving_preTruncated_sublinear_gaussian_margin
#print axioms exists_fullDirectCollapse_dualTriangle_duality_on_right_strip
#print axioms dualMobiusTriangle_forced_above_antipodal_amplification_of_zeta_eq_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
