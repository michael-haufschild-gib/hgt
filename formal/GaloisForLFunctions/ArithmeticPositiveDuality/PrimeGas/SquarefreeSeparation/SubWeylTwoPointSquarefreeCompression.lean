import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation.SubcriticalGaussianSquarefreeMellinAndSubconvexCutoff
import GaloisForLFunctions.ArithmeticHarmonicAnalysis.SubWeylZetaProfiles

/-!
# Sub-Weyl Two-Point Sub-Critical Squarefree Growth Below `1 / 5`, Degree-`16 / 5` Critical-Line Pure-Squarefree Compression, and Sub-`16 / 25` Sublinear Zero Annihilation

This module upgrades Route SFD's sub-critical Gaussian squarefree Mellin shift by replacing classical
Weyl convexity interpolation (`exists_norm_riemannZeta_le_subconvex`) with the two-point Phragmén–Lindelöf
interpolation `ArithmeticHarmonicAnalysis.exists_norm_riemannZeta_le_subWeyl_profile_one` between
`(1 / 2, 33 / 200)` and `(11 / 18, 1 / 9)`:

1. **Sub-`1 / 5` sub-critical vertical growth of `squarefreeZetaQuotient`
   (`exists_subWeyl_squarefreeZetaQuotient_leftLine_bound`)**:
   every sub-critical Stage-3 contour abscissa `σ₁ ∈ (69993 / 160000, 1 / 2)` reflects into
   `1 - σ₁ ∈ (1 / 2, 90007 / 160000) ⊂ [1 / 2, 11 / 18]`, lowering vertical growth of
   `squarefreeZetaQuotient (σ₁ + i t)` from `1 / 2 - 2 * σ₁ / 3 + ε` (`> 1 / 5`) down to
   `(169 - 206 * σ₁) / 400 + ε < 6310721 / 32000000 + ε < 1 / 5 + ε` across all `t ∈ ℝ`.

2. **Sub-Weyl pure-squarefree cutoff compression and closed-strip degree-`16 / 5` theorem
   (`exists_direct_gaussianSquarefreeSection_subWeyl_approx`,
   `exists_closedStrip_gaussianSquarefreeSection_deg_sixteen_fifths`)**:
   lowers the general scale-exponent threshold across `σ₀ ≤ Re s ≤ σ_max` (`σ₀ ≥ 1 / 2`) from
   `33338 / (160000 * σ₀ - 69993)` to `6310721 / (200 * (160000 * σ₀ - 69993))`, compressing the
   closed-strip and critical-line (`Re s = 1 / 2`) pure-squarefree polynomial degree from `7 / 2`
   (and sharp `squarefreeSection`'s `34`) down to `16 / 5 = 3.2` (`X = ⌈|Im s|^{16 / 5}⌉₊`) with
   explicit power saving `O(|Im s|^{-1 / 800})`.

3. **Sub-`16 / 25` strictly sublinear pure-squarefree approximation and parabolic-dual zero
   annihilation (`exists_sublinear_gaussianSquarefreeSection_above_20309321_div_32000000`,
   `parabolicDualSquareSieve_zero_annihilation_above_20309321_div_32000000`,
   `parabolicDualSquareSieve_zero_annihilation_on_sixteen_twentyfifths`)**:
   lowers the strictly sublinear (`X = o(|Im s|)`) pure-squarefree approximation and parabolic-dual
   zero-annihilation threshold from `Re s > 103331 / 160000` (`≈ 0.64582`) below `16 / 25 = 0.64` to
   `Re s > 20309321 / 32000000` (`≈ 0.63467`).
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation

open Complex Filter Set MeasureTheory Finset
open scoped Topology ComplexConjugate BigOperators
open _root_.RHTower.Sieve (invZeta)
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Sub-Weyl Two-Point Sub-Critical Left-Line Bound Below `1 / 5` -/

/-- **Sub-Weyl Two-Point Sub-Critical Left-Line Bound (`69993 / 160000 < σ₁ < 1 / 2`):**
for every `σ₁ ∈ (69993 / 160000, 1 / 2)` and `ε > 0`, `(169 - 206 * σ₁) / 400 < 6310721 / 32000000 < 1 / 5`
and there exists `C > 0` such that across all `t ∈ ℝ`,
`‖squarefreeZetaQuotient (σ₁ + i t)‖ ≤ C * (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε)`. -/
theorem exists_subWeyl_squarefreeZetaQuotient_leftLine_bound
    {σ₁ : ℝ} (hσ₁_lo : 69993 / 160000 < σ₁) (hσ₁_hi : σ₁ < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    (169 - 206 * σ₁) / 400 < 6310721 / 32000000 ∧
    (6310721 / 32000000 : ℝ) < 1 / 5 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖squarefreeZetaQuotient ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε) := by
  refine ⟨by linarith, by norm_num, ?_⟩
  have hσ₁_pos : 0 < σ₁ := lt_trans (by norm_num) hσ₁_lo
  have h1_lo : (1 / 2 : ℝ) ≤ 1 - σ₁ := by linarith
  have h1_hi : 1 - σ₁ ≤ 11 / 18 := by linarith
  obtain ⟨η₀, hη₀_def⟩ : ∃ η₀ : ℝ, η₀ = min (1 / 20) (ε / 2) := ⟨_, rfl⟩
  have hη₀_pos : 0 < η₀ := by rw [hη₀_def]; exact lt_min (by norm_num) (half_pos hε)
  have hη₀_20 : η₀ ≤ 1 / 20 := by rw [hη₀_def]; exact min_le_left _ _
  have hη₀_ε : η₀ ≤ ε / 2 := by rw [hη₀_def]; exact min_le_right _ _
  obtain ⟨C_sw, hC_sw_pos, hC_sw⟩ :=
    GaloisForLFunctions.ArithmeticHarmonicAnalysis.exists_norm_riemannZeta_le_subWeyl_profile_one
      hη₀_pos hη₀_20
  have hcont_refl : Continuous (fun t : ℝ =>
      riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine (differentiableAt_riemannZeta ?_).continuousAt.comp
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const)).continuousAt
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re] at hre
    linarith
  obtain ⟨M₈, hM₈⟩ :=
    (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn hcont_refl.continuousOn
  have hexp_sw_pos : 0 < (-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2 := by linarith
  have hexp_sw_le : (33 / 200 : ℝ) + η₀ - (97 / 200) * ((1 - σ₁) - 1 / 2) ≤
      (-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2 := by linarith
  have hζ_refl : ∀ t : ℝ,
      ‖riemannZeta (1 - ((σ₁ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (max M₈ 0 + C_sw + 1) * (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2) := by
    intro t
    have h1_ge1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hrew : (1 : ℂ) - ((σ₁ : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew]
    rcases le_or_gt |t| 8 with ht8 | ht8
    · have hb := hM₈ t (abs_le.mp ht8)
      have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2) :=
        Real.one_le_rpow h1_ge1 hexp_sw_pos.le
      calc ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖
          ≤ max M₈ 0 + C_sw + 1 := by linarith [le_max_left M₈ 0, le_max_right M₈ 0]
        _ ≤ (max M₈ 0 + C_sw + 1) * (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2) :=
            le_mul_of_one_le_right (by positivity) hpow1
    · have hnorm_abs :
          ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ =
            ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖ := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          have hconj : (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
              conj (((1 - σ₁ : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
            apply Complex.ext
            · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, Complex.conj_re]
              ring
            · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_re, Complex.I_im, Complex.conj_im]
              ring
          rw [hconj, riemannZeta_conj, Complex.norm_conj]
        · rw [abs_of_nonpos ht0]
      rw [hnorm_abs]
      have hsw := hC_sw (1 - σ₁) |t| h1_lo h1_hi ht8.le
      have hexp0_nn : 0 ≤ (33 / 200 : ℝ) + η₀ - (97 / 200) * ((1 - σ₁) - 1 / 2) := by linarith
      calc ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖
          ≤ C_sw * |t| ^ ((33 / 200 : ℝ) + η₀ - (97 / 200) * ((1 - σ₁) - 1 / 2)) := hsw
        _ ≤ C_sw * (1 + |t|) ^ ((33 / 200 : ℝ) + η₀ - (97 / 200) * ((1 - σ₁) - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) (by linarith) hexp0_nn)
              hC_sw_pos.le
        _ ≤ C_sw * (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le h1_ge1 hexp_sw_le) hC_sw_pos.le
        _ ≤ (max M₈ 0 + C_sw + 1) * (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right M₈ 0]) (by positivity)
  obtain ⟨K_chi, hK_chi_nn, hK_chi⟩ :=
    _root_.RHTower.exists_norm_zetaChi_fixed_left_line_le_rpow
      (a := 1 / 2 - σ₁) (by linarith) (by linarith)
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ δ₁ : ℝ, δ₁ = min (1 / 2) (2 * σ₁ - 69993 / 80000) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_def]; exact lt_min (by norm_num) (by linarith)
  have hδ₁_lt1 : δ₁ < 1 := by rw [hδ₁_def]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hzf : ∀ z : ℂ, (69993 / 80000 : ℝ) < z.re → riemannZeta z ≠ 0 := fun _ hz =>
    GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
      hz
  obtain ⟨Kb, hKb_nn, -, hinv_bd⟩ :=
    _root_.RHTower.exists_invZeta_shift_data_of_zeroFree
      (Θ := 69993 / 80000) (by norm_num) (by norm_num) hzf hδ₁_pos hδ₁_lt1 (half_pos hε) 2
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ C_tot : ℝ,
      C_tot = (K_chi + 1) * (max M₈ 0 + C_sw + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) + 1 := ⟨_, rfl⟩
  refine ⟨C_tot, by rw [hC_tot_def]; positivity, fun t => ?_⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℂ, u = (σ₁ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hu_def]
  have hu_pos : (0 : ℝ) < 1 + |t| := by positivity
  have hu_re : u.re = σ₁ := by
    rw [hu_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hu_re; linarith
  have hu1 : u ≠ 1 := fun h => by rw [h, Complex.one_re] at hu_re; linarith
  have hG_ne : Complex.Gammaℝ (1 - u) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re, hu_re]; linarith)
  have hchi_u : ‖_root_.RHTower.zetaChi u‖ ≤ (K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁) := by
    have hrew_u : u = ((1 / 2 - (1 / 2 - σ₁) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      rw [hu_def]; push_cast; ring
    rw [hrew_u]
    have hmax_le : max 1 |t| ≤ 1 + |t| := max_le (by linarith [abs_nonneg t]) (by linarith)
    calc ‖_root_.RHTower.zetaChi (((1 / 2 - (1 / 2 - σ₁) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ K_chi * (max 1 |t|) ^ (1 / 2 - σ₁) := hK_chi t
      _ ≤ (K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁) :=
          mul_le_mul (by linarith)
            (Real.rpow_le_rpow (by positivity) hmax_le (by linarith))
            (by positivity) (by positivity)
  have hζ_u : ‖riemannZeta u‖ ≤
      ((K_chi + 1) * (max M₈ 0 + C_sw + 1)) *
        (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε / 2) := by
    rw [_root_.RHTower.zeta_eq_zetaChi_mul hu0 hu1 hG_ne, norm_mul]
    have hrefl_u := hζ_refl t
    rw [← hu_def] at hrefl_u
    calc ‖_root_.RHTower.zetaChi u‖ * ‖riemannZeta (1 - u)‖
        ≤ ((K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁)) *
            ((max M₈ 0 + C_sw + 1) * (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2)) :=
          mul_le_mul hchi_u hrefl_u (norm_nonneg _) (by positivity)
      _ = ((K_chi + 1) * (max M₈ 0 + C_sw + 1)) *
            ((1 + |t|) ^ (1 / 2 - σ₁) *
              (1 + |t|) ^ ((-31 / 400 : ℝ) + (97 / 200) * σ₁ + ε / 2)) := by ring
      _ = ((K_chi + 1) * (max M₈ 0 + C_sw + 1)) *
            (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε / 2) := by
          rw [← Real.rpow_add hu_pos]; congr 2; ring
  have h2u_mem : 2 * u ∈ GaloisForLFunctions.HTGeometry.verticalStrip
      (69993 / 80000 + δ₁) 2 := by
    change 69993 / 80000 + δ₁ ≤ (2 * u).re ∧ (2 * u).re ≤ 2
    have hre2 : (2 * u).re = 2 * σ₁ := by
      rw [two_mul, Complex.add_re, hu_re]; ring
    rw [hre2]
    exact ⟨by rw [hδ₁_def]; linarith [min_le_right (1 / 2) (2 * σ₁ - 69993 / 80000)],
      by linarith⟩
  have hinv_u : ‖invZeta (2 * u)‖ ≤ ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2) := by
    have hb0 := hinv_bd (2 * u) h2u_mem
    have hu_im : u.im = t := by
      rw [hu_def]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
    have him2 : |(2 * u).im| = 2 * |t| := by
      rw [two_mul, Complex.add_im, hu_im, ← two_mul, abs_mul,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    rw [him2, show 2 + 2 * |t| = 2 * (1 + |t|) by ring,
      Real.mul_rpow zero_le_two hu_pos.le] at hb0
    calc ‖invZeta (2 * u)‖ ≤ Kb * ((2 : ℝ) ^ (ε / 2) * (1 + |t|) ^ (ε / 2)) := hb0
      _ ≤ ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2) := by
          have : 0 ≤ (2 : ℝ) ^ (ε / 2) * (1 + |t|) ^ (ε / 2) := by positivity
          rw [mul_assoc, add_mul, one_mul]; linarith
  rw [squarefreeZetaQuotient, norm_mul]
  calc ‖riemannZeta u‖ * ‖invZeta (2 * u)‖
      ≤ (((K_chi + 1) * (max M₈ 0 + C_sw + 1)) *
          (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε / 2)) *
          (((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2)) :=
        mul_le_mul hζ_u hinv_u (norm_nonneg _) (by positivity)
    _ = ((K_chi + 1) * (max M₈ 0 + C_sw + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2))) *
          ((1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε / 2) * (1 + |t|) ^ (ε / 2)) := by ring
    _ = ((K_chi + 1) * (max M₈ 0 + C_sw + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2))) *
          (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε) := by
        rw [← Real.rpow_add hu_pos]; congr 2; ring
    _ ≤ C_tot * (1 + |t|) ^ ((169 - 206 * σ₁) / 400 + ε) :=
        mul_le_mul_of_nonneg_right (by rw [hC_tot_def]; linarith) (by positivity)

/-! ### Part 2: Sub-Weyl Pure-Squarefree Cutoff Compression and Critical-Line Degree `16 / 5` -/

/-- **Sub-Weyl Two-Point Pure-Squarefree Gaussian Approximation (`σ₀ ≤ Re s ≤ σ_max`, `184 < |Im s|`):**
for every `σ₀ ≥ 1 / 2`, `σ_max ≥ σ₀`, `α > 6310721 / (200 * (160000 * σ₀ - 69993))`, and `η > 0`,
there exist `c > 0` and `C > 0` such that across all `σ₀ ≤ s.re ≤ σ_max`, `184 < |s.im|`,
`‖gaussianSquarefreeSection (|s.im| ^ α) ⌈|s.im| ^ (α + η)⌉₊ s - ζ(s) / ζ(2s)‖ ≤ C * |s.im| ^ (-c)`. -/
theorem exists_direct_gaussianSquarefreeSection_subWeyl_approx
    {σ₀ σ_max α η : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) (hσ_max : σ₀ ≤ σ_max)
    (hα : 6310721 / (200 * (160000 * σ₀ - 69993)) < α) (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ_max → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ α) (Nat.ceil (|s.im| ^ (α + η))) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  have hden_pos : 0 < 200 * (160000 * σ₀ - 69993) := by linarith
  have hα_pos : 0 < α := lt_trans (div_pos (by norm_num) hden_pos) hα
  have hgap_raw : (6310721 / 32000000 : ℝ) < α * (σ₀ - 69993 / 160000) := by
    have hm := (div_lt_iff₀ hden_pos).mp hα
    linarith
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = α * (σ₀ - 69993 / 160000) - 6310721 / 32000000 := ⟨_, rfl⟩
  have hg_pos : 0 < g := by rw [hg_def]; linarith
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = g / 4 := ⟨_, rfl⟩
  have hc_pos : 0 < c := by rw [hc_def]; positivity
  obtain ⟨σ₁, hσ₁_def⟩ : ∃ σ₁ : ℝ,
      σ₁ = 69993 / 160000 + min (1 / 32) (g / (2 * α + 2)) := ⟨_, rfl⟩
  have hσ₁_lo : 69993 / 160000 < σ₁ := by
    rw [hσ₁_def]
    have : 0 < min (1 / 32) (g / (2 * α + 2)) := lt_min (by norm_num) (by positivity)
    linarith
  have hσ₁_hi : σ₁ < 1 / 2 := by
    rw [hσ₁_def]; linarith [min_le_left (1 / 32) (g / (2 * α + 2))]
  obtain ⟨-, -, C_sub, hC_sub_pos, hC_sub⟩ :=
    exists_subWeyl_squarefreeZetaQuotient_leftLine_bound hσ₁_lo hσ₁_hi (ε := c) hc_pos
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = (169 - 206 * σ₁) / 400 + c := ⟨_, rfl⟩
  have hp_pos : 0 < p := by rw [hp_def]; linarith
  have hexp_net : -α * (σ₀ - σ₁) + p ≤ -c := by
    have hdiff_le : σ₁ - 69993 / 160000 ≤ g / (2 * α + 2) := by
      rw [hσ₁_def]; linarith [min_le_right (1 / 32) (g / (2 * α + 2))]
    have hdiff_nn : 0 ≤ σ₁ - 69993 / 160000 := by linarith
    have hmul_le : (α + 1) * (σ₁ - 69993 / 160000) ≤ g / 2 := by
      have h1 : (α + 1) * (σ₁ - 69993 / 160000) ≤ (α + 1) * (g / (2 * α + 2)) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      have h2 : (α + 1) * (g / (2 * α + 2)) = g / 2 := by
        have hne : 2 * α + 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith
    have hid : -α * (σ₀ - σ₁) + p =
        -g + (α + 1) * (σ₁ - 69993 / 160000) - (303 / 200 : ℝ) * (σ₁ - 69993 / 160000) + g / 4 := by
      rw [hp_def, hg_def, hc_def]; ring
    rw [hid]
    linarith
  rw [← hp_def] at hC_sub
  obtain ⟨C, hC_pos, hC⟩ := exists_direct_gaussianSquarefreeSection_of_leftLine_bound
    hσ₁_lo hσ₁_hi hp_pos hC_sub_pos hC_sub hσ₀ hσ_max hα_pos hη hc_pos hexp_net
  exact ⟨c, C, hc_pos, hC_pos, hC⟩

/-- **Closed-Right-Strip Degree-`16 / 5` Pure-Squarefree Compression (`1 / 2 ≤ Re s ≤ 20999 / 24000`, `184 < |Im s|`):**
at `σ₁ = 7 / 16 ∈ (69993 / 160000, 1 / 2)`, `p = 79 / 400 < 1 / 5` and scale `x₀ = |Im s|^{159 / 50}`
(`159 / 50 = 3.18`) yield explicit `O(|Im s|^{-1 / 800})` convergence of the single pure
nonnegative-weight polynomial `gaussianSquarefreeSection (|Im s|^{159 / 50}) ⌈|Im s|^{16 / 5}⌉₊ s`
to `ζ(s) / ζ(2s)` across the entire closed strip `1 / 2 ≤ Re s ≤ 20999 / 24000` (including right on
the critical line `Re s = 1 / 2`, compressing degree `7 / 2` down to `16 / 5 = 3.2`). -/
theorem exists_closedStrip_gaussianSquarefreeSection_deg_sixteen_fifths :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 20999 / 24000 → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ (159 / 50 : ℝ))
            (Nat.ceil (|s.im| ^ (16 / 5 : ℝ))) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-(1 / 800 : ℝ)) := by
  have h716_lo : (69993 / 160000 : ℝ) < 7 / 16 := by norm_num
  have h716_hi : (7 / 16 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨-, -, C_sub, hC_sub_pos, hC_sub⟩ :=
    exists_subWeyl_squarefreeZetaQuotient_leftLine_bound h716_lo h716_hi
      (ε := 1 / 3200) (by norm_num)
  have hp_eq : (169 - 206 * (7 / 16 : ℝ)) / 400 + 1 / 3200 = 79 / 400 := by norm_num
  rw [hp_eq] at hC_sub
  obtain ⟨C, hC_pos, hbd⟩ := exists_direct_gaussianSquarefreeSection_of_leftLine_bound
    h716_lo h716_hi (p := 79 / 400) (by norm_num) hC_sub_pos hC_sub
    (σ₀ := 1 / 2) (σ_max := 20999 / 24000) (α := 159 / 50) (η := 1 / 50) (c := 1 / 800)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, fun s hlo hhi him => ?_⟩
  simpa only [show (159 / 50 : ℝ) + 1 / 50 = 16 / 5 by norm_num] using hbd s hlo hhi him

/-! ### Part 3: Sub-`16 / 25` Strictly Sublinear Pure-Squarefree Compression and Parabolic-Dual Zero Annihilation -/

/-- **Strictly Sublinear Pure-Squarefree Approximation Above `Re s > 20309321 / 32000000` (`≈ 0.63467 < 16 / 25`):**
for every `σ₀ > 20309321 / 32000000` and `σ_max ≥ σ₀`, there exist `0 < α < β < 1`, `c > 0`, and
`C > 0` such that across `σ₀ ≤ Re s ≤ σ_max`, `184 < |Im s|`, the single nonnegative-weight
Gaussian squarefree polynomial of strictly sublinear length `X = ⌈|Im s|^β⌉₊ = o(|Im s|)`
approximates `ζ(s) / ζ(2s)` within `C |Im s|^{-c}`. -/
theorem exists_sublinear_gaussianSquarefreeSection_above_20309321_div_32000000
    {σ₀ σ_max : ℝ} (hσ₀ : 20309321 / 32000000 < σ₀) (hσ_max : σ₀ ≤ σ_max) :
    ∃ α β c C : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ_max → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ α) (Nat.ceil (|s.im| ^ β)) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  have hden_pos : 0 < 200 * (160000 * σ₀ - 69993) := by linarith
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = 6310721 / (200 * (160000 * σ₀ - 69993)) := ⟨_, rfl⟩
  have hr₀_pos : 0 < r₀ := by rw [hr₀_def]; exact div_pos (by norm_num) hden_pos
  have hr₀_lt1 : r₀ < 1 := by rw [hr₀_def]; exact (div_lt_one hden_pos).mpr (by linarith)
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (2 * r₀ + 1) / 3 := ⟨_, rfl⟩
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = (1 - r₀) / 6 := ⟨_, rfl⟩
  have hα_gt : r₀ < α := by rw [hα_def]; linarith
  have hη_pos : 0 < η := by rw [hη_def]; linarith
  have hβ_lt1 : α + η < 1 := by rw [hα_def, hη_def]; linarith
  have hα_thr : 6310721 / (200 * (160000 * σ₀ - 69993)) < α := by rwa [← hr₀_def]
  obtain ⟨c, C, hc, hC, hbd⟩ :=
    exists_direct_gaussianSquarefreeSection_subWeyl_approx
      (σ₀ := σ₀) (σ_max := σ_max) (α := α) (η := η)
      (by linarith) hσ_max hα_thr hη_pos
  exact ⟨α, α + η, c, C, lt_trans hr₀_pos hα_gt, by linarith, hβ_lt1, hc, hC, hbd⟩

/-- **Parabolic Reflected Dual Annihilation at Putative Zeros in `20309321 / 32000000 < Re w ≤ 69993 / 80000`:**
for every `σ₀ > 20309321 / 32000000` (`≈ 0.63467 < 16 / 25`) and `0 < η < 1 / 2`, both
`gaussianSquarefreeSection` and `zetaChi w * parabolicDualSquareSieve η w` at near-linear scale
`x₀ = |Im w|^{1 + η}` decay individually as `O(|Im w|^{-c})` at every putative high zero
`riemannZeta w = 0` (`σ₀ ≤ w.re ≤ 69993 / 80000`, `184 < |w.im|`). -/
theorem parabolicDualSquareSieve_zero_annihilation_above_20309321_div_32000000
    {σ₀ : ℝ} (hσ₀ : 20309321 / 32000000 < σ₀) {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : ℂ, σ₀ ≤ w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w = 0 →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖gaussianSquarefreeSection x₀ X w‖ ≤ C * |w.im| ^ (-c) ∧
          ‖_root_.RHTower.zetaChi w * parabolicDualSquareSieve η w‖ ≤ C * |w.im| ^ (-c) := by
  have hr₀_lt1 : 6310721 / (200 * (160000 * σ₀ - 69993)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨c₂, C₂, hc₂_pos, hC₂_pos, hdir₂⟩ :=
    exists_direct_gaussianSquarefreeSection_subWeyl_approx
      (σ₀ := σ₀) (σ_max := max σ₀ (20999 / 24000)) (α := 1 + η) (η := η)
      (by linarith) (le_max_left _ _) (lt_trans hr₀_lt1 (by linarith)) hη0
  obtain ⟨E, hE_pos, hpar⟩ :=
    exists_fullSquarefree_parabolic_duality_on_right_strip hη0 hη_half c₂
  refine ⟨c₂, C₂ + E + 1, hc₂_pos, by positivity, fun w hlo hhi him hzw => ?_⟩
  dsimp only
  have hτ_gt4 : 4 < |w.im| ^ (1 + 2 * η) := by
    calc (4 : ℝ) < 184 := by norm_num
      _ < |w.im| ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ |w.im| ^ (1 + 2 * η) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hceil_ge4 : 4 ≤ Nat.ceil (|w.im| ^ (1 + 2 * η)) :=
    Nat.le_ceil_iff.mpr (by push_cast; linarith)
  have hmax_eq : max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η))) =
      Nat.ceil (|w.im| ^ ((1 + η) + η)) := by
    rw [max_eq_right hceil_ge4]
    congr 2; ring
  have hd := hdir₂ w hlo ((by linarith : w.re ≤ 20999 / 24000).trans (le_max_right _ _)) him
  rw [hzw, zero_div, sub_zero, ← hmax_eq] at hd
  have hp := hpar w (by linarith) (by linarith) him
  dsimp only at hp
  rw [hzw, mul_zero, zero_sub, norm_neg] at hp
  have htri : ‖_root_.RHTower.zetaChi w * parabolicDualSquareSieve η w‖ ≤
      ‖gaussianSquarefreeSection (|w.im| ^ (1 + η)) (max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))) w‖ +
      ‖gaussianSquarefreeSection (|w.im| ^ (1 + η)) (max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))) w -
        _root_.RHTower.zetaChi w * parabolicDualSquareSieve η w‖ := by
    have := norm_sub_le
      (gaussianSquarefreeSection (|w.im| ^ (1 + η)) (max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))) w)
      (gaussianSquarefreeSection (|w.im| ^ (1 + η)) (max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))) w -
        _root_.RHTower.zetaChi w * parabolicDualSquareSieve η w)
    simpa only [sub_sub_cancel] using this
  have hτ_nn : 0 ≤ |w.im| ^ (-c₂) := Real.rpow_nonneg (abs_nonneg w.im) _
  have h1 : C₂ * |w.im| ^ (-c₂) ≤ (C₂ + E + 1) * |w.im| ^ (-c₂) :=
    mul_le_mul_of_nonneg_right (by linarith) hτ_nn
  have h2 : C₂ * |w.im| ^ (-c₂) + E * |w.im| ^ (-c₂) ≤ (C₂ + E + 1) * |w.im| ^ (-c₂) := by
    rw [add_mul, add_mul, one_mul]; linarith
  exact ⟨hd.trans h1, htri.trans ((add_le_add hd hp).trans h2)⟩

/-- **Uniform Parabolic-Dual Zero Annihilation Across the Closed Band `16 / 25 ≤ Re w ≤ 69993 / 80000`:**
since `20309321 / 32000000 < 16 / 25` (`20309321 < 20480000`), strictly sublinear pure-squarefree
compression and parabolic-dual zero annihilation hold uniformly across the entire closed band
`16 / 25 ≤ Re w ≤ 69993 / 80000`, `184 < |Im w|`. -/
theorem parabolicDualSquareSieve_zero_annihilation_on_sixteen_twentyfifths
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : ℂ, 16 / 25 ≤ w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w = 0 →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖gaussianSquarefreeSection x₀ X w‖ ≤ C * |w.im| ^ (-c) ∧
          ‖_root_.RHTower.zetaChi w * parabolicDualSquareSieve η w‖ ≤ C * |w.im| ^ (-c) :=
  parabolicDualSquareSieve_zero_annihilation_above_20309321_div_32000000
    (σ₀ := 16 / 25) (by norm_num) hη0 hη_half

#print axioms exists_subWeyl_squarefreeZetaQuotient_leftLine_bound
#print axioms exists_direct_gaussianSquarefreeSection_subWeyl_approx
#print axioms exists_closedStrip_gaussianSquarefreeSection_deg_sixteen_fifths
#print axioms exists_sublinear_gaussianSquarefreeSection_above_20309321_div_32000000
#print axioms parabolicDualSquareSieve_zero_annihilation_above_20309321_div_32000000
#print axioms parabolicDualSquareSieve_zero_annihilation_on_sixteen_twentyfifths

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation
