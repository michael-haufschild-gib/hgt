import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation.GaussianSquarefreeParabolicDualityAndTwoLengthReadings
import GaloisForLFunctions.RHTower.ZetaSubconvexStripBound
import GaloisForLFunctions.RHTower.SmoothAFEZetaChiLeftPowerBound
import GaloisForLFunctions.RHTower.SmoothAFEZetaContour
import GaloisForLFunctions.RHTower.ZetaVerticalStripPolynomialBound

/-!
# Sub-Critical Gaussian Squarefree Mellin Shift, Reflected Subconvex Left-Line Bound, and Direct Pure-Squarefree Cutoff Compression

This module shifts the inverse-Mellin representation of the Gaussian-smoothed squarefree Dirichlet
series `∑_{n ≥ 1} μ(n)^2 n^{-s} Φ(n / x)` directly across the critical line `Re(s + z) = 1 / 2`
down to sub-critical vertical lines `69993 / 160000 < Re(s + z) < 1 / 2`, combines it with the
reflected subconvex zeta bound and subpolynomial reciprocal-zeta growth right of
`Θ = 69993 / 80000`, and compresses the direct pure-squarefree cutoff length across the closed
right critical strip:

1. **Holomorphic continuation of `(u - 1) ζ(u) / ζ(2u)` across `Re u = 1 / 2` and sub-critical
   two-pole Gaussian Mellin shift (`differentiableAt_squarefreePoleCleared`,
   `tsum_gaussianSquarefree_eq_quotient_add_residue_add_mellinAt_neg`)**:
   because `invZeta (2 * u)` has a removable zero at `u = 1 / 2` (`invZeta 1 = 0`) and is
   holomorphic throughout `Re u > 69993 / 160000` (`2 Re u > 69993 / 80000`), the pole-filled
   product `squarefreePoleCleared u = zetaResidueUnit u * invZeta (2 * u)` is holomorphic on
   `{u : ℂ | 69993 / 160000 < u.re}` with value `squarefreeDensity = 6 / π^2` at `u = 1`.
   Shifting `[a, b] × [-T, T]` (`69993 / 160000 < s.re + a < 1 < s.re + b`, `a < 0 < b`) yields
   `∑' n, μ(n+1)^2 (n+1)^{-s} Φ((n+1)/x) = G_sqf(s) + (6/π^2) PoleResidue(s, x) + M_sqf(a, s, x)`.

2. **Reflected subconvex growth on sub-critical vertical lines (`69993 / 160000 < σ₁ < 1 / 2`)
   (`exists_subconvex_squarefreeZetaQuotient_leftLine_bound`)**:
   combining `zeta_eq_zetaChi_mul`, `exists_norm_zetaChi_fixed_left_line_le_rpow`,
   `exists_norm_riemannZeta_le_subconvex` at `1 - σ₁ ∈ (1 / 2, 1)`, and
   `exists_invZeta_shift_data_of_zeroFree` at `2(σ₁ + i t)` proves
   `‖squarefreeZetaQuotient (σ₁ + i t)‖ ≤ C (1 + |t|)^{1 / 2 - 2 σ₁ / 3 + ε}` for all `t : ℝ`.

3. **Direct pure-squarefree cutoff compression without pole subtraction or dual sums
   (`exists_direct_gaussianSquarefreeSection_subconvex_approx`,
   `exists_closedStrip_gaussianSquarefreeSection_deg_seven_halves`,
   `exists_sublinear_gaussianSquarefreeSection_above_103331_div_160000`,
   `parabolicDualSquareSieve_zero_annihilation_above_103331_div_160000`,
   `rh_iff_gaussianSquarefreeSection_sub_69993_above_184`)**:
   across all `σ₀ ≤ Re s ≤ σ_max` (`σ₀ ≥ 1 / 2`) and `184 < |Im s|`, any scale exponent
   `α > 33338 / (160000 * σ₀ - 69993)` and `η > 0` yield uniform power-saving convergence of the
   single nonnegative-weight polynomial `gaussianSquarefreeSection (|Im s|^α) ⌈|Im s|^{α + η}⌉₊ s`
   to `ζ(s) / ζ(2s)`. On `1 / 2 ≤ Re s ≤ 20999 / 24000` (including `Re s = 1 / 2`), `X = ⌈|Im s|^{7/2}⌉₊`
   compresses sharp `squarefreeSection`'s critical-line degree `34` to `7 / 2`, while on
   `Re s > 103331 / 160000` (`≈ 0.64582`), `α + η < 1` achieves strictly sublinear length
   `X = o(|Im s|)` and forces individual power-saving annihilation of the reflected parabolic dual
   sum at every putative high zero.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation

open Complex Filter Set MeasureTheory Finset ArithmeticFunction
open scoped Topology ComplexConjugate BigOperators ArithmeticFunction.Moebius
open _root_.RHTower.Sieve (squarefreeDensity invZeta)
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Sub-Critical Holomorphic Continuation of `(u - 1) ζ(u) / ζ(2u)` and Two-Pole Gaussian Mellin Shift -/

/-- Sub-critically continued squarefree Dirichlet quotient `ζ(u) · invZeta(2u)`, agreeing with
`ζ(u) / ζ(2u)` for `u ≠ 1 / 2` and vanishing at `u = 1 / 2`. -/
def squarefreeZetaQuotient (u : ℂ) : ℂ :=
  riemannZeta u * invZeta (2 * u)

/-- Pole-filled numerator `zetaResidueUnit(u) · invZeta(2u)`, holomorphic across the entire open
half-plane `Re u > 69993 / 160000` (including both `u = 1` and `u = 1 / 2`). -/
def squarefreePoleCleared (u : ℂ) : ℂ :=
  _root_.RHTower.zetaResidueUnit u * invZeta (2 * u)

/-- Shifted squarefree Gaussian Mellin integrand `G_sqf(s + z) · x^z · exp(z^2) / z`. -/
def squarefreeGaussianMellinIntegrand (s : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  squarefreeZetaQuotient (s + z) * (x : ℂ) ^ z * _root_.RHTower.smoothAFEGaussianKernel z

/-- Normalized vertical-line Gaussian Mellin integral `(1 / (2π)) • ∫ t, F(c + i t)`. -/
def squarefreeGaussianMellinAt (c : ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) • ∫ t : ℝ,
    squarefreeGaussianMellinIntegrand s x ((c : ℂ) + (t : ℂ) * Complex.I)

/-- Pole-filled numerator `x^z exp(z^2) N_sqf(s + z)` for the two-pole divided-difference shift. -/
def squarefreeGaussianPoleNumerator (s : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ z * Complex.exp (z ^ (2 : ℕ)) * squarefreePoleCleared (s + z)

/-- Doubly divided-difference remainder removing the simple poles at `z = 0` and `z = 1 - s`. -/
def squarefreeGaussianPoleRemainder (s : ℂ) (x : ℝ) : ℂ → ℂ :=
  dslope (dslope (squarefreeGaussianPoleNumerator s x) 0) (1 - s)

theorem squarefreeZetaQuotient_eq_div {u : ℂ} (hu_half : u ≠ ((1 / 2 : ℝ) : ℂ)) :
    squarefreeZetaQuotient u = riemannZeta u / riemannZeta (2 * u) := by
  have h2u : 2 * u ≠ 1 := by
    intro h
    apply hu_half
    push_cast
    linear_combination (1 / 2 : ℂ) * h
  rw [squarefreeZetaQuotient, _root_.RHTower.Sieve.invZeta_eq_inv h2u, div_eq_mul_inv]

theorem squarefreeZetaQuotient_half :
    squarefreeZetaQuotient ((1 / 2 : ℝ) : ℂ) = 0 := by
  rw [squarefreeZetaQuotient, show 2 * (((1 / 2 : ℝ) : ℂ)) = 1 by push_cast; norm_num,
    _root_.RHTower.Sieve.invZeta_one, mul_zero]

theorem squarefreePoleCleared_eq_sub_one_mul {u : ℂ} (hu : u ≠ 1) :
    squarefreePoleCleared u = (u - 1) * squarefreeZetaQuotient u := by
  unfold squarefreePoleCleared squarefreeZetaQuotient _root_.RHTower.zetaResidueUnit
  rw [Function.update_of_ne hu, mul_assoc]

theorem squarefreePoleCleared_one :
    squarefreePoleCleared 1 = (squarefreeDensity : ℂ) := by
  unfold squarefreePoleCleared
  rw [_root_.RHTower.zetaResidueUnit_one, one_mul, show (2 : ℂ) * 1 = 2 by norm_num,
    _root_.RHTower.Sieve.invZeta_eq_inv (by norm_num : (2 : ℂ) ≠ 1),
    riemannZeta_two, _root_.RHTower.Sieve.squarefreeDensity_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- **`squarefreePoleCleared` is complex-differentiable throughout `Re u > 69993 / 160000`
(including at both `u = 1` and `u = 1 / 2`):** -/
theorem differentiableAt_squarefreePoleCleared {u : ℂ} (hu : 69993 / 160000 < u.re) :
    DifferentiableAt ℂ squarefreePoleCleared u := by
  have h2u_re : 69993 / 80000 < (2 * u).re := by
    simp only [two_mul, Complex.add_re]; linarith
  have hru_ne : _root_.RHTower.zetaResidueUnit (2 * u) ≠ 0 := by
    rcases eq_or_ne (2 * u) 1 with h1 | hne
    · rw [h1, _root_.RHTower.zetaResidueUnit_one]; norm_num
    · exact (_root_.RHTower.Sieve.zetaResidueUnit_ne_zero_iff hne).mpr
        (GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          h2u_re)
  exact (_root_.RHTower.analyticAt_zetaResidueUnit u).differentiableAt.mul
    ((_root_.RHTower.Sieve.differentiableAt_invZeta hru_ne).comp u
      ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id))

private lemma analyticOnNhd_squarefreeGaussianPoleRemainder
    {s : ℂ} (hs : 69993 / 160000 < s.re) {x : ℝ} (hx : 0 < x) :
    AnalyticOnNhd ℂ (squarefreeGaussianPoleRemainder s x)
      {z : ℂ | 69993 / 160000 < (s + z).re} := by
  let U : Set ℂ := {z : ℂ | 69993 / 160000 < (s + z).re}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add continuous_id))
  have h0_mem : (0 : ℂ) ∈ U := by
    change (69993 / 160000 : ℝ) < (s + 0).re; simp [hs]
  have h1s_mem : (1 - s : ℂ) ∈ U := by
    change (69993 / 160000 : ℝ) < (s + (1 - s)).re
    rw [add_sub_cancel]; norm_num
  haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hN_diff : DifferentiableOn ℂ (squarefreeGaussianPoleNumerator s x) U := by
    intro z hz
    refine ((((differentiable_const_cpow_of_neZero (x : ℂ)).comp differentiable_id).mul
      (Complex.differentiable_exp.comp (differentiable_pow 2))).differentiableAt.mul
      ((differentiableAt_squarefreePoleCleared hz).comp z
        ((differentiableAt_const s).add differentiableAt_id))).differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ (squarefreeGaussianPoleRemainder s x) U := by
    unfold squarefreeGaussianPoleRemainder
    rw [differentiableOn_dslope (hU_open.mem_nhds h1s_mem),
      differentiableOn_dslope (hU_open.mem_nhds h0_mem)]
    exact hN_diff
  exact hR_diff.analyticOnNhd hU_open

private lemma two_pole_quotient_decomp'
    {Nw N0 Nρ w ρ : ℂ} (hw : w ≠ 0) (hρ : ρ ≠ 0) (hwρ : w - ρ ≠ 0) :
    Nw / (w * (w - ρ)) =
      (-N0 / ρ) * w⁻¹ + (Nρ / ρ) * (w - ρ)⁻¹ +
        (((Nw - N0) / w) - ((Nρ - N0) / ρ)) / (w - ρ) := by
  rw [inv_eq_one_div, inv_eq_one_div]
  field_simp [hw, hρ, hwρ]
  ring

private lemma squarefreeGaussianMellinIntegrand_eq_two_poles_add_remainder
    {s z : ℂ} {x : ℝ} (hs : s ≠ 1) (hz0 : z ≠ 0) (hzρ : z ≠ 1 - s) :
    squarefreeGaussianMellinIntegrand s x z =
      squarefreeZetaQuotient s * z⁻¹ +
        ((squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x) *
          (z - (1 - s))⁻¹ +
        squarefreeGaussianPoleRemainder s x z := by
  have hρ0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hspole : s + z ≠ 1 := fun h => hzρ (by linear_combination h)
  have hzρ0 : z - (1 - s) ≠ 0 := sub_ne_zero.mpr hzρ
  have hquot :
      squarefreeGaussianMellinIntegrand s x z =
        squarefreeGaussianPoleNumerator s x z / (z * (z - (1 - s))) := by
    rw [squarefreeGaussianMellinIntegrand, _root_.RHTower.smoothAFEGaussianKernel,
      squarefreeGaussianPoleNumerator, squarefreePoleCleared_eq_sub_one_mul hspole,
      show s + z - 1 = z - (1 - s) by ring]
    field_simp [hz0, hzρ0]
  have hN0 : squarefreeGaussianPoleNumerator s x 0 = (s - 1) * squarefreeZetaQuotient s := by
    rw [squarefreeGaussianPoleNumerator, add_zero, squarefreePoleCleared_eq_sub_one_mul hs]
    simp
  have hres0 : -squarefreeGaussianPoleNumerator s x 0 / (1 - s) = squarefreeZetaQuotient s := by
    rw [hN0]
    have : -(s - 1) = 1 - s := by ring
    rw [neg_mul, this, mul_div_cancel_left₀ _ hρ0]
  have hNρ : squarefreeGaussianPoleNumerator s x (1 - s) =
      (squarefreeDensity : ℂ) * ((x : ℂ) ^ (1 - s) * Complex.exp ((1 - s) ^ (2 : ℕ))) := by
    rw [squarefreeGaussianPoleNumerator, show s + (1 - s) = 1 by ring, squarefreePoleCleared_one]
    ring
  have hresρ : squarefreeGaussianPoleNumerator s x (1 - s) / (1 - s) =
      (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x := by
    rw [hNρ, _root_.RHTower.smoothAFEZetaShiftedPoleResidue, mul_div_assoc]
  have hrem :
      squarefreeGaussianPoleRemainder s x z =
        (((squarefreeGaussianPoleNumerator s x z -
              squarefreeGaussianPoleNumerator s x 0) / z) -
            ((squarefreeGaussianPoleNumerator s x (1 - s) -
              squarefreeGaussianPoleNumerator s x 0) / (1 - s))) /
          (z - (1 - s)) := by
    rw [squarefreeGaussianPoleRemainder,
      dslope_of_ne _ hzρ, slope_def_field,
      dslope_of_ne _ hz0, slope_def_field,
      dslope_of_ne _ hρ0, slope_def_field]
    simp only [sub_zero]
  rw [hquot,
    two_pole_quotient_decomp'
      (N0 := squarefreeGaussianPoleNumerator s x 0)
      (Nρ := squarefreeGaussianPoleNumerator s x (1 - s))
      hz0 hρ0 hzρ0,
    hres0, hresρ, ← hrem]

private lemma rectIntegral_eq_two_pole_residues_on
    {F R : ℂ → ℂ} {U : Set ℂ} {p q rp rq z₁ z₂ : ℂ}
    (hp1 : z₁.re < p.re) (hp2 : p.re < z₂.re)
    (hp3 : z₁.im < p.im) (hp4 : p.im < z₂.im)
    (hq1 : z₁.re < q.re) (hq2 : q.re < z₂.re)
    (hq3 : z₁.im < q.im) (hq4 : q.im < z₂.im)
    (hsub : (uIcc z₁.re z₂.re ×ℂ uIcc z₁.im z₂.im) ⊆ U)
    (hR : AnalyticOnNhd ℂ R U)
    (hdecomp : ∀ z, z ≠ p → z ≠ q →
      F z = rp * (z - p)⁻¹ + (rq * (z - q)⁻¹ + R z)) :
    _root_.RHTower.rectIntegral F z₁ z₂ = 2 * Real.pi * Complex.I * (rp + rq) := by
  let S : Set ℂ := {z | z ≠ p ∧ z ≠ q}
  have hbot : ∀ x ∈ uIcc z₁.re z₂.re, ((x : ℂ) + z₁.im * Complex.I) ∈ S := fun x _ =>
    ⟨fun heq => by have := congrArg Complex.im heq; simp at this; linarith,
     fun heq => by have := congrArg Complex.im heq; simp at this; linarith⟩
  have htop : ∀ x ∈ uIcc z₁.re z₂.re, ((x : ℂ) + z₂.im * Complex.I) ∈ S := fun x _ =>
    ⟨fun heq => by have := congrArg Complex.im heq; simp at this; linarith,
     fun heq => by have := congrArg Complex.im heq; simp at this; linarith⟩
  have hright : ∀ y ∈ uIcc z₁.im z₂.im, ((z₂.re : ℂ) + y * Complex.I) ∈ S := fun y _ =>
    ⟨fun heq => by have := congrArg Complex.re heq; simp at this; linarith,
     fun heq => by have := congrArg Complex.re heq; simp at this; linarith⟩
  have hleft : ∀ y ∈ uIcc z₁.im z₂.im, ((z₁.re : ℂ) + y * Complex.I) ∈ S := fun y _ =>
    ⟨fun heq => by have := congrArg Complex.re heq; simp at this; linarith,
     fun heq => by have := congrArg Complex.re heq; simp at this; linarith⟩
  have hkernel : ∀ {a b : ℝ} (pt : ℝ → ℂ), Continuous pt →
      ∀ (c pole : ℂ), (∀ t ∈ uIcc a b, pt t ≠ pole) →
        IntervalIntegrable (fun t => c * (pt t - pole)⁻¹) MeasureTheory.volume a b :=
    fun pt hpt c pole hne =>
      (continuousOn_const.mul
        ((hpt.continuousOn.sub continuousOn_const).inv₀
          (fun t ht => sub_ne_zero.mpr (hne t ht)))).intervalIntegrable
  have hregular : ∀ {a b : ℝ} (pt : ℝ → ℂ), Continuous pt →
      (∀ t ∈ uIcc a b, pt t ∈ U) →
      IntervalIntegrable (fun t => R (pt t)) MeasureTheory.volume a b :=
    fun pt hpt hmem =>
      (hR.continuousOn.comp hpt.continuousOn hmem).intervalIntegrable
  have hbU : ∀ x ∈ uIcc z₁.re z₂.re, ((x : ℂ) + z₁.im * Complex.I) ∈ U := fun x hx =>
    hsub (by rw [Complex.mem_reProdIm]; simpa using And.intro hx left_mem_uIcc)
  have htU : ∀ x ∈ uIcc z₁.re z₂.re, ((x : ℂ) + z₂.im * Complex.I) ∈ U := fun x hx =>
    hsub (by rw [Complex.mem_reProdIm]; simpa using And.intro hx right_mem_uIcc)
  have hrU : ∀ y ∈ uIcc z₁.im z₂.im, ((z₂.re : ℂ) + y * Complex.I) ∈ U := fun y hy =>
    hsub (by rw [Complex.mem_reProdIm]; simpa using And.intro right_mem_uIcc hy)
  have hlU : ∀ y ∈ uIcc z₁.im z₂.im, ((z₁.re : ℂ) + y * Complex.I) ∈ U := fun y hy =>
    hsub (by rw [Complex.mem_reProdIm]; simpa using And.intro left_mem_uIcc hy)
  rw [_root_.RHTower.rectIntegral_congr
      (fun z hz => hdecomp z hz.1 hz.2) hbot htop hright hleft,
    _root_.RHTower.rectIntegral_add
      (hkernel _ (by fun_prop) rp p (fun x hx => (hbot x hx).1))
      ((hkernel _ (by fun_prop) rq q (fun x hx => (hbot x hx).2)).add
        (hregular _ (by fun_prop) hbU))
      (hkernel _ (by fun_prop) rp p (fun x hx => (htop x hx).1))
      ((hkernel _ (by fun_prop) rq q (fun x hx => (htop x hx).2)).add
        (hregular _ (by fun_prop) htU))
      (hkernel _ (by fun_prop) rp p (fun y hy => (hright y hy).1))
      ((hkernel _ (by fun_prop) rq q (fun y hy => (hright y hy).2)).add
        (hregular _ (by fun_prop) hrU))
      (hkernel _ (by fun_prop) rp p (fun y hy => (hleft y hy).1))
      ((hkernel _ (by fun_prop) rq q (fun y hy => (hleft y hy).2)).add
        (hregular _ (by fun_prop) hlU)),
    _root_.RHTower.rectIntegral_add
      (hkernel _ (by fun_prop) rq q (fun x hx => (hbot x hx).2))
      (hregular _ (by fun_prop) hbU)
      (hkernel _ (by fun_prop) rq q (fun x hx => (htop x hx).2))
      (hregular _ (by fun_prop) htU)
      (hkernel _ (by fun_prop) rq q (fun y hy => (hright y hy).2))
      (hregular _ (by fun_prop) hrU)
      (hkernel _ (by fun_prop) rq q (fun y hy => (hleft y hy).2))
      (hregular _ (by fun_prop) hlU),
    _root_.RHTower.rectIntegral_const_mul, _root_.RHTower.rectIntegral_cauchyKernel hp1 hp2 hp3 hp4,
    _root_.RHTower.rectIntegral_const_mul, _root_.RHTower.rectIntegral_cauchyKernel hq1 hq2 hq3 hq4,
    _root_.RHTower.rectIntegral_eq_zero_of_analyticOnNhd hsub hR]
  ring

private lemma tsum_moebius_sq_cpow_eq_quotient {w : ℂ} (hw : 1 < w.re) :
    (∑' n : ℕ, ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (1 / ((n + 1 : ℂ) ^ w))) =
      squarefreeZetaQuotient w := by
  have hw_ne_half : w ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
    rw [h, Complex.ofReal_re] at hw; norm_num at hw
  rw [squarefreeZetaQuotient_eq_div hw_ne_half]
  have hseries :
      LSeries (fun n : ℕ => ((((μ n : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) w =
        riemannZeta w / riemannZeta (2 * w) := by
    simpa only [ArithmeticFunction.pmul_apply, Int.cast_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_intCast, pow_two] using
      _root_.RHTower.LSeries_squarefree_eq_riemannZeta_div hw
  rw [← hseries]
  have hmaj : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((((μ k : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) w n‖) := by
    have hζ := (_root_.ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw).norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hζ
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, if_neg hn, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one, norm_div, norm_one]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  have hsum : LSeriesSummable (fun k : ℕ => ((((μ k : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) w :=
    Summable.of_norm hmaj
  unfold LSeries
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast
  ring

/-- **Absolute-half-plane Dirichlet-Mellin identification (`1 < s.re + b`, `0 < b`):**
`squarefreeGaussianMellinAt b s x` expands identically to the Gaussian-smoothed squarefree series
`∑' n : ℕ, μ(n+1)^2 (n+1)^{-s} Φ((n+1) / x)`. -/
theorem squarefreeGaussianMellinAt_eq_tsum_smoothAFECutoff
    {s : ℂ} {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (hsb : 1 < s.re + b) :
    squarefreeGaussianMellinAt b s x =
      ∑' n : ℕ, ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) *
        ((n + 1 : ℕ) : ℂ) ^ (-s) * _root_.RHTower.smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x) := by
  let c_sq : ℕ → ℂ := fun n => ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)
  have hc_le1 : ∀ n : ℕ, ‖c_sq n‖ ≤ 1 := fun n => by
    dsimp only [c_sq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases ArithmeticFunction.moebius_eq_or (n + 1) with h | h | h <;> simp [h]
  have hpt_eq : ∀ t : ℝ,
      squarefreeGaussianMellinIntegrand s x ((b : ℂ) + (t : ℂ) * Complex.I) =
        ∑' n : ℕ, c_sq n *
          _root_.RHTower.smoothAFEZetaMellinTerm s x n ((b : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hre : (s + ((b : ℂ) + (t : ℂ) * Complex.I)).re = s.re + b := by simp
    have hgt1 : 1 < (s + ((b : ℂ) + (t : ℂ) * Complex.I)).re := by linarith
    rw [squarefreeGaussianMellinIntegrand, ← tsum_moebius_sq_cpow_eq_quotient hgt1,
      ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp only [c_sq, _root_.RHTower.smoothAFEZetaMellinTerm]
    ring
  have hterm_int : ∀ n : ℕ, Integrable (fun t : ℝ =>
      c_sq n * _root_.RHTower.smoothAFEZetaMellinTerm s x n ((b : ℂ) + (t : ℂ) * Complex.I)) :=
    fun n => (_root_.RHTower.smoothAFEZetaMellinTerm_verticalIntegrable hx hb n).const_mul (c_sq n)
  have hsum_norm : Summable (fun n : ℕ => ∫ t : ℝ,
      ‖c_sq n * _root_.RHTower.smoothAFEZetaMellinTerm s x n ((b : ℂ) + (t : ℂ) * Complex.I)‖) := by
    refine Summable.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (_root_.RHTower.summable_integral_norm_smoothAFEZetaMellinTerm hx hb hsb)
    refine integral_mono_ae (hterm_int n).norm
      (_root_.RHTower.smoothAFEZetaMellinTerm_verticalIntegrable hx hb n).norm
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc_le1 n)
  unfold squarefreeGaussianMellinAt
  have hint_eq : (∫ t : ℝ, squarefreeGaussianMellinIntegrand s x ((b : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' n : ℕ, ∫ t : ℝ, c_sq n *
        _root_.RHTower.smoothAFEZetaMellinTerm s x n ((b : ℂ) + (t : ℂ) * Complex.I) := by
    rw [integral_congr_ae (Eventually.of_forall hpt_eq)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_norm).symm
  rw [hint_eq, Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [integral_const_mul,
    _root_.RHTower.integral_smoothAFEZetaMellinTerm_eq_cpow_mul_cutoffIntegral hx,
    ← _root_.RHTower.smoothAFECutoffAt_eq_smoothAFECutoff
      (div_pos (by exact_mod_cast Nat.succ_pos n) hx) hb,
    _root_.RHTower.smoothAFECutoffAt_eq_integral, Complex.real_smul]
  dsimp only [c_sq]
  push_cast
  ring

private lemma exists_high_ordinate_strip_bound_squarefreeIntegrand
    {s : ℂ} {x a b : ℝ} (hx : 0 < x) (hab : a ≤ b)
    (hsa : 69993 / 160000 < s.re + a) :
    ∃ K : ℝ, ∃ N : ℕ, 0 < K ∧
      ∀ {u t : ℝ}, a ≤ u → u ≤ b → |s.im| + 2 ≤ |t| →
        ‖squarefreeGaussianMellinIntegrand s x ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          K * (|s.im| + |t|) ^ N * Real.exp (-(t ^ (2 : ℕ))) := by
  set M_ab : ℝ := max |a| |b|
  obtain ⟨Cζ, Nζ, hCζ0, hCζ⟩ :=
    _root_.RHTower.exists_bound_norm_riemannZeta_strip (|s.re| + M_ab + 1)
  set δ₀ : ℝ := min (1 / 2) (2 * (s.re + a) - 69993 / 80000)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set d_top : ℝ := max 3 (2 * (s.re + b) + 1)
  have hzf : ∀ z : ℂ, (69993 / 80000 : ℝ) < z.re → riemannZeta z ≠ 0 := fun _ hz =>
    GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
      hz
  obtain ⟨Kb, hKb0, -, hinv_bd⟩ :=
    _root_.RHTower.exists_invZeta_shift_data_of_zeroFree
      (Θ := 69993 / 80000) (by norm_num) (by norm_num) hzf hδ₀_pos hδ₀_lt1 zero_lt_one d_top
  set X_bd : ℝ := max (x ^ a) (x ^ b)
  have hX_nn : 0 ≤ X_bd := (Real.rpow_nonneg hx.le a).trans (le_max_left _ _)
  set E_bd : ℝ := Real.exp (M_ab ^ (2 : ℕ))
  set K : ℝ := (Cζ + 1) * (4 * Kb + 1) * (X_bd + 1) * E_bd + 1
  refine ⟨K, Nζ + 1, by dsimp only [K]; positivity, fun {u t} hua hub ht => ?_⟩
  set z : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hu_abs : |u| ≤ M_ab := by
    rw [abs_le]
    exact ⟨(by dsimp only [M_ab]; linarith [neg_abs_le a, le_max_left |a| |b|] : -M_ab ≤ a).trans hua,
      hub.trans (by dsimp only [M_ab]; linarith [le_abs_self b, le_max_right |a| |b|])⟩
  have hsz_re : |(s + z).re| ≤ |s.re| + M_ab + 1 := by
    rw [Complex.add_re, show z.re = u by simp [z]]
    linarith [abs_add_le s.re u]
  have hsz_im_ge : 1 ≤ |(s + z).im| := by
    rw [Complex.add_im, show z.im = t by simp [z]]
    have htri := abs_sub_abs_le_abs_sub t (-s.im)
    simpa [abs_neg, sub_neg_eq_add, add_comm] using
      (by linarith [abs_nonneg s.im] : 1 ≤ |t| - |-s.im|).trans htri
  have hsz_im_le : |(s + z).im| ≤ |s.im| + |t| := by
    rw [Complex.add_im, show z.im = t by simp [z]]
    exact abs_add_le s.im t
  have hzeta : ‖riemannZeta (s + z)‖ ≤ (Cζ + 1) * (|s.im| + |t|) ^ Nζ := by
    have hrec : ((((s + z).re : ℝ)) : ℂ) + (((s + z).im : ℝ) : ℂ) * Complex.I = s + z :=
      Complex.re_add_im _
    have hbase := hCζ (s + z).re (s + z).im hsz_re hsz_im_ge
    rw [hrec] at hbase
    exact hbase.trans (mul_le_mul (by linarith)
      (pow_le_pow_left₀ (abs_nonneg _) hsz_im_le Nζ) (by positivity) (by positivity))
  have h2sz_mem : 2 * (s + z) ∈ GaloisForLFunctions.HTGeometry.verticalStrip
      (69993 / 80000 + δ₀) d_top := by
    change 69993 / 80000 + δ₀ ≤ (2 * (s + z)).re ∧ (2 * (s + z)).re ≤ d_top
    have hre2 : (2 * (s + z)).re = 2 * (s.re + u) := by simp [z, two_mul]; ring
    rw [hre2]
    exact ⟨by linarith [min_le_right (1 / 2) (2 * (s.re + a) - 69993 / 80000)],
      (by linarith : 2 * (s.re + u) ≤ 2 * (s.re + b) + 1).trans (le_max_right 3 _)⟩
  have hinv : ‖invZeta (2 * (s + z))‖ ≤ (4 * Kb + 1) * (|s.im| + |t|) := by
    have hb0 := hinv_bd (2 * (s + z)) h2sz_mem
    rw [Real.rpow_one] at hb0
    have him2 : |(2 * (s + z)).im| ≤ 2 * (|s.im| + |t|) := by
      rw [show (2 * (s + z)).im = 2 * (s + z).im by simp [two_mul], abs_mul,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      linarith
    have hge2 : 2 ≤ |s.im| + |t| := by linarith [abs_nonneg s.im]
    calc ‖invZeta (2 * (s + z))‖
        ≤ Kb * (2 + |(2 * (s + z)).im|) := hb0
      _ ≤ Kb * (4 * (|s.im| + |t|)) :=
          mul_le_mul_of_nonneg_left (by linarith) hKb0
      _ ≤ (4 * Kb + 1) * (|s.im| + |t|) := by
          rw [← mul_assoc, mul_comm Kb 4, add_mul, one_mul]
          linarith
  have hpow : ‖(x : ℂ) ^ z‖ ≤ X_bd + 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show z.re = u by simp [z]]
    have h1 : x ^ u ≤ X_bd := by
      rcases le_total 1 x with h1x | h1x
      · exact (Real.rpow_le_rpow_of_exponent_le h1x hub).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx h1x hua).trans (le_max_left _ _)
    linarith
  have hker : ‖_root_.RHTower.smoothAFEGaussianKernel z‖ ≤ E_bd * Real.exp (-(t ^ (2 : ℕ))) := by
    rw [_root_.RHTower.smoothAFEGaussianKernel, norm_div, Complex.norm_exp]
    have hz_sq : (z ^ (2 : ℕ)).re = u ^ (2 : ℕ) - t ^ (2 : ℕ) := by
      dsimp only [z]
      simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hznorm1 : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) ≤ |t| := by linarith [abs_nonneg s.im]
        _ = |z.im| := by simp [z]
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hu2 : u ^ (2 : ℕ) ≤ M_ab ^ (2 : ℕ) := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    rw [hz_sq]
    exact (div_le_self (Real.exp_nonneg _) hznorm1).trans
      (by dsimp only [E_bd]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
  rw [squarefreeGaussianMellinIntegrand, squarefreeZetaQuotient, norm_mul, norm_mul, norm_mul]
  have hprod1 : ‖riemannZeta (s + z)‖ * ‖invZeta (2 * (s + z))‖ ≤
      ((Cζ + 1) * (4 * Kb + 1)) * (|s.im| + |t|) ^ (Nζ + 1) := by
    calc ‖riemannZeta (s + z)‖ * ‖invZeta (2 * (s + z))‖
        ≤ ((Cζ + 1) * (|s.im| + |t|) ^ Nζ) * ((4 * Kb + 1) * (|s.im| + |t|)) :=
          mul_le_mul hzeta hinv (norm_nonneg _) (by positivity)
      _ = ((Cζ + 1) * (4 * Kb + 1)) * (|s.im| + |t|) ^ (Nζ + 1) := by
          rw [pow_succ]; ring
  calc (‖riemannZeta (s + z)‖ * ‖invZeta (2 * (s + z))‖) * ‖(x : ℂ) ^ z‖ *
          ‖_root_.RHTower.smoothAFEGaussianKernel z‖
      ≤ (((Cζ + 1) * (4 * Kb + 1)) * (|s.im| + |t|) ^ (Nζ + 1)) * (X_bd + 1) *
          (E_bd * Real.exp (-(t ^ (2 : ℕ)))) := by
        refine mul_le_mul (mul_le_mul hprod1 hpow (norm_nonneg _) (by positivity))
          hker (norm_nonneg _) (by positivity)
    _ ≤ K * (|s.im| + |t|) ^ (Nζ + 1) * Real.exp (-(t ^ (2 : ℕ))) := by
        have hnn : 0 ≤ (|s.im| + |t|) ^ (Nζ + 1) * Real.exp (-(t ^ (2 : ℕ))) := by positivity
        have hrew : (((Cζ + 1) * (4 * Kb + 1)) * (|s.im| + |t|) ^ (Nζ + 1)) * (X_bd + 1) *
            (E_bd * Real.exp (-(t ^ (2 : ℕ)))) =
            ((Cζ + 1) * (4 * Kb + 1) * (X_bd + 1) * E_bd) *
              ((|s.im| + |t|) ^ (Nζ + 1) * Real.exp (-(t ^ (2 : ℕ)))) := by ring
        rw [hrew, mul_assoc K]
        dsimp only [K]
        rw [add_mul, one_mul]
        linarith

private lemma verticalIntegrable_squarefreeGaussianMellinIntegrand_subcritical
    {s : ℂ} {x a : ℝ} (hx : 0 < x) (ha0 : a ≠ 0)
    (hsa_lo : 69993 / 160000 < s.re + a) (hsa_ne1 : s.re + a ≠ 1) :
    Integrable (fun v : ℝ =>
      squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)) := by
  let g : ℝ → ℂ := fun v =>
    squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)
  haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro v
    set u : ℂ := s + ((a : ℂ) + (v : ℂ) * Complex.I)
    have hu_ne1 : u ≠ 1 := fun h => hsa_ne1 (by have := congrArg Complex.re h; simp [u] at this; linarith)
    have hu_lo : 69993 / 160000 < u.re := by simp [u]; linarith
    have h2u_re : 69993 / 80000 < (2 * u).re := by simp [u, two_mul]; linarith
    have hru_ne : _root_.RHTower.zetaResidueUnit (2 * u) ≠ 0 := by
      rcases eq_or_ne (2 * u) 1 with h1 | hne
      · rw [h1, _root_.RHTower.zetaResidueUnit_one]; norm_num
      · exact (_root_.RHTower.Sieve.zetaResidueUnit_ne_zero_iff hne).mpr
          (GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
            h2u_re)
    have hz_ne0 : ((a : ℂ) + (v : ℂ) * Complex.I) ≠ 0 := fun h =>
      ha0 (by have := congrArg Complex.re h; simp at this; exact this)
    dsimp only [g, squarefreeGaussianMellinIntegrand, squarefreeZetaQuotient,
      _root_.RHTower.smoothAFEGaussianKernel]
    refine (((differentiableAt_riemannZeta hu_ne1).continuousAt.comp (by fun_prop)).mul ?_).mul ?_
    · exact ((_root_.RHTower.Sieve.differentiableAt_invZeta hru_ne).continuousAt.comp
        (by fun_prop))
    · exact (((continuous_const_cpow (x : ℂ)).comp (by fun_prop)).continuousAt).mul
        (((Complex.continuous_exp.comp (by fun_prop)).continuousAt).div
          (by fun_prop) hz_ne0)
  set R₀ : ℝ := |s.im| + 2
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  obtain ⟨M_box, hM_box⟩ :=
    (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨K_hi, N_hi, hK_pos, hhi_bd⟩ :=
    exists_high_ordinate_strip_bound_squarefreeIntegrand (s := s) hx (le_refl a) hsa_lo
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_rpow_mul_exp_neg_quarter_sq_le (2 * (N_hi : ℝ))
  set D : ℝ := (max M_box 0 + 1) * Real.exp (R₀ ^ (2 : ℕ) / 2) +
    K_hi * (2 : ℝ) ^ N_hi * C_exp
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul D)
    hg_cont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rcases le_or_gt |v| R₀ with hv_le | hv_gt
  · have hmem : v ∈ Set.Icc (-R₀) R₀ := abs_le.mp hv_le
    have hgb : ‖g v‖ ≤ max M_box 0 + 1 := by
      have := hM_box v hmem
      linarith [le_max_left M_box 0, le_max_right M_box 0]
    have hv2 : v ^ (2 : ℕ) ≤ R₀ ^ (2 : ℕ) := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg v) hv_le 2
    have hexp1 : (1 : ℝ) ≤ Real.exp (R₀ ^ (2 : ℕ) / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖g v‖ ≤ (max M_box 0 + 1) * 1 := by rw [mul_one]; exact hgb
      _ ≤ (max M_box 0 + 1) *
            (Real.exp (R₀ ^ (2 : ℕ) / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ D * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
          have : 0 ≤ K_hi * (2 : ℝ) ^ N_hi * C_exp * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
            positivity
          dsimp only [D]; linarith
  · have hv1 : 1 ≤ |v| := by dsimp only [R₀] at hv_gt; linarith [abs_nonneg s.im]
    have hb := hhi_bd le_rfl le_rfl hv_gt.le
    have hsum_le : (|s.im| + |v|) ^ N_hi ≤ (2 : ℝ) ^ N_hi * |v| ^ (2 * (N_hi : ℝ)) := by
      have h2v : |s.im| + |v| ≤ 2 * |v| := by dsimp only [R₀] at hv_gt; linarith
      calc (|s.im| + |v|) ^ N_hi ≤ (2 * |v|) ^ N_hi :=
            pow_le_pow_left₀ (by positivity) h2v N_hi
        _ = (2 : ℝ) ^ N_hi * |v| ^ (N_hi : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast |v| N_hi]
        _ ≤ (2 : ℝ) ^ N_hi * |v| ^ (2 * (N_hi : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hv1 (by positivity)) (by positivity)
    have hexp_split : Real.exp (-(v ^ (2 : ℕ))) ≤
        Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
      have hv2 : 0 ≤ v ^ (2 : ℕ) := even_two.pow_nonneg v
      rw [← Real.exp_add, sq_abs]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdom := hC_exp hv1
    calc ‖g v‖ ≤ K_hi * (|s.im| + |v|) ^ N_hi * Real.exp (-(v ^ (2 : ℕ))) := hb
      _ ≤ K_hi * ((2 : ℝ) ^ N_hi * |v| ^ (2 * (N_hi : ℝ))) *
            (Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hK_pos.le) hexp_split
            (Real.exp_nonneg _) (by positivity)
      _ = K_hi * (2 : ℝ) ^ N_hi * (|v| ^ (2 * (N_hi : ℝ)) * Real.exp (-|v| ^ (2 : ℕ) / 4)) *
            Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by ring
      _ ≤ (K_hi * (2 : ℝ) ^ N_hi * C_exp) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdom (by positivity)) (Real.exp_nonneg _)
      _ ≤ D * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
          have : 0 ≤ (max M_box 0 + 1) * Real.exp (R₀ ^ (2 : ℕ) / 2) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by positivity
          dsimp only [D]; linarith

private lemma tendsto_squarefreeGaussianMellinIntegrand_horizontal
    {s : ℂ} {x a b ε : ℝ} (hx : 0 < x) (hab : a < b)
    (hsa : 69993 / 160000 < s.re + a) (hε : |ε| = 1) :
    Tendsto (fun T : ℝ =>
      ∫ u : ℝ in a..b,
        squarefreeGaussianMellinIntegrand s x ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨K_hi, N_hi, hK_pos, hhi_bd⟩ :=
    exists_high_ordinate_strip_bound_squarefreeIntegrand (s := s) hx hab.le hsa
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exists_rpow_mul_exp_neg_quarter_sq_le (2 * (N_hi : ℝ))
  set M_const : ℝ := K_hi * (2 : ℝ) ^ N_hi * C_exp * (b - a)
  have hexp0 : Tendsto (fun T : ℝ => M_const * Real.exp (-(T ^ (2 : ℕ)) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(T ^ (2 : ℕ)) / 2) atTop atBot := by
      simpa only [neg_div] using
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).atBot_div_const
          (by norm_num : (0 : ℝ) < 2)
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul M_const
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [eventually_ge_atTop (|s.im| + 2)] with T hT
  have hT1 : 1 ≤ T := by linarith [abs_nonneg s.im]
  have habs_εT : |ε * T| = T := by
    rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  have hbd : ∀ u ∈ Set.uIoc a b,
      ‖squarefreeGaussianMellinIntegrand s x ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I)‖ ≤
        (K_hi * (2 : ℝ) ^ N_hi * C_exp) * Real.exp (-(T ^ (2 : ℕ)) / 2) := by
    intro u hu
    rw [Set.uIoc_of_le hab.le] at hu
    have hb0 := hhi_bd hu.1.le hu.2 (by rw [habs_εT]; exact hT)
    rw [habs_εT] at hb0
    have hεT_sq : (ε * T) ^ (2 : ℕ) = T ^ (2 : ℕ) := by
      have : ε ^ (2 : ℕ) = 1 := by rw [← sq_abs ε, hε, one_pow]
      rw [mul_pow, this, one_mul]
    rw [hεT_sq] at hb0
    have hsum_le : (|s.im| + T) ^ N_hi ≤ (2 : ℝ) ^ N_hi * T ^ (2 * (N_hi : ℝ)) := by
      calc (|s.im| + T) ^ N_hi ≤ (2 * T) ^ N_hi :=
            pow_le_pow_left₀ (by positivity) (by linarith) N_hi
        _ = (2 : ℝ) ^ N_hi * T ^ (N_hi : ℝ) := by rw [mul_pow, ← Real.rpow_natCast T N_hi]
        _ ≤ (2 : ℝ) ^ N_hi * T ^ (2 * (N_hi : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hT1 (by positivity)) (by positivity)
    have hexp_split : Real.exp (-(T ^ (2 : ℕ))) ≤
        Real.exp (-T ^ (2 : ℕ) / 4) * Real.exp (-(T ^ (2 : ℕ)) / 2) := by
      have hT2 : 0 ≤ T ^ (2 : ℕ) := pow_nonneg (by linarith) 2
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdom : T ^ (2 * (N_hi : ℝ)) * Real.exp (-T ^ (2 : ℕ) / 4) ≤ C_exp := hC_exp hT1
    calc ‖squarefreeGaussianMellinIntegrand s x ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I)‖
        ≤ K_hi * (|s.im| + T) ^ N_hi * Real.exp (-(T ^ (2 : ℕ))) := hb0
      _ ≤ K_hi * ((2 : ℝ) ^ N_hi * T ^ (2 * (N_hi : ℝ))) *
            (Real.exp (-T ^ (2 : ℕ) / 4) * Real.exp (-(T ^ (2 : ℕ)) / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hK_pos.le) hexp_split
            (Real.exp_nonneg _) (by positivity)
      _ = K_hi * (2 : ℝ) ^ N_hi * (T ^ (2 * (N_hi : ℝ)) * Real.exp (-T ^ (2 : ℕ) / 4)) *
            Real.exp (-(T ^ (2 : ℕ)) / 2) := by ring
      _ ≤ (K_hi * (2 : ℝ) ^ N_hi * C_exp) * Real.exp (-(T ^ (2 : ℕ)) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdom (by positivity)) (Real.exp_nonneg _)
  calc ‖∫ u : ℝ in a..b,
          squarefreeGaussianMellinIntegrand s x ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I)‖
      ≤ ((K_hi * (2 : ℝ) ^ N_hi * C_exp) * Real.exp (-(T ^ (2 : ℕ)) / 2)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = M_const * Real.exp (-(T ^ (2 : ℕ)) / 2) := by
        rw [abs_of_pos (sub_pos.mpr hab)]; dsimp only [M_const]; ring

/-- **Sub-Critical Two-Pole Gaussian Squarefree Mellin Shift (`69993 / 160000 < s.re + a < 1 < s.re + b`):**
for every `s ≠ 1`, `x > 0`, and `a < 0 < b` with `69993 / 160000 < s.re + a < 1 < s.re + b`,
shifting `squarefreeGaussianMellinIntegrand s x` from `Re z = b` across `z = 1 - s` and `z = 0`
into the sub-critical zero-free strip `69993 / 160000 < Re(s + z) < 1 / 2` gives
`∑' n, μ(n+1)^2 (n+1)^{-s} Φ((n+1)/x) = G_sqf(s) + (6/π^2) PoleResidue(s, x) + M_sqf(a, s, x)`. -/
theorem tsum_gaussianSquarefree_eq_quotient_add_residue_add_mellinAt_neg
    {s : ℂ} (hs1 : s ≠ 1) {x a b : ℝ} (hx : 0 < x)
    (ha0 : a < 0) (h0b : 0 < b)
    (hsa_lo : 69993 / 160000 < s.re + a) (hsa_hi : s.re + a < 1) (hsb : 1 < s.re + b) :
    (∑' n : ℕ, ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) *
        ((n + 1 : ℕ) : ℂ) ^ (-s) * _root_.RHTower.smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x)) =
      squarefreeZetaQuotient s +
        (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x +
        squarefreeGaussianMellinAt a s x := by
  rw [← squarefreeGaussianMellinAt_eq_tsum_smoothAFECutoff hx h0b hsb]
  have hab : a < b := ha0.trans h0b
  have hs_lo : 69993 / 160000 < s.re := by linarith
  let F : ℂ → ℂ := squarefreeGaussianMellinIntegrand s x
  have hright_int : Integrable (fun v : ℝ => F ((b : ℂ) + (v : ℂ) * Complex.I)) :=
    verticalIntegrable_squarefreeGaussianMellinIntegrand_subcritical hx h0b.ne'
      (by linarith) hsb.ne'
  have hleft_int : Integrable (fun v : ℝ => F ((a : ℂ) + (v : ℂ) * Complex.I)) :=
    verticalIntegrable_squarefreeGaussianMellinIntegrand_subcritical hx ha0.ne hsa_lo hsa_hi.ne
  have hright := MeasureTheory.intervalIntegral_tendsto_integral hright_int
    Filter.tendsto_neg_atTop_atBot tendsto_id
  have hleft := MeasureTheory.intervalIntegral_tendsto_integral hleft_int
    Filter.tendsto_neg_atTop_atBot tendsto_id
  have htop : Tendsto (fun T : ℝ => ∫ u : ℝ in a..b, F ((u : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine (tendsto_squarefreeGaussianMellinIntegrand_horizontal hx hab hsa_lo
      (ε := 1) (by norm_num)).congr fun T => ?_
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]; congr 1; push_cast; ring
  have hbot : Tendsto (fun T : ℝ => ∫ u : ℝ in a..b, F ((u : ℂ) - (T : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine (tendsto_squarefreeGaussianMellinIntegrand_horizontal hx hab hsa_lo
      (ε := -1) (by norm_num)).congr fun T => ?_
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [F]; congr 1; push_cast; ring
  have hcomb := ((hbot.sub htop).add (hright.const_smul Complex.I)).sub
    (hleft.const_smul Complex.I)
  have hR_anal := analyticOnNhd_squarefreeGaussianPoleRemainder hs_lo hx
  have hev : ∀ᶠ T : ℝ in atTop,
      ((∫ u : ℝ in a..b, F ((u : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ u : ℝ in a..b, F ((u : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I • (∫ v : ℝ in (-T)..T, F ((b : ℂ) + (v : ℂ) * Complex.I))) -
        Complex.I • (∫ v : ℝ in (-T)..T, F ((a : ℂ) + (v : ℂ) * Complex.I)) =
        2 * Real.pi * Complex.I *
          (squarefreeZetaQuotient s +
            (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x) := by
    filter_upwards [eventually_gt_atTop (|s.im| + 1)] with T hT
    have hT_pos : 0 < T := lt_of_le_of_lt (abs_nonneg s.im) (by linarith)
    have habs := abs_lt.mp (by linarith : |s.im| < T)
    set z₁ : ℂ := (a : ℂ) - (T : ℂ) * Complex.I
    set z₂ : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
    have hsub : (uIcc z₁.re z₂.re ×ℂ uIcc z₁.im z₂.im) ⊆
        {z : ℂ | 69993 / 160000 < (s + z).re} := by
      intro z hz
      rw [Complex.mem_reProdIm] at hz
      have hre_z1 : z₁.re = a := by simp [z₁]
      have hre_z2 : z₂.re = b := by simp [z₂]
      rw [hre_z1, hre_z2, Set.uIcc_of_le hab.le] at hz
      change (69993 / 160000 : ℝ) < (s + z).re
      rw [Complex.add_re]
      linarith [hz.1.1]
    have hbox := rectIntegral_eq_two_pole_residues_on
      (F := F) (R := squarefreeGaussianPoleRemainder s x)
      (p := 0) (q := 1 - s)
      (rp := squarefreeZetaQuotient s)
      (rq := (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x)
      (z₁ := z₁) (z₂ := z₂)
      (by simp [z₁]; exact ha0) (by simp [z₂]; exact h0b)
      (by simp [z₁]; linarith) (by simp [z₂]; exact hT_pos)
      (by simp [z₁]; linarith) (by simp [z₂]; linarith)
      (by simp [z₁]; linarith) (by simp [z₂]; linarith)
      hsub hR_anal
      (fun z hz0 hzρ => by
        simpa only [F, sub_zero, add_assoc] using
          squarefreeGaussianMellinIntegrand_eq_two_poles_add_remainder hs1 hz0 hzρ)
    simpa [_root_.RHTower.rectIntegral, z₁, z₂, F, sub_eq_add_neg] using hbox
  have hinf := tendsto_nhds_unique (hcomb.congr' hev) tendsto_const_nhds
  let R_int : ℂ := ∫ v : ℝ, F ((b : ℂ) + (v : ℂ) * Complex.I)
  let L_int : ℂ := ∫ v : ℝ, F ((a : ℂ) + (v : ℂ) * Complex.I)
  have hcancel : R_int - L_int =
      (2 * Real.pi : ℂ) *
        (squarefreeZetaQuotient s +
          (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa [R_int, L_int, smul_eq_mul, mul_sub, mul_assoc, mul_left_comm, mul_comm] using hinf
  have hinv : (((1 / (2 * Real.pi) : ℝ) : ℂ)) * (2 * Real.pi : ℂ) = 1 := by
    push_cast; field_simp [Real.pi_ne_zero]
  unfold squarefreeGaussianMellinAt
  rw [Complex.real_smul, Complex.real_smul]
  have hmul := congrArg (fun z : ℂ => (((1 / (2 * Real.pi) : ℝ) : ℂ)) * z) hcancel
  rw [mul_sub, ← mul_assoc, hinv, one_mul] at hmul
  dsimp only [R_int, L_int, F] at hmul
  linear_combination hmul

/-! ### Part 2: Reflected Subconvex Growth of `squarefreeZetaQuotient` on Sub-Critical Vertical Lines -/

/-- **Reflected Subconvex Left-Line Bound on `squarefreeZetaQuotient` (`69993 / 160000 < σ₁ < 1 / 2`):**
for every `σ₁ ∈ (69993 / 160000, 1 / 2)` and `ε > 0`, there exists `C > 0` such that across all
`t ∈ ℝ`, `‖squarefreeZetaQuotient (σ₁ + i t)‖ ≤ C * (1 + |t|) ^ (1 / 2 - 2 * σ₁ / 3 + ε)`. -/
theorem exists_subconvex_squarefreeZetaQuotient_leftLine_bound
    {σ₁ : ℝ} (hσ₁_lo : 69993 / 160000 < σ₁) (hσ₁_hi : σ₁ < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖squarefreeZetaQuotient ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ ((1 / 2 : ℝ) - 2 * σ₁ / 3 + ε) := by
  have hσ₁_pos : 0 < σ₁ := lt_trans (by norm_num) hσ₁_lo
  obtain ⟨η₀, hη₀_def⟩ : ∃ η₀ : ℝ, η₀ = min (1 / 2) (ε / 4) := ⟨_, rfl⟩
  have hη₀_pos : 0 < η₀ := by rw [hη₀_def]; exact lt_min (by norm_num) (by linarith)
  have hη₀_half : η₀ ≤ 1 / 2 := by rw [hη₀_def]; exact min_le_left _ _
  have hη₀_ε : 2 * η₀ ≤ ε / 2 := by
    rw [hη₀_def]; linarith [min_le_right (1 / 2) (ε / 4)]
  obtain ⟨C_sub, hC_sub_pos, hC_sub⟩ :=
    _root_.RHTower.exists_norm_riemannZeta_le_subconvex hη₀_pos hη₀_half
  -- Compact bound on `‖ζ((1 - σ₁) - i t)‖` for `|t| ≤ 8`:
  have hcont_refl : Continuous (fun t : ℝ =>
      riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h
    have := congrArg Complex.re h; simp at this; linarith
  obtain ⟨M₈, hM₈⟩ :=
    (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn hcont_refl.continuousOn
  have hexp_sub : (1 / 6 + η₀) * (1 + η₀ - (1 - σ₁)) / (1 / 2 + η₀) ≤ σ₁ / 3 + ε / 2 := by
    have hstep : (1 / 6 + η₀) * (1 + η₀ - (1 - σ₁)) / (1 / 2 + η₀) ≤ σ₁ / 3 + 2 * η₀ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 / 2 + η₀)]
      have hid : (σ₁ / 3 + 2 * η₀) * (1 / 2 + η₀) - (1 / 6 + η₀) * (1 + η₀ - (1 - σ₁)) =
          η₀ * (5 / 6 - 2 * σ₁ / 3) + η₀ ^ (2 : ℕ) := by ring
      have h1 : 0 ≤ η₀ * (5 / 6 - 2 * σ₁ / 3) := mul_nonneg hη₀_pos.le (by linarith)
      have h2 : 0 ≤ η₀ ^ (2 : ℕ) := pow_nonneg hη₀_pos.le 2
      linarith only [hid, h1, h2]
    linarith only [hstep, hη₀_ε]
  have hζ_refl : ∀ t : ℝ,
      ‖riemannZeta (1 - ((σ₁ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (max M₈ 0 + C_sub + 1) * (1 + |t|) ^ (σ₁ / 3 + ε / 2) := by
    intro t
    have h1_ge1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hrew : (1 : ℂ) - ((σ₁ : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew]
    rcases le_or_gt |t| 8 with ht8 | ht8
    · have hb := hM₈ t (abs_le.mp ht8)
      have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ (σ₁ / 3 + ε / 2) :=
        Real.one_le_rpow h1_ge1 (by positivity)
      calc ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖
          ≤ max M₈ 0 + C_sub + 1 := by linarith [le_max_left M₈ 0, le_max_right M₈ 0]
        _ ≤ (max M₈ 0 + C_sub + 1) * (1 + |t|) ^ (σ₁ / 3 + ε / 2) :=
            le_mul_of_one_le_right (by positivity) hpow1
    · have hnorm_abs :
          ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ =
            ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖ := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
          have hconj : (((1 - σ₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
              conj (((1 - σ₁ : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
            apply Complex.ext <;> simp
          rw [hconj, riemannZeta_conj, Complex.norm_conj]
        · rw [abs_of_nonpos ht0]
      rw [hnorm_abs]
      have hsc := hC_sub (1 - σ₁) |t| (by linarith) (by linarith) ht8.le
      calc ‖riemannZeta (((1 - σ₁ : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖
          ≤ C_sub * |t| ^ ((1 / 6 + η₀) * (1 + η₀ - (1 - σ₁)) / (1 / 2 + η₀)) := hsc
        _ ≤ C_sub * (1 + |t|) ^ ((1 / 6 + η₀) * (1 + η₀ - (1 - σ₁)) / (1 / 2 + η₀)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) (by linarith) ?_)
              hC_sub_pos.le
            exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        _ ≤ C_sub * (1 + |t|) ^ (σ₁ / 3 + ε / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le h1_ge1 hexp_sub) hC_sub_pos.le
        _ ≤ (max M₈ 0 + C_sub + 1) * (1 + |t|) ^ (σ₁ / 3 + ε / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_right M₈ 0]) (by positivity)
  -- Archimedean factor on `Re u = σ₁ = 1 / 2 - (1 / 2 - σ₁)`:
  obtain ⟨K_chi, hK_chi_nn, hK_chi⟩ :=
    _root_.RHTower.exists_norm_zetaChi_fixed_left_line_le_rpow
      (a := 1 / 2 - σ₁) (by linarith) (by linarith)
  -- Subpolynomial `invZeta` factor on `Re(2u) = 2σ₁ > 69993 / 80000`:
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ δ₁ : ℝ, δ₁ = min (1 / 2) (2 * σ₁ - 69993 / 80000) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := by rw [hδ₁_def]; exact lt_min (by norm_num) (by linarith)
  have hδ₁_lt1 : δ₁ < 1 := by rw [hδ₁_def]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hzf : ∀ z : ℂ, (69993 / 80000 : ℝ) < z.re → riemannZeta z ≠ 0 := fun _ hz =>
    GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
      hz
  obtain ⟨Kb, hKb_nn, -, hinv_bd⟩ :=
    _root_.RHTower.exists_invZeta_shift_data_of_zeroFree
      (Θ := 69993 / 80000) (by norm_num) (by norm_num) hzf hδ₁_pos hδ₁_lt1 (half_pos hε) 2
  set C_tot : ℝ := (K_chi + 1) * (max M₈ 0 + C_sub + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) + 1
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, fun t => ?_⟩
  set u : ℂ := (σ₁ : ℂ) + (t : ℂ) * Complex.I
  have hu_pos : (0 : ℝ) < 1 + |t| := by positivity
  have hu0 : u ≠ 0 := fun h => by have := congrArg Complex.re h; simp [u] at this; linarith
  have hu1 : u ≠ 1 := fun h => by have := congrArg Complex.re h; simp [u] at this; linarith
  have hG_ne : Complex.Gammaℝ (1 - u) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp [u]; linarith)
  have hchi_u : ‖_root_.RHTower.zetaChi u‖ ≤ (K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁) := by
    have hrew_u : u = ((1 / 2 - (1 / 2 - σ₁) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [u]; push_cast; ring
    rw [hrew_u]
    have hmax_le : max 1 |t| ≤ 1 + |t| := max_le (by linarith [abs_nonneg t]) (by linarith)
    calc ‖_root_.RHTower.zetaChi (((1 / 2 - (1 / 2 - σ₁) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ K_chi * (max 1 |t|) ^ (1 / 2 - σ₁) := hK_chi t
      _ ≤ (K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁) :=
          mul_le_mul (by linarith)
            (Real.rpow_le_rpow (by positivity) hmax_le (by linarith))
            (by positivity) (by positivity)
  have hζ_u : ‖riemannZeta u‖ ≤
      ((K_chi + 1) * (max M₈ 0 + C_sub + 1)) * (1 + |t|) ^ (1 / 2 - 2 * σ₁ / 3 + ε / 2) := by
    rw [_root_.RHTower.zeta_eq_zetaChi_mul hu0 hu1 hG_ne, norm_mul]
    calc ‖_root_.RHTower.zetaChi u‖ * ‖riemannZeta (1 - u)‖
        ≤ ((K_chi + 1) * (1 + |t|) ^ (1 / 2 - σ₁)) *
            ((max M₈ 0 + C_sub + 1) * (1 + |t|) ^ (σ₁ / 3 + ε / 2)) :=
          mul_le_mul hchi_u (hζ_refl t) (norm_nonneg _) (by positivity)
      _ = ((K_chi + 1) * (max M₈ 0 + C_sub + 1)) *
            ((1 + |t|) ^ (1 / 2 - σ₁) * (1 + |t|) ^ (σ₁ / 3 + ε / 2)) := by ring
      _ = ((K_chi + 1) * (max M₈ 0 + C_sub + 1)) *
            (1 + |t|) ^ (1 / 2 - 2 * σ₁ / 3 + ε / 2) := by
          rw [← Real.rpow_add hu_pos]; congr 2; ring
  have h2u_mem : 2 * u ∈ GaloisForLFunctions.HTGeometry.verticalStrip
      (69993 / 80000 + δ₁) 2 := by
    change 69993 / 80000 + δ₁ ≤ (2 * u).re ∧ (2 * u).re ≤ 2
    have hre2 : (2 * u).re = 2 * σ₁ := by simp [u, two_mul]; ring
    rw [hre2]
    exact ⟨by rw [hδ₁_def]; linarith [min_le_right (1 / 2) (2 * σ₁ - 69993 / 80000)],
      by linarith⟩
  have hinv_u : ‖invZeta (2 * u)‖ ≤ ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2) := by
    have hb0 := hinv_bd (2 * u) h2u_mem
    have him2 : |(2 * u).im| = 2 * |t| := by
      rw [show (2 * u).im = 2 * t by simp [u, two_mul], abs_mul,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    rw [him2, show 2 + 2 * |t| = 2 * (1 + |t|) by ring,
      Real.mul_rpow zero_le_two hu_pos.le] at hb0
    calc ‖invZeta (2 * u)‖ ≤ Kb * ((2 : ℝ) ^ (ε / 2) * (1 + |t|) ^ (ε / 2)) := hb0
      _ ≤ ((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2) := by
          have : 0 ≤ (2 : ℝ) ^ (ε / 2) * (1 + |t|) ^ (ε / 2) := by positivity
          rw [mul_assoc, add_mul, one_mul]
          linarith
  rw [squarefreeZetaQuotient, norm_mul]
  calc ‖riemannZeta u‖ * ‖invZeta (2 * u)‖
      ≤ (((K_chi + 1) * (max M₈ 0 + C_sub + 1)) * (1 + |t|) ^ (1 / 2 - 2 * σ₁ / 3 + ε / 2)) *
          (((Kb + 1) * (2 : ℝ) ^ (ε / 2)) * (1 + |t|) ^ (ε / 2)) :=
        mul_le_mul hζ_u hinv_u (norm_nonneg _) (by positivity)
    _ = ((K_chi + 1) * (max M₈ 0 + C_sub + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2))) *
          ((1 + |t|) ^ (1 / 2 - 2 * σ₁ / 3 + ε / 2) * (1 + |t|) ^ (ε / 2)) := by ring
    _ = ((K_chi + 1) * (max M₈ 0 + C_sub + 1) * ((Kb + 1) * (2 : ℝ) ^ (ε / 2))) *
          (1 + |t|) ^ ((1 / 2 : ℝ) - 2 * σ₁ / 3 + ε) := by
        rw [← Real.rpow_add hu_pos]; congr 2; ring
    _ ≤ C_tot * (1 + |t|) ^ ((1 / 2 : ℝ) - 2 * σ₁ / 3 + ε) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (by positivity)

/-! ### Part 3: Direct Pure-Squarefree Cutoff Compression Across the Closed Right Strip -/

private lemma norm_smoothAFEZetaShiftedPoleResidue_le_of_ge_half
    {σ_max : ℝ} {s : ℂ} (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ σ_max) (him : 184 < |s.im|)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖_root_.RHTower.smoothAFEZetaShiftedPoleResidue s x‖ ≤
      x ^ (1 / 2 : ℝ) * Real.exp ((1 + |σ_max|) ^ (2 : ℕ) - s.im ^ (2 : ℕ)) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have h1s_ne : 1 - s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    rw [this, abs_zero] at him; linarith
  have hnorm_1s : 1 ≤ ‖1 - s‖ := by
    calc (1 : ℝ) ≤ |s.im| := by linarith
      _ = |(1 - s).im| := by simp
      _ ≤ ‖1 - s‖ := Complex.abs_im_le_norm (1 - s)
  rw [_root_.RHTower.smoothAFEZetaShiftedPoleResidue, norm_div]
  refine (div_le_self (norm_nonneg _) hnorm_1s).trans ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.norm_exp]
  have hpow : x ^ (1 - s).re ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by simp; linarith)
  have hre_sq : ((1 - s) ^ (2 : ℕ)).re ≤ (1 + |σ_max|) ^ (2 : ℕ) - s.im ^ (2 : ℕ) := by
    have habs_1s : |1 - s.re| ≤ 1 + |σ_max| := by
      rw [abs_le]
      constructor
      · linarith [le_abs_self σ_max]
      · linarith
    have hsq : (1 - s.re) ^ (2 : ℕ) ≤ (1 + |σ_max|) ^ (2 : ℕ) := by
      rw [← sq_abs (1 - s.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_1s 2
    have hid : ((1 - s) ^ (2 : ℕ)).re = (1 - s.re) ^ (2 : ℕ) - s.im ^ (2 : ℕ) := by
      simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    linarith
  exact mul_le_mul hpow (Real.exp_le_exp.mpr hre_sq) (Real.exp_nonneg _) (by positivity)

private lemma summable_gaussianSquarefree_direct {A : ℝ} (hA : 0 < A)
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hsA : 1 < s.re + A) :
    Summable (fun n : ℕ =>
      ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) *
        _root_.RHTower.smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x)) := by
  have hdir := summable_smoothAFE_direct hA hx hsA
  refine Summable.of_norm_bounded hdir.norm fun n => ?_
  rw [mul_assoc, norm_mul]
  have hmu : ‖((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases ArithmeticFunction.moebius_eq_or (n + 1) with h | h | h <;> simp [h]
  exact mul_le_of_le_one_left (norm_nonneg _) hmu

private lemma summable_norm_nat_add_sqf {f : ℕ → ℂ} (hf : Summable f) (k : ℕ) :
    Summable (fun j : ℕ => ‖f (j + k)‖) :=
  (summable_nat_add_iff (f := fun n : ℕ => ‖f n‖) k).mpr hf.norm

/-- **Black-Box Sub-Critical Left-Line-to-Section Transfer Theorem (`σ₀ ≤ Re s ≤ σ_max`, `184 < |Im s|`):**
for any sub-critical line `σ₁ ∈ (69993 / 160000, 1 / 2)` where
`‖squarefreeZetaQuotient (σ₁ + i t)‖ ≤ C_sub * (1 + |t|) ^ p` (`p > 0`), and any
`1 / 2 ≤ σ₀ ≤ σ_max`, `α > 0`, `η > 0`, `c > 0` satisfying `-α * (σ₀ - σ₁) + p ≤ -c`, the single
pure nonnegative-weight polynomial `gaussianSquarefreeSection (|s.im| ^ α) ⌈|s.im| ^ (α + η)⌉₊ s`
approximates `ζ(s) / ζ(2s)` within `C * |s.im| ^ (-c)` across all `σ₀ ≤ s.re ≤ σ_max`, `184 < |s.im|`. -/
theorem exists_direct_gaussianSquarefreeSection_of_leftLine_bound
    {σ₁ p C_sub σ₀ σ_max α η c : ℝ}
    (hσ₁_lo : 69993 / 160000 < σ₁) (hσ₁_hi : σ₁ < 1 / 2)
    (hp_pos : 0 < p) (hC_sub_pos : 0 < C_sub)
    (hC_sub : ∀ t : ℝ,
      ‖squarefreeZetaQuotient ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_sub * (1 + |t|) ^ p)
    (hσ₀ : 1 / 2 ≤ σ₀) (_hσ_max : σ₀ ≤ σ_max)
    (hα_pos : 0 < α) (hη : 0 < η) (hc_pos : 0 < c)
    (hexp_net : -α * (σ₀ - σ₁) + p ≤ -c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ_max → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ α) (Nat.ceil (|s.im| ^ (α + η))) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  have hI_gauss : Integrable (fun v : ℝ => (1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))) := by
    obtain ⟨K_v, _, hK_v⟩ := exists_rpow_mul_exp_neg_quarter_sq_le p
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((2 : ℝ) ^ p * Real.exp (1 / 2) + (2 : ℝ) ^ p * K_v))
      (by
        have hc1 : Continuous (fun v : ℝ => (1 + |v|) ^ p) :=
          (continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hp_pos.le
        exact (hc1.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt |v| 1 with hv1 | hv1
    · have h1 : (1 + |v|) ^ p ≤ (2 : ℝ) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
      have h2 : Real.exp (-(v ^ (2 : ℕ))) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
        have hv2 : 0 ≤ v ^ (2 : ℕ) := even_two.pow_nonneg v
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc (1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))
          ≤ (2 : ℝ) ^ p * (Real.exp (1 / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ p * Real.exp (1 / 2) + (2 : ℝ) ^ p * K_v) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
            have : 0 ≤ (2 : ℝ) ^ p * K_v * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by positivity
            linarith
    · have h1 : (1 + |v|) ^ p ≤ (2 : ℝ) ^ p * |v| ^ p := by
        calc (1 + |v|) ^ p ≤ (2 * |v|) ^ p :=
              Real.rpow_le_rpow (by positivity) (by linarith) hp_pos.le
          _ = (2 : ℝ) ^ p * |v| ^ p := Real.mul_rpow zero_le_two (abs_nonneg v)
      have h2 : Real.exp (-(v ^ (2 : ℕ))) ≤
          Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
        have hv2 : 0 ≤ v ^ (2 : ℕ) := even_two.pow_nonneg v
        rw [← Real.exp_add, sq_abs]
        exact Real.exp_le_exp.mpr (by linarith)
      have hd := hK_v hv1.le
      calc (1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))
          ≤ ((2 : ℝ) ^ p * |v| ^ p) *
              (Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ p * (|v| ^ p * Real.exp (-|v| ^ (2 : ℕ) / 4)) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by ring
        _ ≤ ((2 : ℝ) ^ p * K_v) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.exp_nonneg _)
        _ ≤ ((2 : ℝ) ^ p * Real.exp (1 / 2) + (2 : ℝ) ^ p * K_v) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
            have : 0 ≤ (2 : ℝ) ^ p * Real.exp (1 / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
              positivity
            linarith
  obtain ⟨I_g, hIg_def⟩ : ∃ I_g : ℝ, I_g = ∫ v : ℝ, (1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ))) :=
    ⟨_, rfl⟩
  have hIg_nn : 0 ≤ I_g := by
    rw [hIg_def]; exact integral_nonneg fun _ => by positivity
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = max 2 (Nat.ceil ((α + 2 * c + 2) / η)) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by rw [hA_def]; exact le_max_left _ _
  have hA_η : α + 2 * c + 2 ≤ (A : ℝ) * η := by
    have hc1 : (α + 2 * c + 2) / η ≤ (Nat.ceil ((α + 2 * c + 2) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((α + 2 * c + 2) / η) : ℝ) ≤ (A : ℝ) := by
      rw [hA_def]; exact Nat.cast_le.mpr (le_max_right 2 _)
    exact (div_le_iff₀ hη).mp (hc1.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_pole, hK_pole_pos, hK_pole⟩ := exists_rpow_mul_exp_neg_quarter_sq_le (α / 2 + c)
  obtain ⟨C_mel, hC_mel_def⟩ : ∃ C_mel : ℝ,
      C_mel = (1 / (2 * Real.pi)) * C_sub * (2 : ℝ) ^ p *
        (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * I_g := ⟨_, rfl⟩
  have hC_mel_nn : 0 ≤ C_mel := by rw [hC_mel_def]; positivity
  obtain ⟨C_pole, hC_pole_def⟩ : ∃ C_pole : ℝ,
      C_pole = Real.exp ((1 + |σ_max|) ^ (2 : ℕ)) * K_pole := ⟨_, rfl⟩
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ C_tot : ℝ, C_tot = C_mel + C_pole + C_dir + 1 := ⟨_, rfl⟩
  refine ⟨C_tot, by rw [hC_tot_def]; positivity, fun s hlo hhi him => ?_⟩
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = |s.im| := ⟨_, rfl⟩
  rw [← hτ_def]
  have hτ1 : 1 ≤ τ := by rw [hτ_def]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  obtain ⟨x₀, hx₀_def⟩ : ∃ x₀ : ℝ, x₀ = τ ^ α := ⟨_, rfl⟩
  rw [← hx₀_def]
  have hx₀_ge1 : 1 ≤ x₀ := by rw [hx₀_def]; exact Real.one_le_rpow hτ1 hα_pos.le
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ, X = Nat.ceil (τ ^ (α + η)) := ⟨_, rfl⟩
  rw [← hX_def]
  have hX1 : 1 ≤ X := by rw [hX_def]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hτ_pos _)
  have hX_ge : τ ^ (α + η) ≤ (X : ℝ) := by rw [hX_def]; exact Nat.le_ceil _
  have hs_ne1 : s ≠ 1 := fun h => by
    rw [h, Complex.one_im, abs_zero] at him; linarith
  have hs_ne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
    rw [h, Complex.ofReal_im, abs_zero] at him; linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = σ₁ - s.re := ⟨_, rfl⟩
  have ha_neg : a < 0 := by rw [ha_def]; linarith
  have hsa_eq : s.re + a = σ₁ := by rw [ha_def]; ring
  have hmellin := tsum_gaussianSquarefree_eq_quotient_add_residue_add_mellinAt_neg
    hs_ne1 hx₀_pos ha_neg (b := 2) (by norm_num)
    (by rw [hsa_eq]; exact hσ₁_lo) (by rw [hsa_eq]; linarith) (by linarith)
  rw [squarefreeZetaQuotient_eq_div hs_ne_half] at hmellin
  have hsA : 1 < s.re + (A : ℝ) := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith
  have hsum_sqf := summable_gaussianSquarefree_direct hA_pos hx₀_pos hsA
  have hprefix :
      (∑ n ∈ Finset.range X,
        ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) *
          _root_.RHTower.smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x₀)) =
      gaussianSquarefreeSection x₀ X s := by
    unfold gaussianSquarefreeSection
    refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro n _; omega
    · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
    · intro n _; rfl
  have hsplit_dir :
      gaussianSquarefreeSection x₀ X s - riemannZeta s / riemannZeta (2 * s) =
        (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x₀ +
        squarefreeGaussianMellinAt a s x₀ -
        ∑' j : ℕ,
          ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀) := by
    have hts := hsum_sqf.sum_add_tsum_nat_add X
    rw [hprefix] at hts
    have hts' :
        (∑' j : ℕ,
          ((((μ ((j + X) + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x₀)) =
        ∑' j : ℕ,
          ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀) :=
      tsum_congr fun j => by simp only [Nat.add_assoc]
    rw [hts'] at hts
    linear_combination hmellin - hts
  rw [hsplit_dir]
  have hb_mel : ‖squarefreeGaussianMellinAt a s x₀‖ ≤ C_mel * τ ^ (-c) := by
    unfold squarefreeGaussianMellinAt
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    have hint_a := verticalIntegrable_squarefreeGaussianMellinIntegrand_subcritical
      hx₀_pos ha_neg.ne (by rw [hsa_eq]; exact hσ₁_lo) (by rw [hsa_eq]; linarith)
    have hpt_a : ∀ v : ℝ,
        ‖squarefreeGaussianMellinIntegrand s x₀ ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) *
            ((1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))) := by
      intro v
      have hcoord : s + ((a : ℂ) + (v : ℂ) * Complex.I) =
          (σ₁ : ℂ) + ((s.im + v : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, ha_def]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im]
          ring
      have hG_le := hC_sub (s.im + v)
      have h1sv : (1 + |s.im + v|) ^ p ≤ (2 : ℝ) ^ p * τ ^ p * (1 + |v|) ^ p := by
        have hbase : 1 + |s.im + v| ≤ (2 * τ) * (1 + |v|) := by
          have htri := abs_add_le s.im v
          have hmv : 0 ≤ τ * |v| := mul_nonneg hτ_pos.le (abs_nonneg v)
          rw [← hτ_def] at htri
          linarith
        calc (1 + |s.im + v|) ^ p
            ≤ ((2 * τ) * (1 + |v|)) ^ p := Real.rpow_le_rpow (by positivity) hbase hp_pos.le
          _ = (2 : ℝ) ^ p * τ ^ p * (1 + |v|) ^ p := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow zero_le_two hτ_pos.le]
      have hxpow : ‖(x₀ : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ τ ^ (-α * (σ₀ - σ₁)) := by
        have hre_av : ((a : ℂ) + (v : ℂ) * Complex.I).re = a := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos, hre_av, hx₀_def, ha_def,
          ← Real.rpow_mul hτ_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
        have h1 : α * (σ₁ - s.re) ≤ α * (σ₁ - σ₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        linarith
      have hker_a : ‖_root_.RHTower.smoothAFEGaussianKernel ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * Real.exp (-(v ^ (2 : ℕ))) := by
        have hk0 := _root_.RHTower.norm_smoothAFEGaussianKernel_vertical_le_of_ne ha_neg.ne v
        have ha_abs : 1 / 2 - σ₁ ≤ |a| := by
          rw [abs_of_neg ha_neg, ha_def]; linarith
        have ha_sq : a ^ (2 : ℕ) ≤ σ_max ^ (2 : ℕ) := by
          have : |a| ≤ σ_max := by
            rw [abs_of_neg ha_neg, ha_def]; linarith
          rw [← sq_abs a]
          exact pow_le_pow_left₀ (abs_nonneg a) this 2
        refine hk0.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
        calc Real.exp (a ^ (2 : ℕ)) / |a|
            ≤ Real.exp (σ_max ^ (2 : ℕ)) / |a| :=
              div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ha_sq) (abs_nonneg a)
          _ ≤ Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁) :=
              div_le_div_of_nonneg_left (Real.exp_nonneg _) (by linarith) ha_abs
      have hτ_comb : τ ^ p * τ ^ (-α * (σ₀ - σ₁)) ≤ τ ^ (-c) := by
        rw [← Real.rpow_add hτ_pos]
        exact Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      rw [squarefreeGaussianMellinIntegrand, hcoord, norm_mul, norm_mul]
      calc ‖squarefreeZetaQuotient ((σ₁ : ℂ) + ((s.im + v : ℝ) : ℂ) * Complex.I)‖ *
              ‖(x₀ : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)‖ *
              ‖_root_.RHTower.smoothAFEGaussianKernel ((a : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ (C_sub * ((2 : ℝ) ^ p * τ ^ p * (1 + |v|) ^ p)) *
              (τ ^ (-α * (σ₀ - σ₁))) *
              ((Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * Real.exp (-(v ^ (2 : ℕ)))) := by
            refine mul_le_mul
              (mul_le_mul (hG_le.trans (mul_le_mul_of_nonneg_left h1sv hC_sub_pos.le))
                hxpow (norm_nonneg _) (by positivity))
              hker_a (norm_nonneg _) (by positivity)
        _ = (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) *
              (τ ^ p * τ ^ (-α * (σ₀ - σ₁)))) *
              ((1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))) := by ring
        _ ≤ (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) *
              ((1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hτ_comb (by positivity)) (by positivity)
    have hint_le :
        ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x₀ ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) * I_g := by
      calc ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x₀ ((a : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ ∫ v : ℝ, ‖squarefreeGaussianMellinIntegrand s x₀ ((a : ℂ) + (v : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) *
              ((1 + |v|) ^ p * Real.exp (-(v ^ (2 : ℕ)))) :=
            integral_mono_ae hint_a.norm (hI_gauss.const_mul _) (Eventually.of_forall hpt_a)
        _ = (C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) * I_g := by
            rw [integral_const_mul, ← hIg_def]
    calc (1 / (2 * Real.pi)) *
            ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x₀ ((a : ℂ) + (v : ℂ) * Complex.I)‖
        ≤ (1 / (2 * Real.pi)) *
            ((C_sub * (2 : ℝ) ^ p * (Real.exp (σ_max ^ (2 : ℕ)) / (1 / 2 - σ₁)) * τ ^ (-c)) * I_g) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C_mel * τ ^ (-c) := by rw [hC_mel_def]; ring
  have hb_pole :
      ‖(squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x₀‖ ≤
        C_pole * τ ^ (-c) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hdens_le1 : |squarefreeDensity| ≤ 1 := by
      rw [_root_.RHTower.Sieve.squarefreeDensity_eq, abs_of_pos (by positivity),
        div_le_iff₀ (pow_pos Real.pi_pos 2)]
      have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) Real.pi_gt_three.le 2
        linarith
      linarith
    have hp0 := norm_smoothAFEZetaShiftedPoleResidue_le_of_ge_half
      (hσ₀.trans hlo) hhi him hx₀_ge1
    have hx_half : x₀ ^ (1 / 2 : ℝ) = τ ^ (α / 2) := by
      rw [hx₀_def, ← Real.rpow_mul hτ_pos.le]; congr 1; ring
    have hexp_le : Real.exp ((1 + |σ_max|) ^ (2 : ℕ) - s.im ^ (2 : ℕ)) ≤
        Real.exp ((1 + |σ_max|) ^ (2 : ℕ)) * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      rw [← Real.exp_add]
      have hsq : τ ^ (2 : ℕ) = s.im ^ (2 : ℕ) := by rw [hτ_def]; exact sq_abs s.im
      have hnn : 0 ≤ s.im ^ (2 : ℕ) := even_two.pow_nonneg s.im
      exact Real.exp_le_exp.mpr (by linarith)
    have hdom : τ ^ (α / 2 + c) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_pole := hK_pole hτ1
    calc |squarefreeDensity| * ‖_root_.RHTower.smoothAFEZetaShiftedPoleResidue s x₀‖
        ≤ 1 * (x₀ ^ (1 / 2 : ℝ) * Real.exp ((1 + |σ_max|) ^ (2 : ℕ) - s.im ^ (2 : ℕ))) :=
          mul_le_mul hdens_le1 hp0 (norm_nonneg _) zero_le_one
      _ ≤ τ ^ (α / 2) * (Real.exp ((1 + |σ_max|) ^ (2 : ℕ)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by
          rw [one_mul, hx_half]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = Real.exp ((1 + |σ_max|) ^ (2 : ℕ)) *
            (τ ^ (α / 2 + c) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-c) := by
          have : τ ^ (α / 2 + c) * τ ^ (-c) = τ ^ (α / 2) := by
            rw [← Real.rpow_add hτ_pos]; congr 1; ring
          rw [← this]; ring
      _ ≤ C_pole * τ ^ (-c) := by
          rw [hC_pole_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdom (Real.exp_nonneg _)) (by positivity)
  have hb_dir :
      ‖∑' j : ℕ,
          ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀)‖ ≤
        C_dir * τ ^ (-c) := by
    have hsum_d := summable_smoothAFE_direct hA_pos hx₀_pos hsA
    have hsh_d := summable_norm_nat_add_sqf hsum_d X
    have hsh_sqf := summable_norm_nat_add_sqf hsum_sqf X
    have hpt : ∀ j : ℕ,
        ‖((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀)‖ ≤
          ‖((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀)‖ := fun j => by
      rw [mul_assoc, norm_mul]
      have hmu : ‖((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rcases ArithmeticFunction.moebius_eq_or (j + X + 1) with h | h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
        · rw [h]; norm_num
      exact mul_le_of_le_one_left (norm_nonneg _) hmu
    have hden1 : 1 ≤ s.re + (A : ℝ) - 1 := by
      have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      linarith
    have hexp_neg : 1 - (s.re + (A : ℝ)) ≤ 0 := by linarith
    calc ‖∑' j : ℕ,
            ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x₀)‖
        ≤ ∑' j : ℕ,
            ‖((((μ ((j + X) + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x₀)‖ := by
          simpa only [Nat.add_assoc] using norm_tsum_le_tsum_norm hsh_sqf
      _ ≤ ∑' j : ℕ,
            ‖(((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x₀)‖ :=
          hsh_sqf.tsum_le_tsum (fun j => by simpa only [Nat.add_assoc] using hpt j) hsh_d
      _ ≤ C_dir * x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (s.re + (A : ℝ))) := by
          simpa only [Nat.add_assoc] using
            (hC_dir s x₀ hx₀_pos hsA X hX1).trans
              (mul_le_mul_of_nonneg_left
                (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg X) _) hden1) (by positivity))
      _ ≤ C_dir * (τ ^ α) ^ (A : ℝ) * (τ ^ (α + η)) ^ (1 - (s.re + (A : ℝ))) := by
          rw [hx₀_def]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg) (by positivity)
      _ = C_dir * τ ^ (α * (A : ℝ) + (α + η) * (1 - (s.re + (A : ℝ)))) := by
          rw [mul_assoc, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le,
            ← Real.rpow_add hτ_pos]
      _ ≤ C_dir * τ ^ (-c) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ1 ?_) hC_dir0
          have hid : α * (A : ℝ) + (α + η) * (1 - (s.re + (A : ℝ))) =
              -((A : ℝ) * η) + (α + η) * (1 - s.re) := by ring
          have h1s_le : (α + η) * (1 - s.re) ≤ (α + η) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hη_le : η / 2 ≤ (A : ℝ) * η / 2 :=
            div_le_div_of_nonneg_right
              (le_mul_of_one_le_left hη.le (Nat.one_le_cast.mpr (by omega : 1 ≤ A))) zero_le_two
          linarith
  have hτc_nn : 0 ≤ τ ^ (-c) := Real.rpow_nonneg hτ_pos.le _
  have hcomb3 : ∀ {u₁ u₂ u₃ : ℂ} {a₁ a₂ a₃ : ℝ},
      ‖u₁‖ ≤ a₁ → ‖u₂‖ ≤ a₂ → ‖u₃‖ ≤ a₃ → ‖u₁ + u₂ - u₃‖ ≤ a₁ + a₂ + a₃ :=
    fun h1 h2 h3 => (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine (hcomb3 hb_pole hb_mel hb_dir).trans ?_
  rw [hC_tot_def]
  linarith only [hτc_nn]

/-- **Subconvex Direct Pure-Squarefree Gaussian Approximation Theorem (`σ₀ ≤ Re s ≤ σ_max`, `184 < |Im s|`):**
for every `σ₀ ≥ 1 / 2`, `σ_max ≥ σ₀`, `α > 33338 / (160000 * σ₀ - 69993)`, and `η > 0`, there exist
`c > 0` and `C > 0` such that across **all** `s ∈ ℂ` with `σ₀ ≤ s.re ≤ σ_max` and `184 < |s.im|`,
setting `x₀ = |s.im|^α` and `X = ⌈|s.im|^{α + η}⌉₊`, the single pure nonnegative-weight polynomial
`gaussianSquarefreeSection x₀ X s` (with **no** pole subtraction, **no** dyadic differencing, and
**no** reflected dual sum) satisfies
`‖gaussianSquarefreeSection x₀ X s - ζ(s) / ζ(2s)‖ ≤ C * |s.im| ^ (-c)`. -/
theorem exists_direct_gaussianSquarefreeSection_subconvex_approx
    {σ₀ σ_max α η : ℝ} (hσ₀ : 1 / 2 ≤ σ₀) (hσ_max : σ₀ ≤ σ_max)
    (hα : 33338 / (160000 * σ₀ - 69993) < α) (hη : 0 < η) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ_max → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ α) (Nat.ceil (|s.im| ^ (α + η))) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  have hden_pos : 0 < 160000 * σ₀ - 69993 := by linarith
  have hα_pos : 0 < α := lt_trans (div_pos (by norm_num) hden_pos) hα
  have hgap_raw : (16669 / 80000 : ℝ) < α * (σ₀ - 69993 / 160000) := by
    have hm := (div_lt_iff₀ hden_pos).mp hα
    linarith
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = α * (σ₀ - 69993 / 160000) - 16669 / 80000 := ⟨_, rfl⟩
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
  obtain ⟨C_sub, hC_sub_pos, hC_sub⟩ :=
    exists_subconvex_squarefreeZetaQuotient_leftLine_bound hσ₁_lo hσ₁_hi (ε := c) hc_pos
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = (1 / 2 : ℝ) - 2 * σ₁ / 3 + c := ⟨_, rfl⟩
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
        field_simp [hne]
        ring
      linarith
    have hid : -α * (σ₀ - σ₁) + p =
        -g + (α + 1) * (σ₁ - 69993 / 160000) - (5 / 3 : ℝ) * (σ₁ - 69993 / 160000) + g / 4 := by
      rw [hp_def, hg_def, hc_def]; ring
    rw [hid]
    linarith
  rw [← hp_def] at hC_sub
  obtain ⟨C, hC_pos, hC⟩ := exists_direct_gaussianSquarefreeSection_of_leftLine_bound
    hσ₁_lo hσ₁_hi hp_pos hC_sub_pos hC_sub hσ₀ hσ_max hα_pos hη hc_pos hexp_net
  exact ⟨c, C, hc_pos, hC_pos, hC⟩

/-- **Closed-Right-Strip Degree-`7 / 2` Pure-Squarefree Compression (`1 / 2 ≤ Re s ≤ 20999 / 24000`, `184 < |Im s|`):**
including right on the critical line `Re s = 1 / 2`, the single pure nonnegative-weight polynomial
`gaussianSquarefreeSection (|Im s|^{17 / 5}) ⌈|Im s|^{7 / 2}⌉₊ s` approximates `ζ(s) / ζ(2s)` with
uniform power saving `O(|Im s|^{-c})` (compressing sharp `squarefreeSection`'s critical-line
polynomial degree `34` down to `7 / 2` without pole subtraction or dyadic differencing). -/
theorem exists_closedStrip_gaussianSquarefreeSection_deg_seven_halves :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 20999 / 24000 → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ (17 / 5 : ℝ))
            (Nat.ceil (|s.im| ^ (7 / 2 : ℝ))) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  obtain ⟨c, C, hc, hC, hbd⟩ :=
    exists_direct_gaussianSquarefreeSection_subconvex_approx
      (σ₀ := 1 / 2) (σ_max := 20999 / 24000) (α := 17 / 5) (η := 1 / 10)
      le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, C, hc, hC, fun s hlo hhi him => ?_⟩
  simpa only [show (17 / 5 : ℝ) + 1 / 10 = 7 / 2 by norm_num] using hbd s hlo hhi him

/-- **Strictly Sublinear Pure-Squarefree Approximation Above `Re s > 103331 / 160000` (`≈ 0.64582`):**
for every `σ₀ > 103331 / 160000` and `σ_max ≥ σ₀`, there exist `0 < β < 1`, `0 < α < β`, `c > 0`,
and `C > 0` such that across `σ₀ ≤ Re s ≤ σ_max`, `184 < |Im s|`, the pure nonnegative-weight
Gaussian squarefree polynomial of **strictly sublinear** length `X = ⌈|Im s|^β⌉₊ = o(|Im s|)`
approximates `ζ(s) / ζ(2s)` within `C |Im s|^{-c}`. -/
theorem exists_sublinear_gaussianSquarefreeSection_above_103331_div_160000
    {σ₀ σ_max : ℝ} (hσ₀ : 103331 / 160000 < σ₀) (hσ_max : σ₀ ≤ σ_max) :
    ∃ α β c C : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ_max → 184 < |s.im| →
        ‖gaussianSquarefreeSection (|s.im| ^ α) (Nat.ceil (|s.im| ^ β)) s -
            riemannZeta s / riemannZeta (2 * s)‖ ≤
          C * |s.im| ^ (-c) := by
  have hden_pos : 0 < 160000 * σ₀ - 69993 := by linarith
  set r₀ : ℝ := 33338 / (160000 * σ₀ - 69993)
  have hr₀_pos : 0 < r₀ := div_pos (by norm_num) hden_pos
  have hr₀_lt1 : r₀ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  set α : ℝ := (2 * r₀ + 1) / 3
  set η : ℝ := (1 - r₀) / 6
  have hα_gt : r₀ < α := by dsimp only [α]; linarith
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hβ_lt1 : α + η < 1 := by dsimp only [α, η]; linarith
  obtain ⟨c, C, hc, hC, hbd⟩ :=
    exists_direct_gaussianSquarefreeSection_subconvex_approx
      (σ₀ := σ₀) (σ_max := σ_max) (α := α) (η := η)
      (by linarith) hσ_max hα_gt hη_pos
  exact ⟨α, α + η, c, C, lt_trans hr₀_pos hα_gt, by linarith, hβ_lt1, hc, hC, hbd⟩

/-- **Parabolic Reflected Dual Annihilation at Putative Zeros in `103331 / 160000 < Re w ≤ 69993 / 80000`:**
for every `σ₀ ∈ (103331 / 160000, 69993 / 80000]` and `0 < η < 1 / 2`, combining sub-critical
Gaussian squarefree Mellin compression with `exists_fullSquarefree_parabolic_duality_on_right_strip`
forces **both** `gaussianSquarefreeSection` and `zetaChi w * parabolicDualSquareSieve η w` at
near-linear scale `x₀ = |Im w|^{1 + η}` to decay individually as `O(|Im w|^{-c})` at every putative
high zero `riemannZeta w = 0` (`σ₀ ≤ w.re ≤ 69993 / 80000`, `184 < |w.im|`). -/
theorem parabolicDualSquareSieve_zero_annihilation_above_103331_div_160000
    {σ₀ : ℝ} (hσ₀ : 103331 / 160000 < σ₀) {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : ℂ, σ₀ ≤ w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w = 0 →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖gaussianSquarefreeSection x₀ X w‖ ≤ C * |w.im| ^ (-c) ∧
          ‖_root_.RHTower.zetaChi w * parabolicDualSquareSieve η w‖ ≤ C * |w.im| ^ (-c) := by
  have hr₀_lt1 : 33338 / (160000 * σ₀ - 69993) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨c₂, C₂, hc₂_pos, hC₂_pos, hdir₂⟩ :=
    exists_direct_gaussianSquarefreeSection_subconvex_approx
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

/-- Dyadically pole-cleared pure-squarefree Gaussian section at scale `x₀` and length `X`,
canceling `smoothAFEZetaShiftedPoleResidue` identically for arbitrary decoupled scales `x₀ > 0`. -/
def poleClearedGaussianSquarefreeSection (x₀ : ℝ) (X : ℕ) (s : ℂ) : ℂ :=
  gaussianSquarefreeSection x₀ X s -
    (2 : ℂ) ^ (-(1 - s)) * gaussianSquarefreeSection (2 * x₀) X s

/-- **Pure-Squarefree Subconvex Gaussian Stage-3 `RiemannHypothesis` Equivalence (`x₀ = y^{7 / 2}`, `X = ⌈y^4⌉₊`):**
shifting directly to `σ₁ = 7 / 16 ∈ (69993 / 160000, 1 / 2)` (`2 σ₁ = 7 / 8 > 69993 / 80000`) with
subconvex exponent `1 / 2 - 2 * (7 / 16) / 3 + 1 / 192 = 41 / 192` and shift gain
`-(7 / 2) * (1 / 16) = -42 / 192` yields uniform `O(y^{-1 / 192})` convergence across all
`1 / 2 ≤ Re s ≤ 20999 / 24000`, `184 < |Im s| ≤ y`, characterizing `RiemannHypothesis` via pure
nonnegative-weight Gaussian squarefree sections without dual sums or Möbius multipliers. -/
theorem rh_iff_gaussianSquarefreeSection_sub_69993_above_184 :
    ∃ C : ℝ, 0 < C ∧
      (∀ (s : ℂ) (y : ℝ),
        1 / 2 ≤ s.re → s.re ≤ 20999 / 24000 → 184 < |s.im| → |s.im| ≤ y →
        ‖poleClearedGaussianSquarefreeSection (y ^ (7 / 2 : ℝ))
            (Nat.ceil (y ^ (4 : ℝ))) s -
            (1 - (2 : ℂ) ^ (-(1 - s))) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
          C * y ^ (-(1 / 192 : ℝ))) ∧
      (RiemannHypothesis ↔
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 69993 / 80000 → 184 < |s.im| →
          ∃ y : ℝ, |s.im| ≤ y ∧
            C * y ^ (-(1 / 192 : ℝ)) <
              ‖poleClearedGaussianSquarefreeSection (y ^ (7 / 2 : ℝ))
                (Nat.ceil (y ^ (4 : ℝ))) s‖) := by
  have h716_lo : (69993 / 160000 : ℝ) < 7 / 16 := by norm_num
  have h716_hi : (7 / 16 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨C_sub, hC_sub_pos, hC_sub⟩ :=
    exists_subconvex_squarefreeZetaQuotient_leftLine_bound h716_lo h716_hi
      (ε := 1 / 192) (by norm_num)
  have hp_eq : (1 / 2 : ℝ) - 2 * (7 / 16 : ℝ) / 3 + 1 / 192 = 41 / 192 := by norm_num
  have hI_gauss : Integrable (fun v : ℝ =>
      (1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))) := by
    obtain ⟨K_v, _, hK_v⟩ := exists_rpow_mul_exp_neg_quarter_sq_le (41 / 192 : ℝ)
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((2 : ℝ) ^ (41 / 192 : ℝ) * Real.exp (1 / 2) + (2 : ℝ) ^ (41 / 192 : ℝ) * K_v))
      (by
        have hc1 : Continuous (fun v : ℝ => (1 + |v|) ^ (41 / 192 : ℝ)) :=
          (continuous_const.add continuous_abs).rpow_const fun _ => Or.inr (by norm_num)
        exact (hc1.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt |v| 1 with hv1 | hv1
    · have h1 : (1 + |v|) ^ (41 / 192 : ℝ) ≤ (2 : ℝ) ^ (41 / 192 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : Real.exp (-(v ^ (2 : ℕ))) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
        have hv2 : 0 ≤ v ^ (2 : ℕ) := pow_nonneg (abs_nonneg v) 2 |> by
          intro _; exact even_two.pow_nonneg v
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc (1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))
          ≤ (2 : ℝ) ^ (41 / 192 : ℝ) * (Real.exp (1 / 2) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ (41 / 192 : ℝ) * Real.exp (1 / 2) + (2 : ℝ) ^ (41 / 192 : ℝ) * K_v) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
            have : 0 ≤ (2 : ℝ) ^ (41 / 192 : ℝ) * K_v * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
              positivity
            linarith
    · have h1 : (1 + |v|) ^ (41 / 192 : ℝ) ≤ (2 : ℝ) ^ (41 / 192 : ℝ) * |v| ^ (41 / 192 : ℝ) := by
        calc (1 + |v|) ^ (41 / 192 : ℝ) ≤ (2 * |v|) ^ (41 / 192 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ (41 / 192 : ℝ) * |v| ^ (41 / 192 : ℝ) :=
              Real.mul_rpow zero_le_two (abs_nonneg v)
      have h2 : Real.exp (-(v ^ (2 : ℕ))) ≤
          Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
        have hv2 : 0 ≤ v ^ (2 : ℕ) := even_two.pow_nonneg v
        rw [← Real.exp_add, sq_abs]
        exact Real.exp_le_exp.mpr (by linarith)
      have hd := hK_v hv1.le
      calc (1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))
          ≤ ((2 : ℝ) ^ (41 / 192 : ℝ) * |v| ^ (41 / 192 : ℝ)) *
              (Real.exp (-|v| ^ (2 : ℕ) / 4) * Real.exp (-(1 / 2 * v ^ (2 : ℕ)))) :=
            mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (41 / 192 : ℝ) * (|v| ^ (41 / 192 : ℝ) * Real.exp (-|v| ^ (2 : ℕ) / 4)) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by ring
        _ ≤ ((2 : ℝ) ^ (41 / 192 : ℝ) * K_v) * Real.exp (-(1 / 2 * v ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.exp_nonneg _)
        _ ≤ ((2 : ℝ) ^ (41 / 192 : ℝ) * Real.exp (1 / 2) + (2 : ℝ) ^ (41 / 192 : ℝ) * K_v) *
              Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by
            have : 0 ≤ (2 : ℝ) ^ (41 / 192 : ℝ) * Real.exp (1 / 2) *
                Real.exp (-(1 / 2 * v ^ (2 : ℕ))) := by positivity
            linarith
  obtain ⟨I_g, hIg_def⟩ : ∃ I_g : ℝ,
      I_g = ∫ v : ℝ, (1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ))) := ⟨_, rfl⟩
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le (A := 8) (by norm_num)
  obtain ⟨C_mel, hC_mel_def⟩ : ∃ C_mel : ℝ,
      C_mel = (1 / (2 * Real.pi)) * C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * I_g :=
    ⟨_, rfl⟩
  obtain ⟨C₀, hC₀_def⟩ : ∃ C₀ : ℝ, C₀ = C_mel + (2 : ℝ) ^ (8 : ℕ) * C_dir := ⟨_, rfl⟩
  obtain ⟨C_tot, hC_tot_def⟩ : ∃ C_tot : ℝ, C_tot = 2 * C₀ + 1 := ⟨_, rfl⟩
  have hsingle : ∀ (s : ℂ) (y κ : ℝ),
      1 / 2 ≤ s.re → s.re ≤ 20999 / 24000 → 184 < |s.im| → |s.im| ≤ y →
      1 ≤ κ → κ ≤ 2 →
      ‖gaussianSquarefreeSection (κ * y ^ (7 / 2 : ℝ)) (Nat.ceil (y ^ (4 : ℝ))) s -
          riemannZeta s / riemannZeta (2 * s) -
          (squarefreeDensity : ℂ) *
            _root_.RHTower.smoothAFEZetaShiftedPoleResidue s (κ * y ^ (7 / 2 : ℝ))‖ ≤
        C₀ * y ^ (-(1 / 192 : ℝ)) := by
    intro s y κ hlo hhi him hy hκ1 hκ2
    have hy1 : 1 ≤ y := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    set x : ℝ := κ * y ^ (7 / 2 : ℝ)
    have hx_pos : 0 < x := mul_pos (lt_of_lt_of_le zero_lt_one hκ1) (Real.rpow_pos_of_pos hy_pos _)
    set X : ℕ := Nat.ceil (y ^ (4 : ℝ))
    have hX1 : 1 ≤ X := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hy_pos _)
    have hX_ge : y ^ (4 : ℝ) ≤ (X : ℝ) := Nat.le_ceil _
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at him; linarith
    have hs_ne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
      rw [h, Complex.ofReal_im, abs_zero] at him; linarith
    set a : ℝ := 7 / 16 - s.re
    have ha_neg : a < 0 := by dsimp only [a]; linarith
    have hsa_eq : s.re + a = 7 / 16 := by dsimp only [a]; ring
    have hmellin := tsum_gaussianSquarefree_eq_quotient_add_residue_add_mellinAt_neg
      hs_ne1 hx_pos ha_neg (b := 2) (by norm_num)
      (by rw [hsa_eq]; exact h716_lo) (by rw [hsa_eq]; linarith) (by linarith)
    rw [squarefreeZetaQuotient_eq_div hs_ne_half] at hmellin
    have hs8 : 1 < s.re + (8 : ℝ) := by linarith
    have hsum_sqf := summable_gaussianSquarefree_direct (A := 8) (by norm_num) hx_pos hs8
    have hprefix :
        (∑ n ∈ Finset.range X,
          ((((μ (n + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x)) =
        gaussianSquarefreeSection x X s := by
      unfold gaussianSquarefreeSection
      refine Finset.sum_nbij' (fun n => n + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro n _; omega
      · intro k hk; have := (Finset.mem_Icc.mp hk).1; omega
      · intro n _; rfl
    have hsplit_dir :
        gaussianSquarefreeSection x X s - riemannZeta s / riemannZeta (2 * s) -
          (squarefreeDensity : ℂ) * _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x =
        squarefreeGaussianMellinAt a s x -
        ∑' j : ℕ,
          ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
            _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x) := by
      have hts := hsum_sqf.sum_add_tsum_nat_add X
      rw [hprefix] at hts
      have hts' :
          (∑' j : ℕ,
            ((((μ ((j + X) + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x)) =
          ∑' j : ℕ,
            ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x) :=
        tsum_congr fun j => by simp only [Nat.add_assoc]
      rw [hts'] at hts
      linear_combination hmellin - hts
    rw [hsplit_dir]
    have hb_mel : ‖squarefreeGaussianMellinAt a s x‖ ≤ C_mel * y ^ (-(1 / 192 : ℝ)) := by
      unfold squarefreeGaussianMellinAt
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
      have hint_a := verticalIntegrable_squarefreeGaussianMellinIntegrand_subcritical
        hx_pos ha_neg.ne (by rw [hsa_eq]; exact h716_lo) (by rw [hsa_eq]; linarith)
      have hpt_a : ∀ v : ℝ,
          ‖squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
            (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) *
              ((1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))) := by
        intro v
        have hcoord : s + ((a : ℂ) + (v : ℂ) * Complex.I) =
            ((7 / 16 : ℝ) : ℂ) + ((s.im + v : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [a] <;> ring
        have hG_le := hC_sub (s.im + v)
        rw [hp_eq] at hG_le
        have h1sv : (1 + |s.im + v|) ^ (41 / 192 : ℝ) ≤
            (2 : ℝ) ^ (41 / 192 : ℝ) * y ^ (41 / 192 : ℝ) * (1 + |v|) ^ (41 / 192 : ℝ) := by
          have hbase : 1 + |s.im + v| ≤ (2 * y) * (1 + |v|) := by
            have htri := abs_add_le s.im v
            have hmv : 0 ≤ y * |v| := mul_nonneg hy_pos.le (abs_nonneg v)
            linarith
          calc (1 + |s.im + v|) ^ (41 / 192 : ℝ)
              ≤ ((2 * y) * (1 + |v|)) ^ (41 / 192 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hbase (by norm_num)
            _ = (2 : ℝ) ^ (41 / 192 : ℝ) * y ^ (41 / 192 : ℝ) * (1 + |v|) ^ (41 / 192 : ℝ) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow zero_le_two hy_pos.le]
        have hx_ge : y ^ (7 / 2 : ℝ) ≤ x := by
          dsimp only [x]; exact le_mul_of_one_le_left (by positivity) hκ1
        have hxpow : ‖(x : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤ y ^ (-(7 / 32 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
            show ((a : ℂ) + (v : ℂ) * Complex.I).re = a by simp]
          calc x ^ a ≤ (y ^ (7 / 2 : ℝ)) ^ a :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge ha_neg.le
            _ = y ^ ((7 / 2 : ℝ) * a) := (Real.rpow_mul hy_pos.le _ _).symm
            _ ≤ y ^ (-(7 / 32 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hy1 (by dsimp only [a]; linarith)
        have hker_a : ‖_root_.RHTower.smoothAFEGaussianKernel ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
            (16 * Real.exp 1) * Real.exp (-(v ^ (2 : ℕ))) := by
          have hk0 := _root_.RHTower.norm_smoothAFEGaussianKernel_vertical_le_of_ne ha_neg.ne v
          have ha_abs : (1 / 16 : ℝ) ≤ |a| := by rw [abs_of_neg ha_neg]; dsimp only [a]; linarith
          have ha_sq : a ^ (2 : ℕ) ≤ 1 := by
            have : |a| ≤ 1 := by rw [abs_of_neg ha_neg]; dsimp only [a]; linarith
            rw [← sq_abs a]
            exact pow_le_one₀ (abs_nonneg a) this
          refine hk0.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
          calc Real.exp (a ^ (2 : ℕ)) / |a|
              ≤ Real.exp 1 / (1 / 16 : ℝ) :=
                div_le_div₀ (Real.exp_nonneg 1) (Real.exp_le_exp.mpr ha_sq) (by norm_num) ha_abs
            _ = 16 * Real.exp 1 := by ring
        have hy_comb : y ^ (41 / 192 : ℝ) * y ^ (-(7 / 32 : ℝ)) = y ^ (-(1 / 192 : ℝ)) := by
          rw [← Real.rpow_add hy_pos]; congr 1; norm_num
        rw [squarefreeGaussianMellinIntegrand, hcoord, norm_mul, norm_mul]
        calc ‖squarefreeZetaQuotient (((7 / 16 : ℝ) : ℂ) + ((s.im + v : ℝ) : ℂ) * Complex.I)‖ *
                ‖(x : ℂ) ^ ((a : ℂ) + (v : ℂ) * Complex.I)‖ *
                ‖_root_.RHTower.smoothAFEGaussianKernel ((a : ℂ) + (v : ℂ) * Complex.I)‖
            ≤ (C_sub * ((2 : ℝ) ^ (41 / 192 : ℝ) * y ^ (41 / 192 : ℝ) * (1 + |v|) ^ (41 / 192 : ℝ))) *
                (y ^ (-(7 / 32 : ℝ))) *
                ((16 * Real.exp 1) * Real.exp (-(v ^ (2 : ℕ)))) := by
              refine mul_le_mul
                (mul_le_mul (hG_le.trans (mul_le_mul_of_nonneg_left h1sv hC_sub_pos.le))
                  hxpow (norm_nonneg _) (by positivity))
                hker_a (norm_nonneg _) (by positivity)
          _ = (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) *
                (y ^ (41 / 192 : ℝ) * y ^ (-(7 / 32 : ℝ)))) *
                ((1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))) := by ring
          _ = (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) *
                ((1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))) := by rw [hy_comb]
      have hint_le :
          ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)‖ ≤
            (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) * I_g := by
        calc ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)‖
            ≤ ∫ v : ℝ, ‖squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ v : ℝ, (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) *
                ((1 + |v|) ^ (41 / 192 : ℝ) * Real.exp (-(v ^ (2 : ℕ)))) :=
              integral_mono_ae hint_a.norm (hI_gauss.const_mul _) (Eventually.of_forall hpt_a)
          _ = (C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) * I_g := by
              rw [integral_const_mul, ← hIg_def]
      calc (1 / (2 * Real.pi)) *
              ‖∫ v : ℝ, squarefreeGaussianMellinIntegrand s x ((a : ℂ) + (v : ℂ) * Complex.I)‖
          ≤ (1 / (2 * Real.pi)) *
              ((C_sub * (2 : ℝ) ^ (41 / 192 : ℝ) * (16 * Real.exp 1) * y ^ (-(1 / 192 : ℝ))) * I_g) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = C_mel * y ^ (-(1 / 192 : ℝ)) := by rw [hC_mel_def]; ring
    have hb_dir :
        ‖∑' j : ℕ,
            ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x)‖ ≤
          ((2 : ℝ) ^ (8 : ℕ) * C_dir) * y ^ (-(1 / 192 : ℝ)) := by
      have hsum_d := summable_smoothAFE_direct (A := 8) (by norm_num) hx_pos hs8
      have hsh_d := summable_norm_nat_add_sqf hsum_d X
      have hsh_sqf := summable_norm_nat_add_sqf hsum_sqf X
      have hpt : ∀ j : ℕ,
          ‖((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x)‖ ≤
            ‖((j + X + 1 : ℕ) : ℂ) ^ (-s) *
              _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x)‖ := fun j => by
        rw [mul_assoc, norm_mul]
        have hmu : ‖((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rcases ArithmeticFunction.moebius_eq_or (j + X + 1) with h | h | h <;> simp [h]
        exact mul_le_of_le_one_left (norm_nonneg _) hmu
      have hx8 : x ^ (8 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) * y ^ (28 : ℝ) := by
        dsimp only [x]
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hy_pos.le,
          show (7 / 2 : ℝ) * 8 = 28 by norm_num, ← Real.rpow_natCast (2 : ℝ) 8]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) hκ2 (by norm_num)) (by positivity)
      calc ‖∑' j : ℕ,
              ((((μ (j + X + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * ((j + X + 1 : ℕ) : ℂ) ^ (-s) *
                _root_.RHTower.smoothAFECutoff (((j + X + 1 : ℕ) : ℝ) / x)‖
          ≤ ∑' j : ℕ,
              ‖((((μ ((j + X) + 1) : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
                _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x)‖ := by
            simpa only [Nat.add_assoc] using norm_tsum_le_tsum_norm hsh_sqf
        _ ≤ ∑' j : ℕ,
              ‖(((j + X) + 1 : ℕ) : ℂ) ^ (-s) *
                _root_.RHTower.smoothAFECutoff ((((j + X) + 1 : ℕ) : ℝ) / x)‖ :=
            hsh_sqf.tsum_le_tsum (fun j => by simpa only [Nat.add_assoc] using hpt j) hsh_d
        _ ≤ C_dir * x ^ (8 : ℝ) * (X : ℝ) ^ (1 - (s.re + (8 : ℝ))) := by
            simpa only [Nat.add_assoc] using
              (hC_dir s x hx_pos hs8 X hX1).trans
                (mul_le_mul_of_nonneg_left
                  (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg X) _) (by linarith))
                  (by positivity))
        _ ≤ C_dir * ((2 : ℝ) ^ (8 : ℕ) * y ^ (28 : ℝ)) * (y ^ (4 : ℝ)) ^ (1 - (s.re + (8 : ℝ))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hx8 hC_dir0)
              (Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge (by linarith))
              (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (8 : ℕ) * C_dir) * y ^ (28 + 4 * (1 - (s.re + (8 : ℝ)))) := by
            rw [← Real.rpow_mul hy_pos.le,
              show C_dir * ((2 : ℝ) ^ (8 : ℕ) * y ^ (28 : ℝ)) * y ^ (4 * (1 - (s.re + (8 : ℝ)))) =
                ((2 : ℝ) ^ (8 : ℕ) * C_dir) * (y ^ (28 : ℝ) * y ^ (4 * (1 - (s.re + (8 : ℝ))))) by ring,
              ← Real.rpow_add hy_pos]
        _ ≤ ((2 : ℝ) ^ (8 : ℕ) * C_dir) * y ^ (-(1 / 192 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) (by positivity)
    have hcomb2 : ∀ {u₁ u₂ : ℂ} {a₁ a₂ : ℝ}, ‖u₁‖ ≤ a₁ → ‖u₂‖ ≤ a₂ → ‖u₁ - u₂‖ ≤ a₁ + a₂ :=
      fun h1 h2 => (norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [hC₀_def, add_mul]
    exact hcomb2 hb_mel hb_dir
  have hmain_bd : ∀ (s : ℂ) (y : ℝ),
      1 / 2 ≤ s.re → s.re ≤ 20999 / 24000 → 184 < |s.im| → |s.im| ≤ y →
      ‖poleClearedGaussianSquarefreeSection (y ^ (7 / 2 : ℝ))
          (Nat.ceil (y ^ (4 : ℝ))) s -
          (1 - (2 : ℂ) ^ (-(1 - s))) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
        C_tot * y ^ (-(1 / 192 : ℝ)) := by
    intro s y hlo hhi him hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy
    set x₀ : ℝ := y ^ (7 / 2 : ℝ)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hy_pos _
    have hs1 := hsingle s y 1 hlo hhi him hy le_rfl (by norm_num)
    have hs2 := hsingle s y 2 hlo hhi him hy (by norm_num) le_rfl
    rw [one_mul] at hs1
    have hpole2 : (2 : ℂ) ^ (-(1 - s)) *
        _root_.RHTower.smoothAFEZetaShiftedPoleResidue s (2 * x₀) =
        _root_.RHTower.smoothAFEZetaShiftedPoleResidue s x₀ := by
      simpa using smoothAFEZetaShiftedPoleResidue_mul_scale (d := 2) (by norm_num) hx₀_pos s
    set X : ℕ := Nat.ceil (y ^ (4 : ℝ))
    have hpc_alg : ∀ {α d₁ d₂ qz c p₁ p₂ : ℂ}, α * p₂ = p₁ →
        (d₁ - α * d₂) - (1 - α) * qz = (d₁ - qz - c * p₁) - α * (d₂ - qz - c * p₂) := by
      intro _ _ _ _ c _ _ hp; linear_combination c * hp
    rw [poleClearedGaussianSquarefreeSection, hpc_alg (c := (squarefreeDensity : ℂ)) hpole2]
    have h2_le1 : ‖(2 : ℂ) ^ (-(1 - s))‖ ≤ 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_two.le (by simp; linarith)
    have hcomb_pc : ∀ {u₁ α u₂ : ℂ} {b : ℝ}, 0 ≤ b → ‖u₁‖ ≤ b → ‖α‖ ≤ 1 → ‖u₂‖ ≤ b →
        ‖u₁ - α * u₂‖ ≤ 2 * b := fun hb h1 hα h2 => by
      have hm : ‖α * u₂‖ ≤ 1 * b := by
        rw [norm_mul]; exact mul_le_mul hα h2 (norm_nonneg _) zero_le_one
      have ht := norm_sub_le u₁ (α * u₂)
      linarith only [ht, h1, hm]
    have hy_nn : 0 ≤ y ^ (-(1 / 192 : ℝ)) := Real.rpow_nonneg hy_pos.le _
    have hC₀_nn : 0 ≤ C₀ := by
      rw [hC₀_def, hC_mel_def]
      have hIg_nn : 0 ≤ I_g := by rw [hIg_def]; exact integral_nonneg fun _ => by positivity
      positivity
    refine (hcomb_pc (mul_nonneg hC₀_nn hy_nn) hs1 h2_le1 hs2).trans ?_
    rw [hC_tot_def]
    linarith only [hy_nn]
  have hC_tot_pos : 0 < C_tot := by
    rw [hC_tot_def, hC₀_def, hC_mel_def]
    have hIg_nn : 0 ≤ I_g := by rw [hIg_def]; exact integral_nonneg fun _ => by positivity
    positivity
  refine ⟨C_tot, hC_tot_pos, hmain_bd, ?_⟩
  constructor
  · intro hRH s hlo hhi him
    have hs1 : s.re < 1 := by linarith
    have hζ : riemannZeta s ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        s hlo hs1
    have h2_ne1 : (1 : ℂ) - (2 : ℂ) ^ (-(1 - s)) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (-(1 - s)) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hlt1 : (2 : ℝ) ^ ((-(1 - s)).re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp; linarith)
      linarith
    have hz2_ne0 : riemannZeta (2 * s) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp [two_mul]; linarith)
    set L : ℂ := (1 - (2 : ℂ) ^ (-(1 - s))) * (riemannZeta s / riemannZeta (2 * s))
    have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr (mul_ne_zero h2_ne1 (div_ne_zero hζ hz2_ne0))
    have herr_lim : Tendsto (fun y : ℝ => C_tot * y ^ (-(1 / 192 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 192)).const_mul C_tot
    have hev := (herr_lim.eventually (Iio_mem_nhds (half_pos hL_pos))).and
      (eventually_ge_atTop |s.im|)
    obtain ⟨y, hy_small, hy_im⟩ := hev.exists
    have hbd := hmain_bd s y hlo.le (by linarith) him hy_im
    have htri := norm_sub_norm_le L
      (poleClearedGaussianSquarefreeSection (y ^ (7 / 2 : ℝ)) (Nat.ceil (y ^ (4 : ℝ))) s)
    rw [norm_sub_rev] at htri
    refine ⟨y, hy_im, ?_⟩
    change C_tot * y ^ (-(1 / 192 : ℝ)) < ‖L‖ / 2 at hy_small
    linarith
  · intro hwit
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro s hlo hhi hzs
    by_cases hreg : 69993 / 80000 < s.re ∨ |s.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt hzs
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hhi (by linarith) him).1 hzs
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨y, hy_im, hstrict⟩ := hwit s hlo hreg.1 hreg.2
      have hbd := hmain_bd s y hlo.le (by linarith) hreg.2 hy_im
      rw [hzs, zero_div, mul_zero, sub_zero] at hbd
      linarith

#print axioms squarefreeZetaQuotient_eq_div
#print axioms squarefreeZetaQuotient_half
#print axioms squarefreePoleCleared_one
#print axioms differentiableAt_squarefreePoleCleared
#print axioms squarefreeGaussianMellinAt_eq_tsum_smoothAFECutoff
#print axioms tsum_gaussianSquarefree_eq_quotient_add_residue_add_mellinAt_neg
#print axioms exists_subconvex_squarefreeZetaQuotient_leftLine_bound
#print axioms exists_direct_gaussianSquarefreeSection_subconvex_approx
#print axioms exists_closedStrip_gaussianSquarefreeSection_deg_seven_halves
#print axioms exists_sublinear_gaussianSquarefreeSection_above_103331_div_160000
#print axioms parabolicDualSquareSieve_zero_annihilation_above_103331_div_160000
#print axioms rh_iff_gaussianSquarefreeSection_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation
