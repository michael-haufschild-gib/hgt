import GaloisForLFunctions.goldbach.OddCharacters.OffDiagonalPowerSavingHS
import GaloisForLFunctions.goldbach.LiLiu.Mellin.BetaContinuation
import GaloisForLFunctions.goldbach.LiLiu.Arithmetic.DensityDirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Right-Half-Plane Dilated Singular-Series Decomposition and the Three-Lines Convexity Barrier

In `OffDiagonalPowerSavingHS`, odd-character orthogonality and single-variable diagonal Hadamard
three-lines interpolation collapsed the unconditional Goldbach error bound to `O_{φ, ε}(N^ε)`,
while `OddModulusParitySaturation` proved that no parity-blind bound on `unconditionalHardyOperator`
can cross below `Θ(𝔖(N) N^{-2a})`.

Here we establish the common-domain right-half-plane dilation structure of `residualKernel` and
prove why vertical-strip Three-Lines / modulus-convexity interpolation across `Re s = 1 / 2` is
algebraically saturated at exponent `2a` even on even moduli and even at `σ₀ = 0`:

1. **Right-half-plane extension of `scaled_betaModel` and dilated singular-series decomposition**
   (`analyticSignedBeta_eq_signedBeta`, `scaled_betaModel_of_one_lt_re`,
   `betaModel_eq_tsum_dilated_singularSeries`,
   `residualKernel_eq_offDiagonal_sub_dilated_beta`):
   Defining `analyticSignedBeta` via the Gamma-cosine factorization extends `scaled_betaModel`
   from the Euler-integral box `(0, 1 / 2)²` to the full half-plane `Re (s + z) > 1`, placing
   both the off-diagonal prime-pair congruence series and the dilated singular-series sum
   `∑_{q ≥ 1} 𝔖(q N) (q N)^{-(s + conj z)}` on the shared domain `Re s > 1 / 2, Re z > 1 / 2`.

2. **Exact closed-form evaluation at `(1, 1)` and strict real-diagonal lower bound on `(1 / 2, 3 / 2)`**
   (`signedBetaGammaFactor_one`, `betaModel_one_one_eq`, `norm_betaModel_real_ge`):
   `signedBetaGammaFactor 1 = 4`, `betaModel N 1 1 = -(4 π² / 3) 𝔖(N) densityEuler N 2 / N²`,
   and for every `u ∈ (1 / 2, 3 / 2)`, `‖betaModel N u u‖ ≥ c_beta(u) 𝔖(N) N^{-2u}` (`c_beta(u) > 0`).

3. **Exponent-sharp `O_η((1 + log N) N^{-(1 + η)})` right-half-plane off-diagonal decay**
   (`norm_characterKernel_sub_diagonalSeries_le_log_mul_rpow`):
   Using antitonicity of `x ↦ log x / x^{1 + η}` on `[3, ∞)` upgrades Cycle 20's
   `O_η(N^{-(1 + η / 2)})` bound to the full endpoint-sharp `O_η((1 + log N) N^{-(1 + η)})`
   across all `N = n + 1 ≥ 1` and all heights `Im s, Im z ∈ ℝ` on `Re s, Re z ≥ 1 / 2 + η`.

4. **Exact Three-Lines convexity exponent deficit law**
   (`three_lines_endpoint_deficit_eq`, `three_lines_endpoint_exponent_lt_two_mul`,
   `three_lines_bulk_deficit_eq`, `three_lines_bulk_exponent_le_two_mul`,
   `three_lines_bulk_exponent_lt_of_pos_left_edge`):
   For `0 ≤ σ₀ < a < 1 / 2` and `η > 0` with `θ = (a - σ₀) / (1 / 2 + η - σ₀)`, the endpoint-governed
   exponent satisfies `θ (1 + η) < 2 a` strictly (even at `σ₀ = 0`), while even the bulk exponent
   `θ (1 + 2 η)` satisfies `θ (1 + 2 η) ≤ 2 a` with strict inequality whenever `σ₀ > 0`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex MeasureTheory Set Filter Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false

/-! ## Part I: Right-half-plane extension of `scaled_betaModel` and dilated singular-series sum -/

/-- Analytic continuation of `signedBeta s z` via its factored Gamma-cosine representation, valid
across all `(s, z)` away from the poles of `Γ(s + z)` and `signedBetaGammaFactor`. -/
def analyticSignedBeta (s z : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - (s + z)) * Complex.Gamma (s + z) *
    Complex.cos (Real.pi * (s + z) / 2) *
    signedBetaGammaFactor s * signedBetaGammaFactor z

/-- On the Euler-integral strip `0 < Re s, Re z < 1 / 2`, `analyticSignedBeta` agrees with
`LiLiu.signedBeta`. -/
theorem analyticSignedBeta_eq_signedBeta {s z : ℂ}
    (hs : 0 < s.re) (hs' : s.re < 1 / 2) (hz : 0 < z.re) (hz' : z.re < 1 / 2) :
    analyticSignedBeta s z = signedBeta s z :=
  (signedBeta_factorization hs hs' hz hz').symm

/-- **Right-half-plane `scaled_betaModel` identity:** for every `N > 0` and every `s, z ∈ ℂ` with
`1 < Re (s + z)` (without requiring `Re s < 1 / 2` or `Re z < 1 / 2`), multiplying `betaModel N s z`
by `N^(s + z)` recovers the density Dirichlet series times `analyticSignedBeta s z`. -/
theorem scaled_betaModel_of_one_lt_re {N : ℕ} (hN : 0 < N) {s z : ℂ}
    (hw : 1 < (s + z).re) :
    (N : ℂ) ^ (s + z) * betaModel N s z =
      ((singularSeries N : ℂ) * riemannZeta (s + z) * densityEuler N (s + z)) *
        analyticSignedBeta s z := by
  let w := s + z
  have hw0 : 0 < w.re := zero_lt_one.trans hw
  have hζ := riemannZeta_one_sub (s := w)
    (fun k h => by
      rw [h, Complex.neg_re, Complex.natCast_re] at hw0
      linarith only [hw0, Nat.cast_nonneg (α := ℝ) k])
    (fun h => by
      have hw1 : w.re = 1 := by rw [h, Complex.one_re]
      linarith only [hw, hw1])
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hscale : (N : ℂ) ^ w * ((Real.pi / N : ℝ) : ℂ) ^ w = (Real.pi : ℂ) ^ w := by
    have h := Complex.mul_cpow_ofReal_nonneg hn.le (div_nonneg Real.pi_pos.le hn.le) w
    rw [← Complex.ofReal_mul, show (N : ℝ) * (Real.pi / N) = Real.pi by field_simp,
      Complex.ofReal_natCast] at h
    exact h.symm
  have hpi : (2 * (Real.pi : ℂ)) ^ (-w) = (2 : ℂ) ^ (-w) * (Real.pi : ℂ) ^ (-w) := by
    simpa only [Complex.ofReal_ofNat] using Complex.mul_cpow_ofReal_nonneg
      (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-w)
  have htwo : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have hcancel : (Real.pi : ℂ) ^ w * (Real.pi : ℂ) ^ (-w) = 1 := by
    rw [← Complex.cpow_add _ _ hp, add_neg_cancel, Complex.cpow_zero]
  rw [analyticSignedBeta, betaModel]
  change (N : ℂ) ^ w * (_ * ((Real.pi / N : ℝ) : ℂ) ^ w * _ * riemannZeta (1 - w) * _ * _) =
    _ * ((2 : ℂ) ^ (1 - w) * _ * _ * _ * _)
  rw [hζ, hpi, htwo]
  calc
    _ = ((N : ℂ) ^ w * ((Real.pi / N : ℝ) : ℂ) ^ w) * (Real.pi : ℂ) ^ (-w) *
        ((singularSeries N : ℂ) * riemannZeta w * densityEuler N w *
          (2 * (2 : ℂ) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2) *
            signedBetaGammaFactor s * signedBetaGammaFactor z)) := by ring
    _ = _ := by rw [hscale, hcancel, one_mul]

/-- `q`-th dilation shell term `𝔖(q N) / (q N)^w` (`0` at `q = 0`) of `betaModel`. -/
def dilatedSingularTerm (N : ℕ) (w : ℂ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else (singularSeries (q * N) : ℂ) / ((q * N : ℕ) : ℂ) ^ w

/-- On `Re w > 1`, `∑_{q ≥ 1} 𝔖(q N) / (q N)^w` converges to
`N^(-w) * (𝔖(N) * ζ(w) * densityEuler N w)`. -/
theorem hasSum_dilatedSingularTerm {N : ℕ} (hN : 0 < N) {w : ℂ} (hw : 1 < w.re) :
    HasSum (dilatedSingularTerm N w)
      ((N : ℂ) ^ (-w) * ((singularSeries N : ℂ) * riemannZeta w * densityEuler N w)) := by
  have hd := (densitySeries_kernel hN.ne' hw).mul_left ((N : ℂ) ^ (-w))
  refine hd.congr_fun fun q => ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [dilatedSingularTerm]
  · rw [LSeries.term_of_ne_zero hq.ne', dilatedSingularTerm, if_neg hq.ne', Complex.cpow_neg,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

/-- **Dilated singular-series expansion of `betaModel`** across `1 < Re (s + z)`. -/
theorem betaModel_eq_tsum_dilated_singularSeries {N : ℕ} (hN : 0 < N) {s z : ℂ}
    (hw : 1 < (s + z).re) :
    betaModel N s z =
      (∑' q : ℕ, dilatedSingularTerm N (s + z) q) * analyticSignedBeta s z := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hinv : (N : ℂ) ^ (-(s + z)) * (N : ℂ) ^ (s + z) = 1 := by
    rw [← Complex.cpow_add _ _ hNC, neg_add_cancel, Complex.cpow_zero]
  have hsc := congrArg (fun u : ℂ => (N : ℂ) ^ (-(s + z)) * u)
    (scaled_betaModel_of_one_lt_re hN hw)
  change (N : ℂ) ^ (-(s + z)) * ((N : ℂ) ^ (s + z) * betaModel N s z) =
    (N : ℂ) ^ (-(s + z)) *
      (((singularSeries N : ℂ) * riemannZeta (s + z) * densityEuler N (s + z)) *
        analyticSignedBeta s z) at hsc
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc] at hsc
  rw [hsc, (hasSum_dilatedSingularTerm hN hw).tsum_eq]

/-- **Joint right-half-plane decomposition of `residualKernel`:** on `Re s > 1 / 2, Re z > 1 / 2`,
both `characterKernel - diagonalSeries` and `betaModel` expand simultaneously into explicit
absolutely convergent series over congruence dilations of `n + 1`. -/
theorem residualKernel_eq_offDiagonal_sub_dilated_beta (n : ℕ) {s z : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) (hz : (1 / 2 : ℝ) < z.re) :
    residualKernel (n + 1) s z =
      (∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m) -
        (∑' q : ℕ, dilatedSingularTerm (n + 1) (s + conj z) q) *
          analyticSignedBeta s (conj z) := by
  have hw : 1 < (s + conj z).re := by
    rw [Complex.add_re, Complex.conj_re]
    linarith only [hs, hz]
  unfold residualKernel
  rw [RCLike.star_def, characterKernel_sub_diagonalSeries_eq_offDiagonal n hs hz,
    betaModel_eq_tsum_dilated_singularSeries (Nat.succ_pos n) hw]

/-! ## Part II: Exact evaluation at `(1, 1)` and strict real-diagonal lower bound on `(1 / 2, 3 / 2)` -/

/-- Exact value `signedBetaGammaFactor 1 = Γ(1 / 4) / Γ(5 / 4) = 4`. -/
theorem signedBetaGammaFactor_one : signedBetaGammaFactor 1 = 4 := by
  unfold signedBetaGammaFactor
  have h1 : ((3 / 2 - (1 : ℂ)) / 2) = (1 / 4 : ℂ) := by norm_num
  have h2 : ((3 / 2 + (1 : ℂ)) / 2) = (1 / 4 : ℂ) + 1 := by norm_num
  have hGne : Complex.Gamma (1 / 4 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [h1, h2, Complex.Gamma_add_one (1 / 4 : ℂ) (by norm_num : (1 / 4 : ℂ) ≠ 0)]
  field_simp [hGne]

/-- **Exact closed-form evaluation of `betaModel` at `(1, 1)`:**
`betaModel N 1 1 = -(4 π² / 3) * 𝔖(N) * densityEuler N 2 / N²` for every `N > 0`. -/
theorem betaModel_one_one_eq {N : ℕ} (hN : 0 < N) :
    betaModel N 1 1 =
      -(4 * (Real.pi : ℂ) ^ 2 / 3) * (singularSeries N : ℂ) *
        densityEuler N 2 / (N : ℂ) ^ 2 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hNC
  have hsc := scaled_betaModel_of_one_lt_re hN (s := 1) (z := 1) (by norm_num)
  have h11 : ((1 : ℂ) + 1) = (2 : ℂ) := by norm_num
  rw [h11] at hsc
  have hNpow : (N : ℂ) ^ (2 : ℂ) = (N : ℂ) ^ 2 := by
    exact_mod_cast Complex.cpow_natCast (N : ℂ) 2
  have h2pow : (2 : ℂ) ^ ((1 : ℂ) - 2) = (2 : ℂ)⁻¹ := by
    rw [show (1 : ℂ) - 2 = -(1 : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_one]
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, Complex.Gamma_add_one (1 : ℂ) one_ne_zero,
      Complex.Gamma_one, mul_one]
  have hcos : Complex.cos ((Real.pi : ℂ) * 2 / 2) = -1 := by
    rw [mul_div_cancel_right₀ _ two_ne_zero, ← Complex.ofReal_cos, Real.cos_pi]
    norm_num
  have han : analyticSignedBeta 1 1 = -8 := by
    unfold analyticSignedBeta
    rw [h11, h2pow, hG2, hcos, signedBetaGammaFactor_one]
    norm_num
  rw [hNpow, han, riemannZeta_two] at hsc
  apply (eq_div_iff hN2).mpr
  linear_combination hsc

private lemma densityProduct_norm_ge_singularSeries {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 1 < σ) :
    singularSeries N ≤
      ‖(singularSeries N : ℂ) * riemannZeta (σ : ℂ) * densityEuler N (σ : ℂ)‖ := by
  have hw : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hd := densitySeries_kernel hN.ne' hw
  have hre_sum : HasSum
      (fun q : ℕ => (LSeries.term (fun q => (singularSeries (q * N) : ℂ)) (σ : ℂ) q).re)
      (((singularSeries N : ℂ) * riemannZeta (σ : ℂ) * densityEuler N (σ : ℂ)).re) :=
    Complex.hasSum_re hd
  have hterm_nn : ∀ q : ℕ,
      0 ≤ (LSeries.term (fun q => (singularSeries (q * N) : ℂ)) (σ : ℂ) q).re := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hcpow : ((q : ℕ) : ℂ) ^ (σ : ℂ) = (((q : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hqp.le]
      rw [LSeries.term_of_ne_zero hq.ne', hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg (singularSeries_pos (q * N)).le (Real.rpow_nonneg hqp.le σ)
  have hterm_one :
      (LSeries.term (fun q => (singularSeries (q * N) : ℂ)) (σ : ℂ) 1).re = singularSeries N := by
    rw [LSeries.term_of_ne_zero one_ne_zero, one_mul, Nat.cast_one, Complex.one_cpow, div_one,
      Complex.ofReal_re]
  have hle_re : singularSeries N ≤
      ((singularSeries N : ℂ) * riemannZeta (σ : ℂ) * densityEuler N (σ : ℂ)).re := by
    have h := hre_sum.summable.le_tsum 1 (fun q _ => hterm_nn q)
    rw [hre_sum.tsum_eq, hterm_one] at h
    exact h
  exact hle_re.trans (Complex.re_le_norm _)

private lemma analyticSignedBeta_real_ne_zero {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    analyticSignedBeta (u : ℂ) (u : ℂ) ≠ 0 := by
  unfold analyticSignedBeta
  have h2pow : (2 : ℂ) ^ (1 - ((u : ℂ) + (u : ℂ))) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]
    exact Complex.exp_ne_zero _
  have hG : Complex.Gamma ((u : ℂ) + (u : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith only [hu.1])
  have hcos : Complex.cos ((Real.pi : ℂ) * ((u : ℂ) + (u : ℂ)) / 2) ≠ 0 := by
    have harg : (Real.pi : ℂ) * ((u : ℂ) + (u : ℂ)) / 2 = ((Real.pi * u : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_cos]
    apply Complex.ofReal_ne_zero.mpr
    have hshift : Real.pi * u = Real.pi * (u - 1) + Real.pi := by ring
    rw [hshift, Real.cos_add_pi, neg_ne_zero]
    have hmem : Real.pi * (u - 1) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor
      · nlinarith [Real.pi_pos, hu.1]
      · nlinarith [Real.pi_pos, hu.2]
    exact (Real.cos_pos_of_mem_Ioo hmem).ne'
  have hsbg : signedBetaGammaFactor (u : ℂ) ≠ 0 := by
    unfold signedBetaGammaFactor
    refine div_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos ?_)
      (Complex.Gamma_ne_zero_of_re_pos ?_)
    · have hre : (((3 / 2 : ℂ) - (u : ℂ)) / 2).re = (3 / 2 - u) / 2 := by
        rw [show (((3 / 2 : ℂ) - (u : ℂ)) / 2) = (((3 / 2 - u) / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre]; linarith only [hu.2]
    · have hre : (((3 / 2 : ℂ) + (u : ℂ)) / 2).re = (3 / 2 + u) / 2 := by
        rw [show (((3 / 2 : ℂ) + (u : ℂ)) / 2) = (((3 / 2 + u) / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre]; linarith only [hu.1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2pow hG) hcos) hsbg) hsbg

/-- **Strict real-diagonal lower bound on `betaModel` across `(1 / 2, 3 / 2)`:** for every
`u ∈ (1 / 2, 3 / 2)`, there exists `c_beta > 0` (depending only on `u`) such that
`‖betaModel N u u‖ ≥ c_beta * 𝔖(N) * N^(-2u)` for every `N > 0`. -/
theorem norm_betaModel_real_ge {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    ∃ c_beta : ℝ, 0 < c_beta ∧ ∀ {N : ℕ}, 0 < N →
      c_beta * singularSeries N * (N : ℝ) ^ (-(2 * u)) ≤ ‖betaModel N (u : ℂ) (u : ℂ)‖ := by
  let c_beta : ℝ := ‖analyticSignedBeta (u : ℂ) (u : ℂ)‖
  have hc_pos : 0 < c_beta := norm_pos_iff.mpr (analyticSignedBeta_real_ne_zero hu)
  refine ⟨c_beta, hc_pos, ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : 1 < (((u : ℂ) + (u : ℂ))).re := by simp; linarith only [hu.1]
  have hsc := congrArg norm (scaled_betaModel_of_one_lt_re hN hw)
  have hre2u : (((u : ℂ) + (u : ℂ))).re = 2 * u := by simp; ring
  have h2u_eq : ((u : ℂ) + (u : ℂ)) = ((2 * u : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hN, hre2u, h2u_eq] at hsc
  have hdens := densityProduct_norm_ge_singularSeries hN (σ := 2 * u) (by linarith only [hu.1])
  have hprod : c_beta * singularSeries N ≤ (N : ℝ) ^ (2 * u) * ‖betaModel N (u : ℂ) (u : ℂ)‖ := by
    rw [hsc]
    calc
      c_beta * singularSeries N = singularSeries N * c_beta := mul_comm _ _
      _ ≤ ‖(singularSeries N : ℂ) * riemannZeta ((2 * u : ℝ) : ℂ) *
            densityEuler N ((2 * u : ℝ) : ℂ)‖ * c_beta :=
          mul_le_mul_of_nonneg_right hdens hc_pos.le
  have hrpow_pos : 0 < (N : ℝ) ^ (2 * u) := Real.rpow_pos_of_pos hN_pos (2 * u)
  have hcancel : (N : ℝ) ^ (2 * u) * (N : ℝ) ^ (-(2 * u)) = 1 := by
    rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  have hm := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hN_pos.le (-(2 * u)))
  calc
    c_beta * singularSeries N * (N : ℝ) ^ (-(2 * u))
      ≤ ((N : ℝ) ^ (2 * u) * ‖betaModel N (u : ℂ) (u : ℂ)‖) * (N : ℝ) ^ (-(2 * u)) := hm
    _ = ((N : ℝ) ^ (2 * u) * (N : ℝ) ^ (-(2 * u))) * ‖betaModel N (u : ℂ) (u : ℂ)‖ := by ring
    _ = ‖betaModel N (u : ℂ) (u : ℂ)‖ := by rw [hcancel, one_mul]

/-! ## Part III: Exponent-sharp `O_η((1 + log N) N^{-(1 + η)})` right-half-plane off-diagonal decay -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h2
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < (5 / 6 : ℝ) ^ 6) hexp_pos).mp h2
  linarith [show ((5 / 6 : ℝ) ^ 6)⁻¹ < 3 by norm_num]

private lemma one_le_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 ≤ Real.log y := by
  have he : Real.exp 1 ≤ y := exp_one_lt_three.le.trans hy
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he

/-- Derivative-free antitonicity of `x ↦ log x / x^σ` on `[3, ∞)` for every `σ ≥ 1`. -/
private lemma log_div_rpow_antitone {σ : ℝ} (hσ : 1 ≤ σ) {y x : ℝ}
    (hy3 : 3 ≤ y) (hyx : y ≤ x) :
    Real.log x / x ^ σ ≤ Real.log y / y ^ σ := by
  have hy_pos : 0 < y := by linarith only [hy3]
  have hx_pos : 0 < x := hy_pos.trans_le hyx
  have ht_ge1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hyx
  have ht_pos : 0 < x / y := div_pos hx_pos hy_pos
  have hlog_y : 1 ≤ Real.log y := one_le_log_of_three_le hy3
  have hlog_t : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hrpow_t : x / y ≤ (x / y) ^ σ := by
    calc
      x / y = (x / y) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x / y) ^ σ := Real.rpow_le_rpow_of_exponent_le ht_ge1 hσ
  have hsub : x / y - 1 ≤ ((x / y) ^ σ - 1) * Real.log y := by
    calc
      x / y - 1 ≤ (x / y) ^ σ - 1 := by linarith only [hrpow_t]
      _ = ((x / y) ^ σ - 1) * 1 := (mul_one _).symm
      _ ≤ ((x / y) ^ σ - 1) * Real.log y :=
          mul_le_mul_of_nonneg_left hlog_y (by linarith only [ht_ge1, hrpow_t])
  have hlog_x : Real.log x = Real.log (x / y) + Real.log y := by
    have hxy : x = (x / y) * y := (div_mul_cancel₀ x hy_pos.ne').symm
    conv_lhs => rw [hxy]
    exact Real.log_mul ht_pos.ne' hy_pos.ne'
  have hlog_bound : Real.log x ≤ (x ^ σ / y ^ σ) * Real.log y := by
    rw [← Real.div_rpow hx_pos.le hy_pos.le]
    linarith only [hlog_x, hlog_t, hsub]
  have hxσ_pos : 0 < x ^ σ := Real.rpow_pos_of_pos hx_pos σ
  have hyσ_pos : 0 < y ^ σ := Real.rpow_pos_of_pos hy_pos σ
  rw [div_le_div_iff₀ hxσ_pos hyσ_pos]
  have hm := mul_le_mul_of_nonneg_right hlog_bound hyσ_pos.le
  calc
    Real.log x * y ^ σ ≤ ((x ^ σ / y ^ σ) * Real.log y) * y ^ σ := hm
    _ = Real.log y * x ^ σ := by field_simp [hyσ_pos.ne']

private lemma log_le_two_div_mul_rpow_half {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 1 ≤ q) :
    Real.log (q : ℝ) ≤ (2 / η) * (q : ℝ) ^ (η / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos (η / 2))
  rw [Real.log_rpow hq_pos] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith only [h1]

private lemma sharp_mangoldt_term_le_of_half_mul_le {N q r : ℕ} (hN : 6 ≤ N) (hq : 1 ≤ q)
    {η : ℝ} (hη : 0 < η) (hr_ge : ((q : ℝ) * (N : ℝ)) / 2 ≤ (r : ℝ)) :
    (Λ r) / (r : ℝ) ^ (1 + η) ≤
      (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
        ((q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hy3 : (3 : ℝ) ≤ ((q : ℝ) * (N : ℝ)) / 2 := by
    have hN6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith only [hq_ge1, hN6]
  have hy_pos : 0 < ((q : ℝ) * (N : ℝ)) / 2 := by positivity
  have hr_pos : 0 < (r : ℝ) := hy_pos.trans_le hr_ge
  have hv_le : (Λ r) / (r : ℝ) ^ (1 + η) ≤ Real.log (r : ℝ) / (r : ℝ) ^ (1 + η) :=
    div_le_div_of_nonneg_right vonMangoldt_le_log (Real.rpow_nonneg hr_pos.le _)
  have hant := log_div_rpow_antitone (σ := 1 + η) (by linarith only [hη]) hy3 hr_ge
  have hlog_y : Real.log (((q : ℝ) * (N : ℝ)) / 2) ≤
      (1 + Real.log (N : ℝ)) + (2 / η) * (q : ℝ) ^ (η / 2) := by
    have hqN_pos : 0 < (q : ℝ) * (N : ℝ) := mul_pos hq_pos hN_pos
    rw [Real.log_div hqN_pos.ne' two_ne_zero, Real.log_mul hq_pos.ne' hN_pos.ne']
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hlq := log_le_two_div_mul_rpow_half hη hq
    linarith only [hlog2, hlq]
  have hden_eq : ((((q : ℝ) * (N : ℝ)) / 2) ^ (1 + η))⁻¹ =
      (2 : ℝ) ^ (1 + η) * (N : ℝ) ^ (-(1 + η)) * (q : ℝ) ^ (-(1 + η)) := by
    rw [Real.div_rpow (mul_nonneg hq_pos.le hN_pos.le) zero_le_two, inv_div,
      div_eq_mul_inv, Real.mul_rpow hq_pos.le hN_pos.le, mul_inv,
      ← Real.rpow_neg hq_pos.le, ← Real.rpow_neg hN_pos.le]
    ring
  have hq_exp : (q : ℝ) ^ (η / 2) * (q : ℝ) ^ (-(1 + η)) = (q : ℝ) ^ (-(1 + η / 2)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have h1_LN : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
  calc
    (Λ r) / (r : ℝ) ^ (1 + η)
      ≤ Real.log (((q : ℝ) * (N : ℝ)) / 2) / (((q : ℝ) * (N : ℝ)) / 2) ^ (1 + η) :=
        hv_le.trans hant
    _ = Real.log (((q : ℝ) * (N : ℝ)) / 2) * ((((q : ℝ) * (N : ℝ)) / 2) ^ (1 + η))⁻¹ :=
        div_eq_mul_inv _ _
    _ ≤ ((1 + Real.log (N : ℝ)) + (2 / η) * (q : ℝ) ^ (η / 2)) *
          ((2 : ℝ) ^ (1 + η) * (N : ℝ) ^ (-(1 + η)) * (q : ℝ) ^ (-(1 + η))) := by
        rw [← hden_eq]
        exact mul_le_mul_of_nonneg_right hlog_y (by positivity)
    _ = (2 : ℝ) ^ (1 + η) * (N : ℝ) ^ (-(1 + η)) *
          ((1 + Real.log (N : ℝ)) * (q : ℝ) ^ (-(1 + η)) +
            1 * ((2 / η) * ((q : ℝ) ^ (η / 2) * (q : ℝ) ^ (-(1 + η))))) := by ring
    _ ≤ (2 : ℝ) ^ (1 + η) * (N : ℝ) ^ (-(1 + η)) *
          ((1 + Real.log (N : ℝ)) * (q : ℝ) ^ (-(1 + η)) +
            (1 + Real.log (N : ℝ)) * ((2 / η) * ((q : ℝ) ^ (η / 2) * (q : ℝ) ^ (-(1 + η))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
        exact mul_le_mul_of_nonneg_right h1_LN (by positivity)
    _ = (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
          ((q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))) := by
        rw [hq_exp]
        ring

private def sharpMangoldtTerm (σ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (Λ k) / (k : ℝ) ^ σ

private lemma sharpMangoldtTerm_nonneg (σ : ℝ) (k : ℕ) :
    0 ≤ sharpMangoldtTerm σ k := by
  unfold sharpMangoldtTerm
  split_ifs
  · exact le_rfl
  · exact div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) σ)

private lemma summable_sharpMangoldtTerm {σ : ℝ} (hσ : 1 < σ) :
    Summable (sharpMangoldtTerm σ) := by
  have hs1 : 1 < ((σ : ℝ) : ℂ).re := by simpa using hσ
  have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
  refine hL.congr fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sharpMangoldtTerm]
  · rw [LSeries.term_of_ne_zero hk.ne']
    change ‖((Λ k : ℝ) : ℂ) / (k : ℂ) ^ ((σ : ℝ) : ℂ)‖ = sharpMangoldtTerm σ k
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hk, Complex.ofReal_re, sharpMangoldtTerm, if_neg hk.ne']

private def sharpCongruenceDiff (N : ℕ) (η : ℝ) (a b : ℕ) : ℝ :=
  if 1 ≤ a ∧ a < b ∧ N ∣ b - a then
    sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) b
  else 0

private def sharpCongruenceSum (N : ℕ) (η : ℝ) (a b : ℕ) : ℝ :=
  if 1 ≤ a ∧ a ≤ b ∧ N ∣ a + b then
    sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) b
  else 0

private lemma sharp_zmod_eq_imp_dvd_sub {N a b : ℕ} (hab : a ≤ b)
    (heq : (a : ZMod N) = (b : ZMod N)) : N ∣ b - a := by
  have hb : b = (b - a) + a := (Nat.sub_add_cancel hab).symm
  have hz : ((b - a : ℕ) : ZMod N) = 0 := by
    have hc : (b : ZMod N) = ((b - a : ℕ) : ZMod N) + (a : ZMod N) := by
      conv_lhs => rw [hb]
      push_cast
      rfl
    linear_combination hc.symm + heq.symm
  exact (ZMod.natCast_eq_zero_iff (b - a) N).mp hz

private lemma sharp_zmod_neg_eq_imp_dvd_add {N a b : ℕ}
    (heq : -((a : ZMod N)) = (b : ZMod N)) : N ∣ a + b := by
  have hz : ((a + b : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -heq
  exact (ZMod.natCast_eq_zero_iff (a + b) N).mp hz

private lemma norm_offDiagonalTerm_le_sharpCongruence (N : ℕ) {η : ℝ}
    {s z : ℂ} (hs : 1 / 2 + η ≤ s.re) (hz : 1 / 2 + η ≤ z.re) (k m : ℕ) :
    ‖offDiagonalTerm N s z k m‖ ≤
      sharpCongruenceDiff N η k m + sharpCongruenceDiff N η m k +
        sharpCongruenceSum N η k m + sharpCongruenceSum N η m k := by
  have h1 : 0 ≤ sharpCongruenceDiff N η k m := by
    unfold sharpCongruenceDiff; split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  have h2 : 0 ≤ sharpCongruenceDiff N η m k := by
    unfold sharpCongruenceDiff; split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  have h3 : 0 ≤ sharpCongruenceSum N η k m := by
    unfold sharpCongruenceSum; split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  have h4 : 0 ≤ sharpCongruenceSum N η m k := by
    unfold sharpCongruenceSum; split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [offDiagonalTerm, offDiagonalCoeff, true_or, ↓reduceIte, Complex.ofReal_zero,
      zero_div, norm_zero]; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [offDiagonalTerm, offDiagonalCoeff, or_true, ↓reduceIte, Complex.ofReal_zero,
      zero_div, norm_zero]; positivity
  unfold offDiagonalTerm offDiagonalCoeff
  rw [if_neg (by omega)]
  by_cases hcop : k.Coprime N ∧ m.Coprime N
  · rw [if_pos hcop, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_natCast_cpow_of_pos hk, Complex.norm_natCast_cpow_of_pos hm]
    have hre_s : (((1 / 2 : ℂ) + s)).re = 1 / 2 + s.re := by norm_num [Complex.add_re]
    have hre_z : (((1 / 2 : ℂ) + conj z)).re = 1 / 2 + z.re := by
      norm_num [Complex.add_re, Complex.conj_re]
    rw [hre_s, hre_z]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk_pow : (k : ℝ) ^ (1 + η) ≤ (k : ℝ) ^ (1 / 2 + s.re) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith only [hs])
    have hm_pow : (m : ℝ) ^ (1 + η) ≤ (m : ℝ) ^ (1 / 2 + z.re) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith only [hz])
    have hprod_pow : (k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η) ≤
        (k : ℝ) ^ (1 / 2 + s.re) * (m : ℝ) ^ (1 / 2 + z.re) :=
      mul_le_mul hk_pow hm_pow (by positivity) (by positivity)
    have hden_pos : 0 < (k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η) :=
      mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
        (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)
    refine (div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hprod_pow).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg vonMangoldt_nonneg]
    have hterm_prod :
        (Λ k * Λ m) / ((k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η)) =
          sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m := by
      rw [sharpMangoldtTerm, if_neg hk.ne', sharpMangoldtTerm, if_neg hm.ne']
      ring
    have hsub_abs :
        |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
          (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)| ≤
        (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
          (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hnum_le :
        (Λ k * Λ m *
          |(if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) -
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)|) /
          ((k : ℝ) ^ (1 + η) * (m : ℝ) ^ (1 + η)) ≤
        sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m *
          ((if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) +
            (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0)) := by
      rw [mul_div_right_comm, hterm_prod]
      exact mul_le_mul_of_nonneg_left hsub_abs
        (mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _))
    refine hnum_le.trans ?_
    rw [mul_add]
    have hdiff_le :
        sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m *
          (if k ≠ m ∧ (k : ZMod N) = (m : ZMod N) then (1 : ℝ) else 0) ≤
        sharpCongruenceDiff N η k m + sharpCongruenceDiff N η m k := by
      by_cases hd : k ≠ m ∧ (k : ZMod N) = (m : ZMod N)
      · rw [if_pos hd, mul_one]
        rcases lt_or_gt_of_ne hd.1 with hlt | hgt
        · have hpos_iff : 1 ≤ k ∧ k < m ∧ N ∣ m - k :=
            ⟨hk, hlt, sharp_zmod_eq_imp_dvd_sub hlt.le hd.2⟩
          have hval : sharpCongruenceDiff N η k m =
              sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m := by
            unfold sharpCongruenceDiff; rw [if_pos hpos_iff]
          linarith only [hval, h2]
        · have hpos_iff : 1 ≤ m ∧ m < k ∧ N ∣ k - m :=
            ⟨hm, hgt, sharp_zmod_eq_imp_dvd_sub hgt.le hd.2.symm⟩
          have hval : sharpCongruenceDiff N η m k =
              sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m := by
            unfold sharpCongruenceDiff; rw [if_pos hpos_iff, mul_comm]
          linarith only [hval, h1]
      · rw [if_neg hd, mul_zero]; linarith only [h1, h2]
    have hsum_le :
        sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m *
          (if -((k : ZMod N)) = (m : ZMod N) then (1 : ℝ) else 0) ≤
        sharpCongruenceSum N η k m + sharpCongruenceSum N η m k := by
      by_cases hs' : -((k : ZMod N)) = (m : ZMod N)
      · rw [if_pos hs', mul_one]
        rcases le_total k m with hle | hge
        · have hpos_iff : 1 ≤ k ∧ k ≤ m ∧ N ∣ k + m :=
            ⟨hk, hle, sharp_zmod_neg_eq_imp_dvd_add hs'⟩
          have hval : sharpCongruenceSum N η k m =
              sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m := by
            unfold sharpCongruenceSum; rw [if_pos hpos_iff]
          linarith only [hval, h4]
        · have hs_sym : -((m : ZMod N)) = (k : ZMod N) := by linear_combination hs'
          have hpos_iff : 1 ≤ m ∧ m ≤ k ∧ N ∣ m + k :=
            ⟨hm, hge, sharp_zmod_neg_eq_imp_dvd_add hs_sym⟩
          have hval : sharpCongruenceSum N η m k =
              sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m := by
            unfold sharpCongruenceSum; rw [if_pos hpos_iff, mul_comm]
          linarith only [hval, h3]
      · rw [if_neg hs', mul_zero]; linarith only [h3, h4]
    linarith only [hdiff_le, hsum_le]
  · rw [if_neg hcop, Complex.ofReal_zero, zero_div, norm_zero]
    positivity

private lemma tsum_sharpCongruenceDiff_row_le {N : ℕ} (hN : 6 ≤ N) {η : ℝ} (hη : 0 < η) (a : ℕ) :
    (∑' b : ℕ, sharpCongruenceDiff N η a b) ≤
      ((2 : ℝ) ^ (1 + η) *
        (∑' q : ℕ, ((q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))))) *
        (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * sharpMangoldtTerm (1 + η) a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let W (q : ℕ) : ℝ := (q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))
  have hW_sum : Summable W :=
    (Real.summable_nat_rpow.mpr (by linarith only [hη])).add
      ((Real.summable_nat_rpow.mpr (by linarith only [hη])).mul_left (2 / η))
  let K_N : ℝ := (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
    sharpMangoldtTerm (1 + η) a
  let G (q : ℕ) : ℝ := K_N * W q
  have hG_sum : Summable G := hW_sum.mul_left K_N
  let S : Set ℕ := {b : ℕ | 1 ≤ a ∧ a < b ∧ N ∣ b - a}
  have hsupp : Function.support (sharpCongruenceDiff N η a) ⊆ S := by
    intro b hb
    unfold sharpCongruenceDiff at hb
    by_contra hnot
    exact hb (if_neg hnot)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let f (r : S) : ℕ := (r.1 - a) / N
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    apply Subtype.ext
    have h1 := Nat.div_mul_cancel r₁.2.2.2
    have h2 := Nat.div_mul_cancel r₂.2.2.2
    have hsub : r₁.1 - a = r₂.1 - a := by
      calc
        r₁.1 - a = f r₁ * N := h1.symm
        _ = f r₂ * N := by rw [hfeq]
        _ = r₂.1 - a := h2
    have hle1 : a ≤ r₁.1 := r₁.2.2.1.le
    have hle2 : a ≤ r₂.1 := r₂.2.2.1.le
    omega
  have hb_le : ∀ r : S, sharpCongruenceDiff N η a r.1 ≤ G (f r) := by
    intro r
    obtain ⟨ha1, hab, hdvd⟩ := r.2
    have hfr_mul : f r * N = r.1 - a := Nat.div_mul_cancel hdvd
    have hfr_pos : 1 ≤ f r := by
      by_contra h0
      have hf0 : f r = 0 := by omega
      rw [hf0, zero_mul] at hfr_mul
      omega
    have hr_ge : ((f r : ℝ) * (N : ℝ)) / 2 ≤ (r.1 : ℝ) := by
      have hnat : f r * N ≤ r.1 := by omega
      have hreal : (f r : ℝ) * (N : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast hnat
      have hnn : 0 ≤ (f r : ℝ) * (N : ℝ) := by positivity
      linarith only [hreal, hnn]
    have hu_r : sharpMangoldtTerm (1 + η) r.1 ≤
        (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * W (f r) := by
      rw [sharpMangoldtTerm, if_neg (by omega)]
      exact sharp_mangoldt_term_le_of_half_mul_le hN hfr_pos hη hr_ge
    unfold sharpCongruenceDiff
    rw [if_pos ⟨ha1, hab, hdvd⟩]
    dsimp only [G, K_N]
    calc
      sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) r.1
        ≤ sharpMangoldtTerm (1 + η) a *
            ((2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * W (f r)) :=
          mul_le_mul_of_nonneg_left hu_r (sharpMangoldtTerm_nonneg _ _)
      _ = (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
            sharpMangoldtTerm (1 + η) a * W (f r) := by ring
  have hr_sum : Summable (fun r : S => sharpCongruenceDiff N η a r.1) :=
    (hG_sum.comp_injective hf_inj).of_nonneg_of_le
      (fun r => by
        unfold sharpCongruenceDiff; split_ifs
        · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
        · exact le_rfl)
      hb_le
  have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
    dsimp only [G, K_N, W]
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
    have hm_nn := sharpMangoldtTerm_nonneg (1 + η) a
    positivity
  have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
  refine hle.trans_eq ?_
  dsimp only [G, K_N, W]
  rw [tsum_mul_left]
  ring

private lemma tsum_sharpCongruenceSum_row_le {N : ℕ} (hN : 6 ≤ N) {η : ℝ} (hη : 0 < η) (a : ℕ) :
    (∑' b : ℕ, sharpCongruenceSum N η a b) ≤
      ((2 : ℝ) ^ (1 + η) *
        (∑' q : ℕ, ((q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))))) *
        (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * sharpMangoldtTerm (1 + η) a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let W (q : ℕ) : ℝ := (q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))
  have hW_sum : Summable W :=
    (Real.summable_nat_rpow.mpr (by linarith only [hη])).add
      ((Real.summable_nat_rpow.mpr (by linarith only [hη])).mul_left (2 / η))
  let K_N : ℝ := (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
    sharpMangoldtTerm (1 + η) a
  let G (q : ℕ) : ℝ := K_N * W q
  have hG_sum : Summable G := hW_sum.mul_left K_N
  let S : Set ℕ := {b : ℕ | 1 ≤ a ∧ a ≤ b ∧ N ∣ a + b}
  have hsupp : Function.support (sharpCongruenceSum N η a) ⊆ S := by
    intro b hb
    unfold sharpCongruenceSum at hb
    by_contra hnot
    exact hb (if_neg hnot)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let f (r : S) : ℕ := (a + r.1) / N
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    apply Subtype.ext
    have h1 := Nat.div_mul_cancel r₁.2.2.2
    have h2 := Nat.div_mul_cancel r₂.2.2.2
    have hadd : a + r₁.1 = a + r₂.1 := by
      calc
        a + r₁.1 = f r₁ * N := h1.symm
        _ = f r₂ * N := by rw [hfeq]
        _ = a + r₂.1 := h2
    omega
  have hb_le : ∀ r : S, sharpCongruenceSum N η a r.1 ≤ G (f r) := by
    intro r
    obtain ⟨ha1, hab, hdvd⟩ := r.2
    have hfr_mul : f r * N = a + r.1 := Nat.div_mul_cancel hdvd
    have hfr_pos : 1 ≤ f r := by
      by_contra h0
      have hf0 : f r = 0 := by omega
      rw [hf0, zero_mul] at hfr_mul
      omega
    have hr_ge : ((f r : ℝ) * (N : ℝ)) / 2 ≤ (r.1 : ℝ) := by
      have hnat : f r * N ≤ 2 * r.1 := by omega
      have hreal : (f r : ℝ) * (N : ℝ) ≤ 2 * (r.1 : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have hu_r : sharpMangoldtTerm (1 + η) r.1 ≤
        (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * W (f r) := by
      rw [sharpMangoldtTerm, if_neg (by omega)]
      exact sharp_mangoldt_term_le_of_half_mul_le hN hfr_pos hη hr_ge
    unfold sharpCongruenceSum
    rw [if_pos ⟨ha1, hab, hdvd⟩]
    dsimp only [G, K_N]
    calc
      sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) r.1
        ≤ sharpMangoldtTerm (1 + η) a *
            ((2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) * W (f r)) :=
          mul_le_mul_of_nonneg_left hu_r (sharpMangoldtTerm_nonneg _ _)
      _ = (2 : ℝ) ^ (1 + η) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 + η)) *
            sharpMangoldtTerm (1 + η) a * W (f r) := by ring
  have hr_sum : Summable (fun r : S => sharpCongruenceSum N η a r.1) :=
    (hG_sum.comp_injective hf_inj).of_nonneg_of_le
      (fun r => by
        unfold sharpCongruenceSum; split_ifs
        · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
        · exact le_rfl)
      hb_le
  have hG_nn : ∀ q : ℕ, 0 ≤ G q := fun q => by
    dsimp only [G, K_N, W]
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
    have hm_nn := sharpMangoldtTerm_nonneg (1 + η) a
    positivity
  have hle := Summable.tsum_le_tsum_of_inj f hf_inj (fun q _ => hG_nn q) hb_le hr_sum hG_sum
  refine hle.trans_eq ?_
  dsimp only [G, K_N, W]
  rw [tsum_mul_left]
  ring

private lemma summable_sharpCongruenceDiff_uncurry {N : ℕ} (_hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    Summable (Function.uncurry (sharpCongruenceDiff N η)) := by
  have hu : Summable (sharpMangoldtTerm (1 + η)) :=
    summable_sharpMangoldtTerm (by linarith only [hη])
  have hprod : Summable (fun p : ℕ × ℕ =>
      sharpMangoldtTerm (1 + η) p.1 * sharpMangoldtTerm (1 + η) p.2) :=
    Summable.mul_of_nonneg hu hu (fun _ => sharpMangoldtTerm_nonneg _ _)
      (fun _ => sharpMangoldtTerm_nonneg _ _)
  refine hprod.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · dsimp only [Function.uncurry, sharpCongruenceDiff]
    split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  · dsimp only [Function.uncurry, sharpCongruenceDiff]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)

private lemma summable_sharpCongruenceSum_uncurry {N : ℕ} (_hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    Summable (Function.uncurry (sharpCongruenceSum N η)) := by
  have hu : Summable (sharpMangoldtTerm (1 + η)) :=
    summable_sharpMangoldtTerm (by linarith only [hη])
  have hprod : Summable (fun p : ℕ × ℕ =>
      sharpMangoldtTerm (1 + η) p.1 * sharpMangoldtTerm (1 + η) p.2) :=
    Summable.mul_of_nonneg hu hu (fun _ => sharpMangoldtTerm_nonneg _ _)
      (fun _ => sharpMangoldtTerm_nonneg _ _)
  refine hprod.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · dsimp only [Function.uncurry, sharpCongruenceSum]
    split_ifs
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)
    · exact le_rfl
  · dsimp only [Function.uncurry, sharpCongruenceSum]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)

/-- **Exponent-sharp `O_η((1 + log N) N^{-(1 + η)})` right-half-plane off-diagonal decay:**
for every `η > 0`, there exists `C_1 > 0` such that for every `n : ℕ` (`N = n + 1 ≥ 1`) and every
`s, z ∈ ℂ` with `Re s ≥ 1 / 2 + η, Re z ≥ 1 / 2 + η`,
`‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ ≤ C_1 (1 + log (n + 1)) (n + 1)^{-(1 + η)}`. -/
theorem norm_characterKernel_sub_diagonalSeries_le_log_mul_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n : ℕ) (s z : ℂ),
      1 / 2 + η ≤ s.re → 1 / 2 + η ≤ z.re →
        ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z)‖ ≤
          C₁ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by
  have hu : Summable (sharpMangoldtTerm (1 + η)) :=
    summable_sharpMangoldtTerm (by linarith only [hη])
  let M_u : ℝ := ∑' k : ℕ, sharpMangoldtTerm (1 + η) k
  have hMu_nn : 0 ≤ M_u := tsum_nonneg (sharpMangoldtTerm_nonneg (1 + η))
  let W (q : ℕ) : ℝ := (q : ℝ) ^ (-(1 + η)) + (2 / η) * (q : ℝ) ^ (-(1 + η / 2))
  have hW_sum : Summable W :=
    (Real.summable_nat_rpow.mpr (by linarith only [hη])).add
      ((Real.summable_nat_rpow.mpr (by linarith only [hη])).mul_left (2 / η))
  have hW_nn : 0 ≤ ∑' q : ℕ, W q := tsum_nonneg fun q => by dsimp only [W]; positivity
  let B₀ : ℝ := (2 : ℝ) ^ (1 + η) * (∑' q : ℕ, W q)
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (by positivity) hW_nn
  let C_ge6 : ℝ := 4 * B₀ * M_u
  let C_lt6 : ℝ := (5 : ℝ) ^ (1 + η) * (4 * M_u ^ 2)
  refine ⟨C_ge6 + C_lt6 + 1, by positivity, ?_⟩
  intro n s z hs hz
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith only [hs, hη]
  have hz_half : (1 / 2 : ℝ) < z.re := by linarith only [hz, hη]
  rw [characterKernel_sub_diagonalSeries_eq_offDiagonal n hs_half hz_half]
  have h1_N : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hLN_ge1 : (1 : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
    linarith [Real.log_nonneg h1_N]
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hd_le_u : ∀ a b : ℕ, 0 ≤ sharpCongruenceDiff (n + 1) η a b ∧
      sharpCongruenceDiff (n + 1) η a b ≤
        sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) b := by
    intro a b; unfold sharpCongruenceDiff; split_ifs
    · exact ⟨mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _), le_rfl⟩
    · exact ⟨le_rfl, mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)⟩
  have hs_le_u : ∀ a b : ℕ, 0 ≤ sharpCongruenceSum (n + 1) η a b ∧
      sharpCongruenceSum (n + 1) η a b ≤
        sharpMangoldtTerm (1 + η) a * sharpMangoldtTerm (1 + η) b := by
    intro a b; unfold sharpCongruenceSum; split_ifs
    · exact ⟨mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _), le_rfl⟩
    · exact ⟨le_rfl, mul_nonneg (sharpMangoldtTerm_nonneg _ _) (sharpMangoldtTerm_nonneg _ _)⟩
  have hd_row : ∀ a : ℕ, Summable (sharpCongruenceDiff (n + 1) η a) := fun a =>
    (hu.mul_left _).of_nonneg_of_le (fun b => (hd_le_u a b).1) (fun b => (hd_le_u a b).2)
  have hd_col : ∀ b : ℕ, Summable (fun a => sharpCongruenceDiff (n + 1) η a b) := fun b =>
    (hu.mul_right _).of_nonneg_of_le (fun a => (hd_le_u a b).1) (fun a => (hd_le_u a b).2)
  have hs_row : ∀ a : ℕ, Summable (sharpCongruenceSum (n + 1) η a) := fun a =>
    (hu.mul_left _).of_nonneg_of_le (fun b => (hs_le_u a b).1) (fun b => (hs_le_u a b).2)
  have hs_col : ∀ b : ℕ, Summable (fun a => sharpCongruenceSum (n + 1) η a b) := fun b =>
    (hu.mul_right _).of_nonneg_of_le (fun a => (hs_le_u a b).1) (fun a => (hs_le_u a b).2)
  have hd_unc := summable_sharpCongruenceDiff_uncurry hN1 hη
  have hs_unc := summable_sharpCongruenceSum_uncurry hN1 hη
  have ho_d1 : Summable (fun k => ∑' m, sharpCongruenceDiff (n + 1) η k m) :=
    (hu.mul_right M_u).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => (hd_le_u a b).1)
      (fun a => (Summable.tsum_le_tsum (fun b => (hd_le_u a b).2) (hd_row a) (hu.mul_left _)).trans_eq
        tsum_mul_left)
  have ho_d2 : Summable (fun k => ∑' m, sharpCongruenceDiff (n + 1) η m k) :=
    (hu.mul_left M_u).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => (hd_le_u a b).1)
      (fun b => (Summable.tsum_le_tsum (fun a => (hd_le_u a b).2) (hd_col b) (hu.mul_right _)).trans_eq
        tsum_mul_right)
  have ho_s1 : Summable (fun k => ∑' m, sharpCongruenceSum (n + 1) η k m) :=
    (hu.mul_right M_u).of_nonneg_of_le
      (fun a => tsum_nonneg fun b => (hs_le_u a b).1)
      (fun a => (Summable.tsum_le_tsum (fun b => (hs_le_u a b).2) (hs_row a) (hu.mul_left _)).trans_eq
        tsum_mul_left)
  have ho_s2 : Summable (fun k => ∑' m, sharpCongruenceSum (n + 1) η m k) :=
    (hu.mul_left M_u).of_nonneg_of_le
      (fun b => tsum_nonneg fun a => (hs_le_u a b).1)
      (fun b => (Summable.tsum_le_tsum (fun a => (hs_le_u a b).2) (hs_col b) (hu.mul_right _)).trans_eq
        tsum_mul_right)
  let R (k m : ℕ) : ℝ :=
    sharpCongruenceDiff (n + 1) η k m + sharpCongruenceDiff (n + 1) η m k +
      sharpCongruenceSum (n + 1) η k m + sharpCongruenceSum (n + 1) η m k
  have hR_row : ∀ k : ℕ, Summable (R k) := fun k =>
    (((hd_row k).add (hd_col k)).add (hs_row k)).add (hs_col k)
  have hrow_add : ∀ k : ℕ,
      (∑' m : ℕ, R k m) =
        (∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m) +
        (∑' m : ℕ, sharpCongruenceDiff (n + 1) η m k) +
        (∑' m : ℕ, sharpCongruenceSum (n + 1) η k m) +
        (∑' m : ℕ, sharpCongruenceSum (n + 1) η m k) := fun k => by
    dsimp only [R]
    rw [Summable.tsum_add (((hd_row k).add (hd_col k)).add (hs_row k)) (hs_col k),
      Summable.tsum_add ((hd_row k).add (hd_col k)) (hs_row k),
      Summable.tsum_add (hd_row k) (hd_col k)]
  have hR_outer : Summable (fun k : ℕ => ∑' m : ℕ, R k m) := by
    have heq : (fun k : ℕ => ∑' m : ℕ, R k m) = fun k =>
        ((∑' m, sharpCongruenceDiff (n + 1) η k m) +
          (∑' m, sharpCongruenceDiff (n + 1) η m k)) +
        (∑' m, sharpCongruenceSum (n + 1) η k m) +
        (∑' m, sharpCongruenceSum (n + 1) η m k) := funext hrow_add
    rw [heq]
    exact ((ho_d1.add ho_d2).add ho_s1).add ho_s2
  have hnorm_row : ∀ k : ℕ, Summable (fun m : ℕ => ‖offDiagonalTerm (n + 1) s z k m‖) := fun k =>
    (hR_row k).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_offDiagonalTerm_le_sharpCongruence (n + 1) hs hz k)
  have hrow_le : ∀ k : ℕ, ‖∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖ ≤ ∑' m : ℕ, R k m := fun k =>
    (norm_tsum_le_tsum_norm (hnorm_row k)).trans
      (Summable.tsum_le_tsum (norm_offDiagonalTerm_le_sharpCongruence (n + 1) hs hz k)
        (hnorm_row k) (hR_row k))
  have houter_norm : Summable (fun k : ℕ => ‖∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖) :=
    hR_outer.of_nonneg_of_le (fun _ => norm_nonneg _) hrow_le
  have htot_le_R :
      ‖∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖ ≤ ∑' k : ℕ, ∑' m : ℕ, R k m :=
    (norm_tsum_le_tsum_norm houter_norm).trans
      (Summable.tsum_le_tsum hrow_le houter_norm hR_outer)
  have hd_eq_swap :
      (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceDiff (n + 1) η m k) =
        ∑' k : ℕ, ∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m :=
    hd_unc.tsum_comm' hd_row hd_col
  have hs_eq_swap :
      (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceSum (n + 1) η m k) =
        ∑' k : ℕ, ∑' m : ℕ, sharpCongruenceSum (n + 1) η k m :=
    hs_unc.tsum_comm' hs_row hs_col
  have hR_split :
      (∑' k : ℕ, ∑' m : ℕ, R k m) =
        2 * (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m) +
          2 * (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceSum (n + 1) η k m) := by
    simp_rw [hrow_add]
    rw [Summable.tsum_add ((ho_d1.add ho_d2).add ho_s1) ho_s2,
      Summable.tsum_add (ho_d1.add ho_d2) ho_s1,
      Summable.tsum_add ho_d1 ho_d2, hd_eq_swap, hs_eq_swap]
    ring
  by_cases hN6 : 6 ≤ n + 1
  · have hd_tot :
        (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m) ≤
          B₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) * M_u := by
      have hle := Summable.tsum_le_tsum
        (fun k => tsum_sharpCongruenceDiff_row_le hN6 hη k)
        ho_d1
        (hu.mul_left (B₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η)))))
      rw [tsum_mul_left] at hle
      exact hle
    have hs_tot :
        (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceSum (n + 1) η k m) ≤
          B₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) * M_u := by
      have hle := Summable.tsum_le_tsum
        (fun k => tsum_sharpCongruenceSum_row_le hN6 hη k)
        ho_s1
        (hu.mul_left (B₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η)))))
      rw [tsum_mul_left] at hle
      exact hle
    have hge6_bd :
        ‖∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖ ≤
          C_ge6 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by
      dsimp only [C_ge6]
      linarith only [htot_le_R, hR_split, hd_tot, hs_tot]
    refine hge6_bd.trans ?_
    have hfac_nn : 0 ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) :=
      mul_nonneg (by linarith only [hLN_ge1]) (by positivity)
    have hC_lt : C_ge6 ≤ C_ge6 + C_lt6 + 1 := by
      dsimp only [C_lt6]; linarith [show 0 ≤ (5 : ℝ) ^ (1 + η) * (4 * M_u ^ 2) by positivity]
    nlinarith only [hfac_nn, hC_lt]
  · -- Small moduli `1 ≤ n + 1 ≤ 5`: uniform convergence bound `4 * M_u^2`.
    have hN5 : ((n + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show n + 1 ≤ 5 by omega)
    have hd_triv : (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m) ≤ M_u ^ 2 := by
      have hrow_triv : ∀ k : ℕ,
          (∑' m : ℕ, sharpCongruenceDiff (n + 1) η k m) ≤ sharpMangoldtTerm (1 + η) k * M_u := by
        intro k
        have hle := Summable.tsum_le_tsum
          (g := fun m => sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m)
          (fun m => (hd_le_u k m).2) (hd_row k) (hu.mul_left _)
        rw [tsum_mul_left] at hle
        exact hle
      have hle := Summable.tsum_le_tsum hrow_triv ho_d1 (hu.mul_right M_u)
      rw [tsum_mul_right] at hle
      exact hle.trans_eq (sq M_u).symm
    have hs_triv : (∑' k : ℕ, ∑' m : ℕ, sharpCongruenceSum (n + 1) η k m) ≤ M_u ^ 2 := by
      have hrow_triv : ∀ k : ℕ,
          (∑' m : ℕ, sharpCongruenceSum (n + 1) η k m) ≤ sharpMangoldtTerm (1 + η) k * M_u := by
        intro k
        have hle := Summable.tsum_le_tsum
          (g := fun m => sharpMangoldtTerm (1 + η) k * sharpMangoldtTerm (1 + η) m)
          (fun m => (hs_le_u k m).2) (hs_row k) (hu.mul_left _)
        rw [tsum_mul_left] at hle
        exact hle
      have hle := Summable.tsum_le_tsum hrow_triv ho_s1 (hu.mul_right M_u)
      rw [tsum_mul_right] at hle
      exact hle.trans_eq (sq M_u).symm
    have h4Mu : ‖∑' k : ℕ, ∑' m : ℕ, offDiagonalTerm (n + 1) s z k m‖ ≤ 4 * M_u ^ 2 := by
      linarith only [htot_le_R, hR_split, hd_triv, hs_triv]
    have hrpow_ge : (5 : ℝ) ^ (-(1 + η)) ≤ (((n + 1 : ℕ) : ℝ)) ^ (-(1 + η)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hN5 (by linarith only [hη])
    have h5_cancel : (5 : ℝ) ^ (1 + η) * (5 : ℝ) ^ (-(1 + η)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5), add_neg_cancel, Real.rpow_zero]
    have h1_le_fac : (1 : ℝ) ≤
        (5 : ℝ) ^ (1 + η) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
          (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by
      have hm1 : (5 : ℝ) ^ (-(1 + η)) ≤
          (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by
        calc
          (5 : ℝ) ^ (-(1 + η)) = 1 * (5 : ℝ) ^ (-(1 + η)) := (one_mul _).symm
          _ ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) :=
              mul_le_mul hLN_ge1 hrpow_ge (by positivity) (by linarith only [hLN_ge1])
      have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ (5 : ℝ) ^ (1 + η) by positivity)
      calc
        (1 : ℝ) = (5 : ℝ) ^ (1 + η) * (5 : ℝ) ^ (-(1 + η)) := h5_cancel.symm
        _ ≤ (5 : ℝ) ^ (1 + η) *
              ((1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η)))) := hm2
        _ = (5 : ℝ) ^ (1 + η) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
              (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by ring
    have hlt6_bd : 4 * M_u ^ 2 ≤
        C_lt6 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) := by
      dsimp only [C_lt6]
      have hm := mul_le_mul_of_nonneg_left h1_le_fac (show 0 ≤ 4 * M_u ^ 2 by positivity)
      linarith only [hm]
    refine (h4Mu.trans hlt6_bd).trans ?_
    have hfac_nn : 0 ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (-(1 + η))) :=
      mul_nonneg (by linarith only [hLN_ge1]) (by positivity)
    have hC_ge : 0 ≤ C_ge6 := by dsimp only [C_ge6]; positivity
    nlinarith only [hfac_nn, hC_ge]

/-! ## Part IV: Exact Three-Lines convexity exponent deficit law -/

/-- Hadamard Three-Lines interpolation weight on `[σ₀, 1 / 2 + η]` evaluated at `a`. -/
def threeLinesWeight (σ₀ a η : ℝ) : ℝ :=
  (a - σ₀) / (1 / 2 + η - σ₀)

/-- **Exact algebraic deficit of endpoint-governed Three-Lines interpolation below `2 a`:**
for `σ₀ < 1 / 2 + η`,
`2 a - θ(σ₀, a, η) * (1 + η) = (a * η + σ₀ * (1 - 2 * a) + σ₀ * η) / (1 / 2 + η - σ₀)`. -/
theorem three_lines_endpoint_deficit_eq {σ₀ a η : ℝ} (hden : σ₀ < 1 / 2 + η) :
    2 * a - threeLinesWeight σ₀ a η * (1 + η) =
      (a * η + σ₀ * (1 - 2 * a) + σ₀ * η) / (1 / 2 + η - σ₀) := by
  unfold threeLinesWeight
  have hd : 1 / 2 + η - σ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hden)
  rw [div_mul_eq_mul_div, sub_div' hd, div_eq_div_iff hd hd]
  ring

/-- **Strict endpoint Three-Lines convexity barrier (even at `σ₀ = 0`):** for every
`0 ≤ σ₀ < a < 1 / 2` and `η > 0`, `θ(σ₀, a, η) * (1 + η) < 2 * a`. -/
theorem three_lines_endpoint_exponent_lt_two_mul {σ₀ a η : ℝ}
    (hσ₀ : 0 ≤ σ₀) (ha : σ₀ < a) (ha_half : a < 1 / 2) (hη : 0 < η) :
    threeLinesWeight σ₀ a η * (1 + η) < 2 * a := by
  have hden : σ₀ < 1 / 2 + η := by linarith only [ha, ha_half, hη]
  have ha_pos : 0 < a := hσ₀.trans_lt ha
  have hdiff_pos : 0 < 2 * a - threeLinesWeight σ₀ a η * (1 + η) := by
    rw [three_lines_endpoint_deficit_eq hden]
    refine div_pos ?_ (sub_pos.mpr hden)
    have h1 : 0 < a * η := mul_pos ha_pos hη
    have h2 : 0 ≤ σ₀ * (1 - 2 * a) := mul_nonneg hσ₀ (by linarith only [ha_half])
    have h3 : 0 ≤ σ₀ * η := mul_nonneg hσ₀ hη.le
    linarith only [h1, h2, h3]
  linarith only [hdiff_pos]

/-- **Exact algebraic deficit of bulk-model Three-Lines interpolation below `2 a`:**
for `σ₀ < 1 / 2 + η`,
`2 a - θ(σ₀, a, η) * (1 + 2 * η) = (σ₀ * (1 - 2 * a + 2 * η)) / (1 / 2 + η - σ₀)`. -/
theorem three_lines_bulk_deficit_eq {σ₀ a η : ℝ} (hden : σ₀ < 1 / 2 + η) :
    2 * a - threeLinesWeight σ₀ a η * (1 + 2 * η) =
      (σ₀ * (1 - 2 * a + 2 * η)) / (1 / 2 + η - σ₀) := by
  unfold threeLinesWeight
  have hd : 1 / 2 + η - σ₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hden)
  rw [div_mul_eq_mul_div, sub_div' hd, div_eq_div_iff hd hd]
  ring

/-- **Bulk Three-Lines saturation ceiling (`≤ 2 a` even at `σ₀ = 0`):** for every
`0 ≤ σ₀ < a < 1 / 2` and `η > 0`, `θ(σ₀, a, η) * (1 + 2 * η) ≤ 2 * a`. -/
theorem three_lines_bulk_exponent_le_two_mul {σ₀ a η : ℝ}
    (hσ₀ : 0 ≤ σ₀) (ha : σ₀ < a) (ha_half : a < 1 / 2) (hη : 0 < η) :
    threeLinesWeight σ₀ a η * (1 + 2 * η) ≤ 2 * a := by
  have hden : σ₀ < 1 / 2 + η := by linarith only [ha, ha_half, hη]
  have hdiff_nn : 0 ≤ 2 * a - threeLinesWeight σ₀ a η * (1 + 2 * η) := by
    rw [three_lines_bulk_deficit_eq hden]
    exact div_nonneg (mul_nonneg hσ₀ (by linarith only [ha_half, hη])) (sub_nonneg.mpr hden.le)
  linarith only [hdiff_nn]

/-- **Strict bulk Three-Lines deficit for every positive zero-free edge `σ₀ > 0`:** for every
`0 < σ₀ < a < 1 / 2` and `η > 0`, `θ(σ₀, a, η) * (1 + 2 * η) < 2 * a`. -/
theorem three_lines_bulk_exponent_lt_of_pos_left_edge {σ₀ a η : ℝ}
    (hσ₀ : 0 < σ₀) (ha : σ₀ < a) (ha_half : a < 1 / 2) (hη : 0 < η) :
    threeLinesWeight σ₀ a η * (1 + 2 * η) < 2 * a := by
  have hden : σ₀ < 1 / 2 + η := by linarith only [ha, ha_half, hη]
  have hdiff_pos : 0 < 2 * a - threeLinesWeight σ₀ a η * (1 + 2 * η) := by
    rw [three_lines_bulk_deficit_eq hden]
    exact div_pos (mul_pos hσ₀ (by linarith only [ha_half, hη])) (sub_pos.mpr hden)
  linarith only [hdiff_pos]

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.scaled_betaModel_of_one_lt_re
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.betaModel_eq_tsum_dilated_singularSeries
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.residualKernel_eq_offDiagonal_sub_dilated_beta
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.signedBetaGammaFactor_one
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.betaModel_one_one_eq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_betaModel_real_ge
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_characterKernel_sub_diagonalSeries_le_log_mul_rpow
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.three_lines_endpoint_exponent_lt_two_mul
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.three_lines_bulk_exponent_le_two_mul
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.three_lines_bulk_exponent_lt_of_pos_left_edge
