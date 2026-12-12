import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation.SubSqrtSquarefreeAndSubcriticalContinuation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius.DirectAnnihilatingGaussianMobiusDuality
import GaloisForLFunctions.ConjugateDiagonalGeometry.NearLineLogMean.SquarefreeDyadicCovariance

/-!
# Gaussian Squarefree Parabolic Duality, Zero-Dual Square-Sieve Nonvanishing Multiplier, and Closed-Strip Two-Length Möbius Correlation

This module establishes the square-sieve complement to linear Gaussian Möbius convolution and closes
the closed-half-plane (`1 / 2 ≤ Re s`) quantitative two-length height-correlation law on Route SFD:

1. **Square-scale pole covariance and exact collapse to `gaussianSquarefreeSection`
   (`smoothAFEZetaShiftedPoleResidue_div_sq_scale`, `squareSieveSurgWeight_eq_moebius_sq_of_le`,
   `convolvedSquareSieveDirectSum_eq_weighted`,
   `convolvedSquareSieveDirectSum_natSqrt_eq_gaussianSquarefreeSection`)**:
   convolving `μ(d) d^{-2w}` (`1 ≤ d ≤ K`) against `riemannZeta_eq_two_tsum_smoothAFE_general` at
   square scales `x₀ / d^2` cancels all `w`-dependence in the pole residue to
   `(μ(d) / d^2) · PoleResidue(w, x₀)`. At `K = Nat.sqrt X`, the direct sum collapses with **zero**
   residual surgery terms across the entire range `1 ≤ n ≤ X` to the pure nonnegative-weight
   Gaussian squarefree polynomial `∑_{n=1}^X μ(n)^2 n^{-w} Φ(n / x₀)`.

2. **Full-squarefree parabolic duality (`K = Nat.sqrt X`, `L_dual(d) = d^2`) across
   `1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`
   (`exists_fullSquarefree_parabolic_duality_on_right_strip`)**:
   at `x₀ = |Im w|^{1 + η}` and `X = max 4 ⌈|Im w|^{1 + 2η}⌉₊`, parabolic dual cutoffs
   `L_dual(d) = d^2` cancel all `d`-exponents (`d^{-2 Re w} d^{4r} (d^2)^{Re w - 2r} = 1`) in the
   deep `-2r` dual tail, approximating `(∑_{d=1}^{⌊√X⌋} μ(d) d^{-2w}) ζ(w)` within `E |Im w|^{-B}`
   for every `B : ℝ` (including right on the critical line `Re w = 1 / 2`).

3. **Over-horizon zero-dual square-sieve carrier and deterministic right-strip multiplier floor
   (`exists_overHorizon_zeroDual_squareSieve_on_right_strip`,
   `exists_squareSieveDirichletPoly_lower_bound_of_gt_half`,
   `rh_iff_zeroDual_squareSieve_sub_69993_above_184`)**:
   for `1 ≤ K ≤ |Im w|^{η / 4}` at `x₀ = |Im w|^{1 + η}` and `X = max (K^2) ⌈|Im w|^{1 + 2η}⌉₊`,
   every scale `x₀ / d^2 ≥ |Im w|^{1 + η / 2}` is strictly over-horizon, annihilating all dual and
   pole terms below `E |Im w|^{-B}`, while for `Re w ≥ σ₀ > 1 / 2`, `2w` lies in `Re(2w) ≥ 2σ₀ > 1`
   so `‖∑_{d=1}^K μ(d) d^{-2w}‖ ≥ (2σ₀ - 1) / (4σ₀) > 0` deterministically at every ordinate with
   zero exceptional height set.

4. **Closed-half-plane quantitative two-length Möbius correlation (`complexMoebiusReading`),
   critical-line zero detection, and starting-height-uniform Stage-3 `RH` equivalence
   (`exists_closedHalfPlane_dyadic_moebius_reading_error`,
   `criticalLine_dyadic_moebius_reading_tendsto_and_zero_iff`,
   `rh_iff_dyadic_moebius_reading_witness_sub_69993_above_184`)**:
   combines `exists_closedHalfPlane_squarefree_quotient_and_dyadic_error` with
   `complex_moebius_reading_error` uniformly across arbitrary independent starting heights `A, B`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation

open Complex Filter Set MeasureTheory Finset ArithmeticFunction
open scoped Topology ComplexConjugate BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CrossHeightMobius
open GaloisForLFunctions.ConjugateDiagonalGeometry.NearLineLogMean
  (squarefreeSection dyadicSquarefreeDifference complexMoebiusReading complex_moebius_reading_error)
open _root_.RHTower

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Square-Scale Pole Covariance and Exact Collapse to `gaussianSquarefreeSection` -/

/-- **Square-scale covariance of `smoothAFEZetaShiftedPoleResidue`:** dividing `x` by `d^2` (`d ≥ 1`)
and weighting by `d^{-2w}` cancels all `w`-dependence into `(1 / d^2) · PoleResidue(w, x)`. -/
theorem smoothAFEZetaShiftedPoleResidue_div_sq_scale
    {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (d : ℂ) ^ (-2 * w) * smoothAFEZetaShiftedPoleResidue w (x / ((d * d : ℕ) : ℝ)) =
      (((d * d : ℕ) : ℂ)⁻¹) * smoothAFEZetaShiftedPoleResidue w x := by
  have hdd1 : 1 ≤ d * d := Nat.mul_le_mul hd hd
  have hdiv := smoothAFEZetaShiftedPoleResidue_div_scale hdd1 hx w
  have hd_ne0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : ((d * d : ℕ) : ℂ) ^ (-w) = (d : ℂ) ^ (-2 * w) := by
    rw [Nat.cast_mul, show (d : ℂ) * (d : ℂ) = ((d : ℝ) : ℂ) * ((d : ℝ) : ℂ) by simp,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d),
      show ((d : ℝ) : ℂ) = (d : ℂ) by simp, ← Complex.cpow_add _ _ hd_ne0]
    congr 1; ring
  rwa [hpow] at hdiv

/-- Truncated square-sieve Möbius divisor weight `∑_{1 ≤ d ≤ K, d^2 ∣ n} μ(d)`. -/
def squareSieveSurgWeight (K n : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 K, if d * d ∣ n then moebiusReal d else 0

/-- Finite square-sieve polynomial `Q^{(2)}_K(w) = ∑_{d=1}^K μ(d) d^{-2w}`. -/
def squareSieveDirichletPoly (K : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)

/-- Scale-matched square-sieve Gaussian direct sum
`∑_{d=1}^K μ(d) d^{-2w} ∑_{q=1}^{⌊X / d^2⌋} q^{-w} Φ(q / (x₀ / d^2))`. -/
def convolvedSquareSieveDirectSum (K : ℕ) (x₀ : ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 K,
    (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
      ∑ q ∈ Finset.Icc 1 (X / (d * d)),
        (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / ((d * d : ℕ) : ℝ)))

/-- Pure nonnegative-weight Gaussian-smoothed squarefree Dirichlet polynomial
`∑_{n=1}^X μ(n)^2 n^{-w} Φ(n / x₀)`. -/
def gaussianSquarefreeSection (x₀ : ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    ((((μ n : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-w) * smoothAFECutoff ((n : ℝ) / x₀)

/-- Whenever `1 ≤ n` and `Nat.sqrt n ≤ K`, every square divisor `d^2 ∣ n` satisfies `d ≤ K`, so
`squareSieveSurgWeight K n = μ(n)^2`. -/
theorem squareSieveSurgWeight_eq_moebius_sq_of_le
    {K n : ℕ} (hn : 1 ≤ n) (hK : Nat.sqrt n ≤ K) :
    squareSieveSurgWeight K n = ((μ n : ℤ) : ℝ) ^ 2 := by
  unfold squareSieveSurgWeight moebiusReal
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 K).filter (fun d => d * d ∣ n) =
      (Finset.Icc 1 n).filter (fun d => d * d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      have hdd_le : d * d ≤ n := Nat.le_of_dvd hn hdvd
      have hd_le_n : d ≤ n := (Nat.le_mul_of_pos_left d hd1).trans hdd_le
      exact ⟨⟨hd1, hd_le_n⟩, hdvd⟩
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      have hdd_le : d * d ≤ n := Nat.le_of_dvd hn hdvd
      have hd_le_K : d ≤ K := (Nat.le_sqrt.mpr hdd_le).trans hK
      exact ⟨⟨hd1, hd_le_K⟩, hdvd⟩
  rw [hfilt]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (_root_.RHTower.sum_moebius_sq_dvd_Icc hn)
  push_cast at h
  exact h

/-- **Exact reindexing of `convolvedSquareSieveDirectSum`:**
for every `K`, `x₀`, `X`, and `w`, `convolvedSquareSieveDirectSum K x₀ X w` equals
`∑_{n=1}^X squareSieveSurgWeight K n * n^{-w} * Φ(n / x₀)`. -/
theorem convolvedSquareSieveDirectSum_eq_weighted
    (K : ℕ) (x₀ : ℝ) (X : ℕ) (w : ℂ) :
    convolvedSquareSieveDirectSum K x₀ X w =
      ∑ n ∈ Finset.Icc 1 X,
        (squareSieveSurgWeight K n : ℂ) * (n : ℂ) ^ (-w) *
          smoothAFECutoff ((n : ℝ) / x₀) := by
  unfold convolvedSquareSieveDirectSum squareSieveSurgWeight
  have hlhs :
      (∑ d ∈ Finset.Icc 1 K,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑ q ∈ Finset.Icc 1 (X / (d * d)),
            (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / ((d * d : ℕ) : ℝ)))) =
      ∑ d ∈ Finset.Icc 1 K,
        ∑ n ∈ Finset.Icc 1 X,
          if d * d ∣ n then
            (moebiusReal d : ℂ) * (n : ℂ) ^ (-w) * smoothAFECutoff ((n : ℝ) / x₀)
          else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    have hdd_pos : 0 < d * d := Nat.mul_pos hd1 hd1
    have hd_ne0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun q => q * (d * d)) (fun n => n / (d * d)) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq1, hq_hi⟩ := Finset.mem_Icc.mp hq
      have h1 : 1 ≤ q * (d * d) := Nat.mul_pos hq1 hdd_pos
      have h2 : q * (d * d) ≤ X := (Nat.le_div_iff_mul_le hdd_pos).mp hq_hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, dvd_mul_left (d * d) q⟩
    · intro n hn
      obtain ⟨hn_mem, hdvd⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_mem
      rcases hdvd with ⟨q, rfl⟩
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · simp at hn1
        · exact hq0
      rw [Nat.mul_div_cancel_left q hdd_pos]
      exact Finset.mem_Icc.mpr ⟨hq1,
        (Nat.le_div_iff_mul_le hdd_pos).mpr (by rw [mul_comm]; exact hnX)⟩
    · intro q _; exact Nat.mul_div_cancel q hdd_pos
    · intro n hn; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    · intro q _
      have hcpow : ((q * (d * d) : ℕ) : ℂ) ^ (-w) =
          (d : ℂ) ^ (-2 * w) * (q : ℂ) ^ (-w) := by
        rw [Nat.cast_mul, Nat.cast_mul,
          show (q : ℂ) * ((d : ℂ) * (d : ℂ)) =
            ((q : ℝ) : ℂ) * (((d * d : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg (d * d)),
          show (((d * d : ℕ) : ℝ) : ℂ) = ((d : ℝ) : ℂ) * ((d : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg d),
          show ((q : ℝ) : ℂ) = (q : ℂ) by simp,
          show ((d : ℝ) : ℂ) = (d : ℂ) by simp,
          ← Complex.cpow_add _ _ hd_ne0, show -w + -w = -2 * w by ring, mul_comm]
      have harg : ((q : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))) =
          (((q * (d * d) : ℕ) : ℝ) / x₀) := by
        have hddr_ne : ((d * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdd_pos.ne'
        rw [div_div_eq_mul_div]
        push_cast; rfl
      rw [hcpow, harg]
      ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- **Zero-Residual Squarefree Collapse at `K = Nat.sqrt X`:**
for every `x₀ : ℝ`, `X : ℕ`, and `w : ℂ`, `convolvedSquareSieveDirectSum (Nat.sqrt X) x₀ X w`
collapses **identically** to `gaussianSquarefreeSection x₀ X w`. -/
theorem convolvedSquareSieveDirectSum_natSqrt_eq_gaussianSquarefreeSection
    (x₀ : ℝ) (X : ℕ) (w : ℂ) :
    convolvedSquareSieveDirectSum (Nat.sqrt X) x₀ X w =
      gaussianSquarefreeSection x₀ X w := by
  rw [convolvedSquareSieveDirectSum_eq_weighted]
  unfold gaussianSquarefreeSection
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  rw [squareSieveSurgWeight_eq_moebius_sq_of_le hn1 (Nat.sqrt_le_sqrt hnX)]

/-! ### Part 2: Full-Squarefree Parabolic Duality and Over-Horizon Zero-Dual Square-Sieve Carrier -/

/-- Parabolic reflected dual square-sieve sum (`1 ≤ d ≤ Nat.sqrt X`, `0 ≤ m < d^2`) at
`x₀ = |Im w|^{1 + η}` and `X = max 4 ⌈|Im w|^{1 + 2η}⌉₊`. -/
def parabolicDualSquareSieve (η : ℝ) (w : ℂ) : ℂ :=
  let τ : ℝ := |w.im|
  let x₀ : ℝ := τ ^ (1 + η)
  let X : ℕ := max 4 (Nat.ceil (τ ^ (1 + 2 * η)))
  ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
    (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
      ∑ m ∈ Finset.range (d * d),
        ((m + 1 : ℕ) : ℂ) ^ (w - 1) *
          smoothAFEZetaDualCutoffGeneral w
            (1 / (((m + 1 : ℕ) : ℝ) * (x₀ / ((d * d : ℕ) : ℝ))))

private lemma riemannZeta_eq_two_tsum_dualCoeff_general'
    {x : ℝ} (hx : 0 < x) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    riemannZeta w =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) * smoothAFECutoff (((n + 1 : ℕ) : ℝ) / x)) -
      (∑' m : ℕ, smoothAFEZetaDualCoefficientGeneral w x m) -
      smoothAFEZetaShiftedPoleResidue w x := by
  have hw_ne1 : w ≠ 1 := fun h => h1.ne (by rw [h, Complex.one_re])
  have h := riemannZeta_eq_two_tsum_smoothAFE_general hx hw_ne1 h0 h1
  simpa only [Nat.cast_add, Nat.cast_one, smoothAFEZetaDualCoefficientGeneral] using h

private lemma sq_decomp_term_algebra {α z a₁ a₂ b₁ b₂ p₁ p₂ : ℂ}
    (hz : z = (a₁ + a₂) - (b₁ + b₂) - p₁) (hp : α * p₁ = p₂) :
    α * z = (α * a₁ + α * a₂) - (α * b₁ + α * b₂) - p₂ := by
  rw [hz]; linear_combination -hp

private lemma sq_sum_decomp_algebra {ι : Type*} (s : Finset ι)
    (A₁ A₂ B₁ B₂ C : ι → ℂ) (P : ℂ) :
    (∑ d ∈ s, ((A₁ d + A₂ d) - (B₁ d + B₂ d) - C d * P)) -
      ((∑ d ∈ s, A₁ d) - (∑ d ∈ s, B₁ d)) =
    (∑ d ∈ s, A₂ d) - (∑ d ∈ s, B₂ d) - (∑ d ∈ s, C d) * P := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma sq_norm_sub_sub_le_of_bounds {u v w : ℂ} {a b c d : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (hw : ‖w‖ ≤ c) (hd : 0 ≤ d) :
    ‖u - v - w‖ ≤ a + b + c + d := by
  have h1 := norm_sub_le (u - v) w
  have h2 := norm_sub_le u v
  linarith only [h1, h2, hu, hv, hw, hd]

private lemma sq_norm_sub_le_of_bounds {u v : ℂ} {a b : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖u - v‖ ≤ a + b :=
  (norm_sub_le u v).trans (add_le_add hu hv)

private lemma sq_err_move_pole_algebra {qz cd u₁ u₂ p : ℂ}
    (h : qz - cd = u₁ - u₂ - p) :
    qz - cd + p = u₁ - u₂ := by
  linear_combination h

private lemma sq_pole_cleared_diff_algebra {α qz d₁ d₂ c p₁ p₂ : ℂ}
    (hp : α * p₂ = p₁) :
    (1 - α) * qz - (d₁ - α * d₂) =
      (qz - d₁ + c * p₁) - α * (qz - d₂ + c * p₂) := by
  linear_combination -c * hp

private lemma squareSieve_error_decomp
    (K : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) (X : ℕ) (L_dual : ℕ → ℕ)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    squareSieveDirichletPoly K w * riemannZeta w -
        (convolvedSquareSieveDirectSum K x₀ X w -
          ∑ d ∈ Finset.Icc 1 K,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
              ∑ m ∈ Finset.range (L_dual d),
                smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) m) =
      (∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff
                  (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))) -
      (∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + L_dual d)) -
      (∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
        smoothAFEZetaShiftedPoleResidue w x₀ := by
  unfold squareSieveDirichletPoly convolvedSquareSieveDirectSum
  rw [Finset.sum_mul]
  have hterm : ∀ d ∈ Finset.Icc 1 K,
      (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * riemannZeta w =
        ((moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑ q ∈ Finset.Icc 1 (X / (d * d)),
            (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))) +
         (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑' j : ℕ,
            (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))) -
        ((moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑ m ∈ Finset.range (L_dual d),
            smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) m +
         (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑' j : ℕ,
            smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + L_dual d)) -
        ((moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀ := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd1 hd1)
    have hxd_pos : 0 < x₀ / ((d * d : ℕ) : ℝ) := div_pos hx₀ hdd_pos
    have hz := riemannZeta_eq_two_tsum_dualCoeff_general' hxd_pos h0 h1
    have hsum_dir := summable_smoothAFE_direct (A := 2) (by norm_num) hxd_pos (by linarith)
    have hsum_dual : Summable (fun m : ℕ =>
        smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) m) := by
      obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos h0 h1
      exact Summable.of_norm_bounded
        ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
    rw [← hsum_dir.sum_add_tsum_nat_add (X / (d * d)),
      ← hsum_dual.sum_add_tsum_nat_add (L_dual d)] at hz
    have hrange_eq :
        (∑ n ∈ Finset.range (X / (d * d)),
          (((n + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))) =
        ∑ q ∈ Finset.Icc 1 (X / (d * d)),
          (q : ℂ) ^ (-w) * smoothAFECutoff ((q : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))) := by
      refine Finset.sum_nbij' (fun n => n + 1) (fun q => q - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro q hq; obtain ⟨h1q, h2q⟩ := Finset.mem_Icc.mp hq; exact Finset.mem_range.mpr (by omega)
      · intro n _; omega
      · intro q hq; have := (Finset.mem_Icc.mp hq).1; omega
      · intro n _; rfl
    rw [hrange_eq] at hz
    simp only [Nat.add_assoc, Nat.add_comm (X / (d * d)) 1] at hz
    have hpole : ((moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)) *
        smoothAFEZetaShiftedPoleResidue w (x₀ / ((d * d : ℕ) : ℝ)) =
        ((moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀ := by
      rw [mul_assoc, smoothAFEZetaShiftedPoleResidue_div_sq_scale hd1 hx₀ w, ← mul_assoc]
    exact sq_decomp_term_algebra hz hpole
  rw [Finset.sum_congr rfl hterm]
  exact sq_sum_decomp_algebra (Finset.Icc 1 K) _ _ _ _ _ _

private lemma sum_Icc_inv_sq_le_two (K : ℕ) :
    (∑ d ∈ Finset.Icc 1 K, ((d : ℝ) ^ (-2 : ℝ))) ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK1
  · simp
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Real.one_rpow]
    by_cases hK2 : 2 ≤ K
    · have hbij : (∑ d ∈ Finset.Icc 2 K, (d : ℝ) ^ (-2 : ℝ)) =
          ∑ j ∈ Finset.range (K - 1), (((j + 1 + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) := by
        refine Finset.sum_nbij' (fun d => d - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
          exact Finset.mem_range.mpr (by omega)
        · intro j hj; have := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
        · intro j _; omega
        · intro d hd
          have : d - 2 + 1 + 1 = d := by have := (Finset.mem_Icc.mp hd).1; omega
          rw [this]
      rw [hbij]
      have hsum_p2 : Summable (fun j : ℕ => (((j + 1 + 1 : ℕ) : ℝ)) ^ (-2 : ℝ)) := by
        have h0 := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
        exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 2).mpr h0).congr
          fun j => by push_cast; congr 1; ring
      have hle1 : (∑ j ∈ Finset.range (K - 1), (((j + 1 + 1 : ℕ) : ℝ)) ^ (-2 : ℝ)) ≤ 1 := by
        calc (∑ j ∈ Finset.range (K - 1), (((j + 1 + 1 : ℕ) : ℝ)) ^ (-2 : ℝ))
            ≤ ∑' j : ℕ, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) :=
              hsum_p2.sum_le_tsum _ fun _ _ => by positivity
          _ ≤ (1 : ℝ) ^ (1 - 2) / (2 - 1) :=
              _root_.RHTower.Sieve.tsum_tail_rpow_neg_le (σ := 2) (by norm_num) le_rfl
          _ = 1 := by norm_num
      linarith
    · have hemp : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty hK2
      rw [hemp, Finset.sum_empty]; norm_num

/-- **Full-Squarefree Parabolic Duality Across `1 / 2 ≤ Re w ≤ 20999 / 24000`, `184 < |Im w|`:**
for every `0 < η < 1 / 2` and `B : ℝ`, there exists `E > 0` such that at `x₀ = |Im w|^{1 + η}`
and `X = max 4 ⌈|Im w|^{1 + 2η}⌉₊`, the pure Gaussian squarefree section minus
`zetaChi w * parabolicDualSquareSieve η w` approximates
`squareSieveDirichletPoly (Nat.sqrt X) w * riemannZeta w` within `E |Im w|^{-B}`
(including right on the critical line `Re w = 1 / 2`). -/
theorem exists_fullSquarefree_parabolic_duality_on_right_strip
    {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max 4 (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖squareSieveDirichletPoly (Nat.sqrt X) w * riemannZeta w -
            (gaussianSquarefreeSection x₀ X w -
              zetaChi w * parabolicDualSquareSieve η w)‖ ≤
          E * |w.im| ^ (-B) := by
  set B₀ : ℝ := max 1 B
  have hB_le : B ≤ B₀ := le_max_right 1 B
  set A : ℕ := max 2 (Nat.ceil ((B₀ + 3) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : B₀ + 3 ≤ (A : ℝ) * η := by
    have hc : (B₀ + 3) / η ≤ (Nat.ceil ((B₀ + 3) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 3) / η) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
    exact (div_le_iff₀ hη0).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((B₀ + 3) / (2 * η)))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : B₀ + 3 ≤ 2 * (r : ℝ) * η := by
    have hc : (B₀ + 3) / (2 * η) ≤ (Nat.ceil ((B₀ + 3) / (2 * η)) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 3) / (2 * η)) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    have := (div_le_iff₀ (by positivity : 0 < 2 * η)).mp (hc.trans hm)
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ := exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 4)
  set E : ℝ := (2 : ℝ) ^ (A + 2) * C_dir + 3 * (2 : ℝ) ^ (2 * r) * K_dual +
    2 * Real.exp 1 * K_exp + 1
  refine ⟨E, by dsimp only [E]; positivity, fun w hlo hhi him => ?_⟩
  dsimp only
  set τ : ℝ := |w.im|
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  set x₀ : ℝ := τ ^ (1 + η)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := Real.one_le_rpow hτ1 (by linarith)
  set X : ℕ := max 4 (Nat.ceil (τ ^ (1 + 2 * η)))
  have hX1 : 1 ≤ X := (by omega : 1 ≤ 4).trans (le_max_left _ _)
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
  have hX_le : (X : ℝ) ≤ 5 * τ ^ (2 : ℝ) := by
    have h1 : τ ^ (1 + 2 * η) ≤ τ ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have h2 : (1 : ℝ) ≤ τ ^ (2 : ℝ) := Real.one_le_rpow hτ1 (by norm_num)
    have hc : (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) ≤ τ ^ (1 + 2 * η) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (X : ℝ) = max (4 : ℝ) (Nat.ceil (τ ^ (1 + 2 * η)) : ℝ) := by
      dsimp only [X]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  set K : ℕ := Nat.sqrt X
  have hK_le : (K : ℝ) ≤ 3 * τ := by
    have hsq_nat : K * K ≤ X := Nat.sqrt_le X
    have hsq : (K : ℝ) ^ 2 ≤ (X : ℝ) := by
      have h1 : ((K * K : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hsq_nat
      simpa only [Nat.cast_mul, sq] using h1
    have h9 : (K : ℝ) ^ 2 ≤ (3 * τ) ^ 2 := by
      have hτ2 : 0 ≤ τ ^ (2 : ℕ) := pow_nonneg hτ_pos.le 2
      have h9eq : (3 * τ) ^ 2 = 9 * τ ^ (2 : ℕ) := by ring
      have : (X : ℝ) ≤ (3 * τ) ^ 2 := by
        calc (X : ℝ) ≤ 5 * τ ^ (2 : ℝ) := hX_le
          _ = 5 * τ ^ (2 : ℕ) := by rw [← Real.rpow_natCast τ 2]; norm_num
          _ ≤ (3 * τ) ^ 2 := by rw [h9eq]; linarith
      exact hsq.trans this
    have hsqrt := Real.sqrt_le_sqrt h9
    rwa [Real.sqrt_sq (Nat.cast_nonneg K), Real.sqrt_sq (by positivity)] at hsqrt
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hpar_eq :
      (∑ d ∈ Finset.Icc 1 K,
        (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
          ∑ m ∈ Finset.range (d * d),
            smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) m) =
      zetaChi w * parabolicDualSquareSieve η w := by
    unfold parabolicDualSquareSieve
    dsimp only [τ, x₀, X, K]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold smoothAFEZetaDualCoefficientGeneral
    push_cast; ring
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hdec := squareSieve_error_decomp K hx₀_pos X (fun d => d * d) hw0 hw1
  rw [convolvedSquareSieveDirectSum_natSqrt_eq_gaussianSquarefreeSection, hpar_eq] at hdec
  rw [hdec]
  -- 1. Direct tails (`1 ≤ d ≤ K`, weighted by `d^{-2}`):
  have hb_dir :
      ‖∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff
                  (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖ ≤
        ((2 : ℝ) ^ (A + 2) * C_dir) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 K,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff
                  (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖ ≤
          ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ) := by
      intro d hd
      obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
      have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
      have hddX : d * d ≤ X := (Nat.mul_le_mul hdK hdK).trans (Nat.sqrt_le X)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr hdd1
      have hxd_pos : 0 < x₀ / ((d * d : ℕ) : ℝ) := div_pos hx₀_pos hdd_pos
      have hq1 : 1 ≤ X / (d * d) := (Nat.le_div_iff_mul_le hdd1).mpr (by simpa using hddX)
      have hwA : 1 < w.re + (A : ℝ) := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
      have hsh_d : Summable (fun j : ℕ =>
          ‖(((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff
              (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖) :=
        (summable_nat_add_iff
          (f := fun n : ℕ =>
            ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖)
          (X / (d * d))).mpr hsum_d.norm
      have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
        ((hC_dir w (x₀ / ((d * d : ℕ) : ℝ)) hxd_pos hwA (X / (d * d)) hq1).trans
          (mul_le_mul_of_nonneg_left
            (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ (d : ℝ) ^ (-2 * w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
          show (-2 * w).re = -2 * w.re by simp]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
      have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hq_ge : (X : ℝ) / (2 * ((d * d : ℕ) : ℝ)) ≤ ((X / (d * d) : ℕ) : ℝ) := by
        have hlt : X < 2 * (d * d) * (X / (d * d)) := by
          have h1 := Nat.div_add_mod X (d * d)
          have h2 := Nat.mod_lt X hdd1
          have h3 := Nat.le_mul_of_pos_right (d * d) hq1
          rw [mul_assoc, two_mul]
          linarith
        have hle_r : (X : ℝ) ≤ ((2 * (d * d) * (X / (d * d)) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
        push_cast at hle_r
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
      have hq_pow : ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
          ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hXr_pos (by positivity))
          hq_ge hexp_neg
      have halg_d : (d : ℝ) ^ (-2 * w.re) *
          (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
            ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
          ((2 : ℝ) ^ (A + 1) * C_dir *
            (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) * (d : ℝ) ^ (-2 : ℝ) := by
        have hdd_eq : ∀ p : ℝ, (((d * d : ℕ) : ℝ)) ^ p = (d : ℝ) ^ (2 * p) := fun p => by
          rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
            ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
          push_cast; rfl
        rw [Real.div_rpow hx₀_pos.le hdd_pos.le,
          Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * ((d * d : ℕ) : ℝ)),
          Real.mul_rpow zero_le_two hdd_pos.le, hdd_eq, hdd_eq]
        have hd_comb : (d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
            ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹ = (d : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg hd_pos.le (2 * (A : ℝ)),
            ← Real.rpow_neg hd_pos.le (2 * (1 - (w.re + (A : ℝ)))),
            ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
        have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
          exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
        have hrew : (d : ℝ) ^ (-2 * w.re) *
            (C_dir * (x₀ ^ (A : ℝ) / (d : ℝ) ^ (2 * (A : ℝ))) *
              ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
                ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) *
                  (d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ))))))) =
            (((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
              (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) *
              ((d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
                ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, hd_comb]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2_pow hC_dir0) (by positivity)
      have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B) := by
        have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
          _ ≤ τ ^ (-B) := by
              refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
              have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                  -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
              have hle1 : (1 + 2 * η) * (1 - w.re) ≤ 1 := by
                calc (1 + 2 * η) * (1 - w.re) ≤ 2 * (1 / 2) :=
                      mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_two
                  _ = 1 := by norm_num
              linarith
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-2 * w.re) *
              (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-2 * w.re) *
              (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
        _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir *
              (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) * (d : ℝ) ^ (-2 : ℝ) :=
            halg_d
        _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hX_pow (by positivity)) (by positivity)
    calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
        ≤ ∑ d ∈ Finset.Icc 1 K, (((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (-2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (by positivity)
      _ = ((2 : ℝ) ^ (A + 2) * C_dir) * τ ^ (-B) := by rw [pow_succ (2 : ℝ) (A + 1)]; ring
  -- 2. Parabolic dual tails (`1 ≤ d ≤ K`, `m ≥ d^2`):
  have hb_dual :
      ‖∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + d * d)‖ ≤
        (3 * (2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 K,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + d * d)‖ ≤
          (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1) := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr hdd1
      have hxd_pos : 0 < x₀ / ((d * d : ℕ) : ℝ) := div_pos hx₀_pos hdd_pos
      have hsum_du : Summable (fun j : ℕ =>
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + d * d)‖) := by
        obtain ⟨Kd0, _, hKd0⟩ := exists_norm_smoothAFEZetaDualCoefficientGeneral_le hxd_pos hw0 hw1
        have hb0 := Summable.of_norm_bounded
          ((summable_smoothAFEZetaMajorant (p := 2 - w.re) (by linarith)).mul_left Kd0) hKd0
        exact (summable_nat_add_iff
          (f := fun m : ℕ =>
            ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) m‖) (d * d)).mpr
          hb0.norm
      have htail0 := (norm_tsum_le_tsum_norm hsum_du).trans
        ((hK_dual w (x₀ / ((d * d : ℕ) : ℝ)) hlo hhi hxd_pos).2 (d * d) hdd1)
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ (d : ℝ) ^ (-2 * w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
          show (-2 * w).re = -2 * w.re by simp]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hcomb : (d : ℝ) ^ (-2 * w.re) * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
          τ ^ (2 * (r : ℝ)) * (((d * d : ℕ) : ℝ)) ^ (w.re - 2 * (r : ℝ)) ≤ τ ^ (-B - 1) := by
        have hdd_eq : ∀ p : ℝ, (((d * d : ℕ) : ℝ)) ^ p = (d : ℝ) ^ (2 * p) := fun p => by
          rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
            ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
          push_cast; rfl
        rw [Real.div_rpow hx₀_pos.le hdd_pos.le, hdd_eq, hdd_eq]
        have hd_one : (d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (-2 * (r : ℝ))))⁻¹ *
            (d : ℝ) ^ (2 * (w.re - 2 * (r : ℝ))) = 1 := by
          rw [← Real.rpow_neg hd_pos.le (2 * (-2 * (r : ℝ))),
            ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          have : -2 * w.re + -(2 * (-2 * (r : ℝ))) + 2 * (w.re - 2 * (r : ℝ)) = 0 := by ring
          rw [this, Real.rpow_zero]
        have hrew : (d : ℝ) ^ (-2 * w.re) *
            (x₀ ^ (-2 * (r : ℝ)) / (d : ℝ) ^ (2 * (-2 * (r : ℝ)))) *
            τ ^ (2 * (r : ℝ)) * (d : ℝ) ^ (2 * (w.re - 2 * (r : ℝ))) =
            ((d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (-2 * (r : ℝ))))⁻¹ *
              (d : ℝ) ^ (2 * (w.re - 2 * (r : ℝ)))) *
            (x₀ ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by
          simp only [div_eq_mul_inv]; ring
        rw [hrew, hd_one, one_mul]
        dsimp only [x₀]
        rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
        refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
        have : (1 + η) * (-2 * (r : ℝ)) + 2 * (r : ℝ) = -2 * (r : ℝ) * η := by ring
        linarith
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-2 * w.re) *
              (K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r) *
                (((d * d : ℕ) : ℝ)) ^ (w.re - 2 * (r : ℝ))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-2 * w.re) *
              (K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
                ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ))) *
                (((d * d : ℕ) : ℝ)) ^ (w.re - 2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1τ_le (by positivity)) (by positivity))
              (by positivity)
        _ = (2 : ℝ) ^ (2 * r) * K_dual *
              ((d : ℝ) ^ (-2 * w.re) * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
                τ ^ (2 * (r : ℝ)) * (((d * d : ℕ) : ℝ)) ^ (w.re - 2 * (r : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
    have hcardK : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 K, ((2 : ℝ) ^ (2 * r) * K_dual * τ ^ (-B - 1)) :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (2 * r) * K_dual * ((K : ℝ) * τ ^ (-B - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardK]; ring
      _ ≤ (3 * (2 : ℝ) ^ (2 * r) * K_dual) * τ ^ (-B) := by
          have hmul : (K : ℝ) * τ ^ (-B - 1) ≤ 3 * τ ^ (-B) := by
            calc (K : ℝ) * τ ^ (-B - 1) ≤ (3 * τ ^ (1 : ℝ)) * τ ^ (-B - 1) := by
                  rw [Real.rpow_one]
                  exact mul_le_mul_of_nonneg_right hK_le (by positivity)
              _ = 3 * (τ ^ (1 : ℝ) * τ ^ (-B - 1)) := by ring
              _ = 3 * τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 2; ring
          have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) ^ (2 * r) * K_dual)
          linarith
  -- 3. Pole sum:
  have hb_pole :
      ‖(∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
        (2 * Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖ ≤ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖)
          ≤ ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (-2 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            have hinv : (((d * d : ℕ) : ℝ))⁻¹ = (d : ℝ) ^ (-2 : ℝ) := by
              rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
                ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hd_pos.le]
              push_cast; rfl
            rw [hinv]
            exact mul_le_of_le_one_left (by positivity) (habs_mob d)
        _ ≤ 2 := sum_Icc_inv_sq_le_two K
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    have hx₀_le4 : x₀ ≤ τ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have hexp_dom : τ ^ (B₀ + 4) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      have hτ2 : 0 ≤ τ ^ (2 : ℕ) := pow_nonneg hτ_pos.le 2
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ‖∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖ *
            ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ 2 * (x₀ * Real.exp (1 - τ ^ (2 : ℕ))) :=
          mul_le_mul hsum_c hpole (norm_nonneg _) zero_le_two
      _ ≤ 2 * (τ ^ (4 : ℝ) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx₀_le4 hexp_le (Real.exp_nonneg _) (by positivity)) zero_le_two
      _ = 2 * Real.exp 1 * (τ ^ (B₀ + 4) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have : τ ^ (B₀ + 4) * τ ^ (-B₀) = τ ^ (4 : ℝ) := by
            rw [← Real.rpow_add hτ_pos]; congr 1; ring
          calc 2 * (τ ^ (4 : ℝ) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)))
              = 2 * Real.exp 1 * (τ ^ (4 : ℝ) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by ring
            _ = 2 * Real.exp 1 * ((τ ^ (B₀ + 4) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by rw [this]
            _ = 2 * Real.exp 1 * (τ ^ (B₀ + 4) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (2 * Real.exp 1 * K_exp) * τ ^ (-B₀) := by
          have := mul_le_mul_of_nonneg_left hexp_dom (by positivity : 0 ≤ 2 * Real.exp 1)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (2 * Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  dsimp only [E]
  rw [add_mul, add_mul, add_mul, one_mul]
  exact sq_norm_sub_sub_le_of_bounds hb_dir hb_dual hb_pole (Real.rpow_nonneg hτ_pos.le _)

/-- **Over-Horizon Zero-Dual Square-Sieve Rapid-Decay Theorem (`1 ≤ K ≤ |Im w|^{η / 4}`):**
for every `η > 0` and `B : ℝ`, there exists `E > 0` such that across `1 / 2 ≤ Re w ≤ 20999 / 24000`,
`184 < |Im w|`, and `1 ≤ K` with `(K : ℝ) ≤ |Im w|^{η / 4}`, setting `x₀ = |Im w|^{1 + η}` and
`X = max (K * K) ⌈|Im w|^{1 + 2η}⌉₊` places every divisor scale `x₀ / d^2 ≥ |Im w|^{1 + η / 2}`
strictly over-horizon, approximating `squareSieveDirichletPoly K w * riemannZeta w` by the
**zero-dual pure-direct** sum `convolvedSquareSieveDirectSum K x₀ X w` within `E |Im w|^{-B}`. -/
theorem exists_overHorizon_zeroDual_squareSieve_on_right_strip
    {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ (w : ℂ) (K : ℕ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| →
        1 ≤ K → (K : ℝ) ≤ |w.im| ^ (η / 4) →
        let x₀ : ℝ := |w.im| ^ (1 + η)
        let X : ℕ := max (K * K) (Nat.ceil (|w.im| ^ (1 + 2 * η)))
        ‖squareSieveDirichletPoly K w * riemannZeta w -
            convolvedSquareSieveDirectSum K x₀ X w‖ ≤
          E * |w.im| ^ (-B) := by
  set B₀ : ℝ := max 1 B
  have hB_le : B ≤ B₀ := le_max_right 1 B
  set A : ℕ := max 2 (Nat.ceil ((B₀ + 2 + 2 * η) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : B₀ + 2 + 2 * η ≤ (A : ℝ) * η := by
    have hc : (B₀ + 2 + 2 * η) / η ≤ (Nat.ceil ((B₀ + 2 + 2 * η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 2 + 2 * η) / η) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((B₀ + 1 + η) / η))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : B₀ + 1 + η ≤ (r : ℝ) * η := by
    have hc : (B₀ + 1 + η) / η ≤ (Nat.ceil ((B₀ + 1 + η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((B₀ + 1 + η) / η) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  obtain ⟨K_exp, hK_exp_pos, hK_exp⟩ :=
    exists_rpow_mul_exp_neg_quarter_sq_le (B₀ + 2 + η)
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 1).mpr h
  set S_p2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hSp2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ => by positivity
  set E : ℝ := (2 : ℝ) ^ (A + 2) * C_dir + (2 : ℝ) ^ (2 * r) * K_dual * S_p2 +
    2 * Real.exp 1 * K_exp + 1
  refine ⟨E, by dsimp only [E]; positivity, fun w K hlo hhi him hK1 hK_im => ?_⟩
  dsimp only
  set τ : ℝ := |w.im|
  have hτ1 : 1 ≤ τ := by dsimp only [τ]; linarith
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
  set x₀ : ℝ := τ ^ (1 + η)
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hτ_pos _
  have hx₀_ge1 : 1 ≤ x₀ := Real.one_le_rpow hτ1 (by linarith)
  set X : ℕ := max (K * K) (Nat.ceil (τ ^ (1 + 2 * η)))
  have hKKX : K * K ≤ X := le_max_left _ _
  have hX_ge : τ ^ (1 + 2 * η) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (K * K) _))
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hw0 : 0 < w.re := by linarith
  have hw1 : w.re < 1 := by linarith
  have hdec := squareSieve_error_decomp K hx₀_pos X (fun _ => 0) hw0 hw1
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero] at hdec
  rw [hdec]
  have hb_dir :
      ‖∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff
                  (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖ ≤
        ((2 : ℝ) ^ (A + 2) * C_dir) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 K,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff
                  (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖ ≤
          ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ) := by
      intro d hd
      obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
      have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
      have hddX : d * d ≤ X := (Nat.mul_le_mul hdK hdK).trans hKKX
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr hdd1
      have hxd_pos : 0 < x₀ / ((d * d : ℕ) : ℝ) := div_pos hx₀_pos hdd_pos
      have hq1 : 1 ≤ X / (d * d) := (Nat.le_div_iff_mul_le hdd1).mpr (by simpa using hddX)
      have hwA : 1 < w.re + (A : ℝ) := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
      have hsh_d : Summable (fun j : ℕ =>
          ‖(((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
            smoothAFECutoff
              (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖) :=
        (summable_nat_add_iff
          (f := fun n : ℕ =>
            ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x₀ / ((d * d : ℕ) : ℝ))))‖)
          (X / (d * d))).mpr hsum_d.norm
      have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
        have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
        linarith
      have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
        ((hC_dir w (x₀ / ((d * d : ℕ) : ℝ)) hxd_pos hwA (X / (d * d)) hq1).trans
          (mul_le_mul_of_nonneg_left
            (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ (d : ℝ) ^ (-2 * w.re) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
          show (-2 * w).re = -2 * w.re by simp]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
      have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hdd1.trans hddX)
      have hq_ge : (X : ℝ) / (2 * ((d * d : ℕ) : ℝ)) ≤ ((X / (d * d) : ℕ) : ℝ) := by
        have hlt : X < 2 * (d * d) * (X / (d * d)) := by
          have h1 := Nat.div_add_mod X (d * d)
          have h2 := Nat.mod_lt X hdd1
          have h3 := Nat.le_mul_of_pos_right (d * d) hq1
          rw [mul_assoc, two_mul]
          linarith
        have hle_r : (X : ℝ) ≤ ((2 * (d * d) * (X / (d * d)) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
        push_cast at hle_r
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
      have hq_pow : ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
          ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hXr_pos (by positivity))
          hq_ge hexp_neg
      have halg_d : (d : ℝ) ^ (-2 * w.re) *
          (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
            ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
          ((2 : ℝ) ^ (A + 1) * C_dir *
            (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) * (d : ℝ) ^ (-2 : ℝ) := by
        have hdd_eq : ∀ p : ℝ, (((d * d : ℕ) : ℝ)) ^ p = (d : ℝ) ^ (2 * p) := fun p => by
          rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
            ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
          push_cast; rfl
        rw [Real.div_rpow hx₀_pos.le hdd_pos.le,
          Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * ((d * d : ℕ) : ℝ)),
          Real.mul_rpow zero_le_two hdd_pos.le, hdd_eq, hdd_eq]
        have hd_comb : (d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
            ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹ = (d : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg hd_pos.le (2 * (A : ℝ)),
            ← Real.rpow_neg hd_pos.le (2 * (1 - (w.re + (A : ℝ)))),
            ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
        have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
          rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
          exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
        have hrew : (d : ℝ) ^ (-2 * w.re) *
            (C_dir * (x₀ ^ (A : ℝ) / (d : ℝ) ^ (2 * (A : ℝ))) *
              ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
                ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) *
                  (d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ))))))) =
            (((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
              (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) *
              ((d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
                ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, hd_comb]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2_pow hC_dir0) (by positivity)
      have hX_pow : x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤ τ ^ (-B) := by
        have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
        calc x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
            ≤ (τ ^ (1 + η)) ^ (A : ℝ) * (τ ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = τ ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]
          _ ≤ τ ^ (-B) := by
              refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
              have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                  -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
              have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
                mul_le_of_le_one_right (by positivity) (by linarith)
              linarith
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
          ≤ (d : ℝ) ^ (-2 * w.re) *
              (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
        _ ≤ (d : ℝ) ^ (-2 * w.re) *
              (C_dir * (x₀ / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
        _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir *
              (x₀ ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) * (d : ℝ) ^ (-2 : ℝ) :=
            halg_d
        _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hX_pow (by positivity)) (by positivity)
    calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
        ≤ ∑ d ∈ Finset.Icc 1 K, (((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * (d : ℝ) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (-2 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (A + 1) * C_dir * τ ^ (-B)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (by positivity)
      _ = ((2 : ℝ) ^ (A + 2) * C_dir) * τ ^ (-B) := by rw [pow_succ (2 : ℝ) (A + 1)]; ring
  have hb_dual :
      ‖∑ d ∈ Finset.Icc 1 K,
          (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
        ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 K,
        ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
            ∑' j : ℕ,
              smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
          ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 4) := by
      intro d hd
      obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
      have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd1 hd1)
      have hxd_pos : 0 < x₀ / ((d * d : ℕ) : ℝ) := div_pos hx₀_pos hdd_pos
      have hdd_le : ((d * d : ℕ) : ℝ) ≤ τ ^ (η / 2) := by
        have hd_le : (d : ℝ) ≤ τ ^ (η / 4) := (Nat.cast_le.mpr hdK).trans hK_im
        calc ((d * d : ℕ) : ℝ) = (d : ℝ) * (d : ℝ) := by push_cast; rfl
          _ ≤ τ ^ (η / 4) * τ ^ (η / 4) := mul_le_mul hd_le hd_le hd_pos.le (by positivity)
          _ = τ ^ (η / 2) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
      have hxd_ge : τ ^ (1 + η / 2) ≤ x₀ / ((d * d : ℕ) : ℝ) := by
        rw [le_div_iff₀ hdd_pos]
        calc τ ^ (1 + η / 2) * ((d * d : ℕ) : ℝ)
            ≤ τ ^ (1 + η / 2) * τ ^ (η / 2) := mul_le_mul_of_nonneg_left hdd_le (by positivity)
          _ = x₀ := by dsimp only [x₀]; rw [← Real.rpow_add hτ_pos]; congr 1; ring
      have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
          show (-2 * w).re = -2 * w.re by simp]
        exact mul_le_one₀ (habs_mob d) (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
      have hcoeff_d := (hK_dual w (x₀ / ((d * d : ℕ) : ℝ)) hlo hhi hxd_pos).1
      have h1τ_le : (1 + τ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
        calc (1 + τ) ^ (2 * r) ≤ (2 * τ) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
          _ = (2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast τ (2 * r)]; push_cast; rfl
      have hmaj_m : ∀ j : ℕ,
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
            (K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) *
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun j => by
        simp only [Nat.add_zero]
        have hle_p2 : ((j + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤
            ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
          push_cast
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
        exact (hcoeff_d j).trans (mul_le_mul_of_nonneg_left hle_p2 (by positivity))
      have hsum_du : Summable (fun j : ℕ =>
          ‖smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + 0)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj_m (hsum_p2.mul_left _)
      have hts_du :
          ‖∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x₀ / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
            (K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) * S_p2 :=
        (norm_tsum_le_tsum_norm hsum_du).trans
          ((hsum_du.tsum_le_tsum hmaj_m (hsum_p2.mul_left _)).trans_eq tsum_mul_left)
      have hscale_low : (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) ≤
          τ ^ (-B - η / 4) := by
        have hexp_neg : -2 * (r : ℝ) ≤ 0 := by
          have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
          linarith
        calc (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))
            ≤ (τ ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge hexp_neg) (by positivity)
          _ = τ ^ (-(r : ℝ) * η) := by
              rw [← Real.rpow_mul hτ_pos.le, ← Real.rpow_add hτ_pos]; congr 1; ring
          _ ≤ τ ^ (-B - η / 4) :=
              Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
      rw [norm_mul]
      calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
          ≤ 1 * ((K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + τ) ^ (2 * r)) * S_p2) :=
            mul_le_mul hcd_le hts_du (norm_nonneg _) zero_le_one
        _ ≤ (K_dual * (x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
              ((2 : ℝ) ^ (2 * r) * τ ^ (2 * (r : ℝ)))) * S_p2 := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1τ_le (by positivity)) hSp2_nn
        _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
              ((x₀ / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * τ ^ (2 * (r : ℝ))) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 4) :=
            mul_le_mul_of_nonneg_left hscale_low (by positivity)
    have hcardK : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
        ≤ ∑ _d ∈ Finset.Icc 1 K, (((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B - η / 4)) :=
          Finset.sum_le_sum hpt
      _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * ((K : ℝ) * τ ^ (-B - η / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardK]; ring
      _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * τ ^ (-B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (K : ℝ) * τ ^ (-B - η / 4) ≤ τ ^ (η / 4) * τ ^ (-B - η / 4) :=
                mul_le_mul_of_nonneg_right hK_im (by positivity)
            _ = τ ^ (-B) := by rw [← Real.rpow_add hτ_pos]; congr 1; ring
  have hb_pole :
      ‖(∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
          smoothAFEZetaShiftedPoleResidue w x₀‖ ≤
        (2 * Real.exp 1 * K_exp) * τ ^ (-B) := by
    rw [norm_mul]
    have hsum_c : ‖∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖ ≤ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖)
          ≤ ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (-2 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
            have hinv : (((d * d : ℕ) : ℝ))⁻¹ = (d : ℝ) ^ (-2 : ℝ) := by
              rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
                ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hd_pos.le]
              push_cast; rfl
            rw [hinv]
            exact mul_le_of_le_one_left (by positivity) (habs_mob d)
        _ ≤ 2 := sum_Icc_inv_sq_le_two K
    have hpole := norm_smoothAFEZetaShiftedPoleResidue_le_of_rightStrip hlo hw1 him hx₀_ge1
    have hx₀_le : x₀ ≤ τ ^ (2 + η) := Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    have hexp_dom : τ ^ (B₀ + 2 + η) * Real.exp (-τ ^ (2 : ℕ) / 4) ≤ K_exp := hK_exp hτ1
    have hexp_le : Real.exp (1 - τ ^ (2 : ℕ)) ≤ Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4) := by
      have hτ2 : 0 ≤ τ ^ (2 : ℕ) := pow_nonneg hτ_pos.le 2
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc ‖∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)‖ *
            ‖smoothAFEZetaShiftedPoleResidue w x₀‖
        ≤ 2 * (x₀ * Real.exp (1 - τ ^ (2 : ℕ))) :=
          mul_le_mul hsum_c hpole (norm_nonneg _) zero_le_two
      _ ≤ 2 * (τ ^ (2 + η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx₀_le hexp_le (Real.exp_nonneg _) (by positivity)) zero_le_two
      _ = 2 * Real.exp 1 * (τ ^ (B₀ + 2 + η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by
          have : τ ^ (B₀ + 2 + η) * τ ^ (-B₀) = τ ^ (2 + η) := by
            rw [← Real.rpow_add hτ_pos]; congr 1; ring
          calc 2 * (τ ^ (2 + η) * (Real.exp 1 * Real.exp (-τ ^ (2 : ℕ) / 4)))
              = 2 * Real.exp 1 * (τ ^ (2 + η) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by ring
            _ = 2 * Real.exp 1 * ((τ ^ (B₀ + 2 + η) * τ ^ (-B₀)) * Real.exp (-τ ^ (2 : ℕ) / 4)) := by rw [this]
            _ = 2 * Real.exp 1 * (τ ^ (B₀ + 2 + η) * Real.exp (-τ ^ (2 : ℕ) / 4)) * τ ^ (-B₀) := by ring
      _ ≤ (2 * Real.exp 1 * K_exp) * τ ^ (-B₀) := by
          have := mul_le_mul_of_nonneg_left hexp_dom (by positivity : 0 ≤ 2 * Real.exp 1)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ (2 * Real.exp 1 * K_exp) * τ ^ (-B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)) (by positivity)
  dsimp only [E]
  rw [add_mul, add_mul, add_mul, one_mul]
  exact sq_norm_sub_sub_le_of_bounds hb_dir hb_dual hb_pole (Real.rpow_nonneg hτ_pos.le _)

/-- **Deterministic Pointwise Lower Bound on `squareSieveDirichletPoly K w` Across `σ₀ ≤ Re w`
(`1 / 2 < σ₀`, Zero Exceptional Heights):**
because `2w` lies in the absolute-convergence half-plane `Re(2w) ≥ 2σ₀ > 1`, there exists `K₀ ≥ 1`
such that for **all** `K ≥ K₀` and **every** `w` with `σ₀ ≤ w.re` (at every ordinate `Im w ∈ ℝ`),
`‖squareSieveDirichletPoly K w‖ ≥ (2σ₀ - 1) / (4σ₀) > 0`. -/
theorem exists_squareSieveDirichletPoly_lower_bound_of_gt_half
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      ∀ {K : ℕ}, K₀ ≤ K → ∀ {w : ℂ}, σ₀ ≤ w.re →
        (2 * σ₀ - 1) / (4 * σ₀) ≤ ‖squareSieveDirichletPoly K w‖ := by
  have hgap : 0 < 2 * σ₀ - 1 := by linarith
  have hσ₀_pos : 0 < σ₀ := lt_trans (by norm_num) hσ₀
  set K₀ : ℕ := max 1 (Nat.ceil (((4 * σ₀) / (2 * σ₀ - 1) ^ 2) ^ (1 / (2 * σ₀ - 1))))
  refine ⟨K₀, le_max_left _ _, fun {K} hK {w} hw => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 _).trans hK
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hKr_ge : ((4 * σ₀) / (2 * σ₀ - 1) ^ 2) ^ (1 / (2 * σ₀ - 1)) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hK))
  have h2w_gt1 : 1 < (2 * w).re := by simp [two_mul]; linarith
  have h2w_ge : 2 * σ₀ ≤ (2 * w).re := by simp [two_mul]; linarith
  -- 1. Upper-bound `‖riemannZeta (2 * w)‖ ≤ 2 * σ₀ / (2 * σ₀ - 1)`:
  have hζ_le : ‖riemannZeta (2 * w)‖ ≤ 2 * σ₀ / (2 * σ₀ - 1) := by
    rw [← LSeries_zeta_eq_riemannZeta h2w_gt1]
    have hsum_ζ : Summable (LSeries.term ↗ζ (2 * w)) :=
      LSeriesSummable_zeta_iff.mpr h2w_gt1
    unfold LSeries
    rw [← hsum_ζ.sum_add_tsum_nat_add 2]
    have hhead : (∑ n ∈ Finset.range 2, LSeries.term ↗ζ (2 * w) n) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [LSeries.term]
    rw [hhead]
    have hsh_ζ : Summable (fun j : ℕ => ‖LSeries.term ↗ζ (2 * w) (j + 2)‖) :=
      (summable_nat_add_iff (f := fun n : ℕ => ‖LSeries.term ↗ζ (2 * w) n‖) 2).mpr hsum_ζ.norm
    have hmaj_ζ : Summable (fun j : ℕ => (((j + 1 + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀))) := by
      have h0 := Real.summable_nat_rpow.mpr (by linarith : -(2 * σ₀) < -1)
      exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ₀))) 2).mpr h0).congr
        fun j => by push_cast; congr 1; ring
    have hpt_ζ : ∀ j : ℕ, ‖LSeries.term ↗ζ (2 * w) (j + 2)‖ ≤
        (((j + 1 + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀)) := fun j => by
      have hne : j + 2 ≠ 0 := by omega
      have hpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      have hge1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
      simp only [LSeries.term, if_neg hne, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, if_neg hne, Nat.cast_one, one_div, norm_inv,
        show ((j + 2 : ℕ) : ℂ) = (((j + 2 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_neg hpos.le,
        show j + 1 + 1 = j + 2 by omega]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    have htail_ζ : ‖∑' j : ℕ, LSeries.term ↗ζ (2 * w) (j + 2)‖ ≤ 1 / (2 * σ₀ - 1) := by
      calc ‖∑' j : ℕ, LSeries.term ↗ζ (2 * w) (j + 2)‖
          ≤ ∑' j : ℕ, ‖LSeries.term ↗ζ (2 * w) (j + 2)‖ := norm_tsum_le_tsum_norm hsh_ζ
        _ ≤ ∑' j : ℕ, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀)) := hsh_ζ.tsum_le_tsum hpt_ζ hmaj_ζ
        _ ≤ (1 : ℝ) ^ (1 - 2 * σ₀) / (2 * σ₀ - 1) :=
            _root_.RHTower.Sieve.tsum_tail_rpow_neg_le (by linarith) le_rfl
        _ = 1 / (2 * σ₀ - 1) := by rw [Real.one_rpow]
    have htri := (norm_add_le (1 : ℂ) (∑' j : ℕ, LSeries.term ↗ζ (2 * w) (j + 2))).trans
      (by rw [norm_one]; exact add_le_add le_rfl htail_ζ)
    refine htri.trans (le_of_eq ?_)
    field_simp [hgap.ne']
  have hζ_ne0 : riemannZeta (2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2w_gt1
  have hinv_ge : (2 * σ₀ - 1) / (2 * σ₀) ≤ ‖(riemannZeta (2 * w))⁻¹‖ := by
    rw [norm_inv]
    have h1 := (inv_le_inv₀ (by positivity) (norm_pos_iff.mpr hζ_ne0)).mpr hζ_le
    simpa only [inv_div] using h1
  -- 2. Split `(riemannZeta (2 * w))⁻¹ = squareSieveDirichletPoly K w + tail`:
  have hL_eq := _root_.RHTower.LSeries_moebius_eq_inv_riemannZeta h2w_gt1
  have hsum_μ : Summable (LSeries.term ↗μ (2 * w)) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h2w_gt1
  have hhead_μ : (∑ d ∈ Finset.range (K + 1), LSeries.term ↗μ (2 * w) d) =
      squareSieveDirichletPoly K w := by
    have hins : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have h0 : LSeries.term ↗μ (2 * w) 0 = 0 := by simp [LSeries.term]
    rw [h0, zero_add]
    unfold squareSieveDirichletPoly moebiusReal
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_ne0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp only [LSeries.term, if_neg hd_ne0, ArithmeticFunction.intCoe_apply, Complex.ofReal_intCast,
      div_eq_mul_inv]
    congr 1
    rw [← Complex.cpow_neg, show -(2 * w) = -2 * w by ring]
  have hsplit_μ : (riemannZeta (2 * w))⁻¹ - squareSieveDirichletPoly K w =
      ∑' j : ℕ, LSeries.term ↗μ (2 * w) (j + (K + 1)) := by
    rw [← hL_eq]
    unfold LSeries
    rw [← hsum_μ.sum_add_tsum_nat_add (K + 1), hhead_μ, add_sub_cancel_left]
  have hsh_μ : Summable (fun j : ℕ => ‖LSeries.term ↗μ (2 * w) (j + (K + 1))‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖LSeries.term ↗μ (2 * w) n‖) (K + 1)).mpr
      hsum_μ.norm
  have hmaj_μ : Summable (fun j : ℕ => (((j + K + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀))) := by
    have h0 := Real.summable_nat_rpow.mpr (by linarith : -(2 * σ₀) < -1)
    exact ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ₀))) (K + 1)).mpr h0).congr
      fun j => by push_cast; congr 1; ring
  have hpt_μ : ∀ j : ℕ, ‖LSeries.term ↗μ (2 * w) (j + (K + 1))‖ ≤
      (((j + K + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀)) := fun j => by
    have hne : j + (K + 1) ≠ 0 := by omega
    have hpos : (0 : ℝ) < ((j + (K + 1) : ℕ) : ℝ) := by positivity
    have hge1 : (1 : ℝ) ≤ ((j + (K + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + (K + 1))
    simp only [LSeries.term, if_neg hne, ArithmeticFunction.intCoe_apply, norm_div,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      show ((j + (K + 1) : ℕ) : ℂ) = (((j + (K + 1) : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, show j + K + 1 = j + (K + 1) by omega]
    have hmu : |((μ (j + (K + 1)) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j + (K + 1))
    calc |((μ (j + (K + 1)) : ℤ) : ℝ)| / (((j + (K + 1) : ℕ) : ℝ)) ^ ((2 * w).re)
        ≤ 1 / (((j + (K + 1) : ℕ) : ℝ)) ^ ((2 * w).re) :=
          div_le_div_of_nonneg_right hmu (by positivity)
      _ = (((j + (K + 1) : ℕ) : ℝ)) ^ (-((2 * w).re)) := by
          rw [one_div, Real.rpow_neg hpos.le]
      _ ≤ (((j + (K + 1) : ℕ) : ℝ)) ^ (-(2 * σ₀)) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  have htail_μ : ‖(riemannZeta (2 * w))⁻¹ - squareSieveDirichletPoly K w‖ ≤
      (2 * σ₀ - 1) / (4 * σ₀) := by
    rw [hsplit_μ]
    calc ‖∑' j : ℕ, LSeries.term ↗μ (2 * w) (j + (K + 1))‖
        ≤ ∑' j : ℕ, ‖LSeries.term ↗μ (2 * w) (j + (K + 1))‖ := norm_tsum_le_tsum_norm hsh_μ
      _ ≤ ∑' j : ℕ, (((j + K + 1 : ℕ) : ℝ)) ^ (-(2 * σ₀)) := hsh_μ.tsum_le_tsum hpt_μ hmaj_μ
      _ ≤ (K : ℝ) ^ (1 - 2 * σ₀) / (2 * σ₀ - 1) :=
          _root_.RHTower.Sieve.tsum_tail_rpow_neg_le (by linarith) hK1
      _ ≤ (((4 * σ₀) / (2 * σ₀ - 1) ^ 2) ^ (1 / (2 * σ₀ - 1))) ^ (1 - 2 * σ₀) / (2 * σ₀ - 1) := by
          refine div_le_div_of_nonneg_right ?_ hgap.le
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hKr_ge (by linarith)
      _ = (2 * σ₀ - 1) / (4 * σ₀) := by
          rw [← Real.rpow_mul (by positivity),
            show (1 / (2 * σ₀ - 1)) * (1 - 2 * σ₀) = -1 by field_simp [hgap.ne'],
            Real.rpow_neg_one, inv_div]
          field_simp [hgap.ne', hσ₀_pos.ne']
  have htri := norm_sub_norm_le ((riemannZeta (2 * w))⁻¹) (squareSieveDirichletPoly K w)
  have hhalf : (2 * σ₀ - 1) / (2 * σ₀) - (2 * σ₀ - 1) / (4 * σ₀) =
      (2 * σ₀ - 1) / (4 * σ₀) := by
    field_simp [hσ₀_pos.ne']
  linarith

/-- Dyadic pole-cleared zero-dual square-sieve Gaussian carrier at scale `x₀`. -/
def poleClearedSquareSieveDirectSum (K : ℕ) (x₀ : ℝ) (X : ℕ) (w : ℂ) : ℂ :=
  convolvedSquareSieveDirectSum K x₀ X w -
    (2 : ℂ) ^ (-(1 - w)) * convolvedSquareSieveDirectSum K (2 * x₀) X w

/-- **Growing-Horizon (`K = max 1 ⌊y^{η / 4}⌋₊ → ∞`) Zero-Dual Square-Sieve Stage-3 `RH` Equivalence:**
unlike linear Möbius polynomials `∑_{d=1}^M μ(d) d^{-w}` (which can vanish at unknown heights on
`1 / 2 < Re w < 1` as `M → ∞`), the growing square-sieve multiplier
`squareSieveDirichletPoly (max 1 ⌊y^{η / 4}⌋₊) w` stays bounded below by `(2 Re w - 1) / (4 Re w) > 0`
for all large `y`, so `RiemannHypothesis` holds iff every `w` in
`1 / 2 < Re w ≤ 69993 / 80000`, `184 < |Im w|` admits an arbitrarily large `y ≥ |Im w|` (hence
arbitrarily large square-sieve horizon `K = max 1 ⌊y^{η / 4}⌋₊`) where
`poleClearedSquareSieveDirectSum` strictly beats `E y⁻¹`. -/
theorem rh_iff_zeroDual_squareSieve_sub_69993_above_184
    {η : ℝ} (hη : 0 < η) :
    ∃ E : ℝ, 0 < E ∧
      (∀ (w : ℂ) (y : ℝ),
        1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
        let K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
        let X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
        ‖(1 - (2 : ℂ) ^ (-(1 - w))) * squareSieveDirichletPoly K w * riemannZeta w -
            poleClearedSquareSieveDirectSum K (y ^ (1 + η)) X w‖ ≤
          E * y ^ (-1 : ℝ)) ∧
      (RiemannHypothesis ↔
        ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
          ∀ Y₀ : ℝ, ∃ y : ℝ, max |w.im| Y₀ ≤ y ∧
            let K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
            let X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
            E * y ^ (-1 : ℝ) <
              ‖poleClearedSquareSieveDirectSum K (y ^ (1 + η)) X w‖) := by
  set A : ℕ := max 2 (Nat.ceil ((3 + 2 * η) / η))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_η : 3 + 2 * η ≤ (A : ℝ) * η := by
    have hc : (3 + 2 * η) / η ≤ (Nat.ceil ((3 + 2 * η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((3 + 2 * η) / η) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (le_max_right 2 _)
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  set r : ℕ := max 1 (Nat.ceil ((2 + η) / η))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_η : 2 + η ≤ (r : ℝ) * η := by
    have hc : (2 + η) / η ≤ (Nat.ceil ((2 + η) / η) : ℝ) := Nat.le_ceil _
    have hm : (Nat.ceil ((2 + η) / η) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    exact (div_le_iff₀ hη).mp (hc.trans hm)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega : 0 < A)
  obtain ⟨C_dir, hC_dir0, hC_dir⟩ := exists_smoothAFE_direct_tail_le hA_pos
  obtain ⟨K_dual, hK_dual_pos, hK_dual⟩ :=
    exists_norm_smoothAFEZetaDualCoefficientGeneral_deep_rightStrip_le
      (σ_max := 20999 / 24000) (by norm_num) (by norm_num) hr1
  have hsum_p2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 1).mpr h
  set S_p2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hSp2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ => by positivity
  set E₀ : ℝ := (2 : ℝ) ^ (2 * A + 2) * C_dir + (2 : ℝ) ^ (2 * r) * K_dual * S_p2
  set E : ℝ := 2 * E₀ + 1
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
        Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, abs_zero]
      exact zero_le_one
  have hsingle : ∀ (w : ℂ) (y κ : ℝ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
      1 ≤ κ → κ ≤ 2 →
      let K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
      let x : ℝ := κ * y ^ (1 + η)
      let X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
      ‖squareSieveDirichletPoly K w * riemannZeta w -
          convolvedSquareSieveDirectSum K x X w +
          (∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)) *
            smoothAFEZetaShiftedPoleResidue w x‖ ≤
        E₀ * y ^ (-1 : ℝ) := by
    intro w y κ hlo hhi him hy hκ1 hκ2
    dsimp only
    have hy1 : 1 ≤ y := by linarith
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    set K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKy : (K : ℝ) ≤ y ^ (η / 4) := by
      have hmax : (K : ℝ) = max (1 : ℝ) (⌊y ^ (η / 4)⌋₊ : ℝ) := by dsimp only [K]; push_cast; rfl
      rw [hmax]
      exact max_le (Real.one_le_rpow hy1 (by positivity)) (Nat.floor_le (by positivity))
    set x : ℝ := κ * y ^ (1 + η)
    have hx_pos : 0 < x := mul_pos (lt_of_lt_of_le zero_lt_one hκ1) (Real.rpow_pos_of_pos hy_pos _)
    set X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
    have hKKX : K * K ≤ X := le_max_left _ _
    have hX_ge : y ^ (1 + 2 * η) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (K * K) _))
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hdec := squareSieve_error_decomp K hx_pos X (fun _ => 0) hw0 hw1
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero] at hdec
    rw [sq_err_move_pole_algebra hdec]
    have hb_dir :
        ‖∑ d ∈ Finset.Icc 1 K,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
              ∑' j : ℕ,
                (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff
                    (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x / ((d * d : ℕ) : ℝ))))‖ ≤
          ((2 : ℝ) ^ (2 * A + 2) * C_dir) * y ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ d ∈ Finset.Icc 1 K,
          ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
              ∑' j : ℕ,
                (((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
                  smoothAFECutoff
                    (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x / ((d * d : ℕ) : ℝ))))‖ ≤
            ((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 : ℝ)) * (d : ℝ) ^ (-2 : ℝ) := by
        intro d hd
        obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
        have hdd1 : 1 ≤ d * d := Nat.mul_pos hd1 hd1
        have hddX : d * d ≤ X := (Nat.mul_le_mul hdK hdK).trans hKKX
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast hdd1
        have hxd_pos : 0 < x / ((d * d : ℕ) : ℝ) := div_pos hx_pos hdd_pos
        have hq1 : 1 ≤ X / (d * d) := (Nat.le_div_iff_mul_le hdd1).mpr (by simpa using hddX)
        have hwA : 1 < w.re + (A : ℝ) := by
          have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
          linarith
        have hsum_d := summable_smoothAFE_direct hA_pos hxd_pos hwA
        have hsh_d : Summable (fun j : ℕ =>
            ‖(((j + (X / (d * d)) + 1 : ℕ) : ℂ) ^ (-w) *
              smoothAFECutoff
                (((j + (X / (d * d)) + 1 : ℕ) : ℝ) / (x / ((d * d : ℕ) : ℝ))))‖) :=
          (summable_nat_add_iff
            (f := fun n : ℕ =>
              ‖(((n + 1 : ℕ) : ℂ) ^ (-w) *
                smoothAFECutoff (((n + 1 : ℕ) : ℝ) / (x / ((d * d : ℕ) : ℝ))))‖)
            (X / (d * d))).mpr hsum_d.norm
        have hden1 : 1 ≤ w.re + (A : ℝ) - 1 := by
          have hA2r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
          linarith
        have htail0 := (norm_tsum_le_tsum_norm hsh_d).trans
          ((hC_dir w (x / ((d * d : ℕ) : ℝ)) hxd_pos hwA (X / (d * d)) hq1).trans
            (mul_le_mul_of_nonneg_left
              (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _) hden1) (by positivity)))
        have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ (d : ℝ) ^ (-2 * w.re) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
            show (-2 * w).re = -2 * w.re by simp]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hd_pos.le _) (habs_mob d)
        have hXr_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hdd1.trans hddX)
        have hq_ge : (X : ℝ) / (2 * ((d * d : ℕ) : ℝ)) ≤ ((X / (d * d) : ℕ) : ℝ) := by
          have hlt : X < 2 * (d * d) * (X / (d * d)) := by
            have h1 := Nat.div_add_mod X (d * d)
            have h2 := Nat.mod_lt X hdd1
            have h3 := Nat.le_mul_of_pos_right (d * d) hq1
            rw [mul_assoc, two_mul]
            linarith
          have hle_r : (X : ℝ) ≤ ((2 * (d * d) * (X / (d * d)) : ℕ) : ℝ) := Nat.cast_le.mpr hlt.le
          push_cast at hle_r
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hexp_neg : 1 - (w.re + (A : ℝ)) ≤ 0 := by linarith
        have hq_pow : ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hXr_pos (by positivity)) hq_ge hexp_neg
        have hxA_le : x ^ (A : ℝ) ≤ (2 : ℝ) ^ A * (y ^ (1 + η)) ^ (A : ℝ) := by
          dsimp only [x]
          rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast (2 : ℝ) A]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by linarith) hκ2 (Nat.cast_nonneg A)) (by positivity)
        have halg_d : (d : ℝ) ^ (-2 * w.re) *
            (C_dir * (x / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
              ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) ≤
            ((2 : ℝ) ^ (2 * A + 1) * C_dir *
              ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) *
              (d : ℝ) ^ (-2 : ℝ) := by
          have hdd_eq : ∀ p : ℝ, (((d * d : ℕ) : ℝ)) ^ p = (d : ℝ) ^ (2 * p) := fun p => by
            rw [show ((d * d : ℕ) : ℝ) = (d : ℝ) ^ (2 : ℕ) by push_cast; ring,
              ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
            push_cast; rfl
          rw [Real.div_rpow hx_pos.le hdd_pos.le,
            Real.div_rpow hXr_pos.le (by positivity : 0 ≤ 2 * ((d * d : ℕ) : ℝ)),
            Real.mul_rpow zero_le_two hdd_pos.le, hdd_eq, hdd_eq]
          have hd_comb : (d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
              ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹ = (d : ℝ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_neg hd_pos.le (2 * (A : ℝ)),
              ← Real.rpow_neg hd_pos.le (2 * (1 - (w.re + (A : ℝ)))),
              ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
            congr 1; ring
          have h2_pow : ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ ≤ (2 : ℝ) ^ (A + 1) := by
            rw [← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (2 : ℝ) (A + 1)]
            exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by push_cast; linarith)
          have hrew : (d : ℝ) ^ (-2 * w.re) *
              (C_dir * (x ^ (A : ℝ) / (d : ℝ) ^ (2 * (A : ℝ))) *
                ((X : ℝ) ^ (1 - (w.re + (A : ℝ))) /
                  ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))) *
                    (d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ))))))) =
              (((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
                (x ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) *
                ((d : ℝ) ^ (-2 * w.re) * ((d : ℝ) ^ (2 * (A : ℝ)))⁻¹ *
                  ((d : ℝ) ^ (2 * (1 - (w.re + (A : ℝ)))))⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
          rw [hrew, hd_comb]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ((2 : ℝ) ^ (1 - (w.re + (A : ℝ))))⁻¹ * C_dir *
                  (x ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))
              ≤ (2 : ℝ) ^ (A + 1) * C_dir *
                  (((2 : ℝ) ^ A * (y ^ (1 + η)) ^ (A : ℝ)) *
                    (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h2_pow hC_dir0)
                  (mul_le_mul_of_nonneg_right hxA_le (by positivity))
                  (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * A + 1) * C_dir *
                  ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))) := by
                rw [show 2 * A + 1 = (A + 1) + A by omega, pow_add]; ring
        have hy_pow : (y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
            y ^ (-1 : ℝ) := by
          have h1 : (X : ℝ) ^ (1 - (w.re + (A : ℝ))) ≤
              (y ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge hexp_neg
          calc (y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ)))
              ≤ (y ^ (1 + η)) ^ (A : ℝ) * (y ^ (1 + 2 * η)) ^ (1 - (w.re + (A : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = y ^ ((1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ)))) := by
                rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
            _ ≤ y ^ (-1 : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
                have hid : (1 + η) * (A : ℝ) + (1 + 2 * η) * (1 - (w.re + (A : ℝ))) =
                    -((A : ℝ) * η) + (1 + 2 * η) * (1 - w.re) := by ring
                have hle_lin : (1 + 2 * η) * (1 - w.re) ≤ 1 + 2 * η :=
                  mul_le_of_le_one_right (by positivity) (by linarith)
                linarith
        rw [norm_mul]
        calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
            ≤ (d : ℝ) ^ (-2 * w.re) *
                (C_dir * (x / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                  ((X / (d * d) : ℕ) : ℝ) ^ (1 - (w.re + (A : ℝ)))) :=
              mul_le_mul hcd_le htail0 (norm_nonneg _) (by positivity)
          _ ≤ (d : ℝ) ^ (-2 * w.re) *
                (C_dir * (x / ((d * d : ℕ) : ℝ)) ^ (A : ℝ) *
                  ((X : ℝ) / (2 * ((d * d : ℕ) : ℝ))) ^ (1 - (w.re + (A : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hq_pow (by positivity)) (by positivity)
          _ ≤ ((2 : ℝ) ^ (2 * A + 1) * C_dir *
                ((y ^ (1 + η)) ^ (A : ℝ) * (X : ℝ) ^ (1 - (w.re + (A : ℝ))))) *
                (d : ℝ) ^ (-2 : ℝ) := halg_d
          _ ≤ ((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 : ℝ)) * (d : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy_pow (by positivity)) (by positivity)
      calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
          ≤ ∑ d ∈ Finset.Icc 1 K,
              (((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 : ℝ)) * (d : ℝ) ^ (-2 : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = ((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 K, (d : ℝ) ^ (-2 : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 : ℝ) ^ (2 * A + 1) * C_dir * y ^ (-1 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (by positivity)
        _ = ((2 : ℝ) ^ (2 * A + 2) * C_dir) * y ^ (-1 : ℝ) := by
            rw [pow_succ (2 : ℝ) (2 * A + 1)]; ring
    have hb_dual :
        ‖∑ d ∈ Finset.Icc 1 K,
            (moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
              ∑' j : ℕ,
                smoothAFEZetaDualCoefficientGeneral w (x / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
          ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ d ∈ Finset.Icc 1 K,
          ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) *
              ∑' j : ℕ,
                smoothAFEZetaDualCoefficientGeneral w (x / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
            ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 4) := by
        intro d hd
        obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hdr1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        have hdd_pos : (0 : ℝ) < ((d * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd1 hd1)
        have hxd_pos : 0 < x / ((d * d : ℕ) : ℝ) := div_pos hx_pos hdd_pos
        have hdd_le : ((d * d : ℕ) : ℝ) ≤ y ^ (η / 2) := by
          have hd_le : (d : ℝ) ≤ y ^ (η / 4) := (Nat.cast_le.mpr hdK).trans hKy
          calc ((d * d : ℕ) : ℝ) = (d : ℝ) * (d : ℝ) := by push_cast; rfl
            _ ≤ y ^ (η / 4) * y ^ (η / 4) := mul_le_mul hd_le hd_le hd_pos.le (by positivity)
            _ = y ^ (η / 2) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
        have hxd_ge : y ^ (1 + η / 2) ≤ x / ((d * d : ℕ) : ℝ) := by
          rw [le_div_iff₀ hdd_pos]
          calc y ^ (1 + η / 2) * ((d * d : ℕ) : ℝ)
              ≤ y ^ (1 + η / 2) * y ^ (η / 2) := mul_le_mul_of_nonneg_left hdd_le (by positivity)
            _ = 1 * y ^ (1 + η) := by rw [one_mul, ← Real.rpow_add hy_pos]; congr 1; ring
            _ ≤ x := mul_le_mul_of_nonneg_right hκ1 (by positivity)
        have hcd_le : ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
            show (-2 * w).re = -2 * w.re by simp]
          exact mul_le_one₀ (habs_mob d) (by positivity)
            (Real.rpow_le_one_of_one_le_of_nonpos hdr1 (by linarith))
        have hcoeff_d := (hK_dual w (x / ((d * d : ℕ) : ℝ)) hlo hhi hxd_pos).1
        have h1y_le : (1 + |w.im|) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
          calc (1 + |w.im|) ^ (2 * r) ≤ (2 * y) ^ (2 * r) :=
                pow_le_pow_left₀ (by positivity) (by linarith) (2 * r)
            _ = (2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast y (2 * r)]; push_cast; rfl
        have hmaj_m : ∀ j : ℕ,
            ‖smoothAFEZetaDualCoefficientGeneral w (x / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
              (K_dual * (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) *
                ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun j => by
          simp only [Nat.add_zero]
          have hle_p2 : ((j + 1 : ℝ) ^ (-(2 * (r : ℝ) + 1 - w.re))) ≤
              ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            push_cast
            have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)
          exact (hcoeff_d j).trans (mul_le_mul_of_nonneg_left hle_p2 (by positivity))
        have hsum_du : Summable (fun j : ℕ =>
            ‖smoothAFEZetaDualCoefficientGeneral w (x / ((d * d : ℕ) : ℝ)) (j + 0)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj_m (hsum_p2.mul_left _)
        have hts_du :
            ‖∑' j : ℕ, smoothAFEZetaDualCoefficientGeneral w (x / ((d * d : ℕ) : ℝ)) (j + 0)‖ ≤
              (K_dual * (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * (1 + |w.im|) ^ (2 * r)) * S_p2 :=
          (norm_tsum_le_tsum_norm hsum_du).trans
            ((hsum_du.tsum_le_tsum hmaj_m (hsum_p2.mul_left _)).trans_eq tsum_mul_left)
        have hscale_low : (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ)) ≤
            y ^ (-1 - η / 4) := by
          have hexp_neg : -2 * (r : ℝ) ≤ 0 := by
            have hr1r : (1 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr1
            linarith
          calc (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))
              ≤ (y ^ (1 + η / 2)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos (by positivity) hxd_ge hexp_neg) (by positivity)
            _ = y ^ (-(r : ℝ) * η) := by
                rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]; congr 1; ring
            _ ≤ y ^ (-1 - η / 4) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
        rw [norm_mul]
        calc ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w)‖ * ‖∑' j : ℕ, _‖
            ≤ 1 * ((K_dual * (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
                (1 + |w.im|) ^ (2 * r)) * S_p2) :=
              mul_le_mul hcd_le hts_du (norm_nonneg _) zero_le_one
          _ ≤ (K_dual * (x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) *
                ((2 : ℝ) ^ (2 * r) * y ^ (2 * (r : ℝ)))) * S_p2 := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1y_le (by positivity)) hSp2_nn
          _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) *
                ((x / ((d * d : ℕ) : ℝ)) ^ (-2 * (r : ℝ)) * y ^ (2 * (r : ℝ))) := by ring
          _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 4) :=
              mul_le_mul_of_nonneg_left hscale_low (by positivity)
      have hcardK : ((Finset.Icc 1 K).card : ℝ) = (K : ℝ) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc (∑ d ∈ Finset.Icc 1 K, ‖(moebiusReal d : ℂ) * (d : ℂ) ^ (-2 * w) * ∑' j : ℕ, _‖)
          ≤ ∑ _d ∈ Finset.Icc 1 K, (((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 - η / 4)) :=
            Finset.sum_le_sum hpt
        _ = ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * ((K : ℝ) * y ^ (-1 - η / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardK]; ring
        _ ≤ ((2 : ℝ) ^ (2 * r) * K_dual * S_p2) * y ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (K : ℝ) * y ^ (-1 - η / 4) ≤ y ^ (η / 4) * y ^ (-1 - η / 4) :=
                  mul_le_mul_of_nonneg_right hKy (by positivity)
              _ = y ^ (-1 : ℝ) := by rw [← Real.rpow_add hy_pos]; congr 1; ring
    dsimp only [E₀]
    rw [add_mul]
    exact sq_norm_sub_le_of_bounds hb_dir hb_dual
  have hmain_bd : ∀ (w : ℂ) (y : ℝ),
      1 / 2 ≤ w.re → w.re ≤ 20999 / 24000 → 184 < |w.im| → |w.im| ≤ y →
      let K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
      let X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
      ‖(1 - (2 : ℂ) ^ (-(1 - w))) * squareSieveDirichletPoly K w * riemannZeta w -
          poleClearedSquareSieveDirectSum K (y ^ (1 + η)) X w‖ ≤
        E * y ^ (-1 : ℝ) := by
    intro w y hlo hhi him hy
    dsimp only
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy
    set x₀ : ℝ := y ^ (1 + η)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hy_pos _
    have hs1 := hsingle w y 1 hlo hhi him hy le_rfl (by norm_num)
    have hs2 := hsingle w y 2 hlo hhi him hy (by norm_num) le_rfl
    dsimp only at hs1 hs2
    rw [one_mul] at hs1
    have hpole2 : (2 : ℂ) ^ (-(1 - w)) * smoothAFEZetaShiftedPoleResidue w (2 * x₀) =
        smoothAFEZetaShiftedPoleResidue w x₀ := by
      simpa using smoothAFEZetaShiftedPoleResidue_mul_scale (d := 2) (by norm_num) hx₀_pos w
    set K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
    set X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
    set C_K : ℂ := ∑ d ∈ Finset.Icc 1 K, (moebiusReal d : ℂ) * (((d * d : ℕ) : ℂ)⁻¹)
    rw [mul_assoc (1 - (2 : ℂ) ^ (-(1 - w))), poleClearedSquareSieveDirectSum,
      sq_pole_cleared_diff_algebra (c := C_K) hpole2]
    have h2_le1 : ‖(2 : ℂ) ^ (-(1 - w))‖ ≤ 1 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact Real.rpow_le_one_of_one_le_of_nonpos one_lt_two.le (by simp; linarith)
    have hm2 : ‖(2 : ℂ) ^ (-(1 - w)) *
        (squareSieveDirichletPoly K w * riemannZeta w -
          convolvedSquareSieveDirectSum K (2 * x₀) X w +
          C_K * smoothAFEZetaShiftedPoleResidue w (2 * x₀))‖ ≤ E₀ * y ^ (-1 : ℝ) := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul h2_le1 hs2 (norm_nonneg _) zero_le_one
    have hsum12 := sq_norm_sub_le_of_bounds hs1 hm2
    have hy_nn : 0 ≤ y ^ (-1 : ℝ) := Real.rpow_nonneg hy_pos.le _
    refine hsum12.trans ?_
    dsimp only [E]
    linarith only [hy_nn]
  refine ⟨E, by dsimp only [E, E₀]; positivity, hmain_bd, ?_⟩
  constructor
  · intro hRH w hlo hhi him Y₀
    have hw1 : w.re < 1 := by linarith
    have hζw : riemannZeta w ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        w hlo hw1
    have hpref_ne : (1 : ℂ) - (2 : ℂ) ^ (-(1 - w)) ≠ 0 := by
      intro h0
      have h2eq : (2 : ℂ) ^ (-(1 - w)) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h2eq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hlt1 : (2 : ℝ) ^ ((-(1 - w)).re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp; linarith)
      linarith
    obtain ⟨K₀, hK₀1, hK₀_bd⟩ := exists_squareSieveDirichletPoly_lower_bound_of_gt_half hlo
    set c_floor : ℝ := ‖(1 - (2 : ℂ) ^ (-(1 - w)))‖ *
      ((2 * w.re - 1) / (4 * w.re)) * ‖riemannZeta w‖
    have hc_pos : 0 < c_floor := by
      dsimp only [c_floor]
      exact mul_pos
        (mul_pos (norm_pos_iff.mpr hpref_ne)
          (div_pos (by linarith) (by linarith)))
        (norm_pos_iff.mpr hζw)
    set y : ℝ := max (max |w.im| Y₀) (max (((K₀ : ℝ) + 1) ^ (4 / η)) (2 * E / c_floor + 1))
    have hy_max : max |w.im| Y₀ ≤ y := le_max_left _ _
    have hy_im : |w.im| ≤ y := (le_max_left _ _).trans hy_max
    have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy_im
    have hy_K₀ : ((K₀ : ℝ) + 1) ^ (4 / η) ≤ y :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hK_ge_K₀ : K₀ ≤ max 1 ⌊y ^ (η / 4)⌋₊ := by
      have h1 : (K₀ : ℝ) + 1 ≤ y ^ (η / 4) := by
        calc (K₀ : ℝ) + 1
            = (((K₀ : ℝ) + 1) ^ (4 / η)) ^ (η / 4) := by
              rw [← Real.rpow_mul (by positivity),
                show (4 / η) * (η / 4) = 1 by field_simp [hη.ne'], Real.rpow_one]
          _ ≤ y ^ (η / 4) := Real.rpow_le_rpow (by positivity) hy_K₀ (by positivity)
      have hfl : K₀ ≤ ⌊y ^ (η / 4)⌋₊ := Nat.le_floor (by linarith)
      exact hfl.trans (le_max_right 1 _)
    set K : ℕ := max 1 ⌊y ^ (η / 4)⌋₊
    set X : ℕ := max (K * K) (Nat.ceil (y ^ (1 + 2 * η)))
    have htarget_ge : c_floor ≤
        ‖(1 - (2 : ℂ) ^ (-(1 - w))) * squareSieveDirichletPoly K w * riemannZeta w‖ := by
      rw [norm_mul, norm_mul]
      dsimp only [c_floor]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK₀_bd hK_ge_K₀ le_rfl) (norm_nonneg _))
        (norm_nonneg _)
    have hbd := hmain_bd w y hlo.le (by linarith) him hy_im
    dsimp only at hbd
    have herr_lt : E * y ^ (-1 : ℝ) < c_floor / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hy_pos]
      have hbig : 2 * E / c_floor < y :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      have := (div_lt_iff₀ hc_pos).mp hbig
      linarith
    have htri := norm_sub_norm_le
      ((1 - (2 : ℂ) ^ (-(1 - w))) * squareSieveDirichletPoly K w * riemannZeta w)
      (poleClearedSquareSieveDirectSum K (y ^ (1 + η)) X w)
    refine ⟨y, hy_max, ?_⟩
    dsimp only
    linarith
  · intro hwit
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hw_lo hw_hi hzw
    by_cases hreg : 69993 / 80000 < w.re ∨ |w.im| ≤ 184
    · rcases hreg with hgt | him
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
          hgt hzw
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hw_hi (by linarith) him).1 hzw
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨y, hy_max, hstrict⟩ := hwit w hw_lo hreg.1 hreg.2 0
      have hy_im : |w.im| ≤ y := (le_max_left _ _).trans hy_max
      have hbd := hmain_bd w y hw_lo.le (by linarith) hreg.2 hy_im
      dsimp only at hbd hstrict
      rw [hzw, mul_zero, zero_sub, norm_neg] at hbd
      linarith

/-! ### Part 3: Closed-Half-Plane Quantitative Two-Length Möbius Correlation (`complexMoebiusReading`) -/

/-- **Singularity-Free Closed-Half-Plane Quantitative Two-Length Möbius Correlation Theorem
(`1 / 2 ≤ Re s`, Uniform in Arbitrary Independent Starting Heights `A, B ∈ ℝ`):**
there exists an unconditional constant `C_sqf > 0` such that across **all** `X ≥ 1`, **all**
`A, B : ℝ`, and **all** `s ∈ ℂ` with `1 / 2 ≤ s.re`:
1. for `s ∉ {1 / 2, 1}`,
   `‖(complexMoebiusReading (2 * X) B s - 2^{1 - s} complexMoebiusReading X A s) - (1 - 2^{1 - s}) (ζ(s) / ζ(2s))‖ ≤ 3 C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s} + 312 X^{-1 / 2}`;
2. at `s = 1 / 2`,
   `‖complexMoebiusReading (2 * X) B (1 / 2) - 2^{1 / 2} complexMoebiusReading X A (1 / 2)‖ ≤ 87 C_sqf X^{-1 / 34} + 312 X^{-1 / 2}`. -/
theorem exists_closedHalfPlane_dyadic_moebius_reading_error :
    ∃ C_sqf : ℝ, 0 < C_sqf ∧
      (∀ {X : ℝ}, 1 ≤ X → ∀ (A B : ℝ) {s : ℂ},
        1 / 2 ≤ s.re → s ≠ 1 → s ≠ ((1 / 2 : ℝ) : ℂ) →
        ‖(complexMoebiusReading (2 * X) B s - (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s) -
            (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))‖ ≤
          3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) +
            312 * X ^ (-(1 / 2 : ℝ))) ∧
      (∀ {X : ℝ}, 1 ≤ X → ∀ (A B : ℝ),
        ‖complexMoebiusReading (2 * X) B ((1 / 2 : ℝ) : ℂ) -
            (2 : ℂ) ^ (1 - ((1 / 2 : ℝ) : ℂ)) *
              complexMoebiusReading X A ((1 / 2 : ℝ) : ℂ)‖ ≤
          87 * C_sqf * X ^ (-(1 / 34 : ℝ)) + 312 * X ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_sqf, hC_pos, -, hmain, hhalf⟩ :=
    exists_closedHalfPlane_squarefree_quotient_and_dyadic_error
  have hcorr_diff : ∀ {X : ℝ}, 1 ≤ X → ∀ (A B : ℝ) {s : ℂ}, 1 / 2 ≤ s.re →
      ‖(complexMoebiusReading (2 * X) B s - (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s) -
          dyadicSquarefreeDifference X s‖ ≤
        312 * X ^ (-(1 / 2 : ℝ)) := by
    intro X hX A B s hs
    have hx_pos : 0 < X := zero_lt_one.trans_le hX
    have h2X : 1 ≤ 2 * X := by linarith
    have hid : (complexMoebiusReading (2 * X) B s -
          (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s) -
        dyadicSquarefreeDifference X s =
        (complexMoebiusReading (2 * X) B s - squarefreeSection (2 * X) s) -
          (2 : ℂ) ^ (1 - s) * (complexMoebiusReading X A s - squarefreeSection X s) := by
      unfold dyadicSquarefreeDifference; ring
    rw [hid]
    have he1 := complex_moebius_reading_error h2X B hs
    have he2 := complex_moebius_reading_error hX A hs
    have h2X_pow : (2 * X) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by norm_num)
    have h2s_norm : ‖(2 : ℂ) ^ (1 - s)‖ ≤ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      exact (Real.rpow_le_rpow_of_exponent_le one_lt_two.le
        (by simp; linarith : (1 - s).re ≤ 1)).trans_eq (Real.rpow_one 2)
    have htri := norm_sub_le
      (complexMoebiusReading (2 * X) B s - squarefreeSection (2 * X) s)
      ((2 : ℂ) ^ (1 - s) * (complexMoebiusReading X A s - squarefreeSection X s))
    rw [norm_mul] at htri
    have hm1 : 104 * (2 * X) ^ (-(1 / 2 : ℝ)) ≤ 104 * X ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2X_pow (by norm_num)
    have hm2 : ‖(2 : ℂ) ^ (1 - s)‖ * ‖complexMoebiusReading X A s - squarefreeSection X s‖ ≤
        2 * (104 * X ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul h2s_norm he2 (norm_nonneg _) zero_le_two
    linarith
  refine ⟨C_sqf, hC_pos, fun {X} hX A B {s} hs hne1 hne_half => ?_, fun {X} hX A B => ?_⟩
  · have hc := hcorr_diff hX A B hs
    have hd := (hmain hX hs hne1 hne_half).2
    have hsplit : (complexMoebiusReading (2 * X) B s -
          (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s) -
        (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s)) =
        ((complexMoebiusReading (2 * X) B s -
            (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s) -
          dyadicSquarefreeDifference X s) +
        (dyadicSquarefreeDifference X s -
          (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  · have hs₀ : (1 / 2 : ℝ) ≤ (((1 / 2 : ℝ) : ℂ)).re := by simp
    have hc := hcorr_diff hX A B hs₀
    have hd := hhalf hX
    have hsplit : complexMoebiusReading (2 * X) B ((1 / 2 : ℝ) : ℂ) -
          (2 : ℂ) ^ (1 - ((1 / 2 : ℝ) : ℂ)) *
            complexMoebiusReading X A ((1 / 2 : ℝ) : ℂ) =
        ((complexMoebiusReading (2 * X) B ((1 / 2 : ℝ) : ℂ) -
            (2 : ℂ) ^ (1 - ((1 / 2 : ℝ) : ℂ)) *
              complexMoebiusReading X A ((1 / 2 : ℝ) : ℂ)) -
          dyadicSquarefreeDifference X ((1 / 2 : ℝ) : ℂ)) +
        dyadicSquarefreeDifference X ((1 / 2 : ℝ) : ℂ) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)

/-- **Critical-Line Convergence and Zero Detection for Two-Length Möbius Correlations (`A, B : ℝ → ℝ`):**
for **arbitrary** independent starting-height functions `A, B : ℝ → ℝ`:
1. at `s = 1 / 2`, `complexMoebiusReading (2 * X) (B X) (1 / 2) - 2^{1 / 2} complexMoebiusReading X (A X) (1 / 2) → 0`;
2. at every nonreal critical-line point `s` (`s.re = 1 / 2`, `s.im ≠ 0`),
   `complexMoebiusReading (2 * X) (B X) s - 2^{1 - s} complexMoebiusReading X (A X) s → (1 - 2^{1 - s}) (ζ(s) / ζ(2s))`,
   and converges to `0` if and only if `riemannZeta s = 0`. -/
theorem criticalLine_dyadic_moebius_reading_tendsto_and_zero_iff (A B : ℝ → ℝ) :
    Tendsto (fun X : ℝ =>
      complexMoebiusReading (2 * X) (B X) ((1 / 2 : ℝ) : ℂ) -
        (2 : ℂ) ^ (1 - ((1 / 2 : ℝ) : ℂ)) *
          complexMoebiusReading X (A X) ((1 / 2 : ℝ) : ℂ)) atTop (𝓝 0) ∧
      ∀ {s : ℂ}, s.re = 1 / 2 → s.im ≠ 0 →
        Tendsto (fun X : ℝ =>
          complexMoebiusReading (2 * X) (B X) s -
            (2 : ℂ) ^ (1 - s) * complexMoebiusReading X (A X) s) atTop
          (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s)))) ∧
        (Tendsto (fun X : ℝ =>
          complexMoebiusReading (2 * X) (B X) s -
            (2 : ℂ) ^ (1 - s) * complexMoebiusReading X (A X) s) atTop (𝓝 0) ↔
          riemannZeta s = 0) := by
  obtain ⟨C_sqf, _, hmain, hhalf⟩ := exists_closedHalfPlane_dyadic_moebius_reading_error
  have hr34 : Tendsto (fun X : ℝ => X ^ (-(1 / 34 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 34)
  have hr2 : Tendsto (fun X : ℝ => X ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨?_, fun {s} hs_re hs_im => ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto
        (fun X : ℝ => 87 * C_sqf * X ^ (-(1 / 34 : ℝ)) + 312 * X ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (hr34.const_mul (87 * C_sqf)).add (hr2.const_mul 312)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact hhalf hX (A X) (B X)
  · have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs_re; norm_num at hs_re
    have hs_ne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => hs_im (by rw [h, Complex.ofReal_im])
    have hlim : Tendsto (fun X : ℝ =>
        complexMoebiusReading (2 * X) (B X) s -
          (2 : ℂ) ^ (1 - s) * complexMoebiusReading X (A X) s) atTop
        (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hmaj : Tendsto
          (fun X : ℝ =>
            (3 * C_sqf * (1 + 34 * ‖s‖)) * X ^ (-(1 / 34 : ℝ)) + 312 * X ^ (-(1 / 2 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hr34.const_mul (3 * C_sqf * (1 + 34 * ‖s‖))).add (hr2.const_mul 312)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hb := hmain hX (A X) (B X) (by linarith) hs_ne1 hs_ne_half
      rwa [hs_re, show (8 / 17 : ℝ) - 1 / 2 = -(1 / 34 : ℝ) by norm_num] at hb
    refine ⟨hlim, ?_⟩
    have h2_ne1 : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hgt1 : 1 < (2 : ℝ) ^ ((1 - s).re) := Real.one_lt_rpow one_lt_two (by simp [hs_re])
      linarith
    have hz2_ne0 : riemannZeta (2 * s) ≠ 0 :=
      GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        (by simp [two_mul, hs_re]; norm_num)
    constructor
    · intro h0
      have heq := tendsto_nhds_unique hlim h0
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left h2_ne1)).resolve_right hz2_ne0
    · intro hζ
      simpa only [hζ, zero_div, mul_zero] using hlim

/-- **Starting-Height-Uniform Stage-3 `RiemannHypothesis` Equivalence for Two-Length Möbius
Correlations (`1 / 2 < Re s ≤ 69993 / 80000`, `184 < |Im s|`):**
there exists `C_sqf > 0` such that `RiemannHypothesis` holds iff at every `s` in
`1 / 2 < Re s ≤ 69993 / 80000` with `184 < |Im s|`, there exists a single cutoff `X ≥ 1` where
for **every** pair of independent starting heights `A, B ∈ ℝ`, the dyadic two-length correlation
strictly exceeds `3 C_sqf (1 + 34 ‖s‖) X^{8 / 17 - Re s} + 312 X^{-1 / 2}`. -/
theorem rh_iff_dyadic_moebius_reading_witness_sub_69993_above_184 :
    ∃ C_sqf : ℝ, 0 < C_sqf ∧
      (RiemannHypothesis ↔
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 69993 / 80000 → 184 < |s.im| →
          ∃ X : ℝ, 1 ≤ X ∧ ∀ A B : ℝ,
            3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) +
                312 * X ^ (-(1 / 2 : ℝ)) <
              ‖complexMoebiusReading (2 * X) B s -
                (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s‖) := by
  obtain ⟨C_sqf, hC_pos, hmain, -⟩ := exists_closedHalfPlane_dyadic_moebius_reading_error
  refine ⟨C_sqf, hC_pos, ?_⟩
  constructor
  · intro hRH s hlo hhi him
    have hs1 : s.re < 1 := by linarith
    have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; norm_num at hs1
    have hne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
      rw [h, Complex.ofReal_re] at hlo; norm_num at hlo
    have hζ : riemannZeta s ≠ 0 :=
      (_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip.mp hRH)
        s hlo hs1
    have h2_ne1 : (1 : ℂ) - (2 : ℂ) ^ (1 - s) ≠ 0 := by
      intro h0
      have heq : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm heq
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two] at hn
      have hgt1 : 1 < (2 : ℝ) ^ ((1 - s).re) := Real.one_lt_rpow one_lt_two (by simp; linarith)
      linarith
    have hz2_ne0 : riemannZeta (2 * s) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp [two_mul]; linarith)
    set L : ℂ := (1 - (2 : ℂ) ^ (1 - s)) * (riemannZeta s / riemannZeta (2 * s))
    have hL_pos : 0 < ‖L‖ :=
      norm_pos_iff.mpr (mul_ne_zero h2_ne1 (div_ne_zero hζ hz2_ne0))
    have herr_lim : Tendsto
        (fun X : ℝ =>
          3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) + 312 * X ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hr1 : Tendsto (fun X : ℝ => X ^ (-(s.re - 8 / 17))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hr2 : Tendsto (fun X : ℝ => X ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa only [show -(s.re - 8 / 17) = (8 / 17 : ℝ) - s.re by ring, mul_zero, add_zero] using
        (hr1.const_mul (3 * C_sqf * (1 + 34 * ‖s‖))).add (hr2.const_mul 312)
    have hev := (herr_lim.eventually (Iio_mem_nhds (half_pos hL_pos))).and
      (eventually_ge_atTop (1 : ℝ))
    obtain ⟨X, hX_small, hX1⟩ := hev.exists
    refine ⟨X, hX1, fun A B => ?_⟩
    have hbd := hmain hX1 A B hlo.le hne1 hne_half
    have htri := norm_sub_norm_le L
      (complexMoebiusReading (2 * X) B s - (2 : ℂ) ^ (1 - s) * complexMoebiusReading X A s)
    rw [norm_sub_rev] at htri
    change 3 * C_sqf * (1 + 34 * ‖s‖) * X ^ ((8 / 17 : ℝ) - s.re) +
        312 * X ^ (-(1 / 2 : ℝ)) < ‖L‖ / 2 at hX_small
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
      obtain ⟨X, hX1, hstrict⟩ := hwit s hlo hreg.1 hreg.2
      have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hhi; norm_num at hhi
      have hne_half : s ≠ ((1 / 2 : ℝ) : ℂ) := fun h => by
        rw [h, Complex.ofReal_re] at hlo; norm_num at hlo
      have hbd := hmain hX1 0 0 hlo.le hne1 hne_half
      rw [hzs, zero_div, mul_zero, sub_zero] at hbd
      linarith [hstrict 0 0]

#print axioms smoothAFEZetaShiftedPoleResidue_div_sq_scale
#print axioms squareSieveSurgWeight_eq_moebius_sq_of_le
#print axioms convolvedSquareSieveDirectSum_eq_weighted
#print axioms convolvedSquareSieveDirectSum_natSqrt_eq_gaussianSquarefreeSection
#print axioms exists_fullSquarefree_parabolic_duality_on_right_strip
#print axioms exists_overHorizon_zeroDual_squareSieve_on_right_strip
#print axioms exists_squareSieveDirichletPoly_lower_bound_of_gt_half
#print axioms rh_iff_zeroDual_squareSieve_sub_69993_above_184
#print axioms exists_closedHalfPlane_dyadic_moebius_reading_error
#print axioms criticalLine_dyadic_moebius_reading_tendsto_and_zero_iff
#print axioms rh_iff_dyadic_moebius_reading_witness_sub_69993_above_184

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SquarefreeSeparation
