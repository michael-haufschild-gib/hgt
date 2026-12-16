import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.GrowingClockBandwidthPhaseTransitionAndPolylogRulers
import GaloisForLFunctions.RHTower.Sieve.MaynardKuzminLandauFactor

/-!
# Kuzmin–Landau Over-Height Type-I Decoupling, Elimination of Linear Height Blow-Up, and Growing-Clock Full-Mode-to-Type-II `L²` Equivalence

This module resolves the high-frequency behavior of the two-octave jet-cleared dyadic Vaughan
Type-I mode `jetClearedDyadicTypeIMode U V (2σ + iω) X` across the over-height band
`|ω| ≤ (π / 24) · X / (U V)` and transfers growing-clock `L²([-X^θ, X^θ])` mean-square bounds
between the full dyadic von Mangoldt error and pure Type-II across all `0 < σ < 1 / 2`:

1. **Unconditional over-height Kuzmin–Landau reciprocal-frequency decay of Type-I
   (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau`)**:
   - Applying `RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau` and
     `RHTower.Sieve.norm_dirichletBlock_log_sigma_le_kuzminLandau` (with conjugation symmetry for
     `ω < 0`) to every divisor fiber `[⌈X / b⌉, ⌈2 X / b⌉)` proves that across `0 < σ < 1 / 2`,
     `U, V ≥ 1`, `32 U V ≤ X`, and `0 < |ω| ≤ (π / 24) · X / (U V)`,
     `‖jetClearedDyadicTypeIMode U V (2σ + iω) X - dyadicSmoothMode (2σ + iω) X‖ ≤ C_KL (log(4 X))³ (X^{1 - 2σ} / |ω| + U V X^{-2σ})`.

2. **Height-uniform over-height hybrid bound eliminating linear `|ω|` blow-up
   (`norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight`,
   `zetaFree_uniform_overHeight_typeI_tendsto_zero`)**:
   - Matching low-frequency double-jet Euler–Maclaurin (`|ω| ≤ √(X / (U V))`) against over-height
     Kuzmin–Landau (`√(X / (U V)) < |ω| ≤ (π / 24) · X / (U V)`) yields a height-uniform bound
     `C_hyb (log(4 X))³ X^{1/2 - 2σ} (U V)^{1/2}` valid for **all** `|ω| ≤ (π / 24) · X / (U V)`
     (including `ω = 0`), giving unconditional (`ζ`-free) uniform power saving `o(X^{1 - 2σ - α})`
     across the entire over-height band whenever `u + v < 1 - 2α`.

3. **Unconditional two-regime growing-clock Type-I mean-square bound saving `√(X / (U V))` over
   raw Montgomery–Vaughan (`jetClearedDyadicTypeIMode_growingClock_meanSquare_le`,
   `zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero`)**:
   - Splitting `[-T, T]` at the crossover height `t_* = |k₀|⁻¹ √(X / (U V))` proves
     `jetClearedTypeIGrowingClockMeanSq σ k₀ U V X T ≤ C_{I,MS} (log(4 X))⁶ (X^{3/2 - 4σ} (U V)^{1/2} / T + (U V)² X^{-4σ})`
     for all `1 ≤ T ≤ (π / (24 |k₀|)) · X / (U V)`.

4. **Growing-clock full-mode-to-Type-II `L²` equivalence and pure-Vaughan super-critical dispersion
   (`fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII`,
   `zeroReSup_le_of_subcritical_growingClock_fullDyadicVonMangoldt`,
   `zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_via_vaughan`)**:
   - Along `U_X = V_X = max 1 ⌊X^{(1 - 2α) / 3}⌋₊`, `O(X^{2(1 - 2σ - α)})` growing-clock
     mean-square decay on `[-X^θ, X^θ]` of `jetClearedDyadicTypeIIMode` is unconditionally
     equivalent (`↔`) to `O(X^{2(1 - 2σ - α)})` growing-clock mean-square decay of the **full**
     dyadic von Mangoldt error `dyadicVonMangoldtMode - dyadicSmoothMode` across every
     `0 ≤ θ < (1 + 4α) / 3` (covering the entire sub-critical zero-sensitive band `0 ≤ θ < 2α`,
     the critical boundary `θ = 2α`, and the super-critical band `2α < θ < (1 + 4α) / 3`).
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology ComplexConjugate

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Growing-Clock Type-I & Full-Mode Mean Squares and Two-Sided Kuzmin–Landau Fibers -/

/-- Symmetric growing-clock mean square of the jet-cleared Type-I error
`(1 / (2 T)) ∫_{-T}^T ‖jetClearedDyadicTypeIMode U V (2σ - i k₀ t) X - dyadicSmoothMode (2σ - i k₀ t) X‖² dt`. -/
def jetClearedTypeIGrowingClockMeanSq (σ : ℝ) (k₀ : ℤ) (U V X : ℕ) (T : ℝ) : ℝ :=
  (1 / (2 * T)) *
    ∫ t in (-T)..T,
      ‖jetClearedDyadicTypeIMode U V
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

/-- Symmetric growing-clock mean square of the full dyadic von Mangoldt error
`(1 / (2 T)) ∫_{-T}^T ‖dyadicVonMangoldtMode (2σ - i k₀ t) X - dyadicSmoothMode (2σ - i k₀ t) X‖² dt`. -/
def fullDyadicVonMangoldtGrowingClockMeanSq (σ : ℝ) (k₀ : ℤ) (X : ℕ) (T : ℝ) : ℝ :=
  (1 / (2 * T)) *
    ∫ t in (-T)..T,
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

private lemma conj_nat_cpow_of_pos {m : ℕ} (hm1 : 1 ≤ m) (z : ℂ) :
    conj ((m : ℂ) ^ z) = (m : ℂ) ^ (conj z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [← Complex.ofReal_natCast,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hm_pos.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

private lemma norm_dirichletBlock_sigma_abs_le
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {ω : ℝ} (hω : ω ≠ 0)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N)
    (htN : 3 * |ω| ≤ 4 * Real.pi * (N : ℝ)) :
    let s : ℂ := ((sigma : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ ≤
      (6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma) := by
  intro s
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have ht : 0 < |ω| := abs_pos.mpr hω
    have hconj_norm :
        ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ =
          ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ))‖ := by
      rw [← Complex.norm_conj (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)), map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans hN (Finset.mem_Ico.mp hm).1
      rw [conj_nat_cpow_of_pos hm1]
      congr 1
      dsimp only [s]
      rw [habs]
      simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hconj_norm]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN
  · have habs : |ω| = ω := abs_of_pos hpos
    have ht : 0 < |ω| := abs_pos.mpr hω
    have hrw : (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)) =
        ∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      dsimp only [s]
      rw [habs]
      ring
    rw [hrw]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN

private lemma norm_dirichletBlock_log_sigma_abs_le
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {ω : ℝ} (hω : ω ≠ 0)
    (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N)
    (htN : 3 * |ω| ≤ 4 * Real.pi * (N : ℝ)) :
    let s : ℂ := ((sigma : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ ≤
      2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (M : ℝ) := by
  intro s
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have ht : 0 < |ω| := abs_pos.mpr hω
    have hconj_norm :
        ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ =
          ‖∑ m ∈ Finset.Ico N M,
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ))‖ := by
      rw [← Complex.norm_conj (∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)),
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans hN (Finset.mem_Ico.mp hm).1
      rw [map_mul, Complex.conj_ofReal, conj_nat_cpow_of_pos hm1]
      congr 2
      dsimp only [s]
      rw [habs]
      simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hconj_norm]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_log_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN
  · have habs : |ω| = ω := abs_of_pos hpos
    have ht : 0 < |ω| := abs_pos.mpr hω
    have hrw : (∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) =
        ∑ m ∈ Finset.Ico N M,
          (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 2
      dsimp only [s]
      rw [habs]
      ring
    rw [hrw]
    exact _root_.RHTower.Sieve.norm_dirichletBlock_log_sigma_le_kuzminLandau
      hsigma |ω| ht N M hN hNM hM htN

private lemma fiber_bounds_for_kuzminLandau {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    1 ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ 2 * M₁ ∧
      (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) ∧ (M₁ : ℝ) ≤ 2 * (X : ℝ) / (b : ℝ) ∧
      (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
  intro M₁ M₂
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hM1_ge1 : 1 ≤ M₁ := Nat.le_add_left 1 _
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM2_le_2M1 : M₂ ≤ 2 * M₁ := by
    have hdiv := Nat.div_add_mod (X - 1) b
    have hmod : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
    have hlt_div : (2 * X - 1) / b < 2 * ((X - 1) / b) + 2 := by
      rw [Nat.div_lt_iff_lt_mul hb1, add_mul, mul_assoc,
        mul_comm ((X - 1) / b) b]
      omega
    dsimp only [M₁, M₂]
    omega
  have hdiv1 := Nat.div_add_mod (X - 1) b
  have hmod1 : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
  have hmul1 : b * M₁ = b * ((X - 1) / b) + b := by dsimp only [M₁]; ring
  have hlo_nat : X ≤ b * M₁ := by omega
  have hhi_nat : b * M₁ ≤ 2 * X := by omega
  have hlo_r : (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) :=
    (div_le_iff₀' hb_pos).mpr (by exact_mod_cast hlo_nat)
  have hhi_r : (M₁ : ℝ) ≤ 2 * (X : ℝ) / (b : ℝ) :=
    (le_div_iff₀' hb_pos).mpr (by exact_mod_cast hhi_nat)
  have hM2_4X : (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
    have h1 : (M₂ : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hM2_le_2M1
    have h2 : 2 * (X : ℝ) / (b : ℝ) ≤ 2 * (X : ℝ) :=
      div_le_self (by positivity) (Nat.one_le_cast.mpr hb1)
    linarith
  exact ⟨hM1_ge1, hM12, hM2_le_2M1, hlo_r, hhi_r, hM2_4X⟩

private lemma norm_dyadicSmoothMode_le_div_abs_omega
    {σ : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ < 1 / 2) {ω : ℝ} (hω : ω ≠ 0)
    {X : ℕ} (hX1 : 1 ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ‖CriticalBorn.dyadicSmoothMode s X‖ ≤ 3 * (X : ℝ) ^ (1 - 2 * σ) / |ω| := by
  intro s
  have hω_abs_pos : 0 < |ω| := abs_pos.mpr hω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_im : (1 - s).im = -ω := by simp [s]
  have hden_ge : |ω| ≤ ‖1 - s‖ := by
    have h := Complex.abs_im_le_norm (1 - s)
    rwa [hs_im, abs_neg] at h
  have hnum2_le : ‖(2 : ℂ) ^ (1 - s) - 1‖ ≤ 3 := by
    have htri := norm_sub_le ((2 : ℂ) ^ (1 - s)) 1
    have h2_norm : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - 2 * σ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re, hs_re]
    rw [h2_norm, norm_one] at htri
    have h2_le : (2 : ℝ) ^ (1 - 2 * σ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - 2 * σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hσ0])
        _ = 2 := Real.rpow_one 2
    linarith only [htri, h2_le]
  have hX_norm : ‖(X : ℂ) ^ (1 - s)‖ = (X : ℝ) ^ (1 - 2 * σ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
      Complex.sub_re, Complex.one_re, hs_re]
  unfold CriticalBorn.dyadicSmoothMode
  rw [norm_div, norm_mul, hX_norm]
  calc ‖(2 : ℂ) ^ (1 - s) - 1‖ * (X : ℝ) ^ (1 - 2 * σ) / ‖1 - s‖
      ≤ (3 * (X : ℝ) ^ (1 - 2 * σ)) / ‖1 - s‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum2_le (Real.rpow_nonneg hX_pos.le _))
          (norm_nonneg _)
    _ ≤ 3 * (X : ℝ) ^ (1 - 2 * σ) / |ω| :=
        div_le_div_of_nonneg_left (by positivity) hω_abs_pos hden_ge

/-! ### Part 2: Over-Height Kuzmin–Landau Pointwise and Uniform Hybrid Type-I Decoupling -/

/-- **Unconditional over-height Kuzmin–Landau reciprocal-frequency Type-I bound
(`0 < σ < 1 / 2`, `U, V ≥ 1`, `32 U V ≤ X`, `0 < |ω| ≤ (π / 24) · X / (U V)`):**
instead of growing like `(1 + |ω|) U V log(4 X) X^{-2σ}`, `jetClearedDyadicTypeIMode` decays like
`O((log(4 X))³ (X^{1 - 2σ} / |ω| + U V X^{-2σ}))` throughout the over-height band. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_KL : ℝ, 0 < C_KL ∧
      ∀ {ω : ℝ}, ω ≠ 0 → ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_KL * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 - 2 * σ) / |ω| + ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_KL : ℝ := 96 * Real.pi * C_BV + 96 * C_BV + 3
  refine ⟨C_KL, by dsimp only [C_KL]; positivity, ?_⟩
  intro ω hω U V X hU1 hV1 h32UVX hω_hi s
  have hX2 : 2 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by omega
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hω_abs_pos : 0 < |ω| := abs_pos.mpr hω
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hinv2X : _root_.RHTower.Sieve.invSum (2 * X) ≤ 2 * Real.log (4 * (X : ℝ)) :=
    invSum_two_mul_le_two_mul_log_four_mul hX2
  have hsupp_jc : ∀ d : ℕ, 32 * V < d → jetClearedMoebius V d = 0 := by
    intro d hd_gt
    change (if d = 0 then _ else _) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hX_pow_comb : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) = (X : ℝ) ^ (1 - 2 * σ) := by
    rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
  -- Universal per-fiber Kuzmin–Landau bounds for every `1 ≤ b ≤ 32 * U * V`.
  have hkl_plain : ∀ {b : ℕ}, 1 ≤ b → b ≤ 32 * U * V →
      ‖(b : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)‖ ≤
        (12 * Real.pi / ((b : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) + (X : ℝ) ^ (-(2 * σ)) := by
    intro b hb1 hb_hi
    have hbX : b ≤ X := le_trans hb_hi h32UVX
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    obtain ⟨hM1_ge1, hM12, hM2_2M1, hM1_lo, hM1_hi, _⟩ := fiber_bounds_for_kuzminLandau hb1 hbX
    set M₁ := (X - 1) / b + 1
    set M₂ := (2 * X - 1) / b + 1
    have htM1 : 3 * |ω| ≤ 4 * Real.pi * (M₁ : ℝ) := by
      have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
      have hb_le_32 : (b : ℝ) ≤ 32 * ((U * V : ℕ) : ℝ) := by
        have : (b : ℝ) ≤ ((32 * U * V : ℕ) : ℝ) := Nat.cast_le.mpr hb_hi
        push_cast at this ⊢; linarith only [this]
      have hdiv_le : (X : ℝ) / (32 * ((U * V : ℕ) : ℝ)) ≤ (X : ℝ) / (b : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le hb_pos hb_le_32
      calc 3 * |ω| ≤ 3 * ((Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hω_hi (by norm_num)
        _ = 4 * Real.pi * ((X : ℝ) / (32 * ((U * V : ℕ) : ℝ))) := by ring
        _ ≤ 4 * Real.pi * ((X : ℝ) / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ 4 * Real.pi * (M₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hM1_lo (by positivity)
    have hkl := norm_dirichletBlock_sigma_abs_le (by positivity : 0 ≤ 2 * σ) hω
      M₁ M₂ hM1_ge1 hM12 hM2_2M1 htM1
    have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      simp [s]
    have hprod_rpow : (b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) := by
      have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
      rw [← Real.mul_rpow hb_pos.le hM1_pos.le]
      have hbm : (X : ℝ) ≤ (b : ℝ) * (M₁ : ℝ) := (div_le_iff₀' hb_pos).mp hM1_lo
      exact Real.rpow_le_rpow_of_nonpos hX_pos hbm (by linarith)
    have hM1_div : 6 * Real.pi * (M₁ : ℝ) / |ω| ≤ 12 * Real.pi * (X : ℝ) / ((b : ℝ) * |ω|) := by
      calc 6 * Real.pi * (M₁ : ℝ) / |ω|
          ≤ 6 * Real.pi * (2 * (X : ℝ) / (b : ℝ)) / |ω| :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM1_hi (by positivity)) hω_abs_pos.le
        _ = 12 * Real.pi * (X : ℝ) / ((b : ℝ) * |ω|) := by
            field_simp [hb_pos.ne', hω_abs_pos.ne']; try ring
    rw [norm_mul, hb_norm]
    calc (b : ℝ) ^ (-(2 * σ)) * ‖∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)‖
        ≤ (b : ℝ) ^ (-(2 * σ)) *
            ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left hkl (Real.rpow_nonneg hb_pos.le _)
      _ = (6 * Real.pi * (M₁ : ℝ) / |ω| + 1) *
            ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) := by ring
      _ ≤ (12 * Real.pi * (X : ℝ) / ((b : ℝ) * |ω|) + 1) * (X : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul (by linarith) hprod_rpow (by positivity) (by positivity)
      _ = (12 * Real.pi / ((b : ℝ) * |ω|)) * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) +
            (X : ℝ) ^ (-(2 * σ)) := by ring
      _ = (12 * Real.pi / ((b : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) + (X : ℝ) ^ (-(2 * σ)) := by
          rw [hX_pow_comb]
  have hkl_log : ∀ {d : ℕ}, 1 ≤ d → d ≤ 32 * V →
      ‖(d : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ ≤
        2 * Real.log (4 * (X : ℝ)) *
          ((12 * Real.pi / ((d : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) + (X : ℝ) ^ (-(2 * σ))) := by
    intro d hd1 hd_hi
    have hd_32UV : d ≤ 32 * U * V := by nlinarith only [hd_hi, hU1]
    have hdX : d ≤ X := le_trans hd_32UV h32UVX
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    obtain ⟨hM1_ge1, hM12, hM2_2M1, hM1_lo, hM1_hi, hM2_4X⟩ := fiber_bounds_for_kuzminLandau hd1 hdX
    set M₁ := (X - 1) / d + 1
    set M₂ := (2 * X - 1) / d + 1
    have htM1 : 3 * |ω| ≤ 4 * Real.pi * (M₁ : ℝ) := by
      have hd_le_32 : (d : ℝ) ≤ 32 * ((U * V : ℕ) : ℝ) := by
        have : (d : ℝ) ≤ ((32 * U * V : ℕ) : ℝ) := Nat.cast_le.mpr hd_32UV
        push_cast at this ⊢; linarith only [this]
      have hdiv_le : (X : ℝ) / (32 * ((U * V : ℕ) : ℝ)) ≤ (X : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_left hX_pos.le hd_pos hd_le_32
      calc 3 * |ω| ≤ 3 * ((Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hω_hi (by norm_num)
        _ = 4 * Real.pi * ((X : ℝ) / (32 * ((U * V : ℕ) : ℝ))) := by ring
        _ ≤ 4 * Real.pi * ((X : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ 4 * Real.pi * (M₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hM1_lo (by positivity)
    have hkl := norm_dirichletBlock_log_sigma_abs_le (by positivity : 0 ≤ 2 * σ) hω
      M₁ M₂ hM1_ge1 hM12 hM2_2M1 htM1
    have hd_norm : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-(2 * σ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
      simp [s]
    have hprod_rpow : (d : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) := by
      have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_ge1
      rw [← Real.mul_rpow hd_pos.le hM1_pos.le]
      have hdm : (X : ℝ) ≤ (d : ℝ) * (M₁ : ℝ) := (div_le_iff₀' hd_pos).mp hM1_lo
      exact Real.rpow_le_rpow_of_nonpos hX_pos hdm (by linarith)
    have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (le_trans hM1_ge1 hM12)
    have hlogM2 : Real.log (M₂ : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log hM2_pos hM2_4X
    have hlogM2_nn : 0 ≤ Real.log (M₂ : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (le_trans hM1_ge1 hM12))
    have hM1_div : 6 * Real.pi * (M₁ : ℝ) / |ω| ≤ 12 * Real.pi * (X : ℝ) / ((d : ℝ) * |ω|) := by
      calc 6 * Real.pi * (M₁ : ℝ) / |ω|
          ≤ 6 * Real.pi * (2 * (X : ℝ) / (d : ℝ)) / |ω| :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM1_hi (by positivity)) hω_abs_pos.le
        _ = 12 * Real.pi * (X : ℝ) / ((d : ℝ) * |ω|) := by
            field_simp [hd_pos.ne', hω_abs_pos.ne']; try ring
    rw [norm_mul, hd_norm]
    calc (d : ℝ) ^ (-(2 * σ)) *
          ‖∑ m ∈ Finset.Ico M₁ M₂, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖
        ≤ (d : ℝ) ^ (-(2 * σ)) *
            (2 * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) *
              Real.log (M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left hkl (Real.rpow_nonneg hd_pos.le _)
      _ = 2 * Real.log (M₂ : ℝ) *
            ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) *
              ((d : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)))) := by ring
      _ ≤ 2 * Real.log (4 * (X : ℝ)) *
            ((12 * Real.pi * (X : ℝ) / ((d : ℝ) * |ω|) + 1) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogM2 zero_le_two)
            (mul_le_mul (by linarith) hprod_rpow (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = 2 * Real.log (4 * (X : ℝ)) *
            ((12 * Real.pi / ((d : ℝ) * |ω|)) * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) +
              (X : ℝ) ^ (-(2 * σ))) := by ring
      _ = 2 * Real.log (4 * (X : ℝ)) *
            ((12 * Real.pi / ((d : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) +
              (X : ℝ) ^ (-(2 * σ))) := by rw [hX_pow_comb]
  -- Term 1: `-(∑_{X ≤ n < 2 X} (ζ * Λ_{≤ U} * μ̂_V)(n) n^{-s})`.
  let G : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V
  have hG_supp : ∀ b : ℕ, 32 * U * V < b → G b = 0 := by
    intro b hb
    dsimp only [G]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hprod : p.1 * p.2 = b := (Nat.mem_divisorsAntidiagonal.mp hp).1
    rw [_root_.RHTower.Sieve.truncAF_apply]
    by_cases hp1 : p.1 ≤ U
    · by_cases hp2 : p.2 ≤ 32 * V
      · exfalso
        have : p.1 * p.2 ≤ 32 * U * V := by
          calc p.1 * p.2 ≤ U * (32 * V) := Nat.mul_le_mul hp1 hp2
            _ = 32 * U * V := by ring
        omega
      · rw [if_pos hp1, hsupp_jc p.2 (by omega), mul_zero]
    · simp [hp1]
  have hG_weighted : ∀ φ : ℕ → ℝ, (∀ n, 0 ≤ φ n) →
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * φ b) ≤
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * |jetClearedMoebius V d| * φ (r * d) := by
    intro φ hφ_nn
    let G_abs : ArithmeticFunction ℝ :=
      ⟨fun r => |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U r|, by simp⟩ *
        ⟨fun d => |jetClearedMoebius V d|, by simp⟩
    have habs_le : ∀ b ∈ Finset.Icc 1 (32 * U * V), |G b| * φ b ≤ G_abs b * φ b := by
      intro b _
      refine mul_le_mul_of_nonneg_right ?_ (hφ_nn b)
      dsimp only [G, G_abs]
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun p _ => abs_mul _ _)
    refine (Finset.sum_le_sum habs_le).trans (le_of_eq ?_)
    dsimp only [G_abs]
    simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
    rw [Finset.sum_sigma']
    let S_sig := ((Finset.Icc 1 (32 * U * V)).sigma fun b => b.divisorsAntidiagonal).filter
      fun x => x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V
    let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
      |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1| *
        |jetClearedMoebius V x.2.2| * φ x.1
    have hfilt :
        (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) =
          ∑ x ∈ S_sig, f_sig x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [Finset.mem_filter] at hnot
      have h_or : ¬(x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V) := fun hc => hnot ⟨hx, hc⟩
      dsimp only [f_sig]
      rw [_root_.RHTower.Sieve.truncAF_apply]
      by_cases h1 : x.2.1 ≤ U
      · have h2 : 32 * V < x.2.2 := by omega
        rw [if_pos h1, hsupp_jc x.2.2 h2, abs_zero, mul_zero, zero_mul]
      · simp [h1]
    change (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
    rw [hfilt, ← Finset.sum_product']
    symm
    refine Finset.sum_bij'
      (fun p _ => ⟨p.1 * p.2, p⟩)
      (fun x _ => x.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
        rw [Finset.mem_Icc] at hr hd
        have hhi : p.1 * p.2 ≤ 32 * U * V := by
          calc p.1 * p.2 ≤ U * (32 * V) := Nat.mul_le_mul hr.2 hd.2
            _ = 32 * U * V := by ring
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.1 hd.1, hhi⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hr.1 hd.1).ne'⟩⟩, hr.2, hd.2⟩)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hsig, h1U, h2V⟩
        rcases Finset.mem_sigma.mp hsig with ⟨hb, hanti⟩
        have hb1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb).1
        have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
        have hx1_pos : 1 ≤ x.2.1 := by
          rcases eq_or_ne x.2.1 0 with h0 | _
          · exfalso; rw [h0, zero_mul] at hprod; omega
          · omega
        have hx2_pos : 1 ≤ x.2.2 := by
          rcases eq_or_ne x.2.2 0 with h0 | _
          · exfalso; rw [h0, mul_zero] at hprod; omega
          · omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hx1_pos, h1U⟩, Finset.mem_Icc.mpr ⟨hx2_pos, h2V⟩⟩)
      (fun _ _ => rfl)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
        rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
        have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
        cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hr, _⟩
        rw [Finset.mem_Icc] at hr
        dsimp only [f_sig]
        rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hr.2,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])
  have hU_le_2X : U ≤ 2 * X := by nlinarith only [hV1, h32UVX]
  have h32V_le_2X : 32 * V ≤ 2 * X := by nlinarith only [hU1, h32UVX]
  have hvm_le : ∀ r ∈ Finset.Icc 1 U,
      (ArithmeticFunction.vonMangoldt r : ℝ) ≤ Real.log (4 * (X : ℝ)) := by
    intro r hr
    obtain ⟨hr1, hrU⟩ := Finset.mem_Icc.mp hr
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hr1) (by
        have : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show r ≤ X by nlinarith only [hrU, hV1, h32UVX])
        linarith))
  have hG_sum_one :
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) ≤
        32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    simpa only [mul_one] using (hG_weighted (fun _ => 1) (fun _ => zero_le_one)).trans (by
      calc ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
              (ArithmeticFunction.vonMangoldt r : ℝ) * |jetClearedMoebius V d| * 1
          ≤ ∑ _r ∈ Finset.Icc 1 U, ∑ _d ∈ Finset.Icc 1 (32 * V),
              (Real.log (4 * (X : ℝ)) * C_BV) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun d _ => by
              rw [mul_one]
              exact mul_le_mul (hvm_le r hr) (hC_BV V hV1 d) (abs_nonneg _) (by positivity)
        _ = 32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]
            ring)
  have hG_sum_inv :
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (1 / (b : ℝ))) ≤
        4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 := by
    refine (hG_weighted (fun b => 1 / (b : ℝ)) (fun _ => by positivity)).trans ?_
    have hfac :
        (∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * |jetClearedMoebius V d| *
            (1 / ((r * d : ℕ) : ℝ))) =
        (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) * (1 / (r : ℝ))) *
          (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [hfac]
    have hU_inv : (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) * (1 / (r : ℝ))) ≤
        2 * (Real.log (4 * (X : ℝ))) ^ 2 := by
      calc (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) * (1 / (r : ℝ)))
          ≤ ∑ r ∈ Finset.Icc 1 U, Real.log (4 * (X : ℝ)) * ((1 : ℝ) / (r : ℝ)) :=
            Finset.sum_le_sum fun r hr =>
              mul_le_mul_of_nonneg_right (hvm_le r hr) (by positivity)
        _ = Real.log (4 * (X : ℝ)) * _root_.RHTower.Sieve.invSum U := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ Real.log (4 * (X : ℝ)) * (2 * Real.log (4 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left
              ((_root_.RHTower.Sieve.invSum_mono hU_le_2X).trans hinv2X)
              (by positivity)
        _ = 2 * (Real.log (4 * (X : ℝ))) ^ 2 := by ring
    have hV_inv : (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ))) ≤
        2 * C_BV * Real.log (4 * (X : ℝ)) := by
      calc (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ)))
          ≤ ∑ d ∈ Finset.Icc 1 (32 * V), C_BV * ((1 : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_right (hC_BV V hV1 d) (by positivity)
        _ = C_BV * _root_.RHTower.Sieve.invSum (32 * V) := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ C_BV * (2 * Real.log (4 * (X : ℝ))) :=
            mul_le_mul_of_nonneg_left
              ((_root_.RHTower.Sieve.invSum_mono h32V_le_2X).trans hinv2X)
              (by positivity)
        _ = 2 * C_BV * Real.log (4 * (X : ℝ)) := by ring
    calc (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) * (1 / (r : ℝ))) *
          (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ)))
        ≤ (2 * (Real.log (4 * (X : ℝ))) ^ 2) * (2 * C_BV * Real.log (4 * (X : ℝ))) :=
          mul_le_mul hU_inv hV_inv
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 := by ring
  have hterm1_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
        ((b : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) := by
    have hassoc : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V =
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G := mul_assoc _ _ _
    simp_rw [hassoc]
    have h1 : (∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (∑ p ∈ n.divisorsAntidiagonal,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1 : ℝ) : ℂ) * (G p.2 : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
      (fun a => (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) a : ℝ) : ℂ))
      (fun b => (G b : ℂ)) (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 32 * U * V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply]; omega
      have hmul_cpow : ((m * b : ℕ) : ℂ) ^ (-s) = (b : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
        have hm := Complex.mul_cpow_ofReal_nonneg hm_pos.le hb_pos.le (-s)
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hm
        rw [Nat.cast_mul, hm, mul_comm]
      rw [hzeta, Complex.ofReal_one, one_mul, hmul_cpow]
    · intro b hb hnot
      rw [Finset.mem_Icc] at hb hnot
      rw [hG_supp b (by omega), Complex.ofReal_zero, zero_mul]
  have hterm1_bd :
      ‖-(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
        48 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) +
          32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [norm_neg, hterm1_conv]
    calc ‖∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
            ((b : ℂ) ^ (-s) *
              ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s))‖
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V),
            |G b| * ((12 * Real.pi / ((b : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) +
              (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hkl_plain hb1 hb_hi) (abs_nonneg _)
      _ = (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) *
            (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| * (1 / (b : ℝ))) +
          (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) * (X : ℝ) ^ (-(2 * σ)) := by
          have hc : ∀ b ∈ Finset.Icc 1 (32 * U * V),
              |G b| * ((12 * Real.pi / ((b : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) +
                (X : ℝ) ^ (-(2 * σ))) =
              (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) * (|G b| * (1 / (b : ℝ))) +
                |G b| * (X : ℝ) ^ (-(2 * σ)) := fun b _ => by ring
          rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) *
            (4 * C_BV * (Real.log (4 * (X : ℝ))) ^ 3) +
          (32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ))) * (X : ℝ) ^ (-(2 * σ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hG_sum_inv (by positivity))
            (mul_le_mul_of_nonneg_right hG_sum_one (Real.rpow_nonneg hX_pos.le _))
      _ = 48 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) +
          32 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Term 2: `∑_{X ≤ n < 2 X} (log * μ̂_V)(n) n^{-s}`.
  have hterm2_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
        ((d : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) := by
    have h1 : (∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (∑ p ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.log p.1 : ℂ) * (jetClearedMoebius V p.2 : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
      (fun a => (ArithmeticFunction.log a : ℂ))
      (fun b => (jetClearedMoebius V b : ℂ))
      (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right h32V_le_2X)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hmul_cpow : ((m * d : ℕ) : ℂ) ^ (-s) = (d : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
        have hm := Complex.mul_cpow_ofReal_nonneg hm_pos.le hd_pos.le (-s)
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hm
        rw [Nat.cast_mul, hm, mul_comm]
      rw [ArithmeticFunction.log_apply, hmul_cpow]
      ring
    · intro d hd hnot
      rw [Finset.mem_Icc] at hd hnot
      rw [hsupp_jc d (by omega), Complex.ofReal_zero, zero_mul]
  have hV_sum_one :
      (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) ≤
        32 * C_BV * ((U * V : ℕ) : ℝ) := by
    have hV_le_UV : (V : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left V hU1
    calc (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * V), C_BV :=
          Finset.sum_le_sum fun d _ => hC_BV V hV1 d
      _ = 32 * C_BV * (V : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          ring
      _ ≤ 32 * C_BV * ((U * V : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hV_le_UV (by positivity)
  have hV_sum_inv :
      (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ))) ≤
        2 * C_BV * Real.log (4 * (X : ℝ)) := by
    calc (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ)))
        ≤ ∑ d ∈ Finset.Icc 1 (32 * V), C_BV * ((1 : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_right (hC_BV V hV1 d) (by positivity)
      _ = C_BV * _root_.RHTower.Sieve.invSum (32 * V) := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ C_BV * (2 * Real.log (4 * (X : ℝ))) :=
          mul_le_mul_of_nonneg_left
            ((_root_.RHTower.Sieve.invSum_mono h32V_le_2X).trans hinv2X)
            (by positivity)
      _ = 2 * C_BV * Real.log (4 * (X : ℝ)) := by ring
  have hterm2_bd :
      ‖∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        48 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) +
          64 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hterm2_conv]
    calc ‖∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
            ((d : ℂ) ^ (-s) *
              ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
                (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s))‖
        ≤ ∑ d ∈ Finset.Icc 1 (32 * V),
            |jetClearedMoebius V d| *
              (2 * Real.log (4 * (X : ℝ)) *
                ((12 * Real.pi / ((d : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) +
                  (X : ℝ) ^ (-(2 * σ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hkl_log hd1 hd_hi) (abs_nonneg _)
      _ = (24 * Real.pi * Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) *
            (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d| * (1 / (d : ℝ))) +
          (2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) *
            (∑ d ∈ Finset.Icc 1 (32 * V), |jetClearedMoebius V d|) := by
          have hc : ∀ d ∈ Finset.Icc 1 (32 * V),
              |jetClearedMoebius V d| *
                (2 * Real.log (4 * (X : ℝ)) *
                  ((12 * Real.pi / ((d : ℝ) * |ω|)) * (X : ℝ) ^ (1 - 2 * σ) +
                    (X : ℝ) ^ (-(2 * σ)))) =
              (24 * Real.pi * Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) *
                (|jetClearedMoebius V d| * (1 / (d : ℝ))) +
              (2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) *
                |jetClearedMoebius V d| := fun d _ => by ring
          rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (24 * Real.pi * Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) *
            (2 * C_BV * Real.log (4 * (X : ℝ))) +
          (2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) *
            (32 * C_BV * ((U * V : ℕ) : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hV_sum_inv (by positivity))
            (mul_le_mul_of_nonneg_left hV_sum_one (by positivity))
      _ = 48 * Real.pi * C_BV * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) +
          64 * C_BV * Real.log (4 * (X : ℝ)) * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by ring
  clear hterm1_conv hterm2_conv hG_weighted hG_supp hG_sum_one hG_sum_inv hV_sum_one hV_sum_inv
    hkl_plain hkl_log
  -- Combine `hterm1_bd`, `hterm2_bd`, and `norm_dyadicSmoothMode_le_div_abs_omega`.
  have hsmooth_bd := norm_dyadicSmoothMode_le_div_abs_omega hσ0 hσ1 hω hX1
  unfold jetClearedDyadicTypeIMode
  have htri1 := norm_sub_le
    (-(∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
      ∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))
    (CriticalBorn.dyadicSmoothMode s X)
  have htri2 := norm_add_le
    (-(∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)))
    (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))
  set L := Real.log (4 * (X : ℝ))
  have hL1 : 1 ≤ L := hlog4X_ge1
  have hL_sq : L ^ 2 ≤ L ^ 3 := by
    have hsq_nn : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith only [hL1, hsq_nn]
  have hL_lin : L ≤ L ^ 3 := le_trans (by nlinarith only [hL1] : L ≤ L ^ 2) hL_sq
  have hL_const : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
  set A_ω : ℝ := (X : ℝ) ^ (1 - 2 * σ) / |ω|
  set B_UV : ℝ := ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
  have hA_nn : 0 ≤ A_ω := div_nonneg (Real.rpow_nonneg hX_pos.le _) hω_abs_pos.le
  have hB_nn : 0 ≤ B_UV := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hsum3 :
      (48 * Real.pi * C_BV * L ^ 3 * A_ω + 32 * C_BV * L * B_UV) +
        (48 * Real.pi * C_BV * L ^ 2 * A_ω + 64 * C_BV * L * B_UV) +
        3 * A_ω ≤
      C_KL * L ^ 3 * (A_ω + B_UV) := by
    have h1 : 48 * Real.pi * C_BV * L ^ 2 * A_ω ≤ 48 * Real.pi * C_BV * L ^ 3 * A_ω :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_sq (by nlinarith only [hpi_nn, hC_BV1])) hA_nn
    have h2 : 3 * A_ω ≤ 3 * L ^ 3 * A_ω := by nlinarith only [hL_const, hA_nn]
    have h3 : 96 * C_BV * L * B_UV ≤ 96 * C_BV * L ^ 3 * B_UV :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_lin (by linarith only [hC_BV1])) hB_nn
    have h4 : 0 ≤ (96 * Real.pi * C_BV + 3) * L ^ 3 * B_UV :=
      mul_nonneg (mul_nonneg (by nlinarith only [hpi_nn, hC_BV1]) (le_trans zero_le_one hL_const)) hB_nn
    have h5 : 0 ≤ 96 * C_BV * L ^ 3 * A_ω :=
      mul_nonneg (mul_nonneg (by linarith only [hC_BV1]) (le_trans zero_le_one hL_const)) hA_nn
    have hring : C_KL * L ^ 3 * (A_ω + B_UV) =
        (96 * Real.pi * C_BV * L ^ 3 * A_ω + 3 * L ^ 3 * A_ω + 96 * C_BV * L ^ 3 * A_ω) +
          (96 * C_BV * L ^ 3 * B_UV + (96 * Real.pi * C_BV + 3) * L ^ 3 * B_UV) := by
      dsimp only [C_KL]; ring
    linarith only [h1, h2, h3, h4, h5, hring]
  have h3s : 3 * (X : ℝ) ^ (1 - 2 * σ) / |ω| = 3 * A_ω := by dsimp only [A_ω]; ring
  rw [h3s] at hsmooth_bd
  have hb1 : ‖-(∑ n ∈ Finset.Ico X (2 * X),
      ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
          jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
      48 * Real.pi * C_BV * L ^ 3 * A_ω + 32 * C_BV * L * B_UV := by
    simpa only [mul_assoc] using hterm1_bd
  have hb2 : ‖∑ n ∈ Finset.Ico X (2 * X),
      (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      48 * Real.pi * C_BV * L ^ 2 * A_ω + 64 * C_BV * L * B_UV := by
    simpa only [mul_assoc] using hterm2_bd
  exact (htri1.trans (add_le_add (htri2.trans (add_le_add hb1 hb2)) hsmooth_bd)).trans hsum3

/-- **Height-uniform over-height hybrid Type-I bound (`0 < σ < 1 / 2`, `32 U V ≤ X`,
`|ω| ≤ (π / 24) · X / (U V)`):**
combining low-frequency double-jet Euler–Maclaurin with over-height Kuzmin–Landau eliminates the
linear `(1 + |ω|)` blow-up across the **entire** band `|ω| ≤ (π / 24) · X / (U V)` (including
`ω = 0`), bounding the Type-I error uniformly by `C_hyb (log(4 X))³ X^{1/2 - 2σ} (U V)^{1/2}`. -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_hyb : ℝ, 0 < C_hyb ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := norm_jetClearedDyadicTypeIMode_sub_smoothMode_le hσ0 hσ1
  obtain ⟨C_KL, hCKL_pos, hCKL⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau hσ0 hσ1
  set C_hyb : ℝ := 2 * max C_I C_KL
  refine ⟨C_hyb, by dsimp only [C_hyb]; positivity, ?_⟩
  intro ω U V X hU1 hV1 h32UVX hω_hi s
  have hX2 : 2 ≤ X := by nlinarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
  have hUV_le_X : ((U * V : ℕ) : ℝ) ≤ (X : ℝ) :=
    Nat.cast_le.mpr (by nlinarith only [h32UVX] : U * V ≤ X)
  have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  set ω_star : ℝ := ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
  have hω_star_ge1 : 1 ≤ ω_star :=
    Real.one_le_rpow ((one_le_div hUV_pos).mpr hUV_le_X) (by norm_num)
  have hω_star_pos : 0 < ω_star := lt_of_lt_of_le zero_lt_one hω_star_ge1
  have hprod_id1 :
      ω_star * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) =
        (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
    dsimp only [ω_star]
    rw [Real.div_rpow hX_pos.le hUV_pos.le,
      show (X : ℝ) ^ (1 / 2 : ℝ) / (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * ((U * V : ℕ) : ℝ) *
          (X : ℝ) ^ (-(2 * σ)) =
        ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(2 * σ))) *
          (((U * V : ℕ) : ℝ) ^ (1 : ℝ) / (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_add hX_pos, ← Real.rpow_sub hUV_pos]
    congr 2; ring
  have hprod_id2 :
      (X : ℝ) ^ (1 - 2 * σ) / ω_star =
        (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
    dsimp only [ω_star]
    rw [Real.div_rpow hX_pos.le hUV_pos.le, div_div_eq_mul_div,
      mul_comm ((X : ℝ) ^ (1 - 2 * σ)), mul_div_assoc, ← Real.rpow_sub hX_pos,
      mul_comm]
    congr 2; ring
  have hUV_le_half :
      ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤
        (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← hprod_id1]
    have h1 := mul_le_mul_of_nonneg_right hω_star_ge1
      (mul_nonneg hUV_pos.le (Real.rpow_nonneg hX_pos.le (-(2 * σ))))
    linarith [show 1 * (((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
      ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) by ring,
      show ω_star * (((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
        ω_star * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) by ring]
  by_cases hle : |ω| ≤ ω_star
  · -- Low-frequency Euler–Maclaurin branch:
    have hb := hCI ω hU1 hV1 h32UVX
    have h1w : 1 + |ω| ≤ 2 * ω_star := by linarith
    have hL_le : Real.log (4 * (X : ℝ)) ≤ (Real.log (4 * (X : ℝ))) ^ 3 := by
      have hsq : 1 ≤ (Real.log (4 * (X : ℝ))) ^ 2 := one_le_pow₀ hlog_ge1
      nlinarith only [hlog_ge1, hsq]
    have hC_le : 2 * C_I ≤ C_hyb := by
      dsimp only [C_hyb]; linarith [le_max_left C_I C_KL]
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_I * (2 * ω_star) * ((U * V : ℕ) : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (-(2 * σ)) := by
          refine hb.trans ?_
          have hm1 : C_I * (1 + |ω|) ≤ C_I * (2 * ω_star) :=
            mul_le_mul_of_nonneg_left h1w hCI_pos.le
          have hm2 := mul_le_mul_of_nonneg_right hm1 hUV_pos.le
          have hm3 := mul_le_mul hm2 hL_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hm3 (Real.rpow_nonneg hX_pos.le _)
      _ = (2 * C_I) * (Real.log (4 * (X : ℝ))) ^ 3 *
            (ω_star * ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by ring
      _ = (2 * C_I) * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) := by
          rw [hprod_id1]
      _ ≤ C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [mul_assoc (C_hyb * _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (by positivity))
            (by positivity)
  · -- Over-height Kuzmin–Landau branch:
    have hgt : ω_star < |ω| := not_le.mp hle
    have hω_ne : ω ≠ 0 := fun h0 => by rw [h0, abs_zero] at hgt; linarith
    have hb := hCKL hω_ne hU1 hV1 h32UVX hω_hi
    have hdiv_le : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤
        (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← hprod_id2]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) hω_star_pos hgt.le
    have hC_le : 2 * C_KL ≤ C_hyb := by
      dsimp only [C_hyb]; linarith [le_max_right C_I C_KL]
    calc ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_KL * (Real.log (4 * (X : ℝ))) ^ 3 *
            (2 * ((X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ))) :=
          hb.trans (mul_le_mul_of_nonneg_left
            (by linarith [hdiv_le, hUV_le_half]) (by positivity))
      _ = (2 * C_KL) * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
            (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [mul_assoc (C_hyb * _)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_le (by positivity))
            (by positivity)

/-- **Unconditional (`ζ`-free) height-uniform power saving across the entire over-height band
(`0 < σ < 1 / 2`, `0 < α < 1 / 2`, `u > 0, v > 0`, `u + v < 1 - 2α`):**
for **any** frequency trajectory `ω : ℕ → ℝ` with `|ω X| ≤ (π / 24) · X / (U_X V_X)` eventually,
`X^{-(1 - 2σ - α)} ‖jetClearedDyadicTypeIMode U_X V_X (2σ + i ω_X) X - dyadicSmoothMode (2σ + i ω_X) X‖ → 0`. -/
theorem zetaFree_uniform_overHeight_typeI_tendsto_zero
    {σ α u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (_hα0 : 0 ≤ α) (_hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - 2 * α)
    (ω : ℕ → ℝ)
    (hω : ∀ᶠ X : ℕ in atTop,
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |ω X| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ))) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      let s := ((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I
      (X : ℝ) ^ (-(1 - 2 * σ - α)) *
        ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖)
      atTop (𝓝 0) := by
  obtain ⟨C_hyb, hChyb_pos, hChyb⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight hσ0 hσ1
  set δ : ℝ := (1 - 2 * α - (u + v)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto (fun X : ℕ => C_hyb * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 3)).tendsto_div_nhds_zero.comp
      h4).pow 3).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 3 ≠ 0), mul_zero] at h1
    have h2 : Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 3)) 3,
        ← Real.rpow_mul (by positivity), show δ / 3 * (3 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul C_hyb
  have hlim_gap : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 1] with X _
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop 2, hlim_gap.eventually_ge_atTop 32, hω]
      with X hX2 hX32 hωX
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
    have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
    have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
    have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul, Real.rpow_add hX_pos]
      exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
    have h32UV : 32 * U_X * V_X ≤ X := by
      have hr : (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        calc (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
              mul_le_mul hX32 hUV_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
          _ = (X : ℝ) := Real.rpow_one _
      have hr' : ((32 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast at hr ⊢; linarith only [hr]
      exact Nat.cast_le.mp hr'
    have hb := hChyb (ω X) (le_max_left 1 _) (le_max_left 1 _) h32UV hωX
    have hUV_half : (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ ((u + v) / 2) := by
      calc (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
          ≤ ((X : ℝ) ^ (u + v)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_rpow (by norm_num)
        _ = (X : ℝ) ^ ((u + v) / 2) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
    have hexp_eq :
        (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ((X : ℝ) ^ (1 / 2 - 2 * σ) * (X : ℝ) ^ ((u + v) / 2)) =
        1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, one_div ((X : ℝ) ^ δ), ← Real.rpow_neg hX_pos.le]
      congr 1; dsimp only [δ]; ring
    calc (X : ℝ) ^ (-(1 - 2 * σ - α)) *
          ‖jetClearedDyadicTypeIMode U_X V_X
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X -
            CriticalBorn.dyadicSmoothMode
              (((2 * σ : ℝ) : ℂ) + (ω X : ℂ) * Complex.I) X‖
        ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hX_pos.le _)
      _ ≤ (X : ℝ) ^ (-(1 - 2 * σ - α)) *
            (C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 / 2 - 2 * σ) * (X : ℝ) ^ ((u + v) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hUV_half (by positivity))
            (Real.rpow_nonneg hX_pos.le _)
      _ = C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
            ((X : ℝ) ^ (-(1 - 2 * σ - α)) *
              ((X : ℝ) ^ (1 / 2 - 2 * σ) * (X : ℝ) ^ ((u + v) / 2))) := by ring
      _ = C_hyb * ((Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) ^ δ) := by
          rw [hexp_eq]; ring

/-! ### Part 3: Unconditional Two-Regime Growing-Clock Type-I Mean-Square Bound -/

/-- **Unconditional (`ζ`-free) two-regime growing-clock Type-I mean-square bound
(`0 < σ < 1 / 2`, `k₀ ≠ 0`, `U, V ≥ 1`, `32 U V ≤ X`, `1 ≤ T ≤ (π / (24 |k₀|)) · X / (U V)`):**
splitting `[-T, T]` at the crossover height `t_* = |k₀|⁻¹ √(X / (U V))` proves
`jetClearedTypeIGrowingClockMeanSq σ k₀ U V X T ≤ C_{I,MS} (log(4 X))⁶ (X^{3/2 - 4σ} (U V)^{1/2} / T + (U V)² X^{-4σ})`,
saving a full factor `√(X / (U V))` over raw Montgomery–Vaughan's `X^{2 - 4σ} / T`. -/
theorem jetClearedDyadicTypeIMode_growingClock_meanSquare_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_IMS : ℝ, 0 < C_IMS ∧
      ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        ∀ {T : ℝ}, 1 ≤ T →
          T ≤ (Real.pi / (24 * |(k₀ : ℝ)|)) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) →
          jetClearedTypeIGrowingClockMeanSq σ k₀ U V X T ≤
            C_IMS * (Real.log (4 * (X : ℝ))) ^ 6 *
              ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / T +
                ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := norm_jetClearedDyadicTypeIMode_sub_smoothMode_le hσ0 hσ1
  obtain ⟨C_KL, hCKL_pos, hCKL⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau hσ0 hσ1
  set C_IMS : ℝ := 4 * C_I ^ 2 + 4 * C_KL ^ 2
  refine ⟨C_IMS, by dsimp only [C_IMS]; positivity, ?_⟩
  intro k₀ hk₀ U V X hU1 hV1 h32UVX T hT1 hT_hi
  have hX2 : 2 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hUV_pos : (0 : ℝ) < ((U * V : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hU1 hV1)
  have hUV_le_X : ((U * V : ℕ) : ℝ) ≤ (X : ℝ) :=
    Nat.cast_le.mpr (by nlinarith only [h32UVX] : U * V ≤ X)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  have hk0_pos : 0 < |(k₀ : ℝ)| := lt_of_lt_of_le zero_lt_one hk0_ge1
  have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL2_le_L6 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hlog_ge1 (by omega)
  let g_sq (t : ℝ) : ℝ :=
    ‖jetClearedDyadicTypeIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
      CriticalBorn.dyadicSmoothMode
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  have hg_cont : Continuous g_sq := by
    dsimp only [g_sq]
    have hfun : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    simp_rw [hfun]
    have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
      (continuous_const.mul continuous_id).neg
    exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
      (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
  set t_star : ℝ := |(k₀ : ℝ)|⁻¹ * ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
  have ht_star_pos : 0 < t_star := by dsimp only [t_star]; positivity
  set B : ℝ := min T t_star
  have hB_pos : 0 < B := lt_min hT_pos ht_star_pos
  have hB_le_T : B ≤ T := min_le_left _ _
  have hB_le_ts : B ≤ t_star := min_le_right _ _
  have hpow_2σ_sq : ((X : ℝ) ^ (-(2 * σ))) ^ 2 = (X : ℝ) ^ (-(4 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
  have hpow_1m2σ_sq : ((X : ℝ) ^ (1 - 2 * σ)) ^ 2 = (X : ℝ) ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
  -- 1. Core integral `∫_{-B}^B g_sq t dt`:
  have hcore_int :
      (∫ t in (-B)..B, g_sq t) ≤
        4 * C_I ^ 2 * L ^ 6 *
          ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
            T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
    have hpt_core : ∀ t ∈ Set.Icc (-B) B,
        g_sq t ≤ (2 * C_I ^ 2 * ((U * V : ℕ) : ℝ) ^ 2 * L ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
          (1 + |(k₀ : ℝ)| ^ 2 * t ^ 2) := by
      intro t _
      set ω : ℝ := -((k₀ : ℝ) * t)
      have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
        dsimp only [ω]; push_cast; ring
      have hb := hCI ω hU1 hV1 h32UVX
      have hg_le : g_sq t ≤
          (C_I * (1 + |ω|) * ((U * V : ℕ) : ℝ) * L * (X : ℝ) ^ (-(2 * σ))) ^ 2 := by
        dsimp only [g_sq, L]
        rw [hs_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      have hsq2 : (1 + |ω|) ^ 2 ≤ 2 * (1 + |(k₀ : ℝ)| ^ 2 * t ^ 2) := by
        have hω_sq : |ω| ^ 2 = |(k₀ : ℝ)| ^ 2 * t ^ 2 := by
          dsimp only [ω]; rw [abs_neg, abs_mul, mul_pow, sq_abs t]
        have : 0 ≤ (1 - |ω|) ^ 2 := sq_nonneg _
        nlinarith
      refine hg_le.trans ?_
      have hfac_eq :
          (C_I * (1 + |ω|) * ((U * V : ℕ) : ℝ) * L * (X : ℝ) ^ (-(2 * σ))) ^ 2 =
            (C_I ^ 2 * ((U * V : ℕ) : ℝ) ^ 2 * L ^ 2 * ((X : ℝ) ^ (-(2 * σ))) ^ 2) *
              (1 + |ω|) ^ 2 := by ring
      rw [hfac_eq, hpow_2σ_sq]
      exact (mul_le_mul_of_nonneg_left hsq2 (by positivity)).trans_eq (by ring)
    have hpoly_int : (∫ t in (-B)..B, (1 + |(k₀ : ℝ)| ^ 2 * t ^ 2)) =
        2 * B + (2 / 3 : ℝ) * |(k₀ : ℝ)| ^ 2 * B ^ 3 := by
      have hd : ∀ t ∈ Set.uIcc (-B) B,
          HasDerivAt (fun u : ℝ => u + |(k₀ : ℝ)| ^ 2 * (u ^ 3 / 3))
            (1 + |(k₀ : ℝ)| ^ 2 * t ^ 2) t := fun t _ => by
        have hd3 : HasDerivAt (fun u : ℝ => u ^ (3 : ℕ) / 3) (t ^ 2) t :=
          ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by push_cast; ring)
        exact ((hasDerivAt_id t).add (hd3.const_mul (|(k₀ : ℝ)| ^ 2))).congr_deriv (by ring)
      have hci : IntervalIntegrable (fun t : ℝ => 1 + |(k₀ : ℝ)| ^ 2 * t ^ 2) volume (-B) B :=
        (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
      ring
    have hci_quad : IntervalIntegrable (fun t : ℝ => 1 + |(k₀ : ℝ)| ^ 2 * t ^ 2) volume (-B) B :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable (-B) B
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -B ≤ B)
      (hg_cont.intervalIntegrable (-B) B)
      (hci_quad.const_mul (2 * C_I ^ 2 * ((U * V : ℕ) : ℝ) ^ 2 * L ^ 2 * (X : ℝ) ^ (-(4 * σ))))
      hpt_core
    rw [intervalIntegral.integral_const_mul, hpoly_int] at hm
    have hB3_le : |(k₀ : ℝ)| ^ 2 * B ^ 3 * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)) ≤
        (X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : |(k₀ : ℝ)| ^ 2 * B ^ 3 ≤ |(k₀ : ℝ)| ^ 3 * t_star ^ 3 := by
        have hb3 : B ^ 3 ≤ t_star ^ 3 := pow_le_pow_left₀ hB_pos.le hB_le_ts 3
        have hk23 : |(k₀ : ℝ)| ^ 2 ≤ |(k₀ : ℝ)| ^ 3 := by
          have : |(k₀ : ℝ)| ^ 2 * 1 ≤ |(k₀ : ℝ)| ^ 2 * |(k₀ : ℝ)| :=
            mul_le_mul_of_nonneg_left hk0_ge1 (by positivity)
          linarith [show |(k₀ : ℝ)| ^ 2 * |(k₀ : ℝ)| = |(k₀ : ℝ)| ^ 3 by ring]
        exact mul_le_mul hk23 hb3 (by positivity) (by positivity)
      have hts3 : |(k₀ : ℝ)| ^ 3 * t_star ^ 3 =
          ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
        dsimp only [t_star]
        rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk0_pos.ne', one_pow, one_mul,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc |(k₀ : ℝ)| ^ 2 * B ^ 3 * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))
          ≤ ((X : ℝ) / ((U * V : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
              ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)) := by
            rw [← hts3]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = ((X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (-(4 * σ))) *
              ((((U * V : ℕ) : ℝ)) ^ (2 : ℝ) / (((U * V : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) := by
            rw [Real.div_rpow hX_pos.le hUV_pos.le, Real.rpow_two]
            ring
        _ = (X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hUV_pos]
            congr 1 <;> congr 1 <;> ring
    calc (∫ t in (-B)..B, g_sq t)
        ≤ (2 * C_I ^ 2 * ((U * V : ℕ) : ℝ) ^ 2 * L ^ 2 * (X : ℝ) ^ (-(4 * σ))) *
            (2 * B + (2 / 3 : ℝ) * |(k₀ : ℝ)| ^ 2 * B ^ 3) := hm
      _ ≤ 4 * C_I ^ 2 * L ^ 2 *
            (|(k₀ : ℝ)| ^ 2 * B ^ 3 * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)) +
              T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
          have hfac_nn : 0 ≤ C_I ^ 2 * ((U * V : ℕ) : ℝ) ^ 2 * L ^ 2 * (X : ℝ) ^ (-(4 * σ)) := by
            positivity
          have hB3_nn : 0 ≤ |(k₀ : ℝ)| ^ 2 * B ^ 3 := by positivity
          nlinarith [hB_le_T]
      _ ≤ 4 * C_I ^ 2 * L ^ 6 *
            ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
              T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hL2_le_L6 (by positivity))
            (add_le_add hB3_le le_rfl)
            (by positivity) (by positivity)
  -- 2. Split `T ≤ t_star` (`B = T`) vs. `t_star < T` (`B = t_star`, Kuzmin–Landau wings):
  have hfull_int :
      (∫ t in (-T)..T, g_sq t) ≤
        (4 * C_I ^ 2 + 4 * C_KL ^ 2) * L ^ 6 *
          ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
            T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
    by_cases hT_le : T ≤ t_star
    · have hBT : B = T := min_eq_left hT_le
      rw [hBT] at hcore_int
      have hC_le : 4 * C_I ^ 2 ≤ 4 * C_I ^ 2 + 4 * C_KL ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      exact hcore_int.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_le (by positivity))
          (by positivity))
    · have hts_lt_T : t_star < T := not_le.mp hT_le
      have hB_eq : B = t_star := min_eq_right hts_lt_T.le
      have hwing_pt : ∀ {t : ℝ}, t_star ≤ |t| → |t| ≤ T →
          g_sq t ≤ 2 * C_KL ^ 2 * L ^ 6 *
            (((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * (t ^ 2)⁻¹ +
              ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
        intro t ht_lo ht_hi
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hω_abs : |ω| = |(k₀ : ℝ)| * |t| := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
        have hω_pos : 0 < |ω| := by rw [hω_abs]; exact mul_pos hk0_pos (lt_of_lt_of_le ht_star_pos ht_lo)
        have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
        have hω_bd : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) := by
          rw [hω_abs]
          calc |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T :=
                mul_le_mul_of_nonneg_left ht_hi hk0_pos.le
            _ ≤ |(k₀ : ℝ)| * ((Real.pi / (24 * |(k₀ : ℝ)|)) * ((X : ℝ) / ((U * V : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hT_hi hk0_pos.le
            _ = (Real.pi / 24) * ((X : ℝ) / ((U * V : ℕ) : ℝ)) := by
                field_simp [hk0_pos.ne']
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        have hb := hCKL hω_ne hU1 hV1 h32UVX hω_bd
        have hg_le : g_sq t ≤
            (C_KL * L ^ 3 *
              ((X : ℝ) ^ (1 - 2 * σ) / |ω| + ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)))) ^ 2 := by
          dsimp only [g_sq, L]
          rw [hs_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) hb 2
        refine hg_le.trans ?_
        set a1 : ℝ := (X : ℝ) ^ (1 - 2 * σ) / |ω|
        set a2 : ℝ := ((U * V : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ))
        have h2sq : (a1 + a2) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by
          have : 0 ≤ (a1 - a2) ^ 2 := sq_nonneg _; linarith
        have ha1_sq : a1 ^ 2 = ((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * (t ^ 2)⁻¹ := by
          dsimp only [a1]
          rw [div_pow, hpow_1m2σ_sq, hω_abs, mul_pow, sq_abs t]
          field_simp [hk0_pos.ne']
        have ha2_sq : a2 ^ 2 = ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)) := by
          dsimp only [a2]; rw [mul_pow, hpow_2σ_sq]
        calc (C_KL * L ^ 3 * (a1 + a2)) ^ 2
            = C_KL ^ 2 * L ^ 6 * (a1 + a2) ^ 2 := by ring
          _ ≤ C_KL ^ 2 * L ^ 6 * (2 * (a1 ^ 2 + a2 ^ 2)) :=
              mul_le_mul_of_nonneg_left h2sq (by positivity)
          _ = 2 * C_KL ^ 2 * L ^ 6 *
                (((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * (t ^ 2)⁻¹ +
                  ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
              rw [ha1_sq, ha2_sq]; ring
      -- Bound right wing `∫_{t_star}^T g_sq t dt`:
      have hinv_r : (∫ t in t_star..T, (t ^ 2)⁻¹) ≤ t_star⁻¹ := by
        have hd : ∀ t ∈ Set.uIcc t_star T, HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
          intro t ht; rw [Set.uIcc_of_le hts_lt_T.le] at ht
          have ht_ne : t ≠ 0 := (lt_of_lt_of_le ht_star_pos ht.1).ne'
          exact ((hasDerivAt_inv ht_ne).neg).congr_deriv (neg_neg _)
        have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume t_star T :=
          ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
            rw [Set.uIcc_of_le hts_lt_T.le] at ht
            exact pow_ne_zero 2 (lt_of_lt_of_le ht_star_pos ht.1).ne').intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
        have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
        linarith
      -- Bound left wing `∫_{-T}^{-t_star} g_sq t dt`:
      have hinv_l : (∫ t in (-T)..(-t_star), (t ^ 2)⁻¹) ≤ t_star⁻¹ := by
        have hd : ∀ t ∈ Set.uIcc (-T) (-t_star), HasDerivAt (fun u : ℝ => -(u⁻¹)) ((t ^ 2)⁻¹) t := by
          intro t ht; rw [Set.uIcc_of_le (neg_le_neg hts_lt_T.le)] at ht
          have ht_ne : t ≠ 0 := (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr ht_star_pos)).ne
          exact ((hasDerivAt_inv ht_ne).neg).congr_deriv (neg_neg _)
        have hci : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-T) (-t_star) :=
          ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
            rw [Set.uIcc_of_le (neg_le_neg hts_lt_T.le)] at ht
            exact pow_ne_zero 2 (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr ht_star_pos)).ne).intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci, inv_neg, neg_neg,
          inv_neg, neg_neg]
        have : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
        linarith
      have hts_inv_calc :
          ((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * t_star⁻¹ ≤
            (X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
        have heq : ((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) * t_star⁻¹ =
            |(k₀ : ℝ)|⁻¹ * ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) := by
          dsimp only [t_star]
          rw [Real.div_rpow hX_pos.le hUV_pos.le, mul_inv, inv_inv, inv_div,
            show ((X : ℝ) ^ (2 - 4 * σ) / |(k₀ : ℝ)| ^ 2) *
                (|(k₀ : ℝ)| * ((((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ))) =
              (|(k₀ : ℝ)| / |(k₀ : ℝ)| ^ 2) *
                (((X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ (1 / 2 : ℝ)) *
                  (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_sub hX_pos]
          have hk_div : |(k₀ : ℝ)| / |(k₀ : ℝ)| ^ 2 = |(k₀ : ℝ)|⁻¹ := by
            field_simp [hk0_pos.ne']
          rw [hk_div]
          congr 2; congr 1; ring
        rw [heq]
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hk0_ge1) (by positivity)).trans_eq
          (one_mul _)
      have hwing_r :
          (∫ t in t_star..T, g_sq t) ≤
            2 * C_KL ^ 2 * L ^ 6 *
              ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
                T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
        have hci_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume t_star T :=
          ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
            rw [Set.uIcc_of_le hts_lt_T.le] at ht
            exact pow_ne_zero 2 (lt_of_lt_of_le ht_star_pos ht.1).ne').intervalIntegrable
        have hm := intervalIntegral.integral_mono_on (μ := volume) hts_lt_T.le
          (hg_cont.intervalIntegrable t_star T)
          (((hci_inv.const_mul _).add intervalIntegrable_const).const_mul _)
          (fun t ht => hwing_pt (ht.1.trans (le_abs_self t))
            (by rw [abs_of_pos (lt_of_lt_of_le ht_star_pos ht.1)]; exact ht.2))
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hci_inv.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
        refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
        · exact (mul_le_mul_of_nonneg_left hinv_r (by positivity)).trans hts_inv_calc
        · exact (mul_le_mul_of_nonneg_right (sub_le_self T ht_star_pos.le) (by positivity)).trans_eq
            (by ring)
      have hwing_l :
          (∫ t in (-T)..(-t_star), g_sq t) ≤
            2 * C_KL ^ 2 * L ^ 6 *
              ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
                T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
        have hci_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume (-T) (-t_star) :=
          ((continuous_pow 2).continuousOn.inv₀ fun t ht => by
            rw [Set.uIcc_of_le (neg_le_neg hts_lt_T.le)] at ht
            exact pow_ne_zero 2 (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr ht_star_pos)).ne).intervalIntegrable
        have hm := intervalIntegral.integral_mono_on (μ := volume) (neg_le_neg hts_lt_T.le)
          (hg_cont.intervalIntegrable (-T) (-t_star))
          (((hci_inv.const_mul _).add intervalIntegrable_const).const_mul _)
          (fun t ht => by
            have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr ht_star_pos)
            exact hwing_pt (by rw [abs_of_neg ht_neg]; linarith [ht.2])
              (by rw [abs_of_neg ht_neg]; linarith [ht.1]))
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hci_inv.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
        refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
        · exact (mul_le_mul_of_nonneg_left hinv_l (by positivity)).trans hts_inv_calc
        · have hlen_l : -t_star - (-T) ≤ T := by linarith only [ht_star_pos]
          exact (mul_le_mul_of_nonneg_right hlen_l (by positivity)).trans_eq (by ring)
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-T) (-t_star)) (hg_cont.intervalIntegrable (-t_star) t_star)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg_cont.intervalIntegrable (-T) t_star) (hg_cont.intervalIntegrable t_star T)
      rw [hB_eq] at hcore_int
      linarith [hs1, hs2, hcore_int, hwing_l, hwing_r]
  unfold jetClearedTypeIGrowingClockMeanSq
  calc (1 / (2 * T)) * ∫ t in (-T)..T, g_sq t
      ≤ (1 / (2 * T)) *
          ((4 * C_I ^ 2 + 4 * C_KL ^ 2) * L ^ 6 *
            ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
              T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)))) :=
        mul_le_mul_of_nonneg_left hfull_int (by positivity)
    _ ≤ C_IMS * L ^ 6 *
          ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / T +
            ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by
        dsimp only [C_IMS]
        have hrew :
            (1 / (2 * T)) *
              ((4 * C_I ^ 2 + 4 * C_KL ^ 2) * L ^ 6 *
                ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) +
                  T * ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)))) =
            (1 / 2 : ℝ) * ((4 * C_I ^ 2 + 4 * C_KL ^ 2) * L ^ 6 *
              ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / T +
                ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ)))) := by
          field_simp [hT_pos.ne']; try ring
        rw [hrew]
        have : 0 ≤ (4 * C_I ^ 2 + 4 * C_KL ^ 2) * L ^ 6 *
            ((X : ℝ) ^ (3 / 2 - 4 * σ) * (((U * V : ℕ) : ℝ)) ^ (1 / 2 : ℝ) / T +
              ((U * V : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ (-(4 * σ))) := by positivity
        linarith

/-! ### Part 4: Growing-Clock Full-Mode-to-Type-II `L²` Transfer and Pure-Vaughan Dispersion -/

/-- **Unconditional (`ζ`-free) growing-clock Type-I mean-square vanishing across the entire interval
`0 ≤ θ < 1 - (u + v)` whenever `u + v < 1 - 2α` (`0 < σ < 1 / 2`, `0 ≤ α < 1 / 2`, `k₀ ≠ 0`):**
along `U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊`, `X^{-2(1 - 2σ - α)} jetClearedTypeIGrowingClockMeanSq → 0`
across all `0 ≤ θ < 1 - (u + v)` simultaneously. -/
theorem zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero
    {σ α θ u v : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (_hα0 : 0 ≤ α) (_hα_half : α < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - 2 * α)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < 1 - (u + v)) :
    Tendsto (fun X : ℕ =>
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
  obtain ⟨C_hyb, hChyb_pos, hChyb⟩ :=
    norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight hσ0 hσ1
  set δ : ℝ := 1 - 2 * α - (u + v)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hk0_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hmaj : Tendsto (fun X : ℕ => C_hyb ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ))
      atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 6)).tendsto_div_nhds_zero.comp
      h4).pow 6).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 6 ≠ 0), mul_zero] at h1
    have h2 : Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 6)) 6,
        ← Real.rpow_mul (by positivity), show δ / 6 * (6 : ℕ) = δ by push_cast; ring,
        Real.mul_rpow (by norm_num) hX_pos.le]
      have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
      field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
    simpa only [mul_zero] using h2.const_mul (C_hyb ^ 2)
  have hlim_32 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_T : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v) - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
    unfold jetClearedTypeIGrowingClockMeanSq
    exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
  · filter_upwards [eventually_ge_atTop 2, hlim_32.eventually_ge_atTop 32,
        hlim_T.eventually_ge_atTop (24 * |(k₀ : ℝ)| / Real.pi)]
      with X hX2 hX32 hXT
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    set T_X : ℝ := (X : ℝ) ^ θ
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hX_ge1 hθ0
    have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
    have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hu0.le) (Nat.floor_le (by positivity))
    have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 hv0.le) (Nat.floor_le (by positivity))
    have hUV_pos : (0 : ℝ) < ((U_X * V_X : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (le_max_left 1 _) (le_max_left 1 _))
    have hUV_rpow : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul, Real.rpow_add hX_pos]
      exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
    have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2; linarith)
    have h32UV : 32 * U_X * V_X ≤ X := by
      have hr : ((32 * U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        push_cast
        calc (32 : ℝ) * (U_X : ℝ) * (V_X : ℝ)
            = (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
              mul_le_mul hX32 hUV_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos, show 1 - (u + v) + (u + v) = 1 by ring, Real.rpow_one]
      exact Nat.cast_le.mp hr
    have hT_band : |(k₀ : ℝ)| * T_X ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
      have h1 : (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
        calc (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ))
            ≤ (X : ℝ) ^ (1 - (u + v) - θ) * ((X : ℝ) ^ θ * (X : ℝ) ^ (u + v)) :=
              mul_le_mul hXT (mul_le_mul_of_nonneg_left hUV_rpow hT_pos.le)
                (by positivity) (by positivity)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos,
                show 1 - (u + v) - θ + (θ + (u + v)) = 1 by ring, Real.rpow_one]
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h2 := (div_le_iff₀ hpi_pos).mp (by
        calc (24 * |(k₀ : ℝ)| * (T_X * ((U_X * V_X : ℕ) : ℝ))) / Real.pi
            = (24 * |(k₀ : ℝ)| / Real.pi) * (T_X * ((U_X * V_X : ℕ) : ℝ)) := by ring
          _ ≤ (X : ℝ) := h1)
      have h3 : |(k₀ : ℝ)| * T_X * ((U_X * V_X : ℕ) : ℝ) ≤ (Real.pi / 24) * (X : ℝ) := by
        linarith
      calc |(k₀ : ℝ)| * T_X
          ≤ ((Real.pi / 24) * (X : ℝ)) / ((U_X * V_X : ℕ) : ℝ) :=
            (le_div_iff₀ hUV_pos).mpr h3
        _ = (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by ring
    let g_sq (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIMode U_X V_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hg_cont : Continuous g_sq := by
      dsimp only [g_sq]
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
        (continuous_const.mul continuous_id).neg
      exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hpt_t : ∀ t ∈ Set.Icc (-T_X) T_X,
        g_sq t ≤ C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
          (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
      intro t ht
      set ω : ℝ := -((k₀ : ℝ) * t)
      have hω_hi : |ω| ≤ (Real.pi / 24) * ((X : ℝ) / ((U_X * V_X : ℕ) : ℝ)) := by
        dsimp only [ω]; rw [abs_neg, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hk0_pos.le).trans hT_band
      have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
        dsimp only [ω]; push_cast; ring
      have hb := hChyb ω (le_max_left 1 _) (le_max_left 1 _) h32UV hω_hi
      have hUV_half : (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ ((u + v) / 2) := by
        calc (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
            ≤ ((X : ℝ) ^ (u + v)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_rpow (by norm_num)
          _ = (X : ℝ) ^ ((u + v) / 2) := by
              rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
      have hb' : ‖jetClearedDyadicTypeIMode U_X V_X
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
          C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (1 / 2 - 2 * σ + (u + v) / 2) := by
        refine hb.trans ?_
        calc C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
              (X : ℝ) ^ (1 / 2 - 2 * σ) * (((U_X * V_X : ℕ) : ℝ)) ^ (1 / 2 : ℝ)
            ≤ C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
                (X : ℝ) ^ (1 / 2 - 2 * σ) * (X : ℝ) ^ ((u + v) / 2) :=
              mul_le_mul_of_nonneg_left hUV_half (by positivity)
          _ = C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
                ((X : ℝ) ^ (1 / 2 - 2 * σ) * (X : ℝ) ^ ((u + v) / 2)) := by ring
          _ = C_hyb * (Real.log (4 * (X : ℝ))) ^ 3 *
                (X : ℝ) ^ (1 / 2 - 2 * σ + (u + v) / 2) := by
              rw [← Real.rpow_add hX_pos]
      dsimp only [g_sq]
      rw [hs_eq]
      refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((X : ℝ) ^ _),
        ← Real.rpow_mul hX_pos.le]
      congr 1; congr 1; push_cast; ring
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
      (hg_cont.intervalIntegrable (-T_X) T_X) intervalIntegrable_const hpt_t
    rw [intervalIntegral.integral_const, smul_eq_mul, show T_X - (-T_X) = 2 * T_X by ring] at hm
    have hms_le : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X ≤
        C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
      unfold jetClearedTypeIGrowingClockMeanSq
      calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t
          ≤ (1 / (2 * T_X)) *
              ((2 * T_X) * (C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
                (X : ℝ) ^ (1 - 4 * σ + (u + v)))) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v)) := by
            field_simp [hT_pos.ne']
    have hexp_eq :
        (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ + (u + v)) =
          1 / (X : ℝ) ^ δ := by
      rw [← Real.rpow_add hX_pos, one_div, ← Real.rpow_neg hX_pos.le]
      congr 1; dsimp only [δ]; ring
    calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
          jetClearedTypeIGrowingClockMeanSq σ k₀ U_X V_X X T_X
        ≤ (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (1 - 4 * σ + (u + v))) :=
          mul_le_mul_of_nonneg_left hms_le (Real.rpow_nonneg hX_pos.le _)
      _ = C_hyb ^ 2 * (Real.log (4 * (X : ℝ))) ^ 6 *
            ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ + (u + v))) := by ring
      _ = C_hyb ^ 2 * ((Real.log (4 * (X : ℝ))) ^ 6 / (X : ℝ) ^ δ) := by
          rw [hexp_eq]; ring

/-- **Exact growing-clock `L²([-X^θ, X^θ])` equivalence between full dyadic von Mangoldt error and
pure Type-II across ALL `0 ≤ θ < (1 + 4α) / 3` (`0 < σ < 1 / 2`, `0 < α < 1 / 2`, `k₀ ≠ 0`):**
along `U_X = V_X = max 1 ⌊X^{(1 - 2α) / 3}⌋₊`, `O(X^{2(1 - 2σ - α)})` growing-clock mean-square
decay on `[-X^θ, X^θ]` of `jetClearedDyadicTypeIIMode` holds **if and only if** `O(X^{2(1 - 2σ - α)})`
growing-clock mean-square decay holds for `dyadicVonMangoldtMode - dyadicSmoothMode` (covering the
entire sub-critical zero-sensitive band `0 ≤ θ < 2α`, the critical boundary `θ = 2α`, and
super-critical `2α < θ < (1 + 4α) / 3`). -/
theorem fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ < (1 + 4 * α) / 3) :
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - 2 * α) / 3)⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) ↔
    (∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
  set u : ℝ := (1 - 2 * α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - 2 * α := by dsimp only [u]; linarith
  have hθ_uv : θ < 1 - (u + u) := by dsimp only [u]; linarith
  have hI_zero := zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero
    hσ0 hσ1 hk₀ hα0.le hα_half hu0 hu0 huv hθ0 hθ_uv
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2)).and
      (hI_zero.eventually (Iic_mem_nhds zero_lt_one)))
  -- For `X ≥ X₁`, `U_X < X` and `M_1 ≤ X^{2(1 - 2σ - α)}`.
  have hlarge : ∀ X : ℕ, X₁ ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      U_X < X ∧
      jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        (X : ℝ) ^ (2 * (1 - 2 * σ - α)) ∧
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) +
          2 * jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ∧
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        2 * fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) +
          2 * jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) := by
    intro X hge U_X
    obtain ⟨⟨hX2, hXu2⟩, hI_le1⟩ := hX₁ X hge
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_ge1 : 1 ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 hθ0
    have hT_pos : 0 < (X : ℝ) ^ θ := lt_of_lt_of_le zero_lt_one hT_ge1
    have hUX_lt : U_X < X := by
      have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
        have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
        have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
          calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
            _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos, show 1 - u + u = 1 by ring, Real.rpow_one]
        have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
        linarith
      exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
    have hI_bd : jetClearedTypeIGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ θ) ≤
        (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
      have hm := mul_le_mul_of_nonneg_left hI_le1
        (Real.rpow_nonneg hX_pos.le (2 * (1 - 2 * σ - α)))
      rw [mul_one, ← mul_assoc, ← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero,
        one_mul] at hm
      exact hm
    have hfun_s : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
      (continuous_const.mul continuous_id).neg
    let f_vm (t : ℝ) : ℝ :=
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_I (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hc_vm : Continuous f_vm := by
      dsimp only [f_vm]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_I : Continuous f_I := by
      dsimp only [f_I]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_II : Continuous f_II := by
      dsimp only [f_II]; simp_rw [hfun_s]
      exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.2.norm).pow 2
    have hpt1 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_vm t ≤ 2 * f_I t + 2 * f_II t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s_t
      have hid : CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X =
          (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) +
            jetClearedDyadicTypeIIMode U_X U_X s_t X := by rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 ≤
        2 * ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖ ^ 2
      rw [hid]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIIMode U_X U_X s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖) ^ 2 := sq_nonneg _
      linarith
    have hpt2 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_II t ≤ 2 * f_vm t + 2 * f_I t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s_t
      have hid : jetClearedDyadicTypeIIMode U_X U_X s_t X =
          (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X) -
            (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X) := by
        rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖jetClearedDyadicTypeIIMode U_X U_X s_t X‖ ^ 2 ≤
        2 * ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2
      rw [hid]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIMode U_X U_X s_t X - CriticalBorn.dyadicSmoothMode s_t X‖) ^ 2 :=
        sq_nonneg _
      linarith
    have hi1 : IntervalIntegrable (fun t : ℝ => 2 * f_I t + 2 * f_II t)
        volume (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
      ((hc_I.const_mul 2).add (hc_II.const_mul 2)).intervalIntegrable _ _
    have hm1 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : -((X : ℝ) ^ θ) ≤ (X : ℝ) ^ θ)
      (hc_vm.intervalIntegrable _ _) hi1 hpt1
    rw [intervalIntegral.integral_add ((hc_I.const_mul 2).intervalIntegrable _ _)
        ((hc_II.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm1
    have hi2 : IntervalIntegrable (fun t : ℝ => 2 * f_vm t + 2 * f_I t)
        volume (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
      ((hc_vm.const_mul 2).add (hc_I.const_mul 2)).intervalIntegrable _ _
    have hm2 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : -((X : ℝ) ^ θ) ≤ (X : ℝ) ^ θ)
      (hc_II.intervalIntegrable _ _) hi2 hpt2
    rw [intervalIntegral.integral_add ((hc_vm.const_mul 2).intervalIntegrable _ _)
        ((hc_I.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm2
    refine ⟨hUX_lt, hI_bd, ?_, ?_⟩
    · unfold fullDyadicVonMangoldtGrowingClockMeanSq jetClearedTypeIGrowingClockMeanSq
        jetClearedGrowingClockMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 1 / (2 * (X : ℝ) ^ θ))
      dsimp only [f_vm, f_I, f_II] at hmul
      linarith
    · unfold fullDyadicVonMangoldtGrowingClockMeanSq jetClearedTypeIGrowingClockMeanSq
        jetClearedGrowingClockMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ 1 / (2 * (X : ℝ) ^ θ))
      dsimp only [f_vm, f_I, f_II] at hmul
      linarith
  constructor
  · rintro ⟨K₂, hK₂_pos, hK₂⟩
    let pad_vm (k : ℕ) : ℝ :=
      |fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ k ((k : ℝ) ^ θ)| *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    set K_vm : ℝ := 2 * K₂ + 3 + ∑ k ∈ Finset.range X₁, pad_vm k
    refine ⟨K_vm, by
        dsimp only [K_vm]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        positivity,
      fun X hX2 => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hge : X₁ ≤ X
    · obtain ⟨_, hI_bd, hvm_le, _⟩ := hlarge X hge
      have hII_bd := hK₂ X hX2
      have hK_ge : 2 + 2 * K₂ ≤ K_vm := by dsimp only [K_vm]; linarith
      calc fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ)
          ≤ (2 + 2 * K₂) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm)
          (fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have hscale : |fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ)| =
          pad_vm X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_vm]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_vm X ≤ K_vm := by dsimp only [K_vm]; linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  · rintro ⟨K_vm, hKvm_pos, hKvm⟩
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      |jetClearedGrowingClockMeanSq σ k₀ U_k U_k k ((k : ℝ) ^ θ)| *
        (k : ℝ) ^ (-(2 * (1 - 2 * σ - α)))
    set K₂ : ℝ := 2 * K_vm + 3 + ∑ k ∈ Finset.range X₁, pad_II k
    refine ⟨K₂, by
        dsimp only [K₂]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        positivity,
      fun X hX2 => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hge : X₁ ≤ X
    · obtain ⟨_, hI_bd, _, hII_le⟩ := hlarge X hge
      have hvm_bd := hKvm X hX2
      have hK_ge : 2 * K_vm + 2 ≤ K₂ := by dsimp only [K₂]; linarith
      calc jetClearedGrowingClockMeanSq σ k₀ (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊)
              X ((X : ℝ) ^ θ)
          ≤ (2 * K_vm + 2) * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by linarith
        _ ≤ K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II)
          (fun _ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hmem
      have hscale : |jetClearedGrowingClockMeanSq σ k₀
            (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊) X ((X : ℝ) ^ θ)| =
          pad_II X * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
        dsimp only [pad_II]
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K₂ := by dsimp only [K₂]; linarith
      exact ((le_abs_self _).trans_eq hscale).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))

/-- **Sub-critical power-bandwidth `0 ≤ θ < 2α` zero-free strip forcing directly from the full
dyadic von Mangoldt growing-clock mean square (`0 < σ < 1 / 2`, `k₀ ≠ 0`):**
if `fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X (X^θ) ≤ K X^{2(1 - 2σ - α)}` across `X ≥ 2`,
then `zeroReSup ≤ 1 - (α - θ / 2) < 1`. -/
theorem zeroReSup_le_of_subcritical_growingClock_fullDyadicVonMangoldt
    {σ α θ K_vm : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_lt : θ < 2 * α)
    (hKvm : 0 < K_vm)
    (hgrow : ∀ X : ℕ, 2 ≤ X →
      fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        K_vm * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) :
    _root_.RHTower.zeroReSup ≤ 1 - (α - θ / 2) := by
  have hθ_hi : θ < (1 + 4 * α) / 3 := by linarith
  obtain ⟨K₂, hK₂_pos, hK₂⟩ :=
    (fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII hσ0 hσ1 hk₀ hα0 hα_half hθ0 hθ_hi).mpr
      ⟨K_vm, hKvm, hgrow⟩
  set u : ℝ := (1 - 2 * α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - (α - θ / 2) := by dsimp only [u]; linarith
  exact zeroReSup_le_of_subcritical_growingClock_typeII hσ0 hσ1 hk₀ hα0 hα_half
    hθ0 hθ_lt hu0 hu0 huv hK₂_pos hK₂

/-- **Unconditional (`ζ`-free) super-critical `2α < θ < (1 + 4α) / 3` dispersion of the full dyadic
von Mangoldt growing-clock mean square via pure jet-cleared Vaughan assembly:**
combining Kuzmin–Landau Type-I decay with Montgomery–Vaughan Type-II decay proves
`X^{-2(1 - 2σ - α)} fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X (X^θ) → 0` unconditionally
across all `0 < σ < 1 / 2`. -/
theorem zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_via_vaughan
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 ≤ α) (hα_half : α < 1 / 2)
    (hθ_lo : 2 * α < θ) (hθ_hi : θ < (1 + 4 * α) / 3) :
    Tendsto (fun X : ℕ =>
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
  set u : ℝ := (1 - 2 * α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - 2 * α := by dsimp only [u]; linarith
  have hθ0 : 0 ≤ θ := by linarith
  have hθ_uv : θ < 1 - (u + u) := by dsimp only [u]; linarith
  let U_fn : ℕ → ℕ := fun X => max 1 ⌊(X : ℝ) ^ u⌋₊
  have hI := zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero
    hσ0 hσ1 hk₀ hα0 hα_half hu0 hu0 huv hθ0 hθ_uv
  have hII_rms := zetaFree_jetClearedTypeII_rms_tendsto_zero_of_two_mul_alpha_lt
    hσ0 hα0 hα_half hθ_lo hk₀ U_fn U_fn (Eventually.of_forall fun _ => le_max_left 1 _)
  have hII : Tendsto (fun X : ℕ =>
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedGrowingClockMeanSq σ k₀ (U_fn X) (U_fn X) X ((X : ℝ) ^ θ))
      atTop (𝓝 0) := by
    have hsq := hII_rms.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
    have hms_nn : 0 ≤ jetClearedGrowingClockMeanSq σ k₀ (U_fn X) (U_fn X) X ((X : ℝ) ^ θ) := by
      unfold jetClearedGrowingClockMeanSq
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)
    dsimp only [jetClearedGrowingClockRMS]
    rw [mul_pow, Real.sq_sqrt hms_nn, ← Real.rpow_natCast ((X : ℝ) ^ _),
      ← Real.rpow_mul hX_pos.le]
    congr 2; push_cast; ring
  have hmaj := (hI.const_mul 2).add (hII.const_mul 2)
  rw [mul_zero, add_zero] at hmaj
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
    unfold fullDyadicVonMangoldtGrowingClockMeanSq
    exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
  · filter_upwards [eventually_ge_atTop 2, hlim_u.eventually_ge_atTop 2] with X hX2 hXu2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hT_ge1 : 1 ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 hθ0
    have hT_pos : 0 < (X : ℝ) ^ θ := lt_of_lt_of_le zero_lt_one hT_ge1
    have hUX_lt : U_fn X < X := by
      have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
        have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
        have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
          calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
            _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos, show 1 - u + u = 1 by ring, Real.rpow_one]
        have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
        linarith
      exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
    have hfun_s : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    have hω_c : Continuous (fun t : ℝ => -((k₀ : ℝ) * t)) :=
      (continuous_const.mul continuous_id).neg
    let f_vm (t : ℝ) : ℝ :=
      ‖CriticalBorn.dyadicVonMangoldtMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_I (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIMode (U_fn X) (U_fn X)
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X -
        CriticalBorn.dyadicSmoothMode
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    let f_II (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode (U_fn X) (U_fn X)
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
    have hc_vm : Continuous f_vm := by
      dsimp only [f_vm]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_c).1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_I : Continuous f_I := by
      dsimp only [f_I]; simp_rw [hfun_s]
      exact (((continuous_jetClearedMode_pieces hX1 σ hω_c).2.1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_c hX1)).norm).pow 2
    have hc_II : Continuous f_II := by
      dsimp only [f_II]; simp_rw [hfun_s]
      exact ((continuous_jetClearedMode_pieces hX1 σ hω_c).2.2.norm).pow 2
    have hpt1 : ∀ t ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ), f_vm t ≤ 2 * f_I t + 2 * f_II t := by
      intro t _
      set s_t : ℂ := (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
      have hd := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt (U_fn X) s_t
      have hid : CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X =
          (jetClearedDyadicTypeIMode (U_fn X) (U_fn X) s_t X - CriticalBorn.dyadicSmoothMode s_t X) +
            jetClearedDyadicTypeIIMode (U_fn X) (U_fn X) s_t X := by rw [hd]; ring
      dsimp only [f_vm, f_I, f_II]
      change ‖CriticalBorn.dyadicVonMangoldtMode s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 ≤
        2 * ‖jetClearedDyadicTypeIMode (U_fn X) (U_fn X) s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ ^ 2 +
          2 * ‖jetClearedDyadicTypeIIMode (U_fn X) (U_fn X) s_t X‖ ^ 2
      rw [hid]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode (U_fn X) (U_fn X) s_t X - CriticalBorn.dyadicSmoothMode s_t X)
        (jetClearedDyadicTypeIIMode (U_fn X) (U_fn X) s_t X)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖jetClearedDyadicTypeIMode (U_fn X) (U_fn X) s_t X - CriticalBorn.dyadicSmoothMode s_t X‖ -
          ‖jetClearedDyadicTypeIIMode (U_fn X) (U_fn X) s_t X‖) ^ 2 := sq_nonneg _
      linarith
    have hi1 : IntervalIntegrable (fun t : ℝ => 2 * f_I t + 2 * f_II t)
        volume (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ) :=
      ((hc_I.const_mul 2).add (hc_II.const_mul 2)).intervalIntegrable _ _
    have hm1 := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : -((X : ℝ) ^ θ) ≤ (X : ℝ) ^ θ)
      (hc_vm.intervalIntegrable _ _) hi1 hpt1
    rw [intervalIntegral.integral_add ((hc_I.const_mul 2).intervalIntegrable _ _)
        ((hc_II.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm1
    have hms : fullDyadicVonMangoldtGrowingClockMeanSq σ k₀ X ((X : ℝ) ^ θ) ≤
        2 * jetClearedTypeIGrowingClockMeanSq σ k₀ (U_fn X) (U_fn X) X ((X : ℝ) ^ θ) +
          2 * jetClearedGrowingClockMeanSq σ k₀ (U_fn X) (U_fn X) X ((X : ℝ) ^ θ) := by
      unfold fullDyadicVonMangoldtGrowingClockMeanSq jetClearedTypeIGrowingClockMeanSq
        jetClearedGrowingClockMeanSq
      have hmul := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 1 / (2 * (X : ℝ) ^ θ))
      dsimp only [f_vm, f_I, f_II] at hmul
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hms (Real.rpow_nonneg hX_pos.le (-(2 * (1 - 2 * σ - α))))
    rw [mul_add, ← mul_assoc, mul_comm ((X : ℝ) ^ _) 2, mul_assoc,
      ← mul_assoc ((X : ℝ) ^ _) 2, mul_comm ((X : ℝ) ^ _) 2, mul_assoc] at hmul2
    exact hmul2

#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_le_kuzminLandau
#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_uniform_overHeight
#print axioms zetaFree_uniform_overHeight_typeI_tendsto_zero
#print axioms jetClearedDyadicTypeIMode_growingClock_meanSquare_le
#print axioms zetaFree_jetClearedTypeI_growingClockMeanSq_tendsto_zero
#print axioms fullDyadicVonMangoldt_growingClockMeanSq_iff_typeII
#print axioms zeroReSup_le_of_subcritical_growingClock_fullDyadicVonMangoldt
#print axioms zetaFree_fullDyadicVonMangoldt_growingClockMeanSq_tendsto_zero_via_vaughan

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
