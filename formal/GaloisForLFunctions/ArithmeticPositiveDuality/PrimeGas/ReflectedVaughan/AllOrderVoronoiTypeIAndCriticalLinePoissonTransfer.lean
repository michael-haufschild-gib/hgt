import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.EntireJetClearedHeathBrownCriticalLineTransfer
import GaloisForLFunctions.ArithmeticInnerFunctionTheory.MollifiedLogDilationBridge
import GaloisForLFunctions.MultiscaleMollifiedZetaField.TheExponentOfTheMollifiedErrorIsRigid
import GaloisForLFunctions.RHTower.Sieve.MoebiusLogarithmicNormalization
import GaloisForLFunctions.RHTower.Sieve.MoebiusHarmonicArbitraryLogRate

/-!
# All-Order Voronoi Super-Polynomial Type-I Cancellation, Balanced `K`-Fold Dual-Sieve Integer-Lattice Equivalences, and Single-Measure Critical-Line Poisson `L²(P₁)` Transfer

This module removes the `3 X < (Z + 1)^K` coverage constraint from
`EntireJetClearedHeathBrownCriticalLineTransfer`, establishes unconditional all-order `K`-fold
Voronoi super-polynomial Type-I cancellation across the sub-length cone `Z^K ≤ X^{1 - δ}`, proves
power-rate strip-width decay of the Barban–Vehov double-jet octave coefficients and unconditional
Stage-3 sub-square-root critical-line saving on `jetClearedMoebiusDirichletPoly`, and collapses
the critical-line integer-collar criterion for `zeroReSup` and `RiemannHypothesis` to a single
unshifted `L²(P₁)` norm of `jetClearedMoebiusDirichletPoly`:

1. **Exact all-`(X, Z, K)` left-line Voronoi–Mellin identity, balanced `K`-fold support pinning, and
   unconditional super-polynomial Type-I cancellation
   (`vonMangoldt_eq_jetClearedHeathBrownCoeff_add_orderKTypeII`,
   `smoothedDyadicVonMangoldtMode_eq_orderKTypeI_add_typeII`,
   `jetClearedOrderKTypeIICoeff_eq_zero_of_lt_two_mul_pow`,
   `smoothedOrderKTypeIMode_sub_smoothMode_eq_any_leftLine_integral`,
   `integral_principalPole_smoothDyadicMellinSymbol_eq_zero_of_lt_one`,
   `exists_norm_smoothedOrderKTypeIMode_sub_smoothMode_voronoi_le`,
   `exists_norm_smoothedOrderKTypeIMode_superPolynomial_le`)**:
   - Across all `Z, K ∈ ℕ`, `jetClearedHeathBrownCoeff Z K + Λ * (jetClearedDualFactor Z)^K = Λ`,
     and `(Λ * (jetClearedDualFactor Z)^K)(n) = 0` for all `n < 2 (Z + 1)^K` (`Z ≥ 1`).
   - Across **all** `X, Z, K ≥ 1`, `σ, ω ∈ ℝ`, and **every** real abscissa `c < 1` (including
     arbitrary negative `c = -A < 0`), `smoothedOrderKTypeIMode Z K s_ω X - smoothedDyadicSmoothMode s_ω X`
     equals the vertical line integral of `jetClearedHeathBrownSeries Z K (c + i t)` (and, for
     `X ≥ 2`, identically of `entireJetHeathBrownReg Z K (c + i t)`).
   - Shifting to `c = -A` (`A ≥ 1`) yields
     `‖smoothedOrderKTypeIMode Z K (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖ ≤ C_{A, K} (2 + |ω|)^{P_{A, K}} X^{-A - 2σ} Z^{K(A + 1)}`,
     hence all-order super-polynomial decay `O(X^{-M - 2σ})` for every `M ∈ ℕ` along
     `Z_X = max(1, ⌊X^{(1 - δ) / K}⌋₊)` (`0 < δ < 1`) uniformly across `|ω| ≤ (log(4 X))^B`.

2. **Power-rate strip-width decay of Barban–Vehov octave coefficients, unconditional sub-square-root
   critical-line saving on `F_Z`, and all-height forward smoothed Prime-Gas transfer
   (`exists_jetClearedOctaveCoeffs_zetaZeroWidth_le`,
   `exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_zetaZeroWidth_le`,
   `unconditional_stage3_jetClearedMoebius_criticalLine_subSqrt`,
   `exists_norm_smoothedDyadicMode_le_zetaZeroWidth_allHeight`)**:
   - Summation by parts from `exists_norm_moebiusPoly_line_le` (`u = 0`) against
     `tendsto_log_pow_mul_deningerHarmonicPartial_zero` and `tendsto_moebiusLogHarmonicPartial_one`
     bounds `|harmonicMoebiusPartial Z|`, `|moebiusLogHarmonicPartial Z - 1|`,
     `|jetClearedCoeffUpper Z|`, and `|jetClearedCoeffLower Z|` by `O_ε(Z^{zetaZeroWidth - 1/2 + ε})`.
   - Consequently `‖F_Z(1 / 2 + i t)‖ ≤ C_ε (1 + |t|) Z^{zetaZeroWidth + ε}` across all `Z ≥ 1` and
     `t ∈ ℝ` (unconditionally `O((1 + |t|) Z^{3 / 8})`), and
     `‖smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖ ≤ C_ε (2 + |ω|)^N X^{1/2 + zetaZeroWidth + ε - 2σ}`
     across all `X ≥ 1` and `ω ∈ ℝ`.

3. **Two-way blind-free integer-lattice balanced `K`-fold dual-sieve rulers and single-measure
   unshifted critical-line Poisson `L²(P₁)` characterization of `zeroReSup` and `RiemannHypothesis`
   (`zeroReSup_le_iff_integerLattice_smoothedDyadicMode`,
   `zeroReSup_le_iff_integerLattice_balancedOrderKTypeII`,
   `riemannHypothesis_iff_integerLattice_balancedOrderKTypeII`,
   `zeroReSup_le_iff_criticalLine_poissonL2_jetClearedMoebius`,
   `riemannHypothesis_iff_criticalLine_poissonL2_jetClearedMoebius`)**:
   - Discrete integer-lattice decay `O_{m, ε}(X^{1 - 2σ - α + ε})` (`m ∈ ℤ`) of the balanced `K`-fold
     dual-sieve sum `smoothedOrderKTypeIIMode Z_X K (2σ - i m) X` is two-ways equivalent (`↔`) to
     `zeroReSup ≤ 1 - α` across every `K ≥ 1`, `0 < δ < 1`, `0 < σ < 1 / 2`, and `0 < α < 1 / 2`.
   - Unshifted critical-line Poisson `L²(P₁)` growth `∫_ℝ ‖F_Z(1 / 2 + i t)‖² P₁(t) dt = O_ε(Z^{2θ₀ + ε})`
     across `Z ≥ 1` is two-ways equivalent (`↔`) to `zeroReSup ≤ 1 / 2 + θ₀` across `0 ≤ θ₀ < 1 / 2`,
     and at `θ₀ = 0` is two-ways equivalent to `RiemannHypothesis`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact All-`(X, Z, K)` Left-Line Voronoi–Mellin Identity, Balanced `K`-Fold Support Pinning, and Super-Polynomial Type-I Cancellation -/

/-- Order-`K` double-jet-cleared dual-sieve arithmetic coefficient
`r̂_{Z, K}(n) = (Λ * (jetClearedDualFactor Z)^K)(n)`. -/
def jetClearedOrderKTypeIICoeff (Z K : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z) ^ K

/-- Smoothed dyadic order-`K` Heath–Brown Type-I mode
`∑_{X ≤ n ≤ 3 X} h_{Z, K}(n) w₀(n / X) n^{-s₀}`. -/
def smoothedOrderKTypeIMode (Z K : ℕ) (s₀ : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc X (3 * X),
    ((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ) *
      ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)

/-- Smoothed dyadic order-`K` balanced dual-sieve Type-II mode
`∑_{X ≤ n ≤ 3 X} (Λ * τ̂_Z^K)(n) w₀(n / X) n^{-s₀}`. -/
def smoothedOrderKTypeIIMode (Z K : ℕ) (s₀ : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc X (3 * X),
    ((jetClearedOrderKTypeIICoeff Z K n : ℝ) : ℂ) *
      ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s₀)

/-- Critical-line Poisson `L²(P₁)` energy of `jetClearedMoebiusDirichletPoly Z`:
`∫ t : ℝ, ‖F_Z(1 / 2 + i t)‖² P₁(t) dt`. -/
def jetClearedCriticalLinePoissonEnergy (Z : ℕ) : ℝ :=
  ∫ t : ℝ,
    ‖jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      _root_.RHTower.halfPlanePoissonKernel 1 t

/-- **Theorem 1a-i (Exact All-Order Arithmetic Telescoping `h_{Z, K} + Λ * τ̂_Z^K = Λ`):**
for all `Z, K ∈ ℕ`, `jetClearedHeathBrownCoeff Z K + jetClearedOrderKTypeIICoeff Z K = vonMangoldt`. -/
theorem vonMangoldt_eq_jetClearedHeathBrownCoeff_add_orderKTypeII (Z K : ℕ) :
    jetClearedHeathBrownCoeff Z K + jetClearedOrderKTypeIICoeff Z K =
      ArithmeticFunction.vonMangoldt := by
  unfold jetClearedHeathBrownCoeff jetClearedOrderKTypeIICoeff
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, zero_add]
  | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hlog : (ArithmeticFunction.log : ArithmeticFunction ℝ) =
          ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta :=
        ArithmeticFunction.vonMangoldt_mul_zeta.symm
      have hstep :
          ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ k +
            ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z * (jetClearedDualFactor Z) ^ k) =
          ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z) ^ k := by
        unfold jetClearedDualFactor
        rw [hlog]
        ring
      calc (∑ m ∈ Finset.range k,
              ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m +
            ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ k) +
            ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z * (jetClearedDualFactor Z) ^ k)
          = (∑ m ∈ Finset.range k,
              ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) +
            (ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ k +
              ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z * (jetClearedDualFactor Z) ^ k)) := by
              abel
        _ = (∑ m ∈ Finset.range k,
              ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) +
            ArithmeticFunction.vonMangoldt * (jetClearedDualFactor Z) ^ k := by rw [hstep]
        _ = ArithmeticFunction.vonMangoldt := ih

/-- **Theorem 1a-ii (Exact All-`(X, Z, K)` Smoothed Mode Decomposition):**
for all `Z, K, X ∈ ℕ` and `s₀ ∈ ℂ`,
`smoothedDyadicVonMangoldtMode s₀ X = smoothedOrderKTypeIMode Z K s₀ X + smoothedOrderKTypeIIMode Z K s₀ X`. -/
theorem smoothedDyadicVonMangoldtMode_eq_orderKTypeI_add_typeII
    (Z K : ℕ) (s₀ : ℂ) (X : ℕ) :
    smoothedDyadicVonMangoldtMode s₀ X =
      smoothedOrderKTypeIMode Z K s₀ X + smoothedOrderKTypeIIMode Z K s₀ X := by
  unfold smoothedDyadicVonMangoldtMode smoothedOrderKTypeIMode smoothedOrderKTypeIIMode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n)
    (vonMangoldt_eq_jetClearedHeathBrownCoeff_add_orderKTypeII Z K)
  rw [ArithmeticFunction.add_apply] at h
  rw [← h, Complex.ofReal_add]
  ring

private lemma jetClearedDualFactor_pow_eq_zero_of_lt
    {Z : ℕ} (hZ1 : 1 ≤ Z) :
    ∀ (K n : ℕ), n < (Z + 1) ^ K → ((jetClearedDualFactor Z) ^ K) n = 0
  | 0, n, hn => by
      have hn0 : n = 0 := by simpa using hn
      subst hn0; simp
  | k + 1, n, hn => by
      obtain ⟨_, _, hprops⟩ := jetClearedDualFactor_properties
      have hvan := (hprops hZ1).2.1
      rw [pow_succ', ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      by_cases hp1 : p.1 ≤ Z
      · rcases eq_or_ne p.1 0 with h0 | hne0
        · rw [h0, ArithmeticFunction.map_zero, zero_mul]
        · rw [hvan p.1 (Nat.pos_of_ne_zero hne0) hp1, zero_mul]
      · have hp1_ge : Z + 1 ≤ p.1 := by omega
        have hp2_lt : p.2 < (Z + 1) ^ k := by
          by_contra hge
          have hle := Nat.mul_le_mul hp1_ge (not_lt.mp hge)
          rw [hprod, ← pow_succ'] at hle
          omega
        rw [jetClearedDualFactor_pow_eq_zero_of_lt hZ1 k p.2 hp2_lt, mul_zero]

/-- **Theorem 1a-iii (Balanced `K`-Fold Support Pinning of `jetClearedOrderKTypeIICoeff`):**
for every `Z ≥ 1` and `K ∈ ℕ`:
1. `jetClearedOrderKTypeIICoeff Z K n = 0` for all `n < 2 * (Z + 1) ^ K`;
2. in every factorization `p₁ * p₂ = n ≤ N` with `Λ(p₁) * ((jetClearedDualFactor Z)^K)(p₂) ≠ 0`,
   the prime-power cofactor satisfies `2 ≤ p₁ ≤ N / (Z + 1) ^ K` and the `K`-fold dual-sieve
   product satisfies `(Z + 1) ^ K ≤ p₂ ≤ N / 2`. -/
theorem jetClearedOrderKTypeIICoeff_eq_zero_of_lt_two_mul_pow
    {Z : ℕ} (hZ1 : 1 ≤ Z) (K : ℕ) :
    (∀ n : ℕ, n < 2 * (Z + 1) ^ K → jetClearedOrderKTypeIICoeff Z K n = 0) ∧
    (∀ {N n p₁ p₂ : ℕ}, p₁ * p₂ = n → n ≤ N →
      ArithmeticFunction.vonMangoldt p₁ * ((jetClearedDualFactor Z) ^ K) p₂ ≠ 0 →
        2 ≤ p₁ ∧ p₁ ≤ N / (Z + 1) ^ K ∧ (Z + 1) ^ K ≤ p₂ ∧ p₂ ≤ N / 2) := by
  have hpow_pos : 0 < (Z + 1) ^ K := pow_pos (by omega) K
  refine ⟨fun n hn => ?_, fun {N n p₁ p₂} hprod hnN hne => ?_⟩
  · unfold jetClearedOrderKTypeIICoeff
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases hp1 : p.1 ≤ 1
    · interval_cases p.1 <;> simp
    · have hp1_ge2 : 2 ≤ p.1 := by omega
      have hp2_lt : p.2 < (Z + 1) ^ K := by
        by_contra hge
        have hle := Nat.mul_le_mul hp1_ge2 (not_lt.mp hge)
        rw [hmul] at hle; omega
      rw [jetClearedDualFactor_pow_eq_zero_of_lt hZ1 K p.2 hp2_lt, mul_zero]
  · have hp1_ne : ArithmeticFunction.vonMangoldt p₁ ≠ 0 := left_ne_zero_of_mul hne
    have hp2_ne : ((jetClearedDualFactor Z) ^ K) p₂ ≠ 0 := right_ne_zero_of_mul hne
    have hp1_ge2 : 2 ≤ p₁ := by
      by_contra hlt
      have hle1 : p₁ ≤ 1 := by omega
      interval_cases p₁ <;> simp at hp1_ne
    have hp2_ge : (Z + 1) ^ K ≤ p₂ := by
      by_contra hlt
      exact hp2_ne (jetClearedDualFactor_pow_eq_zero_of_lt hZ1 K p₂ (not_le.mp hlt))
    have hprod_le : p₁ * p₂ ≤ N := hprod ▸ hnN
    have hp1_hi : p₁ ≤ N / (Z + 1) ^ K :=
      (Nat.le_div_iff_mul_le hpow_pos).mpr ((Nat.mul_le_mul_left p₁ hp2_ge).trans hprod_le)
    have hp2_hi : p₂ ≤ N / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr
        ((by rw [mul_comm]; exact Nat.mul_le_mul_right p₂ hp1_ge2 : p₂ * 2 ≤ p₁ * p₂).trans hprod_le)
    exact ⟨hp1_ge2, hp1_hi, hp2_ge, hp2_hi⟩

/-- Polynomial growth of `jetClearedHeathBrownSeries Z K` at heights `|Im z| ≥ 2` across any wide
vertical strip `c₀ ≤ Re z ≤ 2` (`c₀ ∈ ℝ`, including `c₀ < 0`). -/
private lemma exists_norm_jetClearedHeathBrownSeries_any_strip_le
    {Z : ℕ} (hZ1 : 1 ≤ Z) (K : ℕ) (c₀ : ℝ) :
    ∃ (C_H : ℝ) (A_H : ℕ), 0 < C_H ∧
      ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
        ‖jetClearedHeathBrownSeries Z K z‖ ≤ C_H * (2 + |z.im|) ^ A_H := by
  set M_str : ℝ := max (|c₀|) 2 + 1
  obtain ⟨C₁, N₁, hC₁0, hC₁⟩ := _root_.RHTower.exists_bound_norm_riemannZeta_strip M_str
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ := _root_.RHTower.exists_bound_norm_deriv_riemannZeta_strip M_str
  obtain ⟨C_BV, hC_BV1, hprops⟩ := jetClearedDualFactor_properties
  set e_hi : ℝ := max 0 (-c₀)
  set M_F : ℝ := C_BV * ((32 * Z + 1 : ℕ) : ℝ) * (((32 * Z + 1 : ℕ) : ℝ) ^ e_hi)
  have hF_le : ∀ z : ℂ, c₀ ≤ z.re → ‖jetClearedMoebiusDirichletPoly Z z‖ ≤ M_F := by
    intro z hz
    unfold jetClearedMoebiusDirichletPoly
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 (32 * Z),
            ‖((jetClearedMoebius Z d : ℝ) : ℂ) * (d : ℂ) ^ (-z)‖)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * Z),
            (C_BV * (((32 * Z + 1 : ℕ) : ℝ) ^ e_hi)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
          have hpow : (d : ℝ) ^ ((-z).re) ≤ ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi := by
            calc (d : ℝ) ^ ((-z).re) ≤ (d : ℝ) ^ e_hi :=
                  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd1)
                    (by simp only [Complex.neg_re, e_hi]; exact le_max_of_le_right (by linarith))
              _ ≤ ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi :=
                  Real.rpow_le_rpow hd_pos.le (Nat.cast_le.mpr (by omega)) (le_max_left 0 (-c₀))
          exact mul_le_mul ((hprops hZ1).1 d) hpow (Real.rpow_nonneg hd_pos.le _) (by positivity)
      _ = ((Finset.Icc 1 (32 * Z)).card : ℝ) * (C_BV * (((32 * Z + 1 : ℕ) : ℝ) ^ e_hi)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M_F := by
          rw [Nat.card_Icc]
          dsimp only [M_F]
          have hsub : ((32 * Z + 1 - 1 : ℕ) : ℝ) ≤ ((32 * Z + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le _ _)
          have he_nn : 0 ≤ ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi := by positivity
          have hmul1 : ((32 * Z + 1 - 1 : ℕ) : ℝ) * C_BV ≤ ((32 * Z + 1 : ℕ) * C_BV) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
          calc ((32 * Z + 1 - 1 : ℕ) : ℝ) * (C_BV * ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi)
              = (((32 * Z + 1 - 1 : ℕ) : ℝ) * C_BV) * ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi := by ring
            _ ≤ (((32 * Z + 1 : ℕ) : ℝ) * C_BV) * ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi :=
                mul_le_mul_of_nonneg_right hmul1 he_nn
            _ = C_BV * ((32 * Z + 1 : ℕ) : ℝ) * ((32 * Z + 1 : ℕ) : ℝ) ^ e_hi := by ring
  set A_H : ℕ := N₂ + K * N₁
  set C_base : ℝ := (C₂ + 1) * M_F * ((K : ℝ) + 1) * (1 + (C₁ + 1) * M_F) ^ K
  refine ⟨C_base * (2 : ℝ) ^ A_H + 1, A_H, by positivity, fun z hz_lo hz_hi him2 => ?_⟩
  have hz_abs : |z.re| ≤ M_str := by
    dsimp only [M_str]; rw [abs_le]
    have hc_abs : -|c₀| ≤ c₀ := neg_abs_le c₀
    have hmax1 : |c₀| ≤ max (|c₀|) 2 := le_max_left _ _
    have hmax2 : (2 : ℝ) ≤ max (|c₀|) 2 := le_max_right _ _
    constructor <;> linarith
  have hbase_t : 1 ≤ 2 + |z.im| := by linarith
  have h2t_le : 2 * |z.im| ≤ 2 * (2 + |z.im|) := by linarith
  have hζ_le : ‖riemannZeta z‖ ≤ (C₁ + 1) * (2 + |z.im|) ^ N₁ := by
    have hz_eq : riemannZeta ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = riemannZeta z := by
      rw [Complex.re_add_im]
    have h := hC₁ z.re z.im hz_abs (by linarith)
    rw [hz_eq] at h
    calc ‖riemannZeta z‖ ≤ C₁ * |z.im| ^ N₁ := h
      _ ≤ (C₁ + 1) * (2 + |z.im|) ^ N₁ :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg _) (by linarith) N₁)
            (pow_nonneg (abs_nonneg _) _) (by positivity)
  have hdζ_le : ‖deriv riemannZeta z‖ ≤ (C₂ + 1) * (2 : ℝ) ^ N₂ * (2 + |z.im|) ^ N₂ := by
    have h := hC₂ z hz_abs him2
    calc ‖deriv riemannZeta z‖ ≤ C₂ * (2 * |z.im|) ^ N₂ := h
      _ ≤ (C₂ + 1) * (2 * (2 + |z.im|)) ^ N₂ :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h2t_le N₂)
            (by positivity) (by positivity)
      _ = (C₂ + 1) * (2 : ℝ) ^ N₂ * (2 + |z.im|) ^ N₂ := by rw [mul_pow]; ring
  have hD_le :
      ‖jetClearedDefectDirichletSeries Z z‖ ≤
        (1 + (C₁ + 1) * M_F) * (2 + |z.im|) ^ N₁ := by
    unfold jetClearedDefectDirichletSeries
    have htri := norm_sub_le (1 : ℂ) (riemannZeta z * jetClearedMoebiusDirichletPoly Z z)
    rw [norm_one, norm_mul] at htri
    have hmul :
        ‖riemannZeta z‖ * ‖jetClearedMoebiusDirichletPoly Z z‖ ≤
          (C₁ + 1) * M_F * (2 + |z.im|) ^ N₁ := by
      calc ‖riemannZeta z‖ * ‖jetClearedMoebiusDirichletPoly Z z‖
          ≤ ((C₁ + 1) * (2 + |z.im|) ^ N₁) * M_F :=
            mul_le_mul hζ_le (hF_le z hz_lo) (norm_nonneg _) (by positivity)
        _ = (C₁ + 1) * M_F * (2 + |z.im|) ^ N₁ := by ring
    have h1_le : (1 : ℝ) ≤ 1 * (2 + |z.im|) ^ N₁ := by
      rw [one_mul]; exact one_le_pow₀ hbase_t
    linarith
  unfold jetClearedHeathBrownSeries
  rw [norm_mul, norm_mul, norm_neg]
  have hsum_le :
      ‖∑ m ∈ Finset.range K, (jetClearedDefectDirichletSeries Z z) ^ m‖ ≤
        ((K : ℝ) + 1) * (1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ m ∈ Finset.range K, ‖(jetClearedDefectDirichletSeries Z z) ^ m‖)
        ≤ ∑ _m ∈ Finset.range K,
            ((1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmK : m ≤ K := (Finset.mem_range.mp hm).le
          rw [norm_pow]
          calc ‖jetClearedDefectDirichletSeries Z z‖ ^ m
              ≤ ((1 + (C₁ + 1) * M_F) * (2 + |z.im|) ^ N₁) ^ m :=
                pow_le_pow_left₀ (norm_nonneg _) hD_le m
            _ = (1 + (C₁ + 1) * M_F) ^ m * (2 + |z.im|) ^ (m * N₁) := by
                rw [mul_pow, ← pow_mul, mul_comm N₁ m]
            _ ≤ (1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁) :=
                mul_le_mul
                  (pow_le_pow_right₀ (by positivity) hmK)
                  (pow_le_pow_right₀ hbase_t (Nat.mul_le_mul_right N₁ hmK))
                  (by positivity) (by positivity)
      _ = (K : ℝ) * ((1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((K : ℝ) + 1) * (1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁) := by
          have : 0 ≤ (1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁) := by positivity
          nlinarith only [this]
  have h2_le : (2 : ℝ) ^ N₂ ≤ (2 : ℝ) ^ A_H :=
    pow_le_pow_right₀ one_le_two (Nat.le_add_right N₂ (K * N₁))
  calc (‖deriv riemannZeta z‖ * ‖jetClearedMoebiusDirichletPoly Z z‖) *
          ‖∑ m ∈ Finset.range K, (jetClearedDefectDirichletSeries Z z) ^ m‖
      ≤ (((C₂ + 1) * (2 : ℝ) ^ N₂ * (2 + |z.im|) ^ N₂) * M_F) *
          (((K : ℝ) + 1) * (1 + (C₁ + 1) * M_F) ^ K * (2 + |z.im|) ^ (K * N₁)) :=
        mul_le_mul
          (mul_le_mul hdζ_le (hF_le z hz_lo) (norm_nonneg _) (by positivity))
          hsum_le (norm_nonneg _) (by positivity)
    _ = C_base * (2 : ℝ) ^ N₂ * ((2 + |z.im|) ^ N₂ * (2 + |z.im|) ^ (K * N₁)) := by
        dsimp only [C_base]; ring
    _ = C_base * (2 : ℝ) ^ N₂ * (2 + |z.im|) ^ A_H := by rw [← pow_add]
    _ ≤ (C_base * (2 : ℝ) ^ A_H + 1) * (2 + |z.im|) ^ A_H := by
        have hC_nn : 0 ≤ C_base := by dsimp only [C_base]; positivity
        have hpow_nn : 0 ≤ (2 + |z.im|) ^ A_H := by positivity
        nlinarith only [h2_le, hC_nn, hpow_nn]

/-- **Theorem 1b-i (Exact All-`(X, Z, K)` Left-Line Voronoi–Mellin Integral Formula Across Every
`c < 1`):**
for all `σ, ω ∈ ℝ` (`s_ω = 2σ - iω`), all `X, Z, K ≥ 1`, and every real abscissa `c < 1`,
`smoothedOrderKTypeIMode Z K s_ω X - smoothedDyadicSmoothMode s_ω X` equals
`(1 / (2π)) ∫ t : ℝ, jetClearedHeathBrownSeries Z K (c + i t) * X^{c - 2σ + i(t + ω)} * smoothDyadicMellinSymbol (c - 2σ + i(t + ω))`. -/
theorem smoothedOrderKTypeIMode_sub_smoothMode_eq_any_leftLine_integral
    (σ ω : ℝ) {c : ℝ} (hc1 : c < 1)
    {X Z K : ℕ} (hX1 : 1 ≤ X) (hZ1 : 1 ≤ Z) (hK1 : 1 ≤ K) :
    let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    smoothedOrderKTypeIMode Z K s_ω X - smoothedDyadicSmoothMode s_ω X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ,
          jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) := by
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c_L : ℝ := c - 2 * σ
  set c_R : ℝ := 2 - 2 * σ
  set p : ℂ := 1 - s_ω
  have hc_lt_p : c_L < p.re := by simp [c_L, p, s_ω]; linarith
  have hp_lt_c : p.re < c_R := by simp [c_R, p, s_ω]; linarith
  have hcLR : c_L ≤ c_R := by dsimp only [c_L, c_R]; linarith
  let W_X : ℂ → ℂ := fun w => (X : ℂ) ^ w * smoothDyadicMellinSymbol w
  let f : ℂ → ℂ := fun w => jetClearedHeathBrownSeries Z K (s_ω + w) * W_X w
  have hWX_diff : Differentiable ℂ W_X := fun w =>
    ((differentiable_id.const_cpow (Or.inl hXc_ne)) w).mul
      (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1 w)
  obtain ⟨_, hReg_diff, hReg_eq⟩ := analyticAt_entireJetHeathBrownReg_and_eq hZ1 hK1
  have hf_decomp : ∀ {w : ℂ}, w ≠ p →
      f w = (entireJetHeathBrownReg Z K (s_ω + w) + 1 / (w - p)) * W_X w := by
    intro w hw
    have hsw1 : s_ω + w ≠ 1 := by
      intro h1; apply hw; dsimp only [p]; linear_combination h1
    have hsub_eq : (s_ω + w) - 1 = w - p := by dsimp only [p]; ring
    dsimp only [f]
    rw [← hsub_eq, ← eq_add_of_sub_eq (hReg_eq hsw1)]
  set A_res : ℂ := smoothedDyadicSmoothMode s_ω X
  have hA_eq : A_res = W_X p := by
    dsimp only [A_res, W_X, p]
    exact smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.2.2 X hX1 s_ω
  have hf_holo : HolomorphicOn f (Set.Icc c_L c_R ×ℂ Set.univ \ {p}) := by
    intro w hw
    have hne : w ≠ p := by simpa using hw.2
    have hopen : ({p}ᶜ : Set ℂ) ∈ 𝓝 w := isOpen_compl_singleton.mem_nhds hne
    have hdiff_at : DifferentiableAt ℂ
        (fun u : ℂ => (entireJetHeathBrownReg Z K (s_ω + u) + 1 / (u - p)) * W_X u) w :=
      (((hReg_diff.comp (differentiable_id.const_add s_ω)) w).add
        (differentiableAt_const 1 |>.div (differentiableAt_id.sub_const p)
          (sub_ne_zero.mpr hne))).mul (hWX_diff w)
    exact (hdiff_at.congr_of_eventuallyEq
      (by filter_upwards [hopen] with u hu using (hf_decomp hu).symm)).differentiableWithinAt
  have hpole : (f - fun w : ℂ => A_res / (w - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    let g_reg : ℂ → ℂ := fun w =>
      entireJetHeathBrownReg Z K (s_ω + w) * W_X w + dslope W_X p w
    have hWX_ana : ∀ w : ℂ, AnalyticAt ℂ W_X w :=
      fun w => (hWX_diff.differentiableOn.analyticOnNhd isOpen_univ) w (Set.mem_univ w)
    have hg_cont : ContinuousAt g_reg p :=
      (((hReg_diff.comp (differentiable_id.const_add s_ω)).continuous.mul
          hWX_diff.continuous).continuousAt).add
        ((_root_.RHTower.analyticAt_dslope_of_analyticAt (hWX_ana p) (hWX_ana p)).continuousAt)
    have hg_bigO : g_reg =O[𝓝 p] (1 : ℂ → ℂ) := hg_cont.norm.isBoundedUnder_le.isBigO_one ℝ
    refine (hg_bigO.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw_ne : w ≠ p := hw
    have hsub_ne : w - p ≠ 0 := sub_ne_zero.mpr hw_ne
    dsimp only [Pi.sub_apply, g_reg]
    rw [hf_decomp hw_ne, hA_eq]
    have hdsl : dslope W_X p w = (W_X w - W_X p) / (w - p) := by
      rw [dslope_of_ne _ hw_ne, slope_def_field]
    rw [hdsl]
    field_simp [hsub_ne] <;> ring
  obtain ⟨C_H, A_H, hCH_pos, hCH_bd⟩ := exists_norm_jetClearedHeathBrownSeries_any_strip_le hZ1 K c
  obtain ⟨C_Φ, hCΦ_pos, hCΦ_bd⟩ :=
    exists_norm_smoothDyadicMellinSymbol_any_strip_le (A_H + 2) hcLR
  set M_Xpow : ℝ := (X : ℝ) ^ c_R + (X : ℝ) ^ c_L + 1
  have hMX_le : ∀ x ∈ Set.Icc c_L c_R, (X : ℝ) ^ x ≤ M_Xpow := fun x hx =>
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX1) hx.2).trans
      (by dsimp only [M_Xpow]; linarith [Real.rpow_pos_of_pos hX_pos c_L])
  have hf_high : ∀ x ∈ Set.Icc c_L c_R, ∀ y : ℝ, |ω| + 2 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ) / (1 + |y|) ^ 2 := by
    intro x hx y hy
    set z : ℂ := s_ω + ((x : ℂ) + (y : ℂ) * Complex.I)
    have hz_re : z.re = 2 * σ + x := by simp [z, s_ω]
    have hz_im : z.im = y - ω := by simp [z, s_ω]; ring
    have hz_lo : c ≤ z.re := by rw [hz_re]; dsimp only [c_L] at hx; linarith [hx.1]
    have hz_hi : z.re ≤ 2 := by rw [hz_re]; dsimp only [c_R] at hx; linarith [hx.2]
    have hzim2 : 2 ≤ |z.im| := by
      rw [hz_im]; have := abs_sub_abs_le_abs_sub y ω; linarith
    have hgrow : (2 + |z.im|) ^ A_H ≤ (2 + |ω|) ^ A_H * (1 + |y|) ^ A_H := by
      rw [hz_im, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ A_H
      have h1 := abs_sub y ω
      nlinarith [abs_nonneg y, abs_nonneg ω]
    have hH := (hCH_bd z hz_lo hz_hi hzim2).trans (mul_le_mul_of_nonneg_left hgrow hCH_pos.le)
    have hW : ‖W_X ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M_Xpow * (C_Φ / (1 + |y|) ^ (A_H + 2)) := by
      dsimp only [W_X]
      rw [norm_mul, ← Complex.ofReal_natCast X, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre_x : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      rw [hre_x]
      exact mul_le_mul (hMX_le x hx) (hCΦ_bd x hx y) (norm_nonneg _)
        (by dsimp only [M_Xpow]; positivity)
    dsimp only [f]; rw [norm_mul]
    calc ‖jetClearedHeathBrownSeries Z K z‖ * ‖W_X ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C_H * ((2 + |ω|) ^ A_H * (1 + |y|) ^ A_H)) *
            (M_Xpow * (C_Φ / (1 + |y|) ^ (A_H + 2))) :=
          mul_le_mul hH hW (norm_nonneg _) (by positivity)
      _ = (C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ) *
            ((1 + |y|) ^ A_H / (1 + |y|) ^ (A_H + 2)) := by ring
      _ = (C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ) / (1 + |y|) ^ 2 := by
          rw [pow_add (1 + |y|) A_H 2]
          have hpos : (0 : ℝ) < (1 + |y|) ^ A_H := by positivity
          field_simp [hpos.ne']
  have hhoriz : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      Tendsto (fun T : ℝ => ∫ x in c_L..c_R, f ((x : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro ε hε
    set K_top : ℝ := C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ
    have hM0 : Tendsto (fun T : ℝ => K_top * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul K_top
    refine GaloisForLFunctions.HTGeometry.tendsto_intervalIntegral_of_tendsto_bound
      (G := f) (hgt := fun T => ε * T) ?_ hM0
    filter_upwards [eventually_ge_atTop (|ω| + 2)] with T hT x hx
    rw [Set.uIoc_of_le hcLR] at hx
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
    have habs : |ε * T| = T := by rcases hε with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have h := hf_high x ⟨hx.1.le, hx.2⟩ (ε * T) (by rw [habs]; exact hT)
    rw [habs] at h
    have hK_nn : 0 ≤ K_top := by dsimp only [K_top, M_Xpow]; positivity
    exact h.trans ((div_le_div_of_nonneg_left hK_nn hT_pos (by nlinarith)).trans_eq
      (div_eq_mul_inv _ _))
  have hbot : Tendsto (fun y : ℝ => ∫ x in c_L..c_R, f ((x : ℂ) + (y : ℂ) * Complex.I))
      atBot (𝓝 0) := by
    have h := (hhoriz (-1) (Or.inr rfl)).comp tendsto_neg_atBot_atTop
    refine h.congr fun y => ?_
    dsimp only [Function.comp_apply]; congr 1; funext x; congr 1; push_cast; ring
  have htop : Tendsto (fun y : ℝ => ∫ x in c_L..c_R, f ((x : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    simpa only [one_mul] using hhoriz 1 (Or.inl rfl)
  have hint_edge : ∀ x : ℝ, x ∈ Set.Icc c_L c_R → x ≠ p.re →
      Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x hx hne_re
    have hne_p : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ p := by
      intro y heq; apply hne_re; have := congrArg Complex.re heq; simpa using this
    have hcont : Continuous (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) := by
      have hrw : (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ =>
            (entireJetHeathBrownReg Z K (s_ω + ((x : ℂ) + (y : ℂ) * Complex.I)) +
              1 / (((x : ℂ) + (y : ℂ) * Complex.I) - p)) *
              W_X ((x : ℂ) + (y : ℂ) * Complex.I) := by
        funext y; exact hf_decomp (hne_p y)
      rw [hrw]
      refine ((hReg_diff.continuous.comp (by fun_prop)).add ?_).mul
        (hWX_diff.continuous.comp (by fun_prop))
      exact continuous_const.div (by fun_prop) fun y => sub_ne_zero.mpr (hne_p y)
    obtain ⟨B_mid, hB_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-(|ω| + 2)) (|ω| + 2)) hcont.continuousOn
    set K_dom : ℝ := max (|B_mid| * (1 + (|ω| + 2) ^ 2))
      (C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ)
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K_dom)
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rcases le_or_gt |y| (|ω| + 2) with hlow | hhi
    · have hy_icc : y ∈ Set.Icc (-(|ω| + 2)) (|ω| + 2) := abs_le.mp hlow
      have hb := hB_mid y hy_icc
      have hB_nn : 0 ≤ |B_mid| := abs_nonneg B_mid
      have hy_sq : 1 + y ^ 2 ≤ 1 + (|ω| + 2) ^ 2 := by
        have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        nlinarith [pow_le_pow_left₀ (abs_nonneg y) hlow 2]
      calc ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ |B_mid| := hb.trans (le_abs_self B_mid)
        _ = (|B_mid| * (1 + y ^ 2)) * (1 + y ^ 2)⁻¹ := by
            field_simp [(by positivity : (0 : ℝ) < 1 + y ^ 2).ne']
        _ ≤ (|B_mid| * (1 + (|ω| + 2) ^ 2)) * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_sq hB_nn) (by positivity)
        _ ≤ K_dom * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have h1 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by
        have : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        nlinarith only [this, abs_nonneg y]
      calc ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (C_H * (2 + |ω|) ^ A_H * M_Xpow * C_Φ) / (1 + |y|) ^ 2 :=
            hf_high x hx y hhi.le
        _ ≤ K_dom / (1 + |y|) ^ 2 :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ K_dom / (1 + y ^ 2) :=
            div_le_div_of_nonneg_left (le_trans (by positivity) (le_max_left _ _))
              (by positivity) h1
        _ = K_dom * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hshift_pole := GaloisForLFunctions.HTGeometry.verticalIntegral'_sub_of_simple_pole
    hc_lt_p hp_lt_c hf_holo hpole hbot htop
    (hint_edge c_L ⟨le_rfl, hcLR⟩ hc_lt_p.ne)
    (hint_edge c_R ⟨hcLR, le_rfl⟩ hp_lt_c.ne')
  have hvi_norm : ∀ x : ℝ,
      VerticalIntegral' f x =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, f ((x : ℂ) + (y : ℂ) * Complex.I) := by
    intro x
    unfold VerticalIntegral' VerticalIntegral
    rw [smul_smul]
    have hI : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
    rw [hI, smul_eq_mul]
  have hright_eval :
      VerticalIntegral' f c_R = smoothedOrderKTypeIMode Z K s_ω X := by
    rw [hvi_norm c_R]
    let a_coeff : ℕ → ℂ := fun n =>
      if n = 0 then 0 else ((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ) * (n : ℂ) ^ (-s_ω)
    have hsum_2 : Summable (fun n : ℕ => ‖a_coeff n‖ * (n : ℝ) ^ (-c_R)) := by
      have hre2 : 1 < (2 : ℂ).re := by norm_num
      have hls := (lseries_jetClearedHeathBrownCoeff_eq hZ1 K (z := (2 : ℂ)) hre2).1
      refine hls.norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [a_coeff, LSeries.term_def]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        simp only [a_coeff, if_neg hn0, LSeries.term_def, norm_mul, norm_div,
          ← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre_s : (-s_ω).re = -2 * σ := by simp [s_ω]
        rw [hre_s, Complex.two_re, ← Real.rpow_neg hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]
        congr 2; dsimp only [c_R]; ring
    let F_term : ℕ → ℝ → ℂ := fun n y =>
      a_coeff n *
        ((X : ℂ) ^ ((c_R : ℂ) + (y : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I) *
          (n : ℂ) ^ (-((c_R : ℂ) + (y : ℂ) * Complex.I)))
    have hW_int : Integrable (fun y : ℝ =>
        smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)) :=
      integrable_smoothDyadicMellinSymbol_any_line c_R
    have hF_int : ∀ n : ℕ, Integrable (F_term n) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F_term, a_coeff]
      · have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hcont_F : Continuous (F_term n) := by
          dsimp only [F_term]
          refine continuous_const.mul (((Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)).mul
            (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp
              (by fun_prop))).mul (Continuous.const_cpow (by fun_prop) (Or.inl hnc_ne)))
        refine Integrable.mono'
          (hW_int.norm.const_mul (‖a_coeff n‖ * (X : ℝ) ^ c_R * (n : ℝ) ^ (-c_R)))
          hcont_F.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        dsimp only [F_term]
        rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast X,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, ← Complex.ofReal_natCast n,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hr1 : ((c_R : ℂ) + (y : ℂ) * Complex.I).re = c_R := by simp
        have hr2 : (-((c_R : ℂ) + (y : ℂ) * Complex.I)).re = -c_R := by simp
        rw [hr1, hr2]; ring_nf; exact le_rfl
    set V_R : ℝ := ∫ y : ℝ, ‖smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)‖
    have hsum_int_norm : Summable (fun n : ℕ => ∫ y : ℝ, ‖F_term n y‖) := by
      refine Summable.of_nonneg_of_le
        (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_)
        ((hsum_2.mul_right ((X : ℝ) ^ c_R)).mul_right V_R)
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F_term, a_coeff]
        exact mul_nonneg (by positivity)
          (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have heq : ∀ y : ℝ,
            ‖F_term n y‖ =
              (‖a_coeff n‖ * (n : ℝ) ^ (-c_R) * (X : ℝ) ^ c_R) *
                ‖smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)‖ := by
          intro y; dsimp only [F_term]
          rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast X,
            ← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hr1 : ((c_R : ℂ) + (y : ℂ) * Complex.I).re = c_R := by simp
          have hr2 : (-((c_R : ℂ) + (y : ℂ) * Complex.I)).re = -c_R := by simp
          rw [hr1, hr2]; ring
        rw [integral_congr_ae (Eventually.of_forall heq), integral_const_mul]
        exact le_of_eq (by dsimp only [V_R]; ring)
    have hHS := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_int_norm
    have hpt_f : ∀ y : ℝ, (∑' n : ℕ, F_term n y) = f ((c_R : ℂ) + (y : ℂ) * Complex.I) := by
      intro y
      set z_y : ℂ := s_ω + ((c_R : ℂ) + (y : ℂ) * Complex.I)
      have hzy_re : 1 < z_y.re := by simp [z_y, s_ω, c_R]
      rw [← (lseries_jetClearedHeathBrownCoeff_eq hZ1 K hzy_re).2]
      dsimp only [f, W_X, z_y, LSeries]
      rw [← tsum_mul_right]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F_term, a_coeff, LSeries.term_def]
      · have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        simp only [F_term, a_coeff, if_neg hn0, LSeries.term_def]
        have hpow_join :
            (n : ℂ) ^ (-s_ω) * (n : ℂ) ^ (-((c_R : ℂ) + (y : ℂ) * Complex.I)) =
              1 / (n : ℂ) ^ (s_ω + ((c_R : ℂ) + (y : ℂ) * Complex.I)) := by
          rw [← Complex.cpow_add _ _ hnc_ne,
            show -s_ω + -((c_R : ℂ) + (y : ℂ) * Complex.I) =
              -(s_ω + ((c_R : ℂ) + (y : ℂ) * Complex.I)) by ring,
            Complex.cpow_neg, one_div]
        calc (((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ) * (n : ℂ) ^ (-s_ω)) *
                ((X : ℂ) ^ ((c_R : ℂ) + (y : ℂ) * Complex.I) *
                  smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I) *
                  (n : ℂ) ^ (-((c_R : ℂ) + (y : ℂ) * Complex.I)))
            = ((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ) *
                ((n : ℂ) ^ (-s_ω) * (n : ℂ) ^ (-((c_R : ℂ) + (y : ℂ) * Complex.I))) *
                ((X : ℂ) ^ ((c_R : ℂ) + (y : ℂ) * Complex.I) *
                  smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)) := by ring
          _ = (((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ) /
                (n : ℂ) ^ (s_ω + ((c_R : ℂ) + (y : ℂ) * Complex.I))) *
                ((X : ℂ) ^ ((c_R : ℂ) + (y : ℂ) * Complex.I) *
                  smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)) := by
              rw [hpow_join, div_eq_mul_one_div]
    rw [← integral_congr_ae (Eventually.of_forall hpt_f), ← hHS.tsum_eq, ← tsum_mul_left]
    unfold smoothedOrderKTypeIMode
    rw [tsum_eq_sum (s := Finset.Icc X (3 * X))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := le_trans hX1 hn_lo
      have hn0 : n ≠ 0 := by omega
      dsimp only [F_term, a_coeff]
      rw [if_neg hn0, integral_const_mul, ← mul_assoc,
        mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc,
        ← smoothDyadicWindow_eq_mellin_integral_any_line hn1 hX1 c_R]
      ring
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [F_term, a_coeff]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        dsimp only [F_term, a_coeff]
        rw [if_neg hn0, integral_const_mul, ← mul_assoc,
          mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc,
          ← smoothDyadicWindow_eq_mellin_integral_any_line hn1 hX1 c_R]
        obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
        have hw0 : smoothDyadicWindow ((n : ℝ) / (X : ℝ)) = 0 := by
          by_cases hlt : n < X
          · exact hle1 _ ((div_le_one hX_pos).mpr (Nat.cast_le.mpr hlt.le))
          · have hgt : 3 * X < n := by
              by_contra hle
              exact hn (Finset.mem_Icc.mpr ⟨not_lt.mp hlt, not_lt.mp hle⟩)
            exact hge3 _ ((le_div_iff₀ hX_pos).mpr (by exact_mod_cast hgt.le))
        rw [hw0, Complex.ofReal_zero, mul_zero]
  have hleft_eval :
      VerticalIntegral' f c_L =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ,
            jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
              (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
              smoothDyadicMellinSymbol
                (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) := by
    rw [hvi_norm c_L]
    congr 1
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ => f ((c_L : ℂ) + (y : ℂ) * Complex.I)) ω]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [f, W_X, c_L, s_ω]
    have h1 :
        (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
            (((c - 2 * σ : ℝ) : ℂ) + (((t + ω : ℝ) : ℂ)) * Complex.I) =
          (c : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, mul_assoc]
  rw [hright_eval, hleft_eval] at hshift_pole
  dsimp only [A_res] at hshift_pole
  linear_combination hshift_pole

/-- Uniform quadratic vertical decay of `smoothDyadicMellinSymbol (x + i u)` across the entire
left half-plane `x ≤ x₀`: because `smoothDyadicWindow` is supported on `[1, 3]`, `y^{x + 1}` stays
uniformly bounded as `x → -∞`. -/
private lemma exists_norm_smoothDyadicMellinSymbol_leftHalfPlane_le (x₀ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {x : ℝ}, x ≤ x₀ → ∀ u : ℝ,
      ‖smoothDyadicMellinSymbol ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C₀ / (1 + u ^ 2) := by
  obtain ⟨hw_cd, hle1, hge3, hw_bds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hcd2 : Continuous (iteratedDeriv 2 smoothDyadicWindow) :=
    (GaloisForLFunctions.HTGeometry.contDiff_top_iteratedDeriv hw_cd 2).continuous
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 3) hw_cd.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 : ℝ) 3) hcd2.continuousOn
  set M₀ : ℝ := 2 * (|B₀| + 1) * ((3 : ℝ) ^ (max 0 (x₀ - 1)) + 1)
  set M₂ : ℝ := 2 * (|B₂| + 1) * ((3 : ℝ) ^ (max 0 (x₀ + 1)) + 1)
  set C₀ : ℝ := 4 * (M₀ + M₂) + 1
  refine ⟨C₀, by dsimp only [C₀, M₀, M₂]; positivity, fun {x} hx u => ?_⟩
  have hy_pow_le : ∀ {y : ℝ}, y ∈ Set.Icc (1 : ℝ) 3 → ∀ {e e₀ : ℝ}, e ≤ e₀ →
      y ^ e ≤ (3 : ℝ) ^ (max 0 e₀) + 1 := by
    intro y hy e e₀ he
    have hy1 : 1 ≤ y := hy.1
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    calc y ^ e ≤ y ^ (max 0 e₀) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (he.trans (le_max_right 0 e₀))
      _ ≤ (3 : ℝ) ^ (max 0 e₀) :=
          Real.rpow_le_rpow hy0.le hy.2 (le_max_left 0 e₀)
      _ ≤ (3 : ℝ) ^ (max 0 e₀) + 1 := by linarith
  rcases le_or_gt |u| 1 with hu1 | hu1
  · -- `|u| ≤ 1`: direct bound on `∫ y in 1..3, w₀(y) y^{x - 1 + i u}`:
    unfold smoothDyadicMellinSymbol
    have hcont : ContinuousOn
        (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) *
          (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) - 1)) (Set.Icc 1 3) := by
      refine (Complex.continuous_ofReal.comp hw_cd.continuous).continuousOn.mul ?_
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
        Or.inl (by simp; linarith [hy.1])
    have hbd : ∀ y ∈ Set.Ioc (1 : ℝ) 3,
        ‖((smoothDyadicWindow y : ℝ) : ℂ) *
          (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤
          (|B₀| + 1) * ((3 : ℝ) ^ (max 0 (x₀ - 1)) + 1) := by
      intro y hy
      have hy_icc : y ∈ Set.Icc (1 : ℝ) 3 := ⟨hy.1.le, hy.2⟩
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_icc.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((x : ℂ) + (u : ℂ) * Complex.I) - 1).re = x - 1 := by simp
      rw [hre]
      have hw_le : ‖((smoothDyadicWindow y : ℝ) : ℂ)‖ ≤ |B₀| + 1 := by
        rw [Complex.norm_real]
        exact (hB₀ y hy_icc).trans (by linarith [le_abs_self B₀])
      exact mul_le_mul hw_le (hy_pow_le hy_icc (by linarith)) (by positivity) (by positivity)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 3)
      (C := (|B₀| + 1) * ((3 : ℝ) ^ (max 0 (x₀ - 1)) + 1)) (fun y hy => by
        rw [Set.uIoc_of_le (by norm_num)] at hy; exact hbd y hy)
    have hlen : |(3 : ℝ) - 1| = 2 := by norm_num
    rw [hlen] at hint_le
    have hM0_le : ‖∫ y in (1 : ℝ)..3,
        ((smoothDyadicWindow y : ℝ) : ℂ) *
          (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) - 1)‖ ≤ M₀ := by
      dsimp only [M₀]; linarith
    have hu_sq : 1 + u ^ 2 ≤ 2 := by
      have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu1 2]
    calc ‖∫ y in (1 : ℝ)..3,
            ((smoothDyadicWindow y : ℝ) : ℂ) *
              (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) - 1)‖
        ≤ M₀ := hM0_le
      _ ≤ (2 * M₀) / 2 := by linarith
      _ ≤ C₀ / 2 := div_le_div_of_nonneg_right (by dsimp only [C₀, M₀, M₂]; positivity) (by norm_num)
      _ ≤ C₀ / (1 + u ^ 2) :=
          div_le_div_of_nonneg_left (by dsimp only [C₀, M₀, M₂]; positivity) (by positivity) hu_sq
  · -- `|u| > 1`: `j = 2` integration by parts on `[1 / 2, 4]`, supported on `[1, 3]`:
    have him_ne : ((x : ℂ) + (u : ℂ) * Complex.I).im ≠ 0 := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact fun h0 => by rw [h0, abs_zero] at hu1; linarith
    rw [smoothDyadicMellinSymbol_byParts_iterate_of_im_ne_zero him_ne 2]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have hprod_ge : u ^ 2 ≤ ‖∏ i ∈ Finset.range 2, (((x : ℂ) + (u : ℂ) * Complex.I) + (i : ℂ))‖ := by
      rw [Finset.prod_range_succ, Finset.prod_range_one, norm_mul]
      have h0 : |u| ≤ ‖((x : ℂ) + (u : ℂ) * Complex.I) + ((0 : ℕ) : ℂ)‖ := by
        have := Complex.abs_im_le_norm (((x : ℂ) + (u : ℂ) * Complex.I) + ((0 : ℕ) : ℂ))
        simpa using this
      have h1 : |u| ≤ ‖((x : ℂ) + (u : ℂ) * Complex.I) + ((1 : ℕ) : ℂ)‖ := by
        have := Complex.abs_im_le_norm (((x : ℂ) + (u : ℂ) * Complex.I) + ((1 : ℕ) : ℂ))
        simpa using this
      calc u ^ 2 = |u| * |u| := by rw [← sq_abs, sq]
        _ ≤ _ := mul_le_mul h0 h1 (abs_nonneg u) (norm_nonneg _)
    -- Restrict `[1 / 2, 4]` to `[1, 3]` where `iteratedDeriv 2 smoothDyadicWindow` is supported:
    have hg_cont : ContinuousOn
        (fun y : ℝ => ((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
          (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1))
        (Set.Icc (1 / 2 : ℝ) 4) := by
      refine (Complex.continuous_ofReal.comp hcd2).continuousOn.mul ?_
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
        Or.inl (by simp; linarith [hy.1])
    have hi_a := (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc
      (b := 1) (by norm_num)
    have hi_b := (hg_cont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc
      (a := 1) (b := 3) (by norm_num)
    have hi_c := (hg_cont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc
      (a := 3) (by norm_num)
    have hvan1 : ∀ y : ℝ, y < 1 → iteratedDeriv 2 smoothDyadicWindow y = 0 := fun y hy => by
      have heq : smoothDyadicWindow =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hy] with z hz using hle1 z hz.le
      rw [heq.iteratedDeriv_eq 2, iteratedDeriv_const]; rfl
    have hvan3 : ∀ y : ℝ, 3 < y → iteratedDeriv 2 smoothDyadicWindow y = 0 := fun y hy => by
      have heq : smoothDyadicWindow =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hy] with z hz using hge3 z hz.le
      rw [heq.iteratedDeriv_eq 2, iteratedDeriv_const]; rfl
    have hleft0 :
        (∫ y in (1 / 2 : ℝ)..1,
          ((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1)) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with y hy hy_mem
      have hlt1 : y < 1 := lt_of_le_of_ne hy_mem.2 hy
      rw [hvan1 y hlt1, Complex.ofReal_zero, zero_mul]
    have hright0 :
        (∫ y in (3 : ℝ)..4,
          ((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1)) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards with y hy_mem
      rw [hvan3 y hy_mem.1, Complex.ofReal_zero, zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_a.trans hi_b) hi_c,
      ← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
      hleft0, hright0, zero_add, add_zero]
    have hbd2 : ∀ y ∈ Set.Ioc (1 : ℝ) 3,
        ‖((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
          (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1)‖ ≤
          (|B₂| + 1) * ((3 : ℝ) ^ (max 0 (x₀ + 1)) + 1) := by
      intro y hy
      have hy_icc : y ∈ Set.Icc (1 : ℝ) 3 := ⟨hy.1.le, hy.2⟩
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_icc.1
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1).re = x + 1 := by
        simp; ring
      rw [hre]
      have hw_le : ‖((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ)‖ ≤ |B₂| + 1 := by
        rw [Complex.norm_real]
        exact (hB₂ y hy_icc).trans (by linarith [le_abs_self B₂])
      exact mul_le_mul hw_le (hy_pow_le hy_icc (by linarith)) (by positivity) (by positivity)
    have hint2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 3)
      (C := (|B₂| + 1) * ((3 : ℝ) ^ (max 0 (x₀ + 1)) + 1)) (fun y hy => by
        rw [Set.uIoc_of_le (by norm_num)] at hy; exact hbd2 y hy)
    have hlen : |(3 : ℝ) - 1| = 2 := by norm_num
    rw [hlen] at hint2
    have hM2_le :
        ‖∫ y in (1 : ℝ)..3,
          ((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1)‖ ≤ M₂ := by
      dsimp only [M₂]; linarith
    have hu2_pos : 0 < u ^ 2 := by
      have : 1 < |u| ^ 2 := pow_lt_pow_left₀ hu1 zero_le_one two_ne_zero
      rw [sq_abs] at this; linarith
    have h1u_le : 1 + u ^ 2 ≤ 2 * u ^ 2 := by
      have : 1 < |u| ^ 2 := pow_lt_pow_left₀ hu1 zero_le_one two_ne_zero
      rw [sq_abs] at this; linarith
    calc (1 / ‖∏ i ∈ Finset.range 2, (((x : ℂ) + (u : ℂ) * Complex.I) + (i : ℂ))‖) *
            ‖∫ y in (1 : ℝ)..3,
              ((iteratedDeriv 2 smoothDyadicWindow y : ℝ) : ℂ) *
                (y : ℂ) ^ (((x : ℂ) + (u : ℂ) * Complex.I) + (2 : ℂ) - 1)‖
        ≤ (1 / u ^ 2) * M₂ :=
          mul_le_mul (one_div_le_one_div_of_le hu2_pos hprod_ge) hM2_le
            (norm_nonneg _) (by positivity)
      _ = (2 * M₂) / (2 * u ^ 2) := by field_simp [hu2_pos.ne'] <;> ring
      _ ≤ C₀ / (2 * u ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp only [C₀, M₀, M₂]; positivity) (by positivity)
      _ ≤ C₀ / (1 + u ^ 2) :=
          div_le_div_of_nonneg_left (by dsimp only [C₀, M₀, M₂]; positivity) (by positivity) h1u_le

/-- **Theorem 1b-ii (Identical Vanishing of the Principal-Pole Line Integral Across Every `c < 1`
and Equivalence with `entireJetHeathBrownReg`):**
for all `σ, ω ∈ ℝ`, every `c < 1`, and every integer `X ≥ 2`,
1. `∫ t : ℝ, (1 / ((c + i t) - 1)) * X^{c - 2σ + i(t + ω)} * smoothDyadicMellinSymbol (c - 2σ + i(t + ω)) = 0`;
2. for all `Z, K ≥ 1`, `smoothedOrderKTypeIMode Z K (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X`
   equals `(1 / (2π)) ∫ t : ℝ, entireJetHeathBrownReg Z K (c + i t) * X^{c - 2σ + i(t + ω)} * smoothDyadicMellinSymbol (c - 2σ + i(t + ω))`. -/
theorem integral_principalPole_smoothDyadicMellinSymbol_eq_zero_of_lt_one
    (σ ω : ℝ) {c : ℝ} (hc1 : c < 1) {X : ℕ} (hX2 : 2 ≤ X) :
    let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    (∫ t : ℝ,
      (1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
        smoothDyadicMellinSymbol
          (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) = 0 ∧
    (∀ {Z K : ℕ}, 1 ≤ Z → 1 ≤ K →
      smoothedOrderKTypeIMode Z K s_ω X - smoothedDyadicSmoothMode s_ω X =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ,
            entireJetHeathBrownReg Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
              (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
              smoothDyadicMellinSymbol
                (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) := by
  intro s_ω
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast hX2
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set x₀ : ℝ := c - 2 * σ
  have hgap_pos : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨C₀, hC₀_pos, hΦ_left⟩ := exists_norm_smoothDyadicMellinSymbol_leftHalfPlane_le x₀
  let G : ℂ → ℂ := fun w =>
    (1 / ((s_ω + w) - 1)) * (X : ℂ) ^ w * smoothDyadicMellinSymbol w
  have hG_ne : ∀ {w : ℂ}, w.re ≤ x₀ → (s_ω + w) - 1 ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re, s_ω, x₀] at hre hw
    linarith
  have hG_gap : ∀ {w : ℂ}, w.re ≤ x₀ → 1 - c ≤ ‖(s_ω + w) - 1‖ := by
    intro w hw
    have h1 := Complex.abs_re_le_norm ((s_ω + w) - 1)
    have hre : ((s_ω + w) - 1).re = 2 * σ + w.re - 1 := by simp [s_ω]
    rw [hre] at h1
    have hneg : 1 - c ≤ -(2 * σ + w.re - 1) := by dsimp only [x₀] at hw; linarith
    exact hneg.trans ((le_abs.mpr (Or.inr le_rfl)).trans h1)
  have hG_bd : ∀ {x : ℝ}, x ≤ x₀ → ∀ u : ℝ,
      ‖G ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (C₀ / (1 - c)) * (X : ℝ) ^ x / (1 + u ^ 2) := by
    intro x hx u
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_div, norm_one, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : ((x : ℂ) + (u : ℂ) * Complex.I).re = x := by simp
    rw [hre]
    have hinv : 1 / ‖(s_ω + ((x : ℂ) + (u : ℂ) * Complex.I)) - 1‖ ≤ 1 / (1 - c) :=
      one_div_le_one_div_of_le hgap_pos (hG_gap (by simp [hx]))
    calc (1 / ‖(s_ω + ((x : ℂ) + (u : ℂ) * Complex.I)) - 1‖) * (X : ℝ) ^ x *
            ‖smoothDyadicMellinSymbol ((x : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ((1 / (1 - c)) * (X : ℝ) ^ x) * (C₀ / (1 + u ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hX_pos.le _))
            (hΦ_left hx u) (norm_nonneg _) (by positivity)
      _ = (C₀ / (1 - c)) * (X : ℝ) ^ x / (1 + u ^ 2) := by ring
  have hG_int : ∀ {x : ℝ}, x ≤ x₀ →
      Integrable (fun u : ℝ => G ((x : ℂ) + (u : ℂ) * Complex.I)) := by
    intro x hx
    have hcont : Continuous (fun u : ℝ => G ((x : ℂ) + (u : ℂ) * Complex.I)) := by
      dsimp only [G]
      refine ((continuous_const.div (by fun_prop) fun u => hG_ne (by simp [hx])).mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
        (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul ((C₀ / (1 - c)) * (X : ℝ) ^ x))
      hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simpa only [div_eq_mul_inv] using hG_bd hx u
  -- Shift `x₀` to `x₀ - R` for arbitrary `R > 0`:
  have hshift_R : ∀ R : ℝ, 0 < R →
      ‖∫ u : ℝ, G ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        ((C₀ / (1 - c)) * (∫ u : ℝ, (1 + u ^ 2)⁻¹) * (X : ℝ) ^ x₀) * (X : ℝ) ^ (-R) := by
    intro R hR
    have hxL : x₀ - R ≤ x₀ := by linarith
    have hdiff_strip : DifferentiableOn ℂ G
        (GaloisForLFunctions.HTGeometry.verticalStrip (x₀ - R) x₀) := by
      intro w hw
      have hw_re : w.re ≤ x₀ := hw.2
      dsimp only [G]
      exact (((differentiableAt_const 1 |>.div
          ((differentiableAt_id.const_add s_ω).sub_const 1) (hG_ne hw_re)).mul
        ((differentiable_id.const_cpow (Or.inl hXc_ne)) w)).mul
        (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1 w)).differentiableWithinAt
    have hhoriz_R : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        Tendsto (fun T : ℝ => ∫ x in (x₀ - R)..x₀, G ((x : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro ε hε
      set K_R : ℝ := (C₀ / (1 - c)) * (X : ℝ) ^ x₀
      have hM0 : Tendsto (fun T : ℝ => K_R * (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))
        simpa only [mul_zero] using h1.const_mul K_R
      refine GaloisForLFunctions.HTGeometry.tendsto_intervalIntegral_of_tendsto_bound
        (G := G) (hgt := fun T => ε * T) ?_ hM0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _ x hx
      rw [Set.uIoc_of_le hxL] at hx
      have hsq : (ε * T) ^ 2 = T ^ 2 := by rcases hε with rfl | rfl <;> ring
      have h1 := hG_bd hx.2 (ε * T)
      rw [hsq] at h1
      have hpow_le : (X : ℝ) ^ x ≤ (X : ℝ) ^ x₀ :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le hx.2
      calc ‖G ((x : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I)‖
          ≤ (C₀ / (1 - c)) * (X : ℝ) ^ x / (1 + T ^ 2) := h1
        _ ≤ K_R / (1 + T ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
        _ = K_R * (1 + T ^ 2)⁻¹ := div_eq_mul_inv _ _
    have heq_vert := GaloisForLFunctions.HTGeometry.integral_vertical_line_eq_of_horizontal_tendsto
      hxL hdiff_strip (hG_int hxL) (hG_int le_rfl)
      (by simpa only [neg_one_mul] using hhoriz_R (-1) (Or.inr rfl))
      (by simpa only [one_mul] using hhoriz_R 1 (Or.inl rfl))
    rw [heq_vert]
    calc ‖∫ u : ℝ, G (((x₀ - R : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ∫ u : ℝ, ‖G (((x₀ - R : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, ((C₀ / (1 - c)) * (X : ℝ) ^ (x₀ - R)) * (1 + u ^ 2)⁻¹ := by
          refine MeasureTheory.integral_mono (hG_int hxL).norm
            (integrable_inv_one_add_sq.const_mul _) fun u => ?_
          simpa only [div_eq_mul_inv] using hG_bd hxL u
      _ = ((C₀ / (1 - c)) * (∫ u : ℝ, (1 + u ^ 2)⁻¹) * (X : ℝ) ^ x₀) * (X : ℝ) ^ (-R) := by
          rw [MeasureTheory.integral_const_mul,
            show x₀ - R = x₀ + (-R) by ring, Real.rpow_add hX_pos]
          ring
  have hG0 : (∫ u : ℝ, G ((x₀ : ℂ) + (u : ℂ) * Complex.I)) = 0 := by
    apply norm_le_zero_iff.mp
    have hlim : Tendsto
        (fun R : ℝ => ((C₀ / (1 - c)) * (∫ u : ℝ, (1 + u ^ 2)⁻¹) * (X : ℝ) ^ x₀) * (X : ℝ) ^ (-R))
        atTop (𝓝 0) := by
      have hdec : Tendsto (fun R : ℝ => (X : ℝ) ^ (-R)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hX_gt1)
      simpa only [mul_zero] using hdec.const_mul
        ((C₀ / (1 - c)) * (∫ u : ℝ, (1 + u ^ 2)⁻¹) * (X : ℝ) ^ x₀)
    exact ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using
      hshift_R R hR)
  have hpole0 :
      (∫ t : ℝ,
        (1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1)) *
          (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol
            (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) = 0 := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun u : ℝ => G ((x₀ : ℂ) + (u : ℂ) * Complex.I)) ω] at hG0
    refine (MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)).trans hG0
    dsimp only [G, x₀, s_ω]
    have h1 :
        (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
            (((c - 2 * σ : ℝ) : ℂ) + (((t + ω : ℝ) : ℂ)) * Complex.I) =
          (c : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1]
  refine ⟨hpole0, fun {Z K} hZ1 hK1 => ?_⟩
  rw [smoothedOrderKTypeIMode_sub_smoothMode_eq_any_leftLine_integral σ ω hc1 hX1 hZ1 hK1]
  congr 1
  obtain ⟨_, hReg_diff, hReg_eq⟩ := analyticAt_entireJetHeathBrownReg_and_eq hZ1 hK1
  have hne1 : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h1; have hre := congrArg Complex.re h1; simp at hre; linarith
  have hpole_int : Integrable (fun t : ℝ =>
      (1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
        smoothDyadicMellinSymbol
          (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) := by
    have hi := (hG_int (le_rfl : x₀ ≤ x₀)).comp_add_right ω
    refine hi.congr (Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_apply, G, x₀, s_ω]
    have h1 :
        (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
            (((c - 2 * σ : ℝ) : ℂ) + (((t + ω : ℝ) : ℂ)) * Complex.I) =
          (c : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1]
  have hH_int : Integrable (fun t : ℝ =>
      jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
        smoothDyadicMellinSymbol
          (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) := by
    obtain ⟨C_H, A_H, hCH_pos, hCH_bd⟩ := exists_norm_jetClearedHeathBrownSeries_any_strip_le hZ1 K c
    obtain ⟨C_Φ, _, hCΦ_bd⟩ :=
      exists_norm_smoothDyadicMellinSymbol_any_strip_le (A_H + 2) (le_rfl : x₀ ≤ x₀)
    have hcont : Continuous (fun t : ℝ =>
        jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol
            (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) := by
      have hrw : (fun t : ℝ => jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => entireJetHeathBrownReg Z K ((c : ℂ) + (t : ℂ) * Complex.I) +
            1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1) := by
        funext t; exact eq_add_of_sub_eq (hReg_eq (hne1 t)).symm
      rw [show (fun t : ℝ =>
          jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ =>
            (entireJetHeathBrownReg Z K ((c : ℂ) + (t : ℂ) * Complex.I) +
              1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1)) *
            (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) by
          funext t; rw [← congrFun hrw t]]
      refine (((hReg_diff.continuous.comp (by fun_prop)).add
        (continuous_const.div (by fun_prop) fun t => sub_ne_zero.mpr (hne1 t))).mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
        (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
    obtain ⟨B_mid, hB_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-(|ω| + 2)) (|ω| + 2)) hcont.continuousOn
    set K_dom : ℝ := max (|B_mid| * (1 + (|ω| + 2) ^ 2))
      (C_H * (2 : ℝ) ^ A_H * (X : ℝ) ^ x₀ * C_Φ * (2 + |ω|) ^ (A_H + 2))
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K_dom)
      hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rcases le_or_gt |t| (|ω| + 2) with hlow | hhi
    · have ht_icc : t ∈ Set.Icc (-(|ω| + 2)) (|ω| + 2) := abs_le.mp hlow
      have hb := hB_mid t ht_icc
      have ht_sq : 1 + t ^ 2 ≤ 1 + (|ω| + 2) ^ 2 := by
        have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        nlinarith [pow_le_pow_left₀ (abs_nonneg t) hlow 2]
      calc _ ≤ |B_mid| := hb.trans (le_abs_self B_mid)
        _ = (|B_mid| * (1 + t ^ 2)) * (1 + t ^ 2)⁻¹ := by
            field_simp [(by positivity : (0 : ℝ) < 1 + t ^ 2).ne']
        _ ≤ (|B_mid| * (1 + (|ω| + 2) ^ 2)) * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_sq (abs_nonneg _))
              (by positivity)
        _ ≤ K_dom * (1 + t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have ht2 : 2 ≤ |t| := by linarith [abs_nonneg ω]
      have hH := hCH_bd ((c : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
        (by simpa using ht2)
      have hzim : (((c : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
      rw [hzim] at hH
      have hΦ := hCΦ_bd x₀ ⟨le_rfl, le_rfl⟩ (t + ω)
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre_x : (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I).re = x₀ := by
        simp [x₀]
      rw [hre_x]
      have h2t : 2 + |t| ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
      have h1t : 1 + |t| ≤ (2 + |ω|) * (1 + |t + ω|) := by
        have h1 := abs_sub (t + ω) ω
        rw [add_sub_cancel_right] at h1
        nlinarith [abs_nonneg (t + ω), abs_nonneg ω]
      have hpow_t : (2 + |t|) ^ A_H ≤
          (2 : ℝ) ^ A_H * (2 + |ω|) ^ A_H * (1 + |t + ω|) ^ A_H := by
        calc (2 + |t|) ^ A_H ≤ (2 * ((2 + |ω|) * (1 + |t + ω|))) ^ A_H :=
              pow_le_pow_left₀ (by positivity)
                (h2t.trans (mul_le_mul_of_nonneg_left h1t zero_le_two)) A_H
          _ = _ := by rw [mul_pow, mul_pow]; ring
      have hsq_le : 1 + t ^ 2 ≤ (2 + |ω|) ^ 2 * (1 + |t + ω|) ^ 2 := by
        have h2 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
          have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          nlinarith only [this, abs_nonneg t]
        exact h2.trans ((pow_le_pow_left₀ (by positivity) h1t 2).trans_eq (mul_pow _ _ 2))
      calc ‖jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I)‖ *
              (X : ℝ) ^ x₀ *
              ‖smoothDyadicMellinSymbol (((x₀ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)‖
          ≤ (C_H * ((2 : ℝ) ^ A_H * (2 + |ω|) ^ A_H * (1 + |t + ω|) ^ A_H)) *
              (X : ℝ) ^ x₀ * (C_Φ / (1 + |t + ω|) ^ (A_H + 2)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right
                (hH.trans (mul_le_mul_of_nonneg_left hpow_t hCH_pos.le))
                (Real.rpow_nonneg hX_pos.le _))
              hΦ (norm_nonneg _) (by positivity)
        _ = (C_H * (2 : ℝ) ^ A_H * (X : ℝ) ^ x₀ * C_Φ * (2 + |ω|) ^ (A_H + 2)) /
              ((2 + |ω|) ^ 2 * (1 + |t + ω|) ^ 2) := by
            rw [pow_add (1 + |t + ω|) A_H 2, pow_add (2 + |ω|) A_H 2]
            have hp1 : (0 : ℝ) < (1 + |t + ω|) ^ A_H := by positivity
            have hp2 : (0 : ℝ) < (2 + |ω|) ^ 2 := by positivity
            field_simp [hp1.ne', hp2.ne'] <;> ring
        _ ≤ (C_H * (2 : ℝ) ^ A_H * (X : ℝ) ^ x₀ * C_Φ * (2 + |ω|) ^ (A_H + 2)) /
              (1 + t ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
        _ ≤ K_dom / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = K_dom * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hdiff_eq :
      (∫ t : ℝ,
        entireJetHeathBrownReg Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol
            (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)) =
      (∫ t : ℝ,
        (jetClearedHeathBrownSeries Z K ((c : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) -
          (1 / (((c : ℂ) + (t : ℂ) * Complex.I) - 1)) *
            (X : ℂ) ^ (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((c - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I))) := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
    rw [hReg_eq (hne1 t)]
    ring
  rw [hdiff_eq, MeasureTheory.integral_sub hH_int hpole_int, hpole0, sub_zero]

/-- All-height polynomial bounds on `ζ(-A + i t)` and `ζ'(-A + i t)` along any negative vertical
line `Re z = -(A : ℝ)` (`A ≥ 1`). -/
private lemma exists_norm_zeta_and_deriv_negLine_le {A : ℕ} (hA1 : 1 ≤ A) :
    ∃ (C_z : ℝ) (N_z : ℕ), 0 < C_z ∧ 1 ≤ N_z ∧
      ∀ t : ℝ,
        ‖riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (2 + |t|) ^ N_z ∧
        ‖deriv riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (2 + |t|) ^ N_z := by
  set M_A : ℝ := (A : ℝ) + 1
  obtain ⟨C₁, N₁, hC₁0, hC₁⟩ := _root_.RHTower.exists_bound_norm_riemannZeta_strip M_A
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ := _root_.RHTower.exists_bound_norm_deriv_riemannZeta_strip M_A
  have hne1 : ∀ t : ℝ, ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h; have hre := congrArg Complex.re h
    have hA_pos : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA1
    simp at hre; linarith
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (hne1 t)).continuousAt.comp (by fun_prop)
  have hdζ_cont : Continuous
      (fun t : ℝ => deriv riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    let z_t : ℝ → ℂ := fun t => (-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hsub_ne : ∀ t : ℝ, z_t t - 1 ≠ 0 := fun t => sub_ne_zero.mpr (hne1 t)
    have hP_diff : Differentiable ℂ zetaDoublePoleNumerator :=
      fun z => (analyticAt_zetaDoublePoleNumerator_all z).differentiableAt
    have hzt_cont : Continuous z_t := by dsimp only [z_t]; fun_prop
    have hdζ_eq : (fun t : ℝ => deriv riemannZeta (z_t t)) =
        fun t : ℝ => -zetaDoublePoleNumerator (z_t t) / (z_t t - 1) ^ 2 := by
      funext t
      rw [zetaDoublePoleNumerator_one_and_ne.2 (hne1 t)]
      have h2 : (z_t t - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (hsub_ne t)
      field_simp [h2]
    rw [hdζ_eq]
    exact ((hP_diff.continuous.comp hzt_cont).neg).div
      ((hzt_cont.sub continuous_const).pow 2) fun t => pow_ne_zero 2 (hsub_ne t)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hζ_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hdζ_cont.continuousOn
  set N_z : ℕ := max 1 (max N₁ N₂)
  set C_z : ℝ := |B₁| + |B₂| + (C₁ + C₂ + 1) * (2 : ℝ) ^ N_z + 1
  refine ⟨C_z, N_z, by dsimp only [C_z]; positivity, le_max_left _ _, fun t => ?_⟩
  have hbase : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hpow_ge1 : (1 : ℝ) ≤ (2 + |t|) ^ N_z := one_le_pow₀ hbase
  rcases lt_or_ge |t| 2 with hlt | hge
  · have ht_icc : t ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have h1 : ‖riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |B₁| :=
      (hB₁ t ht_icc).trans (le_abs_self B₁)
    have h2 : ‖deriv riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |B₂| :=
      (hB₂ t ht_icc).trans (le_abs_self B₂)
    have hCz_1 : |B₁| ≤ C_z * (2 + |t|) ^ N_z := by
      calc |B₁| ≤ C_z * 1 := by dsimp only [C_z]; linarith [abs_nonneg B₂, show (0 : ℝ) ≤ (C₁ + C₂ + 1) * 2 ^ N_z by positivity]
        _ ≤ C_z * (2 + |t|) ^ N_z := mul_le_mul_of_nonneg_left hpow_ge1 (by dsimp only [C_z]; positivity)
    have hCz_2 : |B₂| ≤ C_z * (2 + |t|) ^ N_z := by
      calc |B₂| ≤ C_z * 1 := by dsimp only [C_z]; linarith [abs_nonneg B₁, show (0 : ℝ) ≤ (C₁ + C₂ + 1) * 2 ^ N_z by positivity]
        _ ≤ C_z * (2 + |t|) ^ N_z := mul_le_mul_of_nonneg_left hpow_ge1 (by dsimp only [C_z]; positivity)
    exact ⟨h1.trans hCz_1, h2.trans hCz_2⟩
  · have hre_abs : |-(A : ℝ)| ≤ M_A := by simp [M_A]
    have h1 := hC₁ (-(A : ℝ)) t hre_abs (by linarith)
    have h2 := hC₂ ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simpa using hre_abs)
      (by simpa using hge)
    have hzim : (((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im = t := by simp
    rw [hzim] at h2
    have hp1 : |t| ^ N₁ ≤ (2 + |t|) ^ N_z :=
      (pow_le_pow_left₀ (abs_nonneg t) (by linarith) N₁).trans
        (pow_le_pow_right₀ hbase ((le_max_left N₁ N₂).trans (le_max_right 1 _)))
    have hp2 : (2 * |t|) ^ N₂ ≤ (2 : ℝ) ^ N_z * (2 + |t|) ^ N_z := by
      calc (2 * |t|) ^ N₂ ≤ (2 * (2 + |t|)) ^ N₂ :=
            pow_le_pow_left₀ (by positivity) (by linarith) N₂
        _ = (2 : ℝ) ^ N₂ * (2 + |t|) ^ N₂ := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ N_z * (2 + |t|) ^ N_z :=
            mul_le_mul
              (pow_le_pow_right₀ one_le_two ((le_max_right N₁ N₂).trans (le_max_right 1 _)))
              (pow_le_pow_right₀ hbase ((le_max_right N₁ N₂).trans (le_max_right 1 _)))
              (by positivity) (by positivity)
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ N_z := one_le_pow₀ one_le_two
    refine ⟨?_, ?_⟩
    · calc ‖riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ C₁ * (2 + |t|) ^ N_z := h1.trans (mul_le_mul_of_nonneg_left hp1 hC₁0)
        _ ≤ ((C₁ + C₂ + 1) * (2 : ℝ) ^ N_z) * (2 + |t|) ^ N_z :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hC₁0, hC₂0, h2_ge1]) (by positivity)
        _ ≤ C_z * (2 + |t|) ^ N_z :=
            mul_le_mul_of_nonneg_right
              (by dsimp only [C_z]; linarith [abs_nonneg B₁, abs_nonneg B₂]) (by positivity)
    · calc ‖deriv riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ C₂ * ((2 : ℝ) ^ N_z * (2 + |t|) ^ N_z) := h2.trans (mul_le_mul_of_nonneg_left hp2 hC₂0)
        _ ≤ ((C₁ + C₂ + 1) * (2 : ℝ) ^ N_z) * (2 + |t|) ^ N_z := by
            have hnn : 0 ≤ (2 : ℝ) ^ N_z * (2 + |t|) ^ N_z := by positivity
            nlinarith only [hC₁0, hnn]
        _ ≤ C_z * (2 + |t|) ^ N_z :=
            mul_le_mul_of_nonneg_right
              (by dsimp only [C_z]; linarith [abs_nonneg B₁, abs_nonneg B₂]) (by positivity)

/-- **Theorem 1c-i (Unconditional All-Order `K`-Fold Voronoi Bound on `smoothedOrderKTypeIMode`):**
for every `A ≥ 1`, every `K ≥ 1`, and every `σ₀ ≤ σ₁` in `ℝ`, there exist `C_{A, K} > 0` and
`P_{A, K} ∈ ℕ` such that for all `X ≥ 1`, `Z ≥ 1`, `σ ∈ [σ₀, σ₁]`, and `ω ∈ ℝ`,
`‖smoothedOrderKTypeIMode Z K (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖ ≤ C_{A, K} (2 + |ω|)^{P_{A, K}} X^{-A - 2σ} Z^{K(A + 1)}`. -/
theorem exists_norm_smoothedOrderKTypeIMode_sub_smoothMode_voronoi_le
    {A K : ℕ} (hA1 : 1 ≤ A) (hK1 : 1 ≤ K)
    {σ₀ σ₁ : ℝ} (hσ : σ₀ ≤ σ₁) :
    ∃ (C_vor : ℝ) (P_vor : ℕ), 0 < C_vor ∧
      ∀ {X Z : ℕ}, 1 ≤ X → 1 ≤ Z →
        ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ ω : ℝ,
          let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
          ‖smoothedOrderKTypeIMode Z K s_ω X - smoothedDyadicSmoothMode s_ω X‖ ≤
            C_vor * (2 + |ω|) ^ P_vor *
              (X : ℝ) ^ (-(A : ℝ) - 2 * σ) * ((Z : ℝ) ^ (K * (A + 1))) := by
  obtain ⟨C_z, N_z, hCz_pos, _, hζ_neg⟩ := exists_norm_zeta_and_deriv_negLine_le hA1
  obtain ⟨C_BV, hCBV1, hprops⟩ := jetClearedDualFactor_properties
  set P_vor : ℕ := N_z + K * N_z
  have hc_strip : -(A : ℝ) - 2 * σ₁ ≤ -(A : ℝ) - 2 * σ₀ := by linarith
  obtain ⟨C_Φ, hCΦ_pos, hCΦ_bd⟩ :=
    exists_norm_smoothDyadicMellinSymbol_any_strip_le (P_vor + 2) hc_strip
  set B_F : ℝ := C_BV * ((32 : ℝ) ^ (A + 1))
  set B_H : ℝ := C_z * B_F * ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K * (2 : ℝ) ^ P_vor
  set I_sq : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun _ => by positivity
  set C_vor : ℝ := (B_H * C_Φ * (I_sq + 1)) / (2 * Real.pi) + 1
  refine ⟨C_vor, P_vor, by dsimp only [C_vor, B_H, B_F]; positivity,
    fun {X Z} hX1 hZ1 σ hσ_mem ω => ?_⟩
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
  have hcA_lt1 : -(A : ℝ) < 1 := by
    have : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA1
    linarith
  rw [smoothedOrderKTypeIMode_sub_smoothMode_eq_any_leftLine_integral σ ω hcA_lt1 hX1 hZ1 hK1,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- Bound `‖F_Z(-A + i t)‖ ≤ B_F * Z^{A + 1}`:
  have hFZ_le : ∀ t : ℝ,
      ‖jetClearedMoebiusDirichletPoly Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        B_F * (Z : ℝ) ^ (A + 1) := by
    intro t
    unfold jetClearedMoebiusDirichletPoly
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 (32 * Z),
            ‖((jetClearedMoebius Z d : ℝ) : ℂ) *
              (d : ℂ) ^ (-((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * Z), (C_BV * ((32 * (Z : ℝ)) ^ A)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
          have hre : (-((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = (A : ℝ) := by simp
          rw [hre, Real.rpow_natCast]
          have hpow : (d : ℝ) ^ A ≤ (32 * (Z : ℝ)) ^ A :=
            pow_le_pow_left₀ hd_pos.le (by exact_mod_cast hd_hi) A
          exact mul_le_mul ((hprops hZ1).1 d) hpow (by positivity) (by positivity)
      _ = ((Finset.Icc 1 (32 * Z)).card : ℝ) * (C_BV * ((32 * (Z : ℝ)) ^ A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * (Z : ℝ)) * (C_BV * ((32 * (Z : ℝ)) ^ A)) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          push_cast; exact le_rfl
      _ = B_F * (Z : ℝ) ^ (A + 1) := by
          dsimp only [B_F]
          rw [mul_pow, pow_succ (32 : ℝ) A, pow_succ (Z : ℝ) A]
          ring
  -- Pointwise bound on `jetClearedHeathBrownSeries Z K (-A + i t)`:
  have hHZ_le : ∀ t : ℝ,
      ‖jetClearedHeathBrownSeries Z K ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (C_z * B_F * ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K) *
          (2 + |t|) ^ P_vor * (Z : ℝ) ^ (K * (A + 1)) := by
    intro t
    obtain ⟨hζ_t, hdζ_t⟩ := hζ_neg t
    have hbase_t : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
    have hZA_ge1 : (1 : ℝ) ≤ (Z : ℝ) ^ (A + 1) := one_le_pow₀ hZ_ge1
    have hD_t :
        ‖jetClearedDefectDirichletSeries Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (1 + C_z * B_F) * (2 + |t|) ^ N_z * (Z : ℝ) ^ (A + 1) := by
      unfold jetClearedDefectDirichletSeries
      have htri := norm_sub_le (1 : ℂ)
        (riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          jetClearedMoebiusDirichletPoly Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      rw [norm_one, norm_mul] at htri
      have hmul :
          ‖riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖jetClearedMoebiusDirichletPoly Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_z * B_F * (2 + |t|) ^ N_z * (Z : ℝ) ^ (A + 1) := by
        calc _ ≤ (C_z * (2 + |t|) ^ N_z) * (B_F * (Z : ℝ) ^ (A + 1)) :=
              mul_le_mul hζ_t (hFZ_le t) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h1_le : (1 : ℝ) ≤ (2 + |t|) ^ N_z * (Z : ℝ) ^ (A + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase_t) hZA_ge1
      linarith
    unfold jetClearedHeathBrownSeries
    rw [norm_mul, norm_mul, norm_neg]
    have hsum_t :
        ‖∑ m ∈ Finset.range K,
          (jetClearedDefectDirichletSeries Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ m‖ ≤
          ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K *
            (2 + |t|) ^ (K * N_z) * (Z : ℝ) ^ ((K - 1) * (A + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ m ∈ Finset.range K,
              ‖(jetClearedDefectDirichletSeries Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ m‖)
          ≤ ∑ _m ∈ Finset.range K,
              ((1 + C_z * B_F) ^ K * (2 + |t|) ^ (K * N_z) *
                (Z : ℝ) ^ ((K - 1) * (A + 1))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m < K := Finset.mem_range.mp hm
            have hm_le1 : m ≤ K - 1 := by omega
            have hm_leK : m ≤ K := hm_lt.le
            rw [norm_pow]
            calc _ ≤ ((1 + C_z * B_F) * (2 + |t|) ^ N_z * (Z : ℝ) ^ (A + 1)) ^ m :=
                  pow_le_pow_left₀ (norm_nonneg _) hD_t m
              _ = (1 + C_z * B_F) ^ m * (2 + |t|) ^ (m * N_z) * (Z : ℝ) ^ (m * (A + 1)) := by
                  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm N_z m, mul_comm (A + 1) m]
              _ ≤ (1 + C_z * B_F) ^ K * (2 + |t|) ^ (K * N_z) *
                    (Z : ℝ) ^ ((K - 1) * (A + 1)) :=
                  mul_le_mul
                    (mul_le_mul
                      (pow_le_pow_right₀ (by dsimp only [B_F]; positivity) hm_leK)
                      (pow_le_pow_right₀ hbase_t (Nat.mul_le_mul_right N_z hm_leK))
                      (by positivity) (by positivity))
                    (pow_le_pow_right₀ hZ_ge1 (Nat.mul_le_mul_right (A + 1) hm_le1))
                    (by positivity) (by positivity)
        _ = (K : ℝ) * ((1 + C_z * B_F) ^ K * (2 + |t|) ^ (K * N_z) *
              (Z : ℝ) ^ ((K - 1) * (A + 1))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K *
              (2 + |t|) ^ (K * N_z) * (Z : ℝ) ^ ((K - 1) * (A + 1)) := by
            have : 0 ≤ (1 + C_z * B_F) ^ K * (2 + |t|) ^ (K * N_z) *
                (Z : ℝ) ^ ((K - 1) * (A + 1)) := by dsimp only [B_F]; positivity
            nlinarith only [this]
    have hZ_join : (Z : ℝ) ^ (A + 1) * (Z : ℝ) ^ ((K - 1) * (A + 1)) =
        (Z : ℝ) ^ (K * (A + 1)) := by
      rw [← pow_add]
      congr 1
      have : A + 1 + (K - 1) * (A + 1) = (1 + (K - 1)) * (A + 1) := by ring
      rw [this, show 1 + (K - 1) = K by omega]
    calc (‖deriv riemannZeta ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖jetClearedMoebiusDirichletPoly Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
            ‖∑ m ∈ Finset.range K,
              (jetClearedDefectDirichletSeries Z ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ m‖
        ≤ ((C_z * (2 + |t|) ^ N_z) * (B_F * (Z : ℝ) ^ (A + 1))) *
            (((K : ℝ) + 1) * (1 + C_z * B_F) ^ K *
              (2 + |t|) ^ (K * N_z) * (Z : ℝ) ^ ((K - 1) * (A + 1))) :=
          mul_le_mul
            (mul_le_mul hdζ_t (hFZ_le t) (norm_nonneg _) (by dsimp only [B_F]; positivity))
            hsum_t (norm_nonneg _) (by dsimp only [B_F]; positivity)
      _ = (C_z * B_F * ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K) *
            ((2 + |t|) ^ N_z * (2 + |t|) ^ (K * N_z)) *
            ((Z : ℝ) ^ (A + 1) * (Z : ℝ) ^ ((K - 1) * (A + 1))) := by ring
      _ = (C_z * B_F * ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K) *
            (2 + |t|) ^ P_vor * (Z : ℝ) ^ (K * (A + 1)) := by
          rw [← pow_add, hZ_join]
  -- Dominate the integrand by `M_dom * (1 + (t + ω)^2)⁻¹`:
  set x_σ : ℝ := -(A : ℝ) - 2 * σ
  have hx_mem : x_σ ∈ Set.Icc (-(A : ℝ) - 2 * σ₁) (-(A : ℝ) - 2 * σ₀) :=
    ⟨by dsimp only [x_σ]; linarith [hσ_mem.2], by dsimp only [x_σ]; linarith [hσ_mem.1]⟩
  let g_int : ℝ → ℂ := fun t =>
    jetClearedHeathBrownSeries Z K ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)
  set M_dom : ℝ :=
    B_H * C_Φ * (2 + |ω|) ^ P_vor * (X : ℝ) ^ x_σ * (Z : ℝ) ^ (K * (A + 1))
  have hpt_dom : ∀ t : ℝ, ‖g_int t‖ ≤ M_dom * (1 + (t + ω) ^ 2)⁻¹ := by
    intro t
    dsimp only [g_int]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre_x : (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I).re = x_σ := by simp
    rw [hre_x]
    have h2t : 2 + |t| ≤ 2 * (2 + |ω|) * (1 + |t + ω|) := by
      have h1 := abs_sub (t + ω) ω
      rw [add_sub_cancel_right] at h1
      nlinarith [abs_nonneg (t + ω), abs_nonneg ω]
    have hpow_t : (2 + |t|) ^ P_vor ≤
        (2 : ℝ) ^ P_vor * (2 + |ω|) ^ P_vor * (1 + |t + ω|) ^ P_vor := by
      calc (2 + |t|) ^ P_vor ≤ (2 * (2 + |ω|) * (1 + |t + ω|)) ^ P_vor :=
            pow_le_pow_left₀ (by positivity) h2t P_vor
        _ = _ := by rw [mul_pow, mul_pow]
    have hH_t :
        ‖jetClearedHeathBrownSeries Z K ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B_H * (2 + |ω|) ^ P_vor * (Z : ℝ) ^ (K * (A + 1)) * (1 + |t + ω|) ^ P_vor := by
      calc _ ≤ (C_z * B_F * ((K : ℝ) + 1) * (1 + C_z * B_F) ^ K) *
                ((2 : ℝ) ^ P_vor * (2 + |ω|) ^ P_vor * (1 + |t + ω|) ^ P_vor) *
                (Z : ℝ) ^ (K * (A + 1)) :=
            (hHZ_le t).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_t (by dsimp only [B_F]; positivity))
                (by positivity))
        _ = _ := by dsimp only [B_H]; ring
    have hΦ_t := hCΦ_bd x_σ hx_mem (t + ω)
    have hsq_u : 1 + (t + ω) ^ 2 ≤ (1 + |t + ω|) ^ 2 := by
      have : (t + ω) ^ 2 = |t + ω| ^ 2 := (sq_abs (t + ω)).symm
      nlinarith only [this, abs_nonneg (t + ω)]
    calc ‖jetClearedHeathBrownSeries Z K ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            (X : ℝ) ^ x_σ *
            ‖smoothDyadicMellinSymbol (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)‖
        ≤ (B_H * (2 + |ω|) ^ P_vor * (Z : ℝ) ^ (K * (A + 1)) * (1 + |t + ω|) ^ P_vor) *
            (X : ℝ) ^ x_σ * (C_Φ / (1 + |t + ω|) ^ (P_vor + 2)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hH_t (Real.rpow_nonneg hX_pos.le _))
            hΦ_t (norm_nonneg _) (by dsimp only [B_H, B_F]; positivity)
      _ = M_dom / (1 + |t + ω|) ^ 2 := by
          dsimp only [M_dom]
          rw [pow_add (1 + |t + ω|) P_vor 2]
          have hp : (0 : ℝ) < (1 + |t + ω|) ^ P_vor := by positivity
          field_simp [hp.ne'] <;> ring
      _ ≤ M_dom / (1 + (t + ω) ^ 2) :=
          div_le_div_of_nonneg_left (by dsimp only [M_dom, B_H, B_F]; positivity)
            (by positivity) hsq_u
      _ = M_dom * (1 + (t + ω) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hg_cont : Continuous g_int := by
    obtain ⟨_, hReg_diff, hReg_eq⟩ := analyticAt_entireJetHeathBrownReg_and_eq hZ1 hK1
    have hne1 : ∀ t : ℝ, ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro t h; have hre := congrArg Complex.re h
      have : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA1
      simp at hre; linarith
    have hrw : g_int = fun t : ℝ =>
        (entireJetHeathBrownReg Z K ((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          1 / (((-(A : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)) *
        (X : ℂ) ^ (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
        smoothDyadicMellinSymbol (((x_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) := by
      funext t; dsimp only [g_int]; rw [← eq_add_of_sub_eq (hReg_eq (hne1 t))]
    rw [hrw]
    refine (((hReg_diff.continuous.comp (by fun_prop)).add
      (continuous_const.div (by fun_prop) fun t => sub_ne_zero.mpr (hne1 t))).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
      (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
  have hdom_int : Integrable (fun t : ℝ => M_dom * (1 + (t + ω) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_add_right ω).const_mul M_dom
  have hg_int : Integrable g_int :=
    Integrable.mono' hdom_int hg_cont.aestronglyMeasurable (Eventually.of_forall hpt_dom)
  have hint_le : ‖∫ t : ℝ, g_int t‖ ≤ M_dom * I_sq := by
    calc ‖∫ t : ℝ, g_int t‖
        ≤ ∫ t : ℝ, ‖g_int t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, M_dom * (1 + (t + ω) ^ 2)⁻¹ :=
          MeasureTheory.integral_mono hg_int.norm hdom_int hpt_dom
      _ = M_dom * I_sq := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) ω]
  have hM_nn : 0 ≤ (2 + |ω|) ^ P_vor * (X : ℝ) ^ x_σ * (Z : ℝ) ^ (K * (A + 1)) := by positivity
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g_int t‖
      ≤ (1 / (2 * Real.pi)) * (M_dom * (I_sq + 1)) :=
        mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith)
            (by dsimp only [M_dom, B_H, B_F]; positivity)))
          (by positivity)
    _ = ((B_H * C_Φ * (I_sq + 1)) / (2 * Real.pi)) *
          ((2 + |ω|) ^ P_vor * (X : ℝ) ^ x_σ * (Z : ℝ) ^ (K * (A + 1))) := by
        dsimp only [M_dom]; ring
    _ ≤ C_vor * (2 + |ω|) ^ P_vor * (X : ℝ) ^ x_σ * (Z : ℝ) ^ (K * (A + 1)) := by
        dsimp only [C_vor]
        nlinarith only [hM_nn]

/-- Elementary sub-power logarithm bound `log(4 x) ≤ (2 + 1 / η) x^η` (`x ≥ 1`, `η > 0`). -/
private lemma log_four_mul_le_rpow {x η : ℝ} (hx1 : 1 ≤ x) (hη : 0 < η) :
    Real.log (4 * x) ≤ (2 + 1 / η) * x ^ η := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hu_pos : 0 < x ^ η := Real.rpow_pos_of_pos hx_pos η
  have hl1 : Real.log (x ^ η) ≤ x ^ η :=
    (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  rw [Real.log_rpow hx_pos] at hl1
  have hlx : Real.log x ≤ (1 / η) * x ^ η := by
    have hmul := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ 1 / η)
    rwa [← mul_assoc, one_div_mul_cancel hη.ne', one_mul] at hmul
  have hl4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two (by linarith) 2
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq; exact hsq
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
  have h1_le_pow : (1 : ℝ) ≤ x ^ η := Real.one_le_rpow hx1 hη.le
  rw [Real.log_mul (by norm_num) hx_pos.ne']
  nlinarith only [hlx, hl4, h1_le_pow]

/-- **Theorem 1c-ii (All-Order Super-Polynomial Type-I Cancellation Across the Sub-Length Cone
`Z_X = max(1, ⌊X^{(1 - δ) / K}⌋₊)`):**
for every `K ≥ 1`, every `0 < δ < 1`, every `B ∈ ℕ`, every `σ₀ ≤ σ₁` in `ℝ`, and every decay order
`M ∈ ℕ`, there exists `C > 0` such that for all `X ≥ 2`, `σ ∈ [σ₀, σ₁]`, and `|ω| ≤ (log(4 X))^B`,
`‖smoothedOrderKTypeIMode Z_X K (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖ ≤ C X^{-M - 2σ}`. -/
theorem exists_norm_smoothedOrderKTypeIMode_superPolynomial_le
    {K : ℕ} (hK1 : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (B : ℕ) {σ₀ σ₁ : ℝ} (hσ : σ₀ ≤ σ₁) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      let Z_X : ℕ := max 1 ⌊(X : ℝ) ^ ((1 - δ) / (K : ℝ))⌋₊
      ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ ω : ℝ, |ω| ≤ (Real.log (4 * (X : ℝ))) ^ B →
        let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
        ‖smoothedOrderKTypeIMode Z_X K s_ω X - smoothedDyadicSmoothMode s_ω X‖ ≤
          C * (X : ℝ) ^ (-(M : ℝ) - 2 * σ) := by
  set A : ℕ := ⌈((M : ℝ) + 2) / δ⌉₊ + 1
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  obtain ⟨C_vor, P_vor, hCvor_pos, hvor⟩ :=
    exists_norm_smoothedOrderKTypeIMode_sub_smoothMode_voronoi_le hA1 hK1 hσ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  set η_log : ℝ := 1 / (((B * P_vor + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η_log := by dsimp only [η_log]; positivity
  set C_log : ℝ := (2 + (2 + 1 / η_log) ^ B) ^ P_vor
  set C_tot : ℝ := C_vor * C_log + 1
  refine ⟨C_tot, by dsimp only [C_tot, C_log]; positivity, fun X hX2 => ?_⟩
  intro Z_X σ hσ_mem ω hω_le s_ω
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hZ1 : 1 ≤ Z_X := le_max_left 1 _
  have hZX_le : (Z_X : ℝ) ≤ (X : ℝ) ^ ((1 - δ) / (K : ℝ)) := by
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 - δ) / (K : ℝ)) :=
      Real.one_le_rpow hX_ge1 (div_nonneg (by linarith) hK_pos.le)
    dsimp only [Z_X]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hpow_ge1 (Nat.floor_le (by positivity))
  have hZX_K_le : ((Z_X : ℝ) ^ (K * (A + 1))) ≤ (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (Z_X : ℝ) (K * (A + 1))]
    calc (Z_X : ℝ) ^ (((K * (A + 1) : ℕ) : ℝ))
        ≤ ((X : ℝ) ^ ((1 - δ) / (K : ℝ))) ^ (((K * (A + 1) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hZX_le (Nat.cast_nonneg _)
      _ = (X : ℝ) ^ (((1 - δ) / (K : ℝ)) * (((K * (A + 1) : ℕ) : ℝ))) :=
          (Real.rpow_mul hX_pos.le _ _).symm
      _ = (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
          congr 1; push_cast; field_simp [hK_pos.ne']
  have hω_pow_le : (2 + |ω|) ^ P_vor ≤ C_log * (X : ℝ) ^ (1 : ℝ) := by
    have hl := log_four_mul_le_rpow hX_ge1 hη_pos
    have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hω1 : 2 + |ω| ≤ (2 + (2 + 1 / η_log) ^ B) * (X : ℝ) ^ (η_log * (B : ℝ)) := by
      have hb1 : (Real.log (4 * (X : ℝ))) ^ B ≤
          (2 + 1 / η_log) ^ B * ((X : ℝ) ^ η_log) ^ B :=
        (pow_le_pow_left₀ hlog_nn hl B).trans_eq (mul_pow _ _ B)
      rw [← Real.rpow_natCast ((X : ℝ) ^ η_log) B, ← Real.rpow_mul hX_pos.le] at hb1
      have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (η_log * (B : ℝ)) :=
        Real.one_le_rpow hX_ge1 (by positivity)
      linarith [hω_le.trans hb1]
    calc (2 + |ω|) ^ P_vor
        ≤ ((2 + (2 + 1 / η_log) ^ B) * (X : ℝ) ^ (η_log * (B : ℝ))) ^ P_vor :=
          pow_le_pow_left₀ (by positivity) hω1 P_vor
      _ = C_log * ((X : ℝ) ^ (η_log * (B : ℝ))) ^ P_vor := by
          dsimp only [C_log]; rw [mul_pow]
      _ = C_log * (X : ℝ) ^ (η_log * (B : ℝ) * (P_vor : ℝ)) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ _) P_vor, ← Real.rpow_mul hX_pos.le]
      _ ≤ C_log * (X : ℝ) ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_)
            (by dsimp only [C_log]; positivity)
          dsimp only [η_log]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
          refine div_le_one_of_le₀ ?_ (by positivity)
          push_cast; linarith
  have hexp_le : 1 + (-(A : ℝ) - 2 * σ) + (1 - δ) * ((A + 1 : ℕ) : ℝ) ≤ -(M : ℝ) - 2 * σ := by
    have hA_ge : ((M : ℝ) + 2) / δ ≤ ((A - 1 : ℕ) : ℝ) := by
      dsimp only [A]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil _
    have hmul_δ := (div_le_iff₀ hδ0).mp hA_ge
    have hcastA : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hA1_cast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; rfl
    rw [hA1_cast]
    nlinarith only [hmul_δ, hcastA, hδ0]
  have hv := hvor hX1 hZ1 σ hσ_mem ω
  calc ‖smoothedOrderKTypeIMode Z_X K s_ω X - smoothedDyadicSmoothMode s_ω X‖
      ≤ C_vor * (2 + |ω|) ^ P_vor *
          (X : ℝ) ^ (-(A : ℝ) - 2 * σ) * ((Z_X : ℝ) ^ (K * (A + 1))) := hv
    _ ≤ C_vor * (C_log * (X : ℝ) ^ (1 : ℝ)) *
          (X : ℝ) ^ (-(A : ℝ) - 2 * σ) * (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hω_pow_le hCvor_pos.le)
            (Real.rpow_nonneg hX_pos.le _))
          hZX_K_le (by positivity) (by dsimp only [C_log]; positivity)
    _ = (C_vor * C_log) *
          ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(A : ℝ) - 2 * σ) *
            (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ))) := by ring
    _ = (C_vor * C_log) *
          (X : ℝ) ^ (1 + (-(A : ℝ) - 2 * σ) + (1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    _ ≤ (C_vor * C_log) * (X : ℝ) ^ (-(M : ℝ) - 2 * σ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le)
          (by dsimp only [C_log]; positivity)
    _ ≤ C_tot * (X : ℝ) ^ (-(M : ℝ) - 2 * σ) := by
        dsimp only [C_tot]
        have : 0 ≤ (X : ℝ) ^ (-(M : ℝ) - 2 * σ) := Real.rpow_nonneg hX_pos.le _
        linarith

/-! ### Part 2: Power-Rate Strip-Width Decay of Barban–Vehov Octave Coefficients, Unconditional Sub-Square-Root Critical-Line Saving on `F_Z`, and Forward Smoothed Prime-Gas Bound -/

private lemma zetaZeroWidth_le_29993_div_80000 : zetaZeroWidth ≤ 29993 / 80000 := by
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
    show (1 : ℝ) / 2 + 29993 / 80000 = 69993 / 80000 by norm_num]
  exact zeroReSup_le_69993_div_80000

private lemma harmonicMoebiusPartial_eq_deninger (N : ℕ) :
    harmonicMoebiusPartial N = _root_.RHTower.deningerHarmonicPartial N := by
  unfold harmonicMoebiusPartial _root_.RHTower.deningerHarmonicPartial
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma moebiusLogHarmonicPartial_eq_sieve (N : ℕ) :
    moebiusLogHarmonicPartial N = _root_.RHTower.Sieve.moebiusLogHarmonicPartial N := by
  unfold moebiusLogHarmonicPartial _root_.RHTower.Sieve.moebiusLogHarmonicPartial
    _root_.RHTower.Sieve.moebiusLogHarmonicTerm
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), ← Finset.sum_neg_distrib]
  simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Real.rpow_neg_one]
  ring

/-- Real Möbius square-root prefix `∑_{1 ≤ d ≤ k} μ(d) d^{-1/2}`. -/
private def moebiusSqrtPrefix (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))

private lemma moebiusSqrtPrefix_succ_sub (n : ℕ) :
    moebiusSqrtPrefix (n + 1) - moebiusSqrtPrefix n =
      (ArithmeticFunction.moebius (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold moebiusSqrtPrefix
  have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp)]
  ring

private lemma ofReal_moebiusSqrtPrefix_eq_moebiusPoly_zero (k : ℕ) :
    ((moebiusSqrtPrefix k : ℝ) : ℂ) =
      GaloisForLFunctions.MultiscaleMollifiedZetaField.moebiusPoly k
        (GaloisForLFunctions.MultiscaleMollifiedZetaField.linePoint 0) := by
  unfold moebiusSqrtPrefix GaloisForLFunctions.MultiscaleMollifiedZetaField.moebiusPoly
    _root_.RHTower.edPoly _root_.RHTower.mobCoeff
    GaloisForLFunctions.MultiscaleMollifiedZetaField.linePoint
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
  rw [Complex.ofReal_mul, show -((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hd_pos.le]
  push_cast; rfl

/-- Exact finite summation-by-parts identity against `moebiusSqrtPrefix`. -/
private lemma sum_range_moebiusSqrt_by_parts (Z : ℕ) (ψ : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m,
      (ArithmeticFunction.moebius (Z + 1 + j) : ℝ) *
        ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ψ (Z + 1 + j)) =
      moebiusSqrtPrefix (Z + m) * ψ (Z + 1 + m) - moebiusSqrtPrefix Z * ψ (Z + 1) +
        ∑ j ∈ Finset.range m,
          moebiusSqrtPrefix (Z + 1 + j) * (ψ (Z + 1 + j) - ψ (Z + 2 + j)) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hinc := moebiusSqrtPrefix_succ_sub (Z + k)
      have hidx1 : Z + (k + 1) = Z + k + 1 := by omega
      have hidx2 : Z + 1 + k = Z + k + 1 := by omega
      have hidx3 : Z + 1 + (k + 1) = Z + 2 + k := by omega
      rw [hidx1, hidx2, hidx3, ← hinc]
      ring

/-- Finite telescoping tail bound `∑_{j < m} (Z + 1 + j)^{-η - 1} ≤ Z^{-η} / η` (`Z ≥ 1`, `η > 0`). -/
private lemma sum_range_rpow_neg_one_sub_le
    {Z : ℕ} (hZ1 : 1 ≤ Z) {η : ℝ} (hη : 0 < η) (m : ℕ) :
    (∑ j ∈ Finset.range m, ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1)) ≤
      (Z : ℝ) ^ (-η) / η := by
  have hterm : ∀ j : ℕ,
      ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) ≤
        (((Z + j : ℕ) : ℝ) ^ (-η) - ((Z + j + 1 : ℕ) : ℝ) ^ (-η)) / η := by
    intro j
    set a : ℝ := ((Z + j : ℕ) : ℝ)
    have ha1 : 1 ≤ a := Nat.one_le_cast.mpr (by omega)
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have ha_add : ((Z + 1 + j : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
    have ha_add' : ((Z + j + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
    rw [ha_add, ha_add']
    have hci : IntervalIntegrable (fun x : ℝ => (-η) * x ^ (-η - 1)) volume a (a + 1) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
        fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0))).intervalIntegrable_of_Icc
        (by linarith)
    have hci_pos : IntervalIntegrable (fun x : ℝ => x ^ (-η - 1)) volume a (a + 1) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
        fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0)).intervalIntegrable_of_Icc
        (by linarith)
    have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
        HasDerivAt (fun y : ℝ => y ^ (-η)) ((-η) * x ^ (-η - 1)) x := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (ha1.trans hx.1)
      exact Real.hasDerivAt_rpow_const (x := x) (p := -η) (Or.inl hx0.ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci
    rw [intervalIntegral.integral_const_mul] at hftc
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
      (intervalIntegrable_const (c := (a + 1) ^ (-η - 1))) hci_pos fun x hx =>
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (ha1.trans hx.1)) hx.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
    rw [le_div_iff₀ hη]
    nlinarith only [hftc, hmono, hη]
  calc (∑ j ∈ Finset.range m, ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1))
      ≤ ∑ j ∈ Finset.range m,
          ((((Z + j : ℕ) : ℝ) ^ (-η) - ((Z + j + 1 : ℕ) : ℝ) ^ (-η)) / η) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ Finset.range m,
          (((Z + j : ℕ) : ℝ) ^ (-η) - ((Z + j + 1 : ℕ) : ℝ) ^ (-η))) / η := by
        rw [← Finset.sum_div]
    _ = (((Z : ℝ) ^ (-η) - ((Z + m : ℕ) : ℝ) ^ (-η))) / η := by
        congr 1
        have hsub := Finset.sum_range_sub' (fun j : ℕ => ((Z + j : ℕ) : ℝ) ^ (-η)) m
        simpa only [Nat.add_zero] using hsub
    _ ≤ (Z : ℝ) ^ (-η) / η :=
        div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (Z + m)) (-η)]) hη.le

/-- Step differences of `d^{-1/2}` and `(log d) d^{-1/2}` on `d ≥ 8`. -/
private lemma sqrt_and_logSqrt_step_diff_le {d : ℕ} (hd8 : 8 ≤ d) :
    0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) - ((d + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (d : ℝ) ^ (-(1 / 2 : ℝ)) - ((d + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (d : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    0 ≤ Real.log (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) -
        Real.log ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    Real.log (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) -
        Real.log ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * Real.log (d : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) := by
  set a : ℝ := (d : ℝ)
  have ha8 : 8 ≤ a := by exact_mod_cast hd8
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have ha_succ : ((d + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; rfl
  rw [ha_succ]
  -- 1. `x^{-1/2}` on `[a, a + 1]`:
  have hci0 : IntervalIntegrable (fun x : ℝ => (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)))
      volume a (a + 1) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
      fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0))).intervalIntegrable_of_Icc
      (by linarith)
  have hd0 : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (ha1.trans hx.1)
    simpa [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by ring] using
      Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne')
  have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 hci0
  have hci0_pos : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)))
      volume a (a + 1) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
      fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0))).intervalIntegrable_of_Icc
      (by linarith)
  have hneg0 : (∫ x in a..(a + 1), (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) =
      -(∫ x in a..(a + 1), (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
  rw [hneg0] at hftc0
  have hnn0 : 0 ≤ ∫ x in a..(a + 1), (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [hx.1]) _)
  have hup0 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    hci0_pos (intervalIntegrable_const (c := a ^ (-(3 / 2 : ℝ)))) fun x hx => by
      have hp := Real.rpow_le_rpow_of_nonpos ha0 hx.1 (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
      have hp_nn : 0 ≤ a ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ha0.le _
      linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hup0
  -- 2. `(log x) * x^{-1/2}` on `[a, a + 1]` (`a ≥ 8`, so `log x ≥ log 8 = 3 log 2 > 2`):
  have hlog8_gt2 : 2 < Real.log a := by
    have h2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    have hle := Real.log_le_log (by norm_num) ha8
    linarith
  have hci1 : IntervalIntegrable
      (fun x : ℝ => (1 - (1 / 2 : ℝ) * Real.log x) * x ^ (-(3 / 2 : ℝ)))
      volume a (a + 1) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    refine (continuousOn_const.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x hx => by linarith [ha1, hx.1]))).mul ?_
    exact ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
      fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0)
  have hci1_pos : IntervalIntegrable
      (fun x : ℝ => ((1 / 2 : ℝ) * Real.log x - 1) * x ^ (-(3 / 2 : ℝ)))
      volume a (a + 1) := by
    have h := hci1.neg
    refine h.congr fun x _ => by ring
  have hd1 : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(1 / 2 : ℝ)))
        ((1 - (1 / 2 : ℝ) * Real.log x) * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    have h1 := (Real.hasDerivAt_log hx0.ne').mul
      (Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0.ne'))
    refine h1.congr_deriv ?_
    rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by ring]
    have hx_split : x ^ (-(1 / 2 : ℝ)) = x * x ^ (-(3 / 2 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx0]
      congr 1; ring
    rw [hx_split]
    field_simp [hx0.ne'] <;> ring
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hci1
  have hneg1 : (∫ x in a..(a + 1), (1 - (1 / 2 : ℝ) * Real.log x) * x ^ (-(3 / 2 : ℝ))) =
      -(∫ x in a..(a + 1), ((1 / 2 : ℝ) * Real.log x - 1) * x ^ (-(3 / 2 : ℝ))) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
  rw [hneg1] at hftc1
  have hnn1 : 0 ≤ ∫ x in a..(a + 1), ((1 / 2 : ℝ) * Real.log x - 1) * x ^ (-(3 / 2 : ℝ)) :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx => by
      have hlogx : Real.log a ≤ Real.log x := Real.log_le_log ha0 hx.1
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hx.1]) _)
  have hlog_succ : Real.log (a + 1) ≤ 2 * Real.log a := by
    have h2a : a + 1 ≤ a ^ 2 := by nlinarith
    calc Real.log (a + 1) ≤ Real.log (a ^ 2) := Real.log_le_log (by positivity) h2a
      _ = 2 * Real.log a := by rw [Real.log_pow]; push_cast; rfl
  have hup1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    hci1_pos (intervalIntegrable_const (c := 2 * Real.log a * a ^ (-(3 / 2 : ℝ)))) fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
      have hlog_hi : Real.log x ≤ 2 * Real.log a :=
        (Real.log_le_log hx0 hx.2).trans hlog_succ
      have hlog_lo : Real.log a ≤ Real.log x := Real.log_le_log ha0 hx.1
      have hp := Real.rpow_le_rpow_of_nonpos ha0 hx.1 (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
      calc ((1 / 2 : ℝ) * Real.log x - 1) * x ^ (-(3 / 2 : ℝ))
          ≤ (2 * Real.log a) * a ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul (by linarith) hp (Real.rpow_nonneg hx0.le _) (by linarith)
        _ = 2 * Real.log a * a ^ (-(3 / 2 : ℝ)) := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hup1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 2a (Power-Rate Strip-Width Decay of Barban–Vehov Double-Jet Octave Coefficients):**
for every `ε > 0`, there exists `C > 0` such that for all `Z ≥ 1`,
`|harmonicMoebiusPartial Z|`, `|moebiusLogHarmonicPartial Z - 1|`, `|jetClearedCoeffUpper Z|`,
and `|jetClearedCoeffLower Z|` are each bounded by `C * Z^{zetaZeroWidth - 1 / 2 + ε}`. -/
theorem exists_jetClearedOctaveCoeffs_zetaZeroWidth_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ, 1 ≤ Z →
      |harmonicMoebiusPartial Z| ≤ C * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) ∧
      |moebiusLogHarmonicPartial Z - 1| ≤ C * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) ∧
      |jetClearedCoeffUpper Z| ≤ C * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) ∧
      |jetClearedCoeffLower Z| ≤ C * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
  have hw_hi := zetaZeroWidth_le_29993_div_80000
  have hw_nn := GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
  have hgap : 0 < 1 / 2 - zetaZeroWidth := by linarith
  set ε₁ : ℝ := min (ε / 4) ((1 / 2 - zetaZeroWidth) / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_le : 4 * ε₁ ≤ ε := by
    have : ε₁ ≤ ε / 4 := min_le_left _ _; linarith
  set η : ℝ := 1 / 2 - zetaZeroWidth - 2 * ε₁
  have hη_pos : 0 < η := by
    have : ε₁ ≤ (1 / 2 - zetaZeroWidth) / 4 := min_le_right _ _
    dsimp only [η]; linarith
  obtain ⟨K_m, hKm0, hKm⟩ :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.exists_norm_moebiusPoly_line_le hε₁_pos
  have hS_bd : ∀ k : ℕ, 1 ≤ k →
      |moebiusSqrtPrefix k| ≤ (2 * K_m + 1) * (k : ℝ) ^ (zetaZeroWidth + ε₁) := by
    intro k hk1
    have h1 := hKm k 0 hk1
    rw [← ofReal_moebiusSqrtPrefix_eq_moebiusPoly_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_zero, add_zero, mul_one] at h1
    have hk_pow_nn : 0 ≤ (k : ℝ) ^ (zetaZeroWidth + ε₁) :=
      Real.rpow_nonneg (Nat.cast_nonneg k) _
    nlinarith only [h1, hk_pow_nn]
  -- 1. Uniform Cauchy tail bounds on `Z ≥ 8` for `harmonicMoebiusPartial` and `moebiusLogHarmonicPartial`:
  set B_0 : ℝ := (2 * K_m + 1) * (2 + 1 / η)
  set B_1 : ℝ := (2 * K_m + 1) * (2 + 1 / ε₁) * (3 + 2 / η)
  have htail_0 : ∀ Z : ℕ, 8 ≤ Z → ∀ m : ℕ,
      |harmonicMoebiusPartial (Z + m) - harmonicMoebiusPartial Z| ≤
        B_0 * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
    intro Z hZ8 m
    have hZ1 : 1 ≤ Z := by omega
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
    have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
    have hdiff_eq : harmonicMoebiusPartial (Z + m) - harmonicMoebiusPartial Z =
        ∑ j ∈ Finset.range m,
          (ArithmeticFunction.moebius (Z + 1 + j) : ℝ) *
            ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      unfold harmonicMoebiusPartial
      induction m with
      | zero => simp
      | succ k ih =>
          have hins : Finset.Icc 1 (Z + (k + 1)) =
              insert (Z + 1 + k) (Finset.Icc 1 (Z + k)) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp; omega), Finset.sum_range_succ, ← ih]
          have hd_pos : (0 : ℝ) < ((Z + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hpow : ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / ((Z + 1 + k : ℕ) : ℝ) := by
            rw [← Real.rpow_add hd_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
              Real.rpow_neg_one, one_div]
          rw [mul_assoc, hpow, div_eq_mul_one_div]
          ring
    rw [hdiff_eq, sum_range_moebiusSqrt_by_parts Z (fun d => (d : ℝ) ^ (-(1 / 2 : ℝ))) m]
    have he1 : |moebiusSqrtPrefix (Z + m) * ((Z + 1 + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        (2 * K_m + 1) * (Z : ℝ) ^ (-η) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have hZm1 : 1 ≤ Z + m := by omega
      have hZm_pos : (0 : ℝ) < ((Z + m : ℕ) : ℝ) := Nat.cast_pos.mpr hZm1
      have hp_le : ((Z + 1 + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          ((Z + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hZm_pos (Nat.cast_le.mpr (by omega)) (by norm_num)
      calc |moebiusSqrtPrefix (Z + m)| * ((Z + 1 + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ((2 * K_m + 1) * ((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁)) *
              ((Z + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (hS_bd (Z + m) hZm1) hp_le
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = (2 * K_m + 1) * ((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁ - 1 / 2) := by
            rw [mul_assoc, ← Real.rpow_add hZm_pos]; congr 2; ring
        _ ≤ (2 * K_m + 1) * (Z : ℝ) ^ (-η) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁ - 1 / 2)
                ≤ (Z : ℝ) ^ (zetaZeroWidth + ε₁ - 1 / 2) :=
                  Real.rpow_le_rpow_of_nonpos hZ_pos (Nat.cast_le.mpr (by omega))
                    (by dsimp only [η] at hη_pos; linarith)
              _ ≤ (Z : ℝ) ^ (-η) :=
                  Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by dsimp only [η]; linarith)
    have he2 : |moebiusSqrtPrefix Z * ((Z + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        (2 * K_m + 1) * (Z : ℝ) ^ (-η) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have hp_le : ((Z + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Z : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hZ_pos (Nat.cast_le.mpr (by omega)) (by norm_num)
      calc |moebiusSqrtPrefix Z| * ((Z + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ((2 * K_m + 1) * (Z : ℝ) ^ (zetaZeroWidth + ε₁)) * (Z : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul (hS_bd Z hZ1) hp_le
              (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = (2 * K_m + 1) * (Z : ℝ) ^ (zetaZeroWidth + ε₁ - 1 / 2) := by
            rw [mul_assoc, ← Real.rpow_add hZ_pos]; congr 2; ring
        _ ≤ (2 * K_m + 1) * (Z : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by dsimp only [η]; linarith))
              (by positivity)
    have hsum_bd :
        |∑ j ∈ Finset.range m,
          moebiusSqrtPrefix (Z + 1 + j) *
            (((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))| ≤
          ((2 * K_m + 1) / η) * (Z : ℝ) ^ (-η) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ j ∈ Finset.range m,
              |moebiusSqrtPrefix (Z + 1 + j) *
                (((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
                  ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))|)
          ≤ ∑ j ∈ Finset.range m,
              ((2 * K_m + 1) * ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hstep := sqrt_and_logSqrt_step_diff_le (d := Z + 1 + j) (by omega)
            have hidx : Z + 1 + j + 1 = Z + 2 + j := by omega
            rw [hidx] at hstep
            rw [abs_mul, abs_of_nonneg hstep.1]
            have hd_pos : (0 : ℝ) < ((Z + 1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hd_ge1 : (1 : ℝ) ≤ ((Z + 1 + j : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            calc |moebiusSqrtPrefix (Z + 1 + j)| *
                    (((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
                      ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
                ≤ ((2 * K_m + 1) * ((Z + 1 + j : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁)) *
                    ((Z + 1 + j : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                  mul_le_mul (hS_bd _ (by omega)) hstep.2.1 hstep.1 (by positivity)
              _ = (2 * K_m + 1) * ((Z + 1 + j : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁ - 3 / 2) := by
                  rw [mul_assoc, ← Real.rpow_add hd_pos]; congr 2; ring
              _ ≤ (2 * K_m + 1) * ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by dsimp only [η]; linarith))
                    (by positivity)
        _ = (2 * K_m + 1) * ∑ j ∈ Finset.range m, ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * K_m + 1) * ((Z : ℝ) ^ (-η) / η) :=
            mul_le_mul_of_nonneg_left (sum_range_rpow_neg_one_sub_le hZ1 hη_pos m) (by positivity)
        _ = ((2 * K_m + 1) / η) * (Z : ℝ) ^ (-η) := by ring
    have htri1 := abs_add_le
      (moebiusSqrtPrefix (Z + m) * ((Z + 1 + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
        moebiusSqrtPrefix Z * ((Z + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (∑ j ∈ Finset.range m,
        moebiusSqrtPrefix (Z + 1 + j) *
          (((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
    have htri2 := abs_sub
      (moebiusSqrtPrefix (Z + m) * ((Z + 1 + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (moebiusSqrtPrefix Z * ((Z + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    have hexp_eq : -η = zetaZeroWidth - 1 / 2 + 2 * ε₁ := by dsimp only [η]; ring
    rw [← hexp_eq]
    dsimp only [B_0]
    linarith only [htri1, htri2, he1, he2, hsum_bd]
  have htail_1 : ∀ Z : ℕ, 8 ≤ Z → ∀ m : ℕ,
      |moebiusLogHarmonicPartial (Z + m) - moebiusLogHarmonicPartial Z| ≤
        B_1 * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
    intro Z hZ8 m
    have hZ1 : 1 ≤ Z := by omega
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
    have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
    let ψ₁ : ℕ → ℝ := fun d => Real.log (d : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))
    have hlog_bound : ∀ d : ℕ, 1 ≤ d → Real.log (d : ℝ) ≤ (2 + 1 / ε₁) * (d : ℝ) ^ ε₁ := by
      intro d hd1
      have h1 : Real.log (d : ℝ) ≤ Real.log (4 * (d : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hd1) (by linarith [Nat.one_le_cast.mpr hd1])
      exact h1.trans (log_four_mul_le_rpow (Nat.one_le_cast.mpr hd1) hε₁_pos)
    have hdiff_eq : -(moebiusLogHarmonicPartial (Z + m) - moebiusLogHarmonicPartial Z) =
        ∑ j ∈ Finset.range m,
          (ArithmeticFunction.moebius (Z + 1 + j) : ℝ) *
            ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ψ₁ (Z + 1 + j) := by
      unfold moebiusLogHarmonicPartial
      induction m with
      | zero => simp
      | succ k ih =>
          have hins : Finset.Icc 1 (Z + (k + 1)) =
              insert (Z + 1 + k) (Finset.Icc 1 (Z + k)) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp; omega), Finset.sum_range_succ]
          have hd_pos : (0 : ℝ) < ((Z + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hpow : ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / ((Z + 1 + k : ℕ) : ℝ) := by
            rw [← Real.rpow_add hd_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring,
              Real.rpow_neg_one, one_div]
          dsimp only [ψ₁]
          have hterm : (ArithmeticFunction.moebius (Z + 1 + k) : ℝ) *
              ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Real.log ((Z + 1 + k : ℕ) : ℝ) * ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
              (ArithmeticFunction.moebius (Z + 1 + k) : ℝ) *
                Real.log ((Z + 1 + k : ℕ) : ℝ) / ((Z + 1 + k : ℕ) : ℝ) := by
            calc _ = (ArithmeticFunction.moebius (Z + 1 + k) : ℝ) *
                      Real.log ((Z + 1 + k : ℕ) : ℝ) *
                      (((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
                        ((Z + 1 + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
              _ = _ := by rw [hpow, div_eq_mul_one_div]
          rw [hterm]
          linarith only [ih]
    rw [← abs_neg, hdiff_eq, sum_range_moebiusSqrt_by_parts Z ψ₁ m]
    have hψ1_nn : ∀ d : ℕ, 1 ≤ d → 0 ≤ ψ₁ d := fun d hd1 =>
      mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hd1))
        (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    have hψ1_mono : ∀ d : ℕ, 8 ≤ d → ψ₁ (d + 1) ≤ ψ₁ d := fun d hd8 => by
      have hstep := (sqrt_and_logSqrt_step_diff_le hd8).2.2.1
      dsimp only [ψ₁]; linarith
    have he1 : |moebiusSqrtPrefix (Z + m) * ψ₁ (Z + 1 + m)| ≤
        (2 * K_m + 1) * (2 + 1 / ε₁) * (Z : ℝ) ^ (-η) := by
      rw [abs_mul, abs_of_nonneg (hψ1_nn _ (by omega))]
      have hZm_pos : (0 : ℝ) < ((Z + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hidx : Z + 1 + m = (Z + m) + 1 := by omega
      have hψ_le : ψ₁ (Z + 1 + m) ≤ (2 + 1 / ε₁) * ((Z + m : ℕ) : ℝ) ^ (ε₁ - 1 / 2) := by
        rw [hidx]
        refine (hψ1_mono (Z + m) (by omega)).trans ?_
        dsimp only [ψ₁]
        calc Real.log ((Z + m : ℕ) : ℝ) * ((Z + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ((2 + 1 / ε₁) * ((Z + m : ℕ) : ℝ) ^ ε₁) *
                ((Z + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hlog_bound (Z + m) (by omega))
                (Real.rpow_nonneg hZm_pos.le _)
          _ = (2 + 1 / ε₁) * ((Z + m : ℕ) : ℝ) ^ (ε₁ - 1 / 2) := by
              rw [mul_assoc, ← Real.rpow_add hZm_pos, ← sub_eq_add_neg]
      calc |moebiusSqrtPrefix (Z + m)| * ψ₁ (Z + 1 + m)
          ≤ ((2 * K_m + 1) * ((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁)) *
              ((2 + 1 / ε₁) * ((Z + m : ℕ) : ℝ) ^ (ε₁ - 1 / 2)) :=
            mul_le_mul (hS_bd (Z + m) (by omega)) hψ_le (hψ1_nn _ (by omega)) (by positivity)
        _ = (2 * K_m + 1) * (2 + 1 / ε₁) * ((Z + m : ℕ) : ℝ) ^ (-η) := by
            have : ((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁) *
                ((Z + m : ℕ) : ℝ) ^ (ε₁ - 1 / 2) = ((Z + m : ℕ) : ℝ) ^ (-η) := by
              rw [← Real.rpow_add hZm_pos]; congr 1; dsimp only [η]; ring
            calc _ = (2 * K_m + 1) * (2 + 1 / ε₁) *
                      (((Z + m : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁) *
                        ((Z + m : ℕ) : ℝ) ^ (ε₁ - 1 / 2)) := by ring
              _ = _ := by rw [this]
        _ ≤ (2 * K_m + 1) * (2 + 1 / ε₁) * (Z : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hZ_pos (Nat.cast_le.mpr (by omega)) (by linarith))
              (by positivity)
    have he2 : |moebiusSqrtPrefix Z * ψ₁ (Z + 1)| ≤
        (2 * K_m + 1) * (2 + 1 / ε₁) * (Z : ℝ) ^ (-η) := by
      rw [abs_mul, abs_of_nonneg (hψ1_nn _ (by omega))]
      have hψ_le : ψ₁ (Z + 1) ≤ (2 + 1 / ε₁) * (Z : ℝ) ^ (ε₁ - 1 / 2) := by
        refine (hψ1_mono Z hZ8).trans ?_
        dsimp only [ψ₁]
        calc Real.log (Z : ℝ) * (Z : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ((2 + 1 / ε₁) * (Z : ℝ) ^ ε₁) * (Z : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hlog_bound Z hZ1) (Real.rpow_nonneg hZ_pos.le _)
          _ = (2 + 1 / ε₁) * (Z : ℝ) ^ (ε₁ - 1 / 2) := by
              rw [mul_assoc, ← Real.rpow_add hZ_pos, ← sub_eq_add_neg]
      calc |moebiusSqrtPrefix Z| * ψ₁ (Z + 1)
          ≤ ((2 * K_m + 1) * (Z : ℝ) ^ (zetaZeroWidth + ε₁)) *
              ((2 + 1 / ε₁) * (Z : ℝ) ^ (ε₁ - 1 / 2)) :=
            mul_le_mul (hS_bd Z hZ1) hψ_le (hψ1_nn _ (by omega)) (by positivity)
        _ = (2 * K_m + 1) * (2 + 1 / ε₁) * (Z : ℝ) ^ (-η) := by
            have : (Z : ℝ) ^ (zetaZeroWidth + ε₁) * (Z : ℝ) ^ (ε₁ - 1 / 2) =
                (Z : ℝ) ^ (-η) := by
              rw [← Real.rpow_add hZ_pos]; congr 1; dsimp only [η]; ring
            calc _ = (2 * K_m + 1) * (2 + 1 / ε₁) *
                      ((Z : ℝ) ^ (zetaZeroWidth + ε₁) * (Z : ℝ) ^ (ε₁ - 1 / 2)) := by ring
              _ = _ := by rw [this]
    have hsum_bd :
        |∑ j ∈ Finset.range m,
          moebiusSqrtPrefix (Z + 1 + j) * (ψ₁ (Z + 1 + j) - ψ₁ (Z + 2 + j))| ≤
          ((2 * K_m + 1) * (2 + 1 / ε₁) * (2 / η)) * (Z : ℝ) ^ (-η) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ j ∈ Finset.range m,
              |moebiusSqrtPrefix (Z + 1 + j) * (ψ₁ (Z + 1 + j) - ψ₁ (Z + 2 + j))|)
          ≤ ∑ j ∈ Finset.range m,
              (2 * (2 * K_m + 1) * (2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hstep := (sqrt_and_logSqrt_step_diff_le (d := Z + 1 + j) (by omega)).2.2
            have hidx : Z + 1 + j + 1 = Z + 2 + j := by omega
            rw [hidx] at hstep
            dsimp only [ψ₁]
            rw [abs_mul, abs_of_nonneg hstep.1]
            have hd_pos : (0 : ℝ) < ((Z + 1 + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hdiff_le :
                Real.log ((Z + 1 + j : ℕ) : ℝ) * ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
                  Real.log ((Z + 2 + j : ℕ) : ℝ) * ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
                2 * (2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ (ε₁ - 3 / 2) := by
              calc _ ≤ 2 * Real.log ((Z + 1 + j : ℕ) : ℝ) *
                        ((Z + 1 + j : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := hstep.2
                _ ≤ 2 * ((2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ ε₁) *
                      ((Z + 1 + j : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hlog_bound _ (by omega)) zero_le_two)
                      (Real.rpow_nonneg hd_pos.le _)
                _ = 2 * (2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ (ε₁ - 3 / 2) := by
                    rw [mul_assoc (2 * (2 + 1 / ε₁)), ← Real.rpow_add hd_pos, ← sub_eq_add_neg]; ring
            calc |moebiusSqrtPrefix (Z + 1 + j)| *
                    (Real.log ((Z + 1 + j : ℕ) : ℝ) * ((Z + 1 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) -
                      Real.log ((Z + 2 + j : ℕ) : ℝ) * ((Z + 2 + j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
                ≤ ((2 * K_m + 1) * ((Z + 1 + j : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁)) *
                    (2 * (2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ (ε₁ - 3 / 2)) :=
                  mul_le_mul (hS_bd _ (by omega)) hdiff_le hstep.1 (by positivity)
              _ = 2 * (2 * K_m + 1) * (2 + 1 / ε₁) * ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) := by
                  have : ((Z + 1 + j : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁) *
                      ((Z + 1 + j : ℕ) : ℝ) ^ (ε₁ - 3 / 2) =
                      ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) := by
                    rw [← Real.rpow_add hd_pos]; congr 1; dsimp only [η]; ring
                  calc _ = 2 * (2 * K_m + 1) * (2 + 1 / ε₁) *
                            (((Z + 1 + j : ℕ) : ℝ) ^ (zetaZeroWidth + ε₁) *
                              ((Z + 1 + j : ℕ) : ℝ) ^ (ε₁ - 3 / 2)) := by ring
                    _ = _ := by rw [this]
        _ = (2 * (2 * K_m + 1) * (2 + 1 / ε₁)) *
              ∑ j ∈ Finset.range m, ((Z + 1 + j : ℕ) : ℝ) ^ (-η - 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * (2 * K_m + 1) * (2 + 1 / ε₁)) * ((Z : ℝ) ^ (-η) / η) :=
            mul_le_mul_of_nonneg_left (sum_range_rpow_neg_one_sub_le hZ1 hη_pos m) (by positivity)
        _ = ((2 * K_m + 1) * (2 + 1 / ε₁) * (2 / η)) * (Z : ℝ) ^ (-η) := by ring
    have htri1 := abs_add_le
      (moebiusSqrtPrefix (Z + m) * ψ₁ (Z + 1 + m) - moebiusSqrtPrefix Z * ψ₁ (Z + 1))
      (∑ j ∈ Finset.range m,
        moebiusSqrtPrefix (Z + 1 + j) * (ψ₁ (Z + 1 + j) - ψ₁ (Z + 2 + j)))
    have htri2 := abs_sub
      (moebiusSqrtPrefix (Z + m) * ψ₁ (Z + 1 + m))
      (moebiusSqrtPrefix Z * ψ₁ (Z + 1))
    have hexp_eq : -η = zetaZeroWidth - 1 / 2 + 2 * ε₁ := by dsimp only [η]; ring
    rw [← hexp_eq]
    have hpos_z : 0 ≤ (Z : ℝ) ^ (-η) := Real.rpow_nonneg hZ_pos.le _
    dsimp only [B_1]
    nlinarith only [htri1, htri2, he1, he2, hsum_bd, hpos_z]
  -- 2. Pass `m → ∞` using `deningerHarmonicPartial → 0` and `moebiusLogHarmonicPartial → 1`:
  have hlim_0 : Tendsto harmonicMoebiusPartial atTop (𝓝 0) := by
    have h := _root_.RHTower.Sieve.tendsto_log_pow_mul_deningerHarmonicPartial_zero 0
    simp only [pow_zero, one_mul] at h
    exact h.congr fun N => (harmonicMoebiusPartial_eq_deninger N).symm
  have hlim_1 : Tendsto moebiusLogHarmonicPartial atTop (𝓝 1) :=
    _root_.RHTower.Sieve.tendsto_moebiusLogHarmonicPartial_one.congr
      fun N => (moebiusLogHarmonicPartial_eq_sieve N).symm
  have hZ8_0 : ∀ Z : ℕ, 8 ≤ Z →
      |harmonicMoebiusPartial Z| ≤ B_0 * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
    intro Z hZ8
    have ht : Tendsto (fun m : ℕ => |harmonicMoebiusPartial (Z + m) - harmonicMoebiusPartial Z|)
        atTop (𝓝 (|0 - harmonicMoebiusPartial Z|)) :=
      ((hlim_0.comp (tendsto_add_atTop_nat Z)).sub_const (harmonicMoebiusPartial Z)).abs
    rw [zero_sub, abs_neg] at ht
    exact ge_of_tendsto ht (Eventually.of_forall fun m => htail_0 Z hZ8 m)
  have hZ8_1 : ∀ Z : ℕ, 8 ≤ Z →
      |moebiusLogHarmonicPartial Z - 1| ≤ B_1 * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
    intro Z hZ8
    have ht : Tendsto
        (fun m : ℕ => |moebiusLogHarmonicPartial (Z + m) - moebiusLogHarmonicPartial Z|)
        atTop (𝓝 (|1 - moebiusLogHarmonicPartial Z|)) :=
      ((hlim_1.comp (tendsto_add_atTop_nat Z)).sub_const (moebiusLogHarmonicPartial Z)).abs
    rw [abs_sub_comm] at ht
    exact ge_of_tendsto ht (Eventually.of_forall fun m => htail_1 Z hZ8 m)
  -- 3. Extend to all `Z ≥ 1` and bound `jetClearedCoeffUpper` and `jetClearedCoeffLower`:
  set M_small : ℝ := ∑ Z ∈ Finset.Icc 1 7,
    (|harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1|) * (8 : ℝ) ^ (1 / 2 : ℝ)
  have hMsmall_nn : 0 ≤ M_small :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by positivity)
  set B_base : ℝ := B_0 + B_1 + M_small + 1
  have hbase_all : ∀ Z : ℕ, 1 ≤ Z →
      |harmonicMoebiusPartial Z| ≤ B_base * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) ∧
      |moebiusLogHarmonicPartial Z - 1| ≤ B_base * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
    intro Z hZ1
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
    have hpow_pos : 0 < (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) :=
      Real.rpow_pos_of_pos hZ_pos _
    by_cases hlt8 : Z < 8
    · have hmem : Z ∈ Finset.Icc 1 7 := Finset.mem_Icc.mpr ⟨hZ1, by omega⟩
      have hle_sum :
          (|harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1|) *
            (8 : ℝ) ^ (1 / 2 : ℝ) ≤ M_small :=
        Finset.single_le_sum (fun _ _ => mul_nonneg (by positivity) (by positivity)) hmem
      have hpow_lo : (1 : ℝ) ≤ (8 : ℝ) ^ (1 / 2 : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
        have h1 : (Z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hZ1) (by linarith)
        have h2 : (8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Z : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hZ_pos (by exact_mod_cast hlt8.le) (by norm_num)
        have h3 : (8 : ℝ) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity : (0 : ℝ) ≤ 8 ^ (1 / 2 : ℝ))]
      have hcomb :
          |harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1| ≤
            M_small * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by
        calc |harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1|
            ≤ (|harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1|) *
                ((8 : ℝ) ^ (1 / 2 : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁)) :=
              le_mul_of_one_le_right (by positivity) hpow_lo
          _ = ((|harmonicMoebiusPartial Z| + |moebiusLogHarmonicPartial Z - 1|) *
                (8 : ℝ) ^ (1 / 2 : ℝ)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) := by ring
          _ ≤ M_small * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) :=
              mul_le_mul_of_nonneg_right hle_sum hpow_pos.le
      have hB_ge : M_small ≤ B_base := by
        dsimp only [B_base, B_0, B_1]; positivity
      have hM_le_B := mul_le_mul_of_nonneg_right hB_ge hpow_pos.le
      exact ⟨by linarith [abs_nonneg (moebiusLogHarmonicPartial Z - 1)],
        by linarith [abs_nonneg (harmonicMoebiusPartial Z)]⟩
    · obtain ⟨h0, h1⟩ := ⟨hZ8_0 Z (by omega), hZ8_1 Z (by omega)⟩
      have hB0_le : B_0 ≤ B_base := by dsimp only [B_base, B_1]; positivity
      have hB1_le : B_1 ≤ B_base := by dsimp only [B_base, B_0]; positivity
      exact ⟨h0.trans (mul_le_mul_of_nonneg_right hB0_le hpow_pos.le),
        h1.trans (mul_le_mul_of_nonneg_right hB1_le hpow_pos.le)⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_fin : ℝ := B_base * (2 + (3 + 1 / ε₁) / Real.log 2) + 1
  refine ⟨C_fin, by dsimp only [C_fin, B_base, B_0, B_1]; positivity, fun Z hZ1 => ?_⟩
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
  have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
  obtain ⟨hH0, hH1⟩ := hbase_all Z hZ1
  obtain ⟨_, _, hL1_lo, hL1_hi, hsep⟩ := jetClearedOctaveSeparation hZ1
  have hL1_nn : 0 ≤ lowerOctaveMeanLog Z :=
    le_trans (Real.log_nonneg hZ_ge1) hL1_lo
  have hL1_rpow : lowerOctaveMeanLog Z ≤ (2 + 1 / ε₁) * (Z : ℝ) ^ ε₁ :=
    hL1_hi.trans (log_four_mul_le_rpow hZ_ge1 hε₁_pos)
  have hden_pos : 0 < upperOctaveMeanLog Z - lowerOctaveMeanLog Z := lt_of_lt_of_le hlog2_pos hsep
  have hpow_mono :
      (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) ≤ (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith)
  have hpow3_mono :
      (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 3 * ε₁) ≤ (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith)
  have hB_le_C : B_base ≤ C_fin := by
    have : 0 ≤ B_base * (1 + (3 + 1 / ε₁) / Real.log 2) := by
      dsimp only [B_base, B_0, B_1]; positivity
    dsimp only [C_fin]; linarith
  have hc2_bd :
      |jetClearedCoeffUpper Z| ≤
        (B_base * ((3 + 1 / ε₁) / Real.log 2)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
    unfold jetClearedCoeffUpper
    rw [abs_div, abs_of_pos hden_pos]
    have hnum :
        |moebiusLogHarmonicPartial Z + harmonicMoebiusPartial Z * lowerOctaveMeanLog Z - 1| ≤
          (B_base * (3 + 1 / ε₁)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
      rw [show moebiusLogHarmonicPartial Z + harmonicMoebiusPartial Z * lowerOctaveMeanLog Z - 1 =
          (moebiusLogHarmonicPartial Z - 1) + harmonicMoebiusPartial Z * lowerOctaveMeanLog Z by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hL1_nn]
      have h1 : |moebiusLogHarmonicPartial Z - 1| ≤
          B_base * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) :=
        hH1.trans (mul_le_mul_of_nonneg_left hpow_mono (by dsimp only [B_base, B_0, B_1]; positivity))
      have h2 : |harmonicMoebiusPartial Z| * lowerOctaveMeanLog Z ≤
          (B_base * (2 + 1 / ε₁)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
        calc |harmonicMoebiusPartial Z| * lowerOctaveMeanLog Z
            ≤ (B_base * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁)) *
                ((2 + 1 / ε₁) * (Z : ℝ) ^ ε₁) :=
              mul_le_mul hH0 hL1_rpow hL1_nn (by dsimp only [B_base, B_0, B_1]; positivity)
          _ = (B_base * (2 + 1 / ε₁)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 3 * ε₁) := by
              have : (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) * (Z : ℝ) ^ ε₁ =
                  (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 3 * ε₁) := by
                rw [← Real.rpow_add hZ_pos]; congr 1; ring
              calc _ = (B_base * (2 + 1 / ε₁)) *
                        ((Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + 2 * ε₁) * (Z : ℝ) ^ ε₁) := by ring
                _ = _ := by rw [this]
          _ ≤ (B_base * (2 + 1 / ε₁)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) :=
              mul_le_mul_of_nonneg_left hpow3_mono (by dsimp only [B_base, B_0, B_1]; positivity)
      linarith
    calc |moebiusLogHarmonicPartial Z + harmonicMoebiusPartial Z * lowerOctaveMeanLog Z - 1| /
            (upperOctaveMeanLog Z - lowerOctaveMeanLog Z)
        ≤ ((B_base * (3 + 1 / ε₁)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε)) / Real.log 2 :=
          div_le_div₀ (by dsimp only [B_base, B_0, B_1]; positivity) hnum hlog2_pos hsep
      _ = (B_base * ((3 + 1 / ε₁) / Real.log 2)) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
          ring
  have hc1_bd :
      |jetClearedCoeffLower Z| ≤ C_fin * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := by
    unfold jetClearedCoeffLower
    rw [show -harmonicMoebiusPartial Z - jetClearedCoeffUpper Z =
        -(harmonicMoebiusPartial Z + jetClearedCoeffUpper Z) by ring, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have h0' : |harmonicMoebiusPartial Z| ≤
        B_base * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) :=
      hH0.trans (mul_le_mul_of_nonneg_left hpow_mono (by dsimp only [B_base, B_0, B_1]; positivity))
    have hzp_nn : 0 ≤ (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := Real.rpow_nonneg hZ_pos.le _
    have hB_nn : 0 ≤ B_base := by dsimp only [B_base, B_0, B_1]; positivity
    dsimp only [C_fin]
    nlinarith only [h0', hc2_bd, hzp_nn, hB_nn]
  have hzp_nn : 0 ≤ (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) := Real.rpow_nonneg hZ_pos.le _
  have hB_nn : 0 ≤ B_base := by dsimp only [B_base, B_0, B_1]; positivity
  refine ⟨hH0.trans ((mul_le_mul_of_nonneg_left hpow_mono hB_nn).trans
      (mul_le_mul_of_nonneg_right hB_le_C hzp_nn)),
    hH1.trans ((mul_le_mul_of_nonneg_left hpow_mono hB_nn).trans
      (mul_le_mul_of_nonneg_right hB_le_C hzp_nn)),
    hc2_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_fin]; linarith) hzp_nn),
    hc1_bd⟩

/-- **Theorem 2b (Critical-Line Strip-Width Bound and Unconditional Sub-Square-Root `Z^{3 / 8}`
Saving on `jetClearedMoebiusDirichletPoly`):**
1. for every `ε > 0`, there exists `C > 0` such that for all `Z ≥ 1` and `t ∈ ℝ`,
   `‖jetClearedMoebiusDirichletPoly Z (1 / 2 + i t)‖ ≤ C * (1 + |t|) * Z^{zetaZeroWidth + ε}`;
2. unconditionally, there exists `C > 0` such that for all `Z ≥ 1` and `t ∈ ℝ`,
   `‖jetClearedMoebiusDirichletPoly Z (1 / 2 + i t)‖ ≤ C * (1 + |t|) * Z^{3 / 8}`. -/
theorem exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_zetaZeroWidth_le
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : ℕ}, 1 ≤ Z → ∀ t : ℝ,
      ‖jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
  obtain ⟨K_m, hKm0, hKm⟩ :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.exists_norm_moebiusPoly_line_le hε
  obtain ⟨C_oc, hCoc_pos, hCoc⟩ := exists_jetClearedOctaveCoeffs_zetaZeroWidth_le hε
  refine ⟨2 * K_m + 27 * C_oc + 1, by positivity, fun {Z} hZ1 t => ?_⟩
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
  obtain ⟨hH1_ge1, hH2_ge1, _, _, _⟩ := jetClearedOctaveSeparation hZ1
  obtain ⟨_, _, hc2_le, hc1_le⟩ := hCoc Z hZ1
  -- Split `Finset.Icc 1 (32 * Z)` into `Icc 1 Z` and `Icc (Z + 1) (32 * Z)`:
  have hsplit : Finset.Icc 1 (32 * Z) = Finset.Icc 1 Z ∪ Finset.Icc (Z + 1) (32 * Z) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 Z) (Finset.Icc (Z + 1) (32 * Z)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (Finset.mem_Icc.mp hd1).2
    have h2 := (Finset.mem_Icc.mp hd2).1
    omega
  unfold jetClearedMoebiusDirichletPoly
  rw [hsplit, Finset.sum_union hdisj]
  -- Head `[1, Z]` equals `moebiusPoly Z (linePoint t)`:
  have hhead_eq :
      (∑ d ∈ Finset.Icc 1 Z,
        ((jetClearedMoebius Z d : ℝ) : ℂ) *
          (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
      GaloisForLFunctions.MultiscaleMollifiedZetaField.moebiusPoly Z
        (GaloisForLFunctions.MultiscaleMollifiedZetaField.linePoint t) := by
    unfold GaloisForLFunctions.MultiscaleMollifiedZetaField.moebiusPoly
      _root_.RHTower.edPoly _root_.RHTower.mobCoeff
      GaloisForLFunctions.MultiscaleMollifiedZetaField.linePoint
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdZ⟩ := Finset.mem_Icc.mp hd
    have hd0 : d ≠ 0 := by omega
    have hmu : jetClearedMoebius Z d = (ArithmeticFunction.moebius d : ℝ) := by
      unfold jetClearedMoebius
      simp only [ArithmeticFunction.coe_mk, if_neg hd0, if_pos hdZ]
    rw [hmu]
    congr 1
    · push_cast; rfl
    · congr 1; norm_num
  have hhead_bd :
      ‖∑ d ∈ Finset.Icc 1 Z,
        ((jetClearedMoebius Z d : ℝ) : ℂ) *
          (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        2 * K_m * (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
    rw [hhead_eq]
    calc _ ≤ 2 * (Z : ℝ) ^ (zetaZeroWidth + ε) * (K_m * (1 + |t|)) := hKm Z t hZ1
      _ = _ := by ring
  -- Tail `[Z + 1, 32 * Z]`: at most `31 * Z` terms? Better: split or bound each term by
  -- `max (|c₁| / H₁) (|c₂| / H₂) * Z^{-1/2}`, and note `(4 Z - Z) + (32 Z - 8 Z)` or simply all
  -- `31 * Z` terms (wait: `31 * C_oc`, so let's bound across all `31 * Z` terms by `(|c₁| + |c₂|) * Z^{-1/2}`? No: `31 * 2 = 62`, or split `[Z + 1, 4 Z]`, `[4 Z + 1, 8 Z]` (= 0), `[8 Z + 1, 32 Z]` giving `3 |c₁| + 24 |c₂| ≤ 27 C_oc`!):
  have htail_bd :
      ‖∑ d ∈ Finset.Icc (Z + 1) (32 * Z),
        ((jetClearedMoebius Z d : ℝ) : ℂ) *
          (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        27 * C_oc * (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
    have hsp1 : Finset.Icc (Z + 1) (32 * Z) =
        Finset.Icc (Z + 1) (4 * Z) ∪
          (Finset.Icc (4 * Z + 1) (8 * Z) ∪ Finset.Icc (8 * Z + 1) (32 * Z)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj1 : Disjoint (Finset.Icc (Z + 1) (4 * Z))
        (Finset.Icc (4 * Z + 1) (8 * Z) ∪ Finset.Icc (8 * Z + 1) (32 * Z)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := (Finset.mem_Icc.mp hd1).2
      rcases Finset.mem_union.mp hd2 with h2 | h2 <;>
        (have := (Finset.mem_Icc.mp h2).1; omega)
    have hdj2 : Disjoint (Finset.Icc (4 * Z + 1) (8 * Z)) (Finset.Icc (8 * Z + 1) (32 * Z)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := (Finset.mem_Icc.mp hd1).2
      have h2 := (Finset.mem_Icc.mp hd2).1
      omega
    rw [hsp1, Finset.sum_union hdj1, Finset.sum_union hdj2]
    have hmid0 :
        (∑ d ∈ Finset.Icc (4 * Z + 1) (8 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) *
            (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
      have h0 : jetClearedMoebius Z d = 0 := by
        unfold jetClearedMoebius
        simp only [ArithmeticFunction.coe_mk]
        split_ifs <;> first | rfl | omega
      rw [h0, Complex.ofReal_zero, zero_mul]
    rw [hmid0, zero_add]
    have hoct1 :
        ‖∑ d ∈ Finset.Icc (Z + 1) (4 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) *
            (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          3 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc (Z + 1) (4 * Z),
              ‖((jetClearedMoebius Z d : ℝ) : ℂ) *
                (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖)
          ≤ ∑ _d ∈ Finset.Icc (Z + 1) (4 * Z),
              (|jetClearedCoeffLower Z| * (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
              Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
            have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
            rw [hre]
            have hval : jetClearedMoebius Z d =
                jetClearedCoeffLower Z / lowerOctaveHarmonic Z := by
              unfold jetClearedMoebius
              simp only [ArithmeticFunction.coe_mk]
              split_ifs <;> first | rfl | omega
            rw [hval, abs_div, abs_of_pos (by linarith)]
            exact mul_le_mul (div_le_self (abs_nonneg _) hH1_ge1)
              (Real.rpow_le_rpow_of_nonpos hZ_pos (Nat.cast_le.mpr (by omega)) (by norm_num))
              (Real.rpow_nonneg hd_pos.le _) (abs_nonneg _)
        _ = (3 * (Z : ℝ)) * (|jetClearedCoeffLower Z| * (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : 4 * Z + 1 - (Z + 1) = 3 * Z := by omega
            rw [this]; push_cast; rfl
        _ ≤ (3 * (Z : ℝ)) *
              ((C_oc * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε)) * (Z : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc1_le (Real.rpow_nonneg hZ_pos.le _)) (by positivity)
        _ = 3 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
            have hjoin : (Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) *
                (Z : ℝ) ^ (-(1 / 2 : ℝ)) = (Z : ℝ) ^ (zetaZeroWidth + ε) := by
              nth_rw 1 [← Real.rpow_one (Z : ℝ)]
              rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
              congr 1; ring
            calc _ = 3 * C_oc *
                      ((Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) *
                        (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
              _ = _ := by rw [hjoin]
    have hoct2 :
        ‖∑ d ∈ Finset.Icc (8 * Z + 1) (32 * Z),
          ((jetClearedMoebius Z d : ℝ) : ℂ) *
            (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          24 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
      refine (norm_sum_le _ _).trans ?_
      calc (∑ d ∈ Finset.Icc (8 * Z + 1) (32 * Z),
              ‖((jetClearedMoebius Z d : ℝ) : ℂ) *
                (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖)
          ≤ ∑ _d ∈ Finset.Icc (8 * Z + 1) (32 * Z),
              (|jetClearedCoeffUpper Z| * (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
              Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
            have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
            rw [hre]
            have hval : jetClearedMoebius Z d =
                jetClearedCoeffUpper Z / upperOctaveHarmonic Z := by
              unfold jetClearedMoebius
              simp only [ArithmeticFunction.coe_mk]
              split_ifs <;> first | rfl | omega
            rw [hval, abs_div, abs_of_pos (by linarith)]
            exact mul_le_mul (div_le_self (abs_nonneg _) hH2_ge1)
              (Real.rpow_le_rpow_of_nonpos hZ_pos (Nat.cast_le.mpr (by omega)) (by norm_num))
              (Real.rpow_nonneg hd_pos.le _) (abs_nonneg _)
        _ = (24 * (Z : ℝ)) * (|jetClearedCoeffUpper Z| * (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : 32 * Z + 1 - (8 * Z + 1) = 24 * Z := by omega
            rw [this]; push_cast; rfl
        _ ≤ (24 * (Z : ℝ)) *
              ((C_oc * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε)) * (Z : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc2_le (Real.rpow_nonneg hZ_pos.le _)) (by positivity)
        _ = 24 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
            have hjoin : (Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) *
                (Z : ℝ) ^ (-(1 / 2 : ℝ)) = (Z : ℝ) ^ (zetaZeroWidth + ε) := by
              nth_rw 1 [← Real.rpow_one (Z : ℝ)]
              rw [← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]
              congr 1; ring
            calc _ = 24 * C_oc *
                      ((Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε) *
                        (Z : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
              _ = _ := by rw [hjoin]
    have htri := norm_add_le
      (∑ d ∈ Finset.Icc (Z + 1) (4 * Z),
        ((jetClearedMoebius Z d : ℝ) : ℂ) *
          (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      (∑ d ∈ Finset.Icc (8 * Z + 1) (32 * Z),
        ((jetClearedMoebius Z d : ℝ) : ℂ) *
          (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
    have h27 : 27 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε) ≤
        27 * C_oc * (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) := by
      have ht_ge1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      calc 27 * C_oc * (Z : ℝ) ^ (zetaZeroWidth + ε)
          = 27 * C_oc * 1 * (Z : ℝ) ^ (zetaZeroWidth + ε) := by ring
        _ ≤ 27 * C_oc * (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_ge1 (by positivity))
              (Real.rpow_nonneg hZ_pos.le _)
    linarith only [htri, hoct1, hoct2, h27]
  have htri_all := norm_add_le
    (∑ d ∈ Finset.Icc 1 Z,
      ((jetClearedMoebius Z d : ℝ) : ℂ) *
        (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
    (∑ d ∈ Finset.Icc (Z + 1) (32 * Z),
      ((jetClearedMoebius Z d : ℝ) : ℂ) *
        (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
  have hextra : 0 ≤ (1 + |t|) * (Z : ℝ) ^ (zetaZeroWidth + ε) := by positivity
  linarith only [htri_all, hhead_bd, htail_bd, hextra]

/-- Unconditional Stage-3 sub-square-root critical-line power saving `O((1 + |t|) Z^{3 / 8})` on
`jetClearedMoebiusDirichletPoly Z (1 / 2 + i t)`. -/
theorem unconditional_stage3_jetClearedMoebius_criticalLine_subSqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : ℕ}, 1 ≤ Z → ∀ t : ℝ,
      ‖jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) * (Z : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_zetaZeroWidth_le
      (ε := (1 / 80000 : ℝ)) (by norm_num)
  refine ⟨C, hC_pos, fun {Z} hZ1 t => (hC hZ1 t).trans ?_⟩
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hZ1) ?_) (by positivity)
  linarith [zetaZeroWidth_le_29993_div_80000]

/-- **Theorem 2c (All-Height Forward Smoothed Prime-Gas Strip-Width Bound):**
for every `ε > 0` and every `σ₀ ≤ σ₁` in `ℝ`, there exist `C > 0` and `N ∈ ℕ` such that for all
`X ≥ 1`, `σ ∈ [σ₀, σ₁]`, and `ω ∈ ℝ`,
`‖smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖ ≤ C (2 + |ω|)^N X^{1 / 2 + zetaZeroWidth + ε - 2σ}`. -/
theorem exists_norm_smoothedDyadicMode_le_zetaZeroWidth_allHeight
    {ε : ℝ} (hε : 0 < ε) {σ₀ σ₁ : ℝ} (hσ : σ₀ ≤ σ₁) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {X : ℕ}, 1 ≤ X →
      ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ ω : ℝ,
        let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
        ‖smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X‖ ≤
          C * (2 + |ω|) ^ N * (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ) := by
  obtain ⟨C_F, hCF_pos, hCF⟩ :=
    exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_zetaZeroWidth_le hε
  obtain ⟨C_z, N_z, hCz_pos, hNz1, _, hdζ⟩ := by
    obtain ⟨_, hdζ_cont, _, C_dζ, N₀, _, hCdζ_pos, hN₀1, _, hdζ_bd⟩ :=
      continuous_zeta_and_deriv_criticalLine_and_bounds
    exact ⟨C_dζ, N₀, hCdζ_pos, hN₀1, hdζ_cont, hdζ_bd⟩
  obtain ⟨_, hdζ_cont, _, _, _, _, _, _, _, _⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  set N : ℕ := N_z + 1
  have hc_strip : 1 / 2 - 2 * σ₁ ≤ 1 / 2 - 2 * σ₀ := by linarith
  obtain ⟨C_Φ, hCΦ_pos, hCΦ_bd⟩ :=
    exists_norm_smoothDyadicMellinSymbol_any_strip_le (N + 2) hc_strip
  set I_sq : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun _ => by positivity
  set C_amp : ℝ := C_z * C_F * (2 : ℝ) ^ N * (3 : ℝ) ^ (1 / 2 + ε) * C_Φ
  set C_tot : ℝ := (C_amp * (I_sq + 1)) / (2 * Real.pi) + 1
  refine ⟨C_tot, N, by dsimp only [C_tot, C_amp]; positivity, fun {X} hX1 σ hσ_mem ω => ?_⟩
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3X1 : 1 ≤ 3 * X := by omega
  have hcov : 3 * X < (3 * X + 1) ^ 1 := by simp
  rw [smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral σ ω hX1 h3X1 le_rfl hcov,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set c_σ : ℝ := 1 / 2 - 2 * σ
  have hc_mem : c_σ ∈ Set.Icc (1 / 2 - 2 * σ₁) (1 / 2 - 2 * σ₀) :=
    ⟨by dsimp only [c_σ]; linarith [hσ_mem.2], by dsimp only [c_σ]; linarith [hσ_mem.1]⟩
  let g₀ : ℝ → ℂ := fun t =>
    jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ (((c_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol (((c_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)
  set M_dom : ℝ := C_amp * (2 + |ω|) ^ N * (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ)
  have h3X_pow : ((3 * X : ℕ) : ℝ) ^ (zetaZeroWidth + ε) ≤
      (3 : ℝ) ^ (1 / 2 + ε) * (X : ℝ) ^ (zetaZeroWidth + ε) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hX_pos.le]
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (Real.rpow_nonneg hX_pos.le _)
    linarith [zetaZeroWidth_le_29993_div_80000]
  have hpt_dom : ∀ t : ℝ, ‖g₀ t‖ ≤ M_dom * (1 + (t + ω) ^ 2)⁻¹ := by
    intro t
    dsimp only [g₀]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : (((c_σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I).re = c_σ := by simp
    rw [hre]
    have hHB1 :
        ‖jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
          ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖jetClearedMoebiusDirichletPoly (3 * X)
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      unfold jetClearedHeathBrownSeries; simp [norm_mul]
    rw [hHB1]
    have h2t : 2 + |t| ≤ 2 * (2 + |ω|) * (1 + |t + ω|) := by
      have h1 := abs_sub (t + ω) ω
      rw [add_sub_cancel_right] at h1
      nlinarith [abs_nonneg (t + ω), abs_nonneg ω]
    have hpow_t : (2 + |t|) ^ N ≤
        (2 : ℝ) ^ N * (2 + |ω|) ^ N * (1 + |t + ω|) ^ N := by
      calc (2 + |t|) ^ N ≤ (2 * (2 + |ω|) * (1 + |t + ω|)) ^ N :=
            pow_le_pow_left₀ (by positivity) h2t N
        _ = _ := by rw [mul_pow, mul_pow]
    have hprod_t :
        ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_z * C_F * (3 : ℝ) ^ (1 / 2 + ε) * (2 : ℝ) ^ N * (2 + |ω|) ^ N *
          (X : ℝ) ^ (zetaZeroWidth + ε) * (1 + |t + ω|) ^ N := by
      have h1t : 1 + |t| ≤ 2 + |t| := by linarith
      calc _ ≤ (C_z * (2 + |t|) ^ N_z) *
                (C_F * (1 + |t|) * ((3 * X : ℕ) : ℝ) ^ (zetaZeroWidth + ε)) :=
            mul_le_mul (hdζ t) (hCF h3X1 t) (norm_nonneg _) (by positivity)
        _ ≤ (C_z * (2 + |t|) ^ N_z) *
              (C_F * (2 + |t|) * ((3 : ℝ) ^ (1 / 2 + ε) * (X : ℝ) ^ (zetaZeroWidth + ε))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul
                (mul_le_mul_of_nonneg_left h1t hCF_pos.le)
                h3X_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
              (by positivity)
        _ = C_z * C_F * (3 : ℝ) ^ (1 / 2 + ε) * (X : ℝ) ^ (zetaZeroWidth + ε) *
              (2 + |t|) ^ N := by
            dsimp only [N]; rw [pow_succ]; ring
        _ ≤ C_z * C_F * (3 : ℝ) ^ (1 / 2 + ε) * (X : ℝ) ^ (zetaZeroWidth + ε) *
              ((2 : ℝ) ^ N * (2 + |ω|) ^ N * (1 + |t + ω|) ^ N) :=
            mul_le_mul_of_nonneg_left hpow_t (by positivity)
        _ = _ := by ring
    have hΦ_t := hCΦ_bd c_σ hc_mem (t + ω)
    have hsq_u : 1 + (t + ω) ^ 2 ≤ (1 + |t + ω|) ^ 2 := by
      have : (t + ω) ^ 2 = |t + ω| ^ 2 := (sq_abs (t + ω)).symm
      nlinarith only [this, abs_nonneg (t + ω)]
    have hX_join : (X : ℝ) ^ (zetaZeroWidth + ε) * (X : ℝ) ^ c_σ =
        (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; dsimp only [c_σ]; ring
    calc _ ≤ (C_z * C_F * (3 : ℝ) ^ (1 / 2 + ε) * (2 : ℝ) ^ N * (2 + |ω|) ^ N *
                (X : ℝ) ^ (zetaZeroWidth + ε) * (1 + |t + ω|) ^ N) *
              (X : ℝ) ^ c_σ * (C_Φ / (1 + |t + ω|) ^ (N + 2)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hprod_t (Real.rpow_nonneg hX_pos.le _))
            hΦ_t (norm_nonneg _) (by positivity)
      _ = (C_amp * (2 + |ω|) ^ N * ((X : ℝ) ^ (zetaZeroWidth + ε) * (X : ℝ) ^ c_σ)) *
            ((1 + |t + ω|) ^ N / (1 + |t + ω|) ^ (N + 2)) := by
          dsimp only [C_amp]; ring
      _ = M_dom / (1 + |t + ω|) ^ 2 := by
          dsimp only [M_dom]
          rw [hX_join, pow_add (1 + |t + ω|) N 2]
          have hp : (0 : ℝ) < (1 + |t + ω|) ^ N := by positivity
          field_simp [hp.ne'] <;> ring
      _ ≤ M_dom / (1 + (t + ω) ^ 2) :=
          div_le_div_of_nonneg_left (by dsimp only [M_dom, C_amp]; positivity)
            (by positivity) hsq_u
      _ = M_dom * (1 + (t + ω) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hg_cont : Continuous g₀ := by
    have hF_cont : Continuous (fun t : ℝ =>
        jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      (fun z => (analyticAt_jetClearedMoebiusDirichletPoly (3 * X) z).differentiableAt).continuous.comp
        (by fun_prop)
    have hHB1_eq : (fun t : ℝ =>
        jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ =>
          -deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      funext t; unfold jetClearedHeathBrownSeries; simp
    have hHB1_cont : Continuous (fun t : ℝ =>
        jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [hHB1_eq]; exact (hdζ_cont.neg).mul hF_cont
    exact (hHB1_cont.mul (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
      (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
  have hdom_int : Integrable (fun t : ℝ => M_dom * (1 + (t + ω) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_add_right ω).const_mul M_dom
  have hg_int : Integrable g₀ :=
    Integrable.mono' hdom_int hg_cont.aestronglyMeasurable (Eventually.of_forall hpt_dom)
  have hint_le : ‖∫ t : ℝ, g₀ t‖ ≤ M_dom * I_sq := by
    calc ‖∫ t : ℝ, g₀ t‖
        ≤ ∫ t : ℝ, ‖g₀ t‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, M_dom * (1 + (t + ω) ^ 2)⁻¹ :=
          MeasureTheory.integral_mono hg_int.norm hdom_int hpt_dom
      _ = M_dom * I_sq := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) ω]
  have hM_nn : 0 ≤ (2 + |ω|) ^ N * (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ) := by positivity
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g₀ t‖
      ≤ (1 / (2 * Real.pi)) * (M_dom * (I_sq + 1)) :=
        mul_le_mul_of_nonneg_left
          (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith)
            (by dsimp only [M_dom, C_amp]; positivity)))
          (by positivity)
    _ = ((C_amp * (I_sq + 1)) / (2 * Real.pi)) *
          ((2 + |ω|) ^ N * (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ)) := by
        dsimp only [M_dom]; ring
    _ ≤ C_tot * (2 + |ω|) ^ N * (X : ℝ) ^ (1 / 2 + zetaZeroWidth + ε - 2 * σ) := by
        dsimp only [C_tot]
        nlinarith only [hM_nn]

/-! ### Part 3: Two-Way Blind-Free Integer-Lattice Balanced `K`-Fold Dual-Sieve Rulers and Single-Measure Critical-Line Poisson `L²(P₁)` Equivalences -/

/-- **Theorem 3a-i (Two-Way Blind-Free Integer-Lattice Equivalence for `smoothedDyadicVonMangoldtMode`):**
across all `0 < σ < 1 / 2` and `0 < α ≤ 1 / 2`, `zeroReSup ≤ 1 - α` holds if and only if for every
`ε > 0` and every `m ∈ ℤ`, `‖smoothedDyadicVonMangoldtMode (2σ - i m) X - smoothedDyadicSmoothMode (2σ - i m) X‖ = O_{m, ε}(X^{1 - 2σ - α + ε})`. -/
theorem zeroReSup_le_iff_integerLattice_smoothedDyadicMode
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    _root_.RHTower.zeroReSup ≤ 1 - α ↔
      ∀ ε : ℝ, 0 < ε → ∀ m : ℤ, ∃ K_m : ℝ, 0 < K_m ∧ ∀ X : ℕ, 16 ≤ X →
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
        ‖smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
          K_m * (X : ℝ) ^ (1 - 2 * σ - α + ε) := by
  constructor
  · intro hsup ε hε m
    have hw_le : zetaZeroWidth ≤ 1 / 2 - α := by
      rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
          (by linarith),
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le
          (by linarith)]
      linarith
    obtain ⟨C, N, hC_pos, hbd⟩ :=
      exists_norm_smoothedDyadicMode_le_zetaZeroWidth_allHeight hε (le_rfl : σ ≤ σ)
    refine ⟨C * (2 + |(m : ℝ)|) ^ N, by positivity, fun X hX16 => ?_⟩
    intro s₀
    have hX1 : 1 ≤ X := by omega
    have h1 := hbd hX1 σ ⟨le_rfl, le_rfl⟩ (m : ℝ)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX1) (by linarith)
  · intro hlat
    by_contra hgt
    replace hgt : 1 - α < _root_.RHTower.zeroReSup := not_le.mp hgt
    set ε : ℝ := min (α / 2) ((_root_.RHTower.zeroReSup - (1 - α)) / 2)
    have hε0 : 0 < ε := lt_min (half_pos hα0) (half_pos (sub_pos.mpr hgt))
    have hα'0 : 0 < α - ε := by
      have : ε ≤ α / 2 := min_le_left _ _; linarith
    have hα'_half : α - ε < 1 / 2 := by linarith
    have hle := zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
      hσ0 hσ1 hα'0 hα'_half fun m => by
        obtain ⟨K_m, hKm, hbd⟩ := hlat ε hε0 m
        refine ⟨K_m, hKm, fun X hX16 => ?_⟩
        simpa only [show 1 - 2 * σ - (α - ε) = 1 - 2 * σ - α + ε by ring] using hbd X hX16
    have : ε ≤ (_root_.RHTower.zeroReSup - (1 - α)) / 2 := min_le_right _ _
    linarith

/-- **Theorem 3a-ii (Two-Way Blind-Free Integer-Lattice Balanced `K`-Fold Dual-Sieve Equivalence for
`zeroReSup`):**
for every Heath–Brown order `K ≥ 1`, every `0 < δ < 1`, every `0 < σ < 1 / 2`, and every
`0 < α ≤ 1 / 2` (`Z_X = max(1, ⌊X^{(1 - δ) / K}⌋₊)`), `zeroReSup ≤ 1 - α` holds if and only if
`‖smoothedOrderKTypeIIMode Z_X K (2σ - i m) X‖ = O_{m, ε}(X^{1 - 2σ - α + ε})` across every integer
ordinate `m ∈ ℤ`. -/
theorem zeroReSup_le_iff_integerLattice_balancedOrderKTypeII
    {K : ℕ} (hK1 : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    _root_.RHTower.zeroReSup ≤ 1 - α ↔
      ∀ ε : ℝ, 0 < ε → ∀ m : ℤ, ∃ K_m : ℝ, 0 < K_m ∧ ∀ X : ℕ, 16 ≤ X →
        let Z_X : ℕ := max 1 ⌊(X : ℝ) ^ ((1 - δ) / (K : ℝ))⌋₊
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
        ‖smoothedOrderKTypeIIMode Z_X K s₀ X‖ ≤
          K_m * (X : ℝ) ^ (1 - 2 * σ - α + ε) := by
  rw [zeroReSup_le_iff_integerLattice_smoothedDyadicMode hσ0 hσ1 hα0 hα_half]
  -- By Voronoi at `A = ⌈3 / δ⌉₊ + 1`, `‖TypeI - Smooth‖ ≤ C_m X^{-1 - 2σ} ≤ C_m X^{1 - 2σ - α + ε}`:
  set A : ℕ := ⌈(3 : ℝ) / δ⌉₊ + 1
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  obtain ⟨C_vor, P_vor, hCvor_pos, hvor⟩ :=
    exists_norm_smoothedOrderKTypeIMode_sub_smoothMode_voronoi_le hA1 hK1 (le_rfl : σ ≤ σ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have htypeI_fixed : ∀ (m : ℤ) (X : ℕ), 16 ≤ X →
      let Z_X : ℕ := max 1 ⌊(X : ℝ) ^ ((1 - δ) / (K : ℝ))⌋₊
      let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
      ‖smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X‖ ≤
        (C_vor * (2 + |(m : ℝ)|) ^ P_vor) * (X : ℝ) ^ (-1 - 2 * σ) := by
    intro m X hX16 Z_X s₀
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hZ1 : 1 ≤ Z_X := le_max_left 1 _
    have hZX_le : (Z_X : ℝ) ≤ (X : ℝ) ^ ((1 - δ) / (K : ℝ)) := by
      dsimp only [Z_X]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow hX_ge1 (div_nonneg (by linarith) hK_pos.le))
        (Nat.floor_le (by positivity))
    have hZX_K_le : ((Z_X : ℝ) ^ (K * (A + 1))) ≤ (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (Z_X : ℝ) (K * (A + 1))]
      calc (Z_X : ℝ) ^ (((K * (A + 1) : ℕ) : ℝ))
          ≤ ((X : ℝ) ^ ((1 - δ) / (K : ℝ))) ^ (((K * (A + 1) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hZX_le (Nat.cast_nonneg _)
        _ = (X : ℝ) ^ (((1 - δ) / (K : ℝ)) * (((K * (A + 1) : ℕ) : ℝ))) :=
            (Real.rpow_mul hX_pos.le _ _).symm
        _ = (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
            congr 1; push_cast; field_simp [hK_pos.ne']
    have hexp : -(A : ℝ) - 2 * σ + (1 - δ) * ((A + 1 : ℕ) : ℝ) ≤ -1 - 2 * σ := by
      have hA_ge : (3 : ℝ) / δ ≤ ((A - 1 : ℕ) : ℝ) := by
        dsimp only [A]; rw [Nat.add_sub_cancel]; exact Nat.le_ceil _
      have hmul_δ := (div_le_iff₀ hδ0).mp hA_ge
      have hcastA : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hA1_cast : ((A + 1 : ℕ) : ℝ) = (A : ℝ) + 1 := by push_cast; rfl
      rw [hA1_cast]; nlinarith only [hmul_δ, hcastA, hδ0]
    calc ‖smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X‖
        ≤ C_vor * (2 + |(m : ℝ)|) ^ P_vor *
            (X : ℝ) ^ (-(A : ℝ) - 2 * σ) * ((Z_X : ℝ) ^ (K * (A + 1))) :=
          hvor hX1 hZ1 σ ⟨le_rfl, le_rfl⟩ (m : ℝ)
      _ ≤ C_vor * (2 + |(m : ℝ)|) ^ P_vor *
            (X : ℝ) ^ (-(A : ℝ) - 2 * σ) * (X : ℝ) ^ ((1 - δ) * ((A + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hZX_K_le (by positivity)
      _ = (C_vor * (2 + |(m : ℝ)|) ^ P_vor) *
            (X : ℝ) ^ (-(A : ℝ) - 2 * σ + (1 - δ) * ((A + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]
      _ ≤ (C_vor * (2 + |(m : ℝ)|) ^ P_vor) * (X : ℝ) ^ (-1 - 2 * σ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp) (by positivity)
  constructor <;> intro hlat ε hε m <;> obtain ⟨K_m, hKm_pos, hbd⟩ := hlat ε hε m
  · refine ⟨K_m + C_vor * (2 + |(m : ℝ)|) ^ P_vor, by positivity, fun X hX16 => ?_⟩
    intro Z_X s₀
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hsplit : smoothedOrderKTypeIIMode Z_X K s₀ X =
        (smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X) -
          (smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X) := by
      rw [smoothedDyadicVonMangoldtMode_eq_orderKTypeI_add_typeII Z_X K s₀ X]; ring
    rw [hsplit]
    have htri := norm_sub_le
      (smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X)
      (smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X)
    have hI := (htypeI_fixed m X hX16).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by positivity))
    have hfull := hbd X hX16
    linarith only [htri, hfull, hI]
  · refine ⟨K_m + C_vor * (2 + |(m : ℝ)|) ^ P_vor, by positivity, fun X hX16 => ?_⟩
    intro s₀
    set Z_X : ℕ := max 1 ⌊(X : ℝ) ^ ((1 - δ) / (K : ℝ))⌋₊
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hsplit : smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X =
        smoothedOrderKTypeIIMode Z_X K s₀ X +
          (smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X) := by
      rw [smoothedDyadicVonMangoldtMode_eq_orderKTypeI_add_typeII Z_X K s₀ X]; ring
    rw [hsplit]
    have htri := norm_add_le
      (smoothedOrderKTypeIIMode Z_X K s₀ X)
      (smoothedOrderKTypeIMode Z_X K s₀ X - smoothedDyadicSmoothMode s₀ X)
    have hI := (htypeI_fixed m X hX16).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) (by positivity))
    have hII := hbd X hX16
    linarith only [htri, hII, hI]

/-- **Theorem 3a-iii (Blind-Free Integer-Lattice Balanced `K`-Fold Dual-Sieve `RiemannHypothesis`
Equivalence):**
for every `K ≥ 1`, `0 < δ < 1`, and `0 < σ < 1 / 2`, `RiemannHypothesis` holds if and only if for
every `ε > 0` and every `m ∈ ℤ`,
`‖smoothedOrderKTypeIIMode Z_X K (2σ - i m) X‖ = O_{m, ε}(X^{1 / 2 - 2σ + ε})`. -/
theorem riemannHypothesis_iff_integerLattice_balancedOrderKTypeII
    {K : ℕ} (hK1 : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∀ m : ℤ, ∃ K_m : ℝ, 0 < K_m ∧ ∀ X : ℕ, 16 ≤ X →
        let Z_X : ℕ := max 1 ⌊(X : ℝ) ^ ((1 - δ) / (K : ℝ))⌋₊
        let s₀ : ℂ := ((2 * σ : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
        ‖smoothedOrderKTypeIIMode Z_X K s₀ X‖ ≤
          K_m * (X : ℝ) ^ (1 / 2 - 2 * σ + ε) := by
  have hrh_iff_sup : RiemannHypothesis ↔ _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
    constructor
    · intro hw0
      have h0 : zetaZeroWidth ≤ 0 := le_of_eq hw0
      rwa [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
        add_zero] at h0
    · intro hsup
      apply le_antisymm _ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
        add_zero]
      exact hsup
  rw [hrh_iff_sup, show (1 / 2 : ℝ) = 1 - (1 / 2 : ℝ) by norm_num,
    zeroReSup_le_iff_integerLattice_balancedOrderKTypeII hK1 hδ0 hδ1 hσ0 hσ1 (by norm_num) le_rfl]
  simp only [show 1 - 2 * σ - (1 / 2 : ℝ) = 1 / 2 - 2 * σ by ring]

/-- Summatory prefix `∑_{1 ≤ d ≤ k} μ̂_Z(d)` of `jetClearedMoebius Z`. -/
private def jetClearedMoebiusPrefix (Z k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 k, jetClearedMoebius Z d

/-- Exact Abel square identity for `jetClearedCriticalLinePoissonEnergy Z` (`Z ≥ 1`). -/
private lemma jetClearedCriticalLinePoissonEnergy_eq_abel_squares {Z : ℕ} (hZ1 : 1 ≤ Z) :
    jetClearedCriticalLinePoissonEnergy Z =
      (jetClearedMoebiusPrefix Z (32 * Z)) ^ 2 / ((32 * Z : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc 1 (32 * Z - 1),
          (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (jetClearedMoebiusPrefix Z k) ^ 2) := by
  unfold jetClearedCriticalLinePoissonEnergy
  have hpoly_eq : ∀ t : ℝ,
      jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        GaloisForLFunctions.ArithmeticInnerFunctionTheory.realDirichletPoly (32 * Z)
          (fun d => jetClearedMoebius Z d) (1 / 2 + ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold jetClearedMoebiusDirichletPoly
      GaloisForLFunctions.ArithmeticInnerFunctionTheory.realDirichletPoly
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2; norm_num
  simp_rw [hpoly_eq]
  rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.integral_dirichletPoly_norm_sq_poisson,
    GaloisForLFunctions.ArithmeticInnerFunctionTheory.dirichletGram_eq_abel_squares
      (by omega : 1 ≤ 32 * Z) (fun m => jetClearedMoebius Z m * (m : ℝ) ^ (-(0 : ℝ)))]
  simp only [neg_zero, Real.rpow_zero, mul_one]
  rfl

/-- Elementary power-sum bound `∑_{1 ≤ k ≤ M} k^{p - 1} ≤ (1 + 1 / η) M^p` whenever `0 < η ≤ p`
(`M ≥ 1`). -/
private lemma sum_Icc_rpow_sub_one_le {M : ℕ} (hM1 : 1 ≤ M) {p η : ℝ}
    (hη0 : 0 < η) (hη_le : η ≤ p) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (p - 1)) ≤ (1 + 1 / η) * (M : ℝ) ^ p := by
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  rcases le_or_gt 1 p with hp1 | hp1
  · calc (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (p - 1))
        ≤ ∑ _k ∈ Finset.Icc 1 M, (M : ℝ) ^ (p - 1) :=
          Finset.sum_le_sum fun k hk =>
            Real.rpow_le_rpow (Nat.cast_nonneg k)
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) (by linarith)
      _ = (M : ℝ) * (M : ℝ) ^ (p - 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 1 * (M : ℝ) ^ p := by
          nth_rw 1 [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos, one_mul]; congr 1; ring
      _ ≤ (1 + 1 / η) * (M : ℝ) ^ p :=
          mul_le_mul_of_nonneg_right (by linarith [div_pos zero_lt_one hη0])
            (Real.rpow_nonneg hM_pos.le _)
  · -- `0 < η ≤ p < 1`: `x^{p - 1}` is decreasing on `(0, ∞)`, compare `k ≥ 2` with `∫_{k-1}^k x^{p-1}`:
    have hp_pos : 0 < p := lt_of_lt_of_le hη0 hη_le
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hterm : ∀ k ∈ Finset.Icc 2 M,
        (k : ℝ) ^ (p - 1) ≤ ((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p) / p := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      set a : ℝ := ((k - 1 : ℕ) : ℝ)
      have ha1 : 1 ≤ a := Nat.one_le_cast.mpr (by omega)
      have ha_succ : (k : ℝ) = a + 1 := by
        dsimp only [a]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      rw [ha_succ]
      have hci : IntervalIntegrable (fun x : ℝ => p * x ^ (p - 1)) volume a (a + 1) :=
        (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
          fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0))).intervalIntegrable_of_Icc
          (by linarith)
      have hci1 : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume a (a + 1) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
          fun x hx => Or.inl (by linarith [ha1, hx.1] : x ≠ 0)).intervalIntegrable_of_Icc
          (by linarith)
      have hd : ∀ x ∈ Set.uIcc a (a + 1),
          HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x := by
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (ha1.trans hx.1)
        exact Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx0.ne')
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
      rw [intervalIntegral.integral_const_mul] at hftc
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
        (intervalIntegrable_const (c := (a + 1) ^ (p - 1))) hci1 fun x hx =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (ha1.trans hx.1)) hx.2
            (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
      rw [le_div_iff₀ hp_pos]
      nlinarith only [hftc, hmono, hp_pos]
    have htele :
        (∑ k ∈ Finset.Icc 2 M, (((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p))) ≤ (M : ℝ) ^ p := by
      have hbij : (∑ k ∈ Finset.Icc 2 M, (((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p))) =
          ∑ j ∈ Finset.range (M - 1), ((((j + 2 : ℕ) : ℝ) ^ p - ((j + 1 : ℕ) : ℝ) ^ p)) := by
        refine Finset.sum_nbij' (fun k => k - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h2, hM⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro j hj; have hjM := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk; have h2 := (Finset.mem_Icc.mp hk).1; omega
        · intro j _; omega
        · intro k hk; have h2 := (Finset.mem_Icc.mp hk).1
          congr 2 <;> congr 1 <;> omega
      rw [hbij]
      have hsub := Finset.sum_range_sub (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ p) (M - 1)
      have hcongr : (∑ j ∈ Finset.range (M - 1), ((((j + 2 : ℕ) : ℝ) ^ p - ((j + 1 : ℕ) : ℝ) ^ p))) =
          ∑ i ∈ Finset.range (M - 1), (((i + 1 + 1 : ℕ) : ℝ) ^ p - ((i + 1 : ℕ) : ℝ) ^ p) :=
        rfl
      rw [hcongr, hsub, show M - 1 + 1 = M by omega]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg 1) p]
    have hMp_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ p := Real.one_le_rpow hM_ge1 hp_pos.le
    have hinv_le : 1 / p ≤ 1 / η := one_div_le_one_div_of_le hη0 hη_le
    calc 1 + ∑ k ∈ Finset.Icc 2 M, (k : ℝ) ^ (p - 1)
        ≤ 1 + (∑ k ∈ Finset.Icc 2 M, (((k : ℝ) ^ p - ((k - 1 : ℕ) : ℝ) ^ p))) / p := by
          rw [Finset.sum_div]
          linarith [Finset.sum_le_sum hterm]
      _ ≤ (M : ℝ) ^ p + ((M : ℝ) ^ p) * (1 / p) := by
          rw [div_eq_mul_one_div]
          exact add_le_add hMp_ge1 (mul_le_mul_of_nonneg_right htele (by positivity))
      _ ≤ (M : ℝ) ^ p + ((M : ℝ) ^ p) * (1 / η) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hinv_le (by positivity)) _
      _ = (1 + 1 / η) * (M : ℝ) ^ p := by ring

/-- **Theorem 3b-i (Single-Measure Unshifted Critical-Line Poisson `L²(P₁)` Characterization of
`zeroReSup`):**
for every `0 ≤ θ₀ < 1 / 2`, `zeroReSup ≤ 1 / 2 + θ₀` holds if and only if for every `ε > 0`,
`∫ t : ℝ, ‖jetClearedMoebiusDirichletPoly Z (1 / 2 + i t)‖² P₁(t) dt = O_ε(Z^{2θ₀ + ε})` across all
`Z ≥ 1`. -/
theorem zeroReSup_le_iff_criticalLine_poissonL2_jetClearedMoebius
    {θ₀ : ℝ} (hθ₀_nn : 0 ≤ θ₀) (hθ₀_half : θ₀ < 1 / 2) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + θ₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ, 1 ≤ Z →
        jetClearedCriticalLinePoissonEnergy Z ≤ C * (Z : ℝ) ^ (2 * θ₀ + ε) := by
  constructor
  · -- Forward (`zeroReSup ≤ 1 / 2 + θ₀ ⇒ jetClearedCriticalLinePoissonEnergy Z ≤ C Z^{2θ₀ + ε}`):
    intro hsup ε hε
    have hw_le : zetaZeroWidth ≤ θ₀ := by
      rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hθ₀_nn,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
      exact hsup
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨K_m, hKm0, hKm⟩ :=
      GaloisForLFunctions.MultiscaleMollifiedZetaField.exists_norm_moebiusPoly_line_le hε2
    obtain ⟨C_oc, hCoc_pos, hCoc⟩ := exists_jetClearedOctaveCoeffs_zetaZeroWidth_le hε2
    -- Bound `|∑_{1 ≤ d ≤ k} μ(d)| ≤ 4 K_m k^{1/2 + θ₀ + ε/2}` via `norm_sum_range_smul_le`:
    have hmert_bd : ∀ k : ℕ, 1 ≤ k →
        |∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ)| ≤
          (4 * K_m + 1) * (k : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
      intro k hk1
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      let a_seq : ℕ → ℂ := fun i =>
        if i < k then
          (((ArithmeticFunction.moebius (i + 1) : ℝ) *
            ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        else 0
      let w_seq : ℕ → ℝ := fun i => ((i + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
      have hw0 : ∀ i : ℕ, 0 ≤ w_seq i := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hw_mono : Monotone w_seq := fun i j hij =>
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by norm_num)
      have hpart : ∀ j : ℕ, ‖∑ i ∈ Finset.range j, a_seq i‖ ≤
          2 * K_m * (k : ℝ) ^ (zetaZeroWidth + ε / 2) := by
        intro j
        set m_j : ℕ := min j k
        have hm_le : m_j ≤ k := min_le_right j k
        have hcap : (∑ i ∈ Finset.range j, a_seq i) =
            ∑ i ∈ Finset.range m_j,
              (((ArithmeticFunction.moebius (i + 1) : ℝ) *
                ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
          rcases le_total j k with hjk | hkj
          · have hm_eq : m_j = j := min_eq_left hjk
            rw [hm_eq]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hjk
            dsimp only [a_seq]; rw [if_pos hik]
          · have hm_eq : m_j = k := min_eq_right hkj
            rw [hm_eq]
            have hsub : Finset.range k ⊆ Finset.range j := Finset.range_mono hkj
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have hik : i < k := Finset.mem_range.mp hi
              dsimp only [a_seq]; rw [if_pos hik]
            · intro i _ hnot
              have hge : ¬ (i < k) := fun h => hnot (Finset.mem_range.mpr h)
              dsimp only [a_seq]; rw [if_neg hge]
        rw [hcap]
        rcases eq_or_ne m_j 0 with h0 | hj0
        · rw [h0]; simp; positivity
        · have hj1 : 1 ≤ m_j := Nat.pos_of_ne_zero hj0
          have hsum_eq :
              (∑ i ∈ Finset.range m_j,
                (((ArithmeticFunction.moebius (i + 1) : ℝ) *
                  ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
              ((moebiusSqrtPrefix m_j : ℝ) : ℂ) := by
            unfold moebiusSqrtPrefix
            rw [Complex.ofReal_sum]
            refine Finset.sum_nbij' (fun i => i + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
            · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
              exact Finset.mem_range.mpr (by omega)
            · intro i _; omega
            · intro d hd; have h1 := (Finset.mem_Icc.mp hd).1; omega
            · intro i _; rfl
          rw [hsum_eq, ofReal_moebiusSqrtPrefix_eq_moebiusPoly_zero]
          have h1 := hKm m_j 0 hj1
          rw [abs_zero, add_zero, mul_one] at h1
          calc _ ≤ 2 * (m_j : ℝ) ^ (zetaZeroWidth + ε / 2) * K_m := h1
            _ = 2 * K_m * (m_j : ℝ) ^ (zetaZeroWidth + ε / 2) := by ring
            _ ≤ 2 * K_m * (k : ℝ) ^ (zetaZeroWidth + ε / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_le)
                    (by linarith [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg]))
                  (by positivity)
      have hab := GaloisForLFunctions.MultiscaleMollifiedZetaField.norm_sum_range_smul_le
        hw0 hw_mono hpart k
      have hsum_mert :
          (∑ i ∈ Finset.range k, w_seq i • a_seq i) =
            (((∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_nbij' (fun i => i + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
        · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
          exact Finset.mem_range.mpr (by omega)
        · intro i _; omega
        · intro d hd; have h1 := (Finset.mem_Icc.mp hd).1; omega
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          dsimp only [w_seq, a_seq]
          rw [if_pos hik, Complex.real_smul, ← Complex.ofReal_mul]
          congr 1
          have hcancel : ((i + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add hi_pos, add_neg_cancel, Real.rpow_zero]
          calc ((i + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                  ((ArithmeticFunction.moebius (i + 1) : ℝ) *
                    ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
              = (ArithmeticFunction.moebius (i + 1) : ℝ) *
                  (((i + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                    ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
            _ = (ArithmeticFunction.moebius (i + 1) : ℝ) := by rw [hcancel, mul_one]
      rw [hsum_mert, Complex.norm_real, Real.norm_eq_abs] at hab
      have hwk : w_seq (k - 1) = (k : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp only [w_seq]; congr 2; omega
      rw [hwk] at hab
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc |∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ)|
          ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) * (2 * K_m * (k : ℝ) ^ (zetaZeroWidth + ε / 2)) := hab
        _ = 4 * K_m * (k : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
            have : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (zetaZeroWidth + ε / 2) =
                (k : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
              rw [← Real.rpow_add hk_pos]; congr 1; ring
            calc _ = 4 * K_m * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (zetaZeroWidth + ε / 2)) := by
                      ring
              _ = _ := by rw [this]
        _ ≤ (4 * K_m + 1) * (k : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
            have hmono := Real.rpow_le_rpow_of_exponent_le hk_ge1
              (by linarith : 1 / 2 + zetaZeroWidth + ε / 2 ≤ 1 / 2 + θ₀ + ε / 2)
            have hpos := Real.rpow_nonneg hk_pos.le (1 / 2 + θ₀ + ε / 2)
            nlinarith only [hmono, hKm0, hpos]
    -- Bound `|jetClearedMoebiusPrefix Z k| ≤ C_p * k^{1/2 + θ₀ + ε/2}` for all `1 ≤ k ≤ 32 Z`:
    set C_p : ℝ := 4 * K_m + 27 * C_oc + 2
    have hpref_bd : ∀ {Z k : ℕ}, 1 ≤ Z → 1 ≤ k → k ≤ 32 * Z →
        |jetClearedMoebiusPrefix Z k| ≤ C_p * (k : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
      intro Z k hZ1 hk1 hk_hi
      have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
      have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
      by_cases hkZ : k ≤ Z
      · have heq : jetClearedMoebiusPrefix Z k =
            ∑ d ∈ Finset.Icc 1 k, (ArithmeticFunction.moebius d : ℝ) := by
          unfold jetClearedMoebiusPrefix
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hd1, hdk⟩ := Finset.mem_Icc.mp hd
          unfold jetClearedMoebius
          simp only [ArithmeticFunction.coe_mk, if_neg (show d ≠ 0 by omega),
            if_pos (le_trans hdk hkZ)]
        rw [heq]
        refine (hmert_bd k hk1).trans (mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        dsimp only [C_p]; linarith
      · have hZ_lt_k : Z < k := not_le.mp hkZ
        obtain ⟨hH1_ge1, hH2_ge1, _, _, _⟩ := jetClearedOctaveSeparation hZ1
        obtain ⟨_, _, hc2_le, hc1_le⟩ := hCoc Z hZ1
        have hsp : Finset.Icc 1 k = Finset.Icc 1 Z ∪ Finset.Icc (Z + 1) k := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 Z) (Finset.Icc (Z + 1) k) := by
          rw [Finset.disjoint_left]
          intro d hd1 hd2
          have h1 := (Finset.mem_Icc.mp hd1).2
          have h2 := (Finset.mem_Icc.mp hd2).1
          omega
        unfold jetClearedMoebiusPrefix
        rw [hsp, Finset.sum_union hdj]
        have hhead_Z :
            (∑ d ∈ Finset.Icc 1 Z, jetClearedMoebius Z d) =
              ∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius d : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          obtain ⟨hd1, hdZ⟩ := Finset.mem_Icc.mp hd
          unfold jetClearedMoebius
          simp only [ArithmeticFunction.coe_mk, if_neg (show d ≠ 0 by omega), if_pos hdZ]
        rw [hhead_Z]
        -- Subset `Finset.Icc (Z + 1) k ⊆ Finset.Icc (Z + 1) (32 * Z)`:
        have hsub_tail :
            |∑ d ∈ Finset.Icc (Z + 1) k, jetClearedMoebius Z d| ≤
              ∑ d ∈ Finset.Icc (Z + 1) (32 * Z), |jetClearedMoebius Z d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right hk_hi) (fun _ _ _ => abs_nonneg _))
        have hsum_32 :
            (∑ d ∈ Finset.Icc (Z + 1) (32 * Z), |jetClearedMoebius Z d|) ≤
              27 * C_oc * (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
          have hsp1 : Finset.Icc (Z + 1) (32 * Z) =
              Finset.Icc (Z + 1) (4 * Z) ∪
                (Finset.Icc (4 * Z + 1) (8 * Z) ∪ Finset.Icc (8 * Z + 1) (32 * Z)) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj1 : Disjoint (Finset.Icc (Z + 1) (4 * Z))
              (Finset.Icc (4 * Z + 1) (8 * Z) ∪ Finset.Icc (8 * Z + 1) (32 * Z)) := by
            rw [Finset.disjoint_left]; intro d hd1 hd2
            have h1 := (Finset.mem_Icc.mp hd1).2
            rcases Finset.mem_union.mp hd2 with h2 | h2 <;>
              (have := (Finset.mem_Icc.mp h2).1; omega)
          have hdj2 : Disjoint (Finset.Icc (4 * Z + 1) (8 * Z))
              (Finset.Icc (8 * Z + 1) (32 * Z)) := by
            rw [Finset.disjoint_left]; intro d hd1 hd2
            have h1 := (Finset.mem_Icc.mp hd1).2
            have h2 := (Finset.mem_Icc.mp hd2).1
            omega
          rw [hsp1, Finset.sum_union hdj1, Finset.sum_union hdj2]
          have hmid0 : (∑ d ∈ Finset.Icc (4 * Z + 1) (8 * Z), |jetClearedMoebius Z d|) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd
            unfold jetClearedMoebius; simp only [ArithmeticFunction.coe_mk]
            split_ifs <;> first | simp | omega
          rw [hmid0, zero_add]
          have ho1 : (∑ d ∈ Finset.Icc (Z + 1) (4 * Z), |jetClearedMoebius Z d|) ≤
              3 * C_oc * (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
            calc (∑ d ∈ Finset.Icc (Z + 1) (4 * Z), |jetClearedMoebius Z d|)
                ≤ ∑ _d ∈ Finset.Icc (Z + 1) (4 * Z), |jetClearedCoeffLower Z| := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd
                  have hv : jetClearedMoebius Z d =
                      jetClearedCoeffLower Z / lowerOctaveHarmonic Z := by
                    unfold jetClearedMoebius; simp only [ArithmeticFunction.coe_mk]
                    split_ifs <;> first | rfl | omega
                  rw [hv, abs_div, abs_of_pos (by linarith)]
                  exact div_le_self (abs_nonneg _) hH1_ge1
              _ = 3 * (Z : ℝ) * |jetClearedCoeffLower Z| := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  have : 4 * Z + 1 - (Z + 1) = 3 * Z := by omega
                  rw [this]; push_cast; ring
              _ ≤ 3 * (Z : ℝ) * (C_oc * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2)) :=
                  mul_le_mul_of_nonneg_left hc1_le (by positivity)
              _ = 3 * C_oc * (Z : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
                  have hj : (Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2) =
                      (Z : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
                    nth_rw 1 [← Real.rpow_one (Z : ℝ)]
                    rw [← Real.rpow_add hZ_pos]; congr 1; ring
                  calc _ = 3 * C_oc * ((Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2)) := by
                            ring
                    _ = _ := by rw [hj]
              _ ≤ 3 * C_oc * (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith)) (by positivity)
          have ho2 : (∑ d ∈ Finset.Icc (8 * Z + 1) (32 * Z), |jetClearedMoebius Z d|) ≤
              24 * C_oc * (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) := by
            calc (∑ d ∈ Finset.Icc (8 * Z + 1) (32 * Z), |jetClearedMoebius Z d|)
                ≤ ∑ _d ∈ Finset.Icc (8 * Z + 1) (32 * Z), |jetClearedCoeffUpper Z| := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd
                  have hv : jetClearedMoebius Z d =
                      jetClearedCoeffUpper Z / upperOctaveHarmonic Z := by
                    unfold jetClearedMoebius; simp only [ArithmeticFunction.coe_mk]
                    split_ifs <;> first | rfl | omega
                  rw [hv, abs_div, abs_of_pos (by linarith)]
                  exact div_le_self (abs_nonneg _) hH2_ge1
              _ = 24 * (Z : ℝ) * |jetClearedCoeffUpper Z| := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  have : 32 * Z + 1 - (8 * Z + 1) = 24 * Z := by omega
                  rw [this]; push_cast; ring
              _ ≤ 24 * (Z : ℝ) * (C_oc * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2)) :=
                  mul_le_mul_of_nonneg_left hc2_le (by positivity)
              _ = 24 * C_oc * (Z : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
                  have hj : (Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2) =
                      (Z : ℝ) ^ (1 / 2 + zetaZeroWidth + ε / 2) := by
                    nth_rw 1 [← Real.rpow_one (Z : ℝ)]
                    rw [← Real.rpow_add hZ_pos]; congr 1; ring
                  calc _ = 24 * C_oc * ((Z : ℝ) * (Z : ℝ) ^ (zetaZeroWidth - 1 / 2 + ε / 2)) := by
                            ring
                    _ = _ := by rw [hj]
              _ ≤ 24 * C_oc * (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith)) (by positivity)
          linarith only [ho1, ho2]
        have htri := abs_add_le
          (∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius d : ℝ))
          (∑ d ∈ Finset.Icc (Z + 1) k, jetClearedMoebius Z d)
        have hZ_le_k : (Z : ℝ) ^ (1 / 2 + θ₀ + ε / 2) ≤ (k : ℝ) ^ (1 / 2 + θ₀ + ε / 2) :=
          Real.rpow_le_rpow hZ_pos.le (Nat.cast_le.mpr hZ_lt_k.le) (by positivity)
        have hmZ := (hmert_bd Z hZ1).trans
          (mul_le_mul_of_nonneg_left hZ_le_k (by positivity))
        have htZ := (hsub_tail.trans hsum_32).trans
          (mul_le_mul_of_nonneg_left hZ_le_k (by positivity))
        have hk_nn : 0 ≤ (k : ℝ) ^ (1 / 2 + θ₀ + ε / 2) :=
          Real.rpow_nonneg (Nat.cast_nonneg k) _
        dsimp only [C_p]
        linarith only [htri, hmZ, htZ, hk_nn]
    -- Assemble `jetClearedCriticalLinePoissonEnergy_eq_abel_squares`:
    set C_E : ℝ := C_p ^ 2 * (2 + 1 / ε) * (32 : ℝ) ^ (2 * θ₀ + ε) + 1
    refine ⟨C_E, by dsimp only [C_E, C_p]; positivity, fun Z hZ1 => ?_⟩
    rw [jetClearedCriticalLinePoissonEnergy_eq_abel_squares hZ1]
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ1
    have h32Z_pos : (0 : ℝ) < ((32 * Z : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_bd : ∀ k : ℕ, 1 ≤ k → k ≤ 32 * Z →
        (jetClearedMoebiusPrefix Z k) ^ 2 ≤
          C_p ^ 2 * (k : ℝ) ^ (1 + 2 * θ₀ + ε) := by
      intro k hk1 hk_hi
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpref_bd hZ1 hk1 hk_hi) 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _) 2,
        ← Real.rpow_mul hk_pos.le] at h1
      simpa only [show (1 / 2 + θ₀ + ε / 2) * ((2 : ℕ) : ℝ) = 1 + 2 * θ₀ + ε by
        push_cast; ring] using h1
    have htop_term :
        (jetClearedMoebiusPrefix Z (32 * Z)) ^ 2 / ((32 * Z : ℕ) : ℝ) ≤
          C_p ^ 2 * ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε) := by
      rw [div_le_iff₀ h32Z_pos]
      calc (jetClearedMoebiusPrefix Z (32 * Z)) ^ 2
          ≤ C_p ^ 2 * ((32 * Z : ℕ) : ℝ) ^ (1 + 2 * θ₀ + ε) :=
            hsq_bd (32 * Z) (by omega) le_rfl
        _ = C_p ^ 2 * ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε) * ((32 * Z : ℕ) : ℝ) := by
            rw [show 1 + 2 * θ₀ + ε = (2 * θ₀ + ε) + 1 by ring,
              Real.rpow_add h32Z_pos, Real.rpow_one]
            ring
    have hsum_terms :
        (∑ k ∈ Finset.Icc 1 (32 * Z - 1),
          (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (jetClearedMoebiusPrefix Z k) ^ 2)) ≤
          C_p ^ 2 * (1 + 1 / ε) * ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε) := by
      calc (∑ k ∈ Finset.Icc 1 (32 * Z - 1),
              (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (jetClearedMoebiusPrefix Z k) ^ 2))
          ≤ ∑ k ∈ Finset.Icc 1 (32 * Z),
              (C_p ^ 2 * (k : ℝ) ^ ((2 * θ₀ + ε) - 1)) := by
            calc _ ≤ ∑ k ∈ Finset.Icc 1 (32 * Z - 1),
                      (C_p ^ 2 * (k : ℝ) ^ ((2 * θ₀ + ε) - 1)) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
                  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
                  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                  have hinv_diff : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (k : ℝ) ^ (-(2 : ℝ)) := by
                    have hd1 : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ =
                        1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                      push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)] <;> ring
                    have hd2 : (k : ℝ) ^ (-(2 : ℝ)) = 1 / ((k : ℝ) * (k : ℝ)) := by
                      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
                        Real.rpow_neg hk_pos.le, Real.rpow_natCast, sq, one_div]
                    rw [hd1, hd2]
                    exact one_div_le_one_div_of_le (by positivity)
                      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hk_pos.le)
                  have hdiff_nn : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ :=
                    sub_nonneg.mpr (inv_anti₀ hk_pos (Nat.cast_le.mpr (by omega)))
                  calc ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (jetClearedMoebiusPrefix Z k) ^ 2
                      ≤ (k : ℝ) ^ (-(2 : ℝ)) * (C_p ^ 2 * (k : ℝ) ^ (1 + 2 * θ₀ + ε)) :=
                        mul_le_mul hinv_diff (hsq_bd k hk1 (by omega))
                          (sq_nonneg _) (Real.rpow_nonneg hk_pos.le _)
                    _ = C_p ^ 2 * (k : ℝ) ^ ((2 * θ₀ + ε) - 1) := by
                        have hj : (k : ℝ) ^ (-(2 : ℝ)) * (k : ℝ) ^ (1 + 2 * θ₀ + ε) =
                            (k : ℝ) ^ ((2 * θ₀ + ε) - 1) := by
                          rw [← Real.rpow_add hk_pos]; congr 1; ring
                        calc _ = C_p ^ 2 *
                                  ((k : ℝ) ^ (-(2 : ℝ)) * (k : ℝ) ^ (1 + 2 * θ₀ + ε)) := by ring
                          _ = _ := by rw [hj]
              _ ≤ ∑ k ∈ Finset.Icc 1 (32 * Z),
                    (C_p ^ 2 * (k : ℝ) ^ ((2 * θ₀ + ε) - 1)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
                    (fun _ _ _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = C_p ^ 2 * ∑ k ∈ Finset.Icc 1 (32 * Z), (k : ℝ) ^ ((2 * θ₀ + ε) - 1) := by
            rw [← Finset.mul_sum]
        _ ≤ C_p ^ 2 * ((1 + 1 / ε) * ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε)) :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_rpow_sub_one_le (by omega) hε (by linarith)) (sq_nonneg C_p)
        _ = C_p ^ 2 * (1 + 1 / ε) * ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε) := by ring
    have h32_split : ((32 * Z : ℕ) : ℝ) ^ (2 * θ₀ + ε) =
        (32 : ℝ) ^ (2 * θ₀ + ε) * (Z : ℝ) ^ (2 * θ₀ + ε) := by
      push_cast; exact Real.mul_rpow (by norm_num) hZ_pos.le
    rw [h32_split] at htop_term hsum_terms
    have hZp_nn : 0 ≤ (Z : ℝ) ^ (2 * θ₀ + ε) := Real.rpow_nonneg hZ_pos.le _
    dsimp only [C_E]
    linarith only [htop_term, hsum_terms, hZp_nn]
  · -- Reverse (`jetClearedCriticalLinePoissonEnergy Z ≤ C Z^{2θ₀ + ε} ⇒ zeroReSup ≤ 1 / 2 + θ₀`):
    intro hL2
    -- Prove `zeroReSup ≤ 1 / 2 + θ'` for every `θ' ∈ (θ₀, 1 / 2)` (handling `θ₀ = 0` and `θ₀ > 0` uniformly):
    by_contra hgt
    replace hgt : 1 / 2 + θ₀ < _root_.RHTower.zeroReSup := not_le.mp hgt
    set Δ : ℝ := min (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀) / 2
    have hΔ0 : 0 < Δ := half_pos (lt_min (sub_pos.mpr hgt) (sub_pos.mpr hθ₀_half))
    set α : ℝ := 1 / 2 - θ₀ - Δ
    have hα0 : 0 < α := by
      have : 2 * Δ ≤ 1 / 2 - θ₀ := by
        dsimp only [Δ]
        linarith [min_le_right (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀)]
      dsimp only [α]; linarith
    have hα_half : α < 1 / 2 := by dsimp only [α]; linarith
    have hsup_gt : 1 - α < _root_.RHTower.zeroReSup := by
      have : 2 * Δ ≤ _root_.RHTower.zeroReSup - (1 / 2 + θ₀) := by
        dsimp only [Δ]
        linarith [min_le_left (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀)]
      dsimp only [α]; linarith
    obtain ⟨C_E, hCE_pos, hCE_bd⟩ := hL2 (2 * Δ) (by positivity)
    obtain ⟨_, hdζ_cont, _, C_dζ, N₀, _, hCdζ_pos, _, _, hdζ_bd⟩ :=
      continuous_zeta_and_deriv_criticalLine_and_bounds
    obtain ⟨C_Φ, hCΦ_pos, hCΦ_bd⟩ :=
      exists_norm_smoothDyadicMellinSymbol_any_strip_le (N₀ + 2) (le_rfl : (0 : ℝ) ≤ 0)
    -- `P₁(t) ≥ 0` and `∫ t : ℝ, P₁(t) = 1`:
    have hP1_eq : ∀ t : ℝ,
        _root_.RHTower.halfPlanePoissonKernel 1 t = 1 / (2 * Real.pi * (1 / 4 + t ^ 2)) := by
      intro t
      unfold _root_.RHTower.halfPlanePoissonKernel
      simp only [Complex.one_re, Complex.one_im, sub_zero]
      have h1 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
      have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
      field_simp [h1.ne', hπ.ne'] <;> ring
    have hP1_nn : ∀ t : ℝ, 0 ≤ _root_.RHTower.halfPlanePoissonKernel 1 t := fun t => by
      rw [hP1_eq t]; positivity
    have hP1_int1 : ∫ t : ℝ, _root_.RHTower.halfPlanePoissonKernel 1 t = 1 := by
      have h0 :=
        GaloisForLFunctions.ArithmeticInnerFunctionTheory.integral_cos_mul_halfPlanePoissonKernel_one 0
      simpa using h0
    have hP1_integrable : Integrable (_root_.RHTower.halfPlanePoissonKernel 1) := by
      refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
        (by
          have heq : _root_.RHTower.halfPlanePoissonKernel 1 =
              fun t : ℝ => 1 / (2 * Real.pi * (1 / 4 + t ^ 2)) := funext hP1_eq
          rw [heq]
          exact (continuous_const.div (by fun_prop) fun t => by positivity).aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (hP1_nn t), hP1_eq t]
      have h1 : 1 + t ^ 2 ≤ 4 * (1 / 4 + t ^ 2) := by nlinarith [sq_nonneg t]
      have h2 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
      have h3 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      rw [show (2 / Real.pi) * (1 + t ^ 2)⁻¹ = 4 / (2 * Real.pi * (1 + t ^ 2)) by
        field_simp [Real.pi_ne_zero, h3.ne'] <;> ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1, Real.pi_pos]
    have hsup_le := zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
      (σ := 1 / 4) (α := α) (by norm_num) (by norm_num) hα0 hα_half fun m => by
        set A_m : ℝ :=
          C_dζ * (3 + |(m : ℝ)|) ^ N₀ * C_Φ * (2 * Real.pi * (2 + |(m : ℝ)|) ^ 2)
        set K_m : ℝ :=
          (A_m / (2 * Real.pi)) * Real.sqrt C_E * (3 : ℝ) ^ (θ₀ + Δ) + 1
        refine ⟨K_m, by dsimp only [K_m, A_m]; positivity, fun X hX16 => ?_⟩
        intro s₀
        have hX1 : 1 ≤ X := by omega
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
        have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h3X1 : 1 ≤ 3 * X := by omega
        have hcov : 3 * X < (3 * X + 1) ^ 1 := by simp
        have hrep := smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral
          (1 / 4 : ℝ) (m : ℝ) hX1 h3X1 le_rfl hcov
        have hs_eq : (((2 * (1 / 4 : ℝ) : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I) = s₀ := rfl
        have hc0 : (1 / 2 - 2 * (1 / 4 : ℝ) : ℝ) = 0 := by norm_num
        rw [hs_eq, hc0] at hrep
        rw [hrep, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        let g_m : ℝ → ℂ := fun t =>
          jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)
        -- Pointwise kernel domination `‖g_m t‖ ≤ A_m * ‖F_{3 X}(1/2 + i t)‖ * P₁(t)`:
        have hpt_P1 : ∀ t : ℝ,
            ‖g_m t‖ ≤
              A_m * ‖jetClearedMoebiusDirichletPoly (3 * X)
                  (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                _root_.RHTower.halfPlanePoissonKernel 1 t := by
          intro t
          dsimp only [g_m]
          rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
            Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
          have hre0 : (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [hre0, Real.rpow_zero, mul_one]
          have hHB1 :
              ‖jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
                ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                  ‖jetClearedMoebiusDirichletPoly (3 * X)
                    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
            unfold jetClearedHeathBrownSeries; simp [norm_mul]
          rw [hHB1]
          have h2t : 2 + |t| ≤ (3 + |(m : ℝ)|) * (1 + |t + (m : ℝ)|) := by
            have h1 := abs_sub (t + (m : ℝ)) (m : ℝ)
            rw [add_sub_cancel_right] at h1
            nlinarith [abs_nonneg (t + (m : ℝ)), abs_nonneg (m : ℝ)]
          have hpow_t : (2 + |t|) ^ N₀ ≤
              (3 + |(m : ℝ)|) ^ N₀ * (1 + |t + (m : ℝ)|) ^ N₀ :=
            (pow_le_pow_left₀ (by positivity) h2t N₀).trans_eq (mul_pow _ _ N₀)
          have hΦ_t := hCΦ_bd 0 ⟨le_rfl, le_rfl⟩ (t + (m : ℝ))
          rw [Complex.ofReal_zero] at hΦ_t ⊢
          have hP_shift :
              1 / (1 + |t + (m : ℝ)|) ^ 2 ≤
                (2 * Real.pi * (2 + |(m : ℝ)|) ^ 2) *
                  _root_.RHTower.halfPlanePoissonKernel 1 t := by
            rw [hP1_eq t]
            have hpos1 : (0 : ℝ) < (1 + |t + (m : ℝ)|) ^ 2 := by positivity
            have hpos2 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
            have hsimp :
                (2 * Real.pi * (2 + |(m : ℝ)|) ^ 2) *
                    (1 / (2 * Real.pi * (1 / 4 + t ^ 2))) =
                  (2 + |(m : ℝ)|) ^ 2 / (1 / 4 + t ^ 2) := by
              field_simp [Real.pi_ne_zero, hpos2.ne'] <;> ring
            rw [hsimp, div_le_div_iff₀ hpos1 hpos2, one_mul]
            have habs_t : |t| ≤ (1 + |(m : ℝ)|) * (1 + |t + (m : ℝ)|) := by
              have h1 := abs_sub (t + (m : ℝ)) (m : ℝ)
              rw [add_sub_cancel_right] at h1
              nlinarith [abs_nonneg (t + (m : ℝ)), abs_nonneg (m : ℝ)]
            have hsq_t : t ^ 2 ≤ (1 + |(m : ℝ)|) ^ 2 * (1 + |t + (m : ℝ)|) ^ 2 := by
              rw [← sq_abs t]
              exact (pow_le_pow_left₀ (abs_nonneg t) habs_t 2).trans_eq (mul_pow _ _ 2)
            have h1_le : (1 : ℝ) ≤ (1 + |t + (m : ℝ)|) ^ 2 :=
              one_le_pow₀ (by linarith [abs_nonneg (t + (m : ℝ))])
            nlinarith only [hsq_t, h1_le, abs_nonneg (m : ℝ)]
          have hkern :
              ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                  ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
                A_m * _root_.RHTower.halfPlanePoissonKernel 1 t := by
            calc ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                    ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖
                ≤ (C_dζ * ((3 + |(m : ℝ)|) ^ N₀ * (1 + |t + (m : ℝ)|) ^ N₀)) *
                    (C_Φ / (1 + |t + (m : ℝ)|) ^ (N₀ + 2)) :=
                  mul_le_mul
                    ((hdζ_bd t).trans (mul_le_mul_of_nonneg_left hpow_t hCdζ_pos.le))
                    hΦ_t (norm_nonneg _) (by positivity)
              _ = (C_dζ * (3 + |(m : ℝ)|) ^ N₀ * C_Φ) *
                    (1 / (1 + |t + (m : ℝ)|) ^ 2) := by
                  rw [pow_add (1 + |t + (m : ℝ)|) N₀ 2]
                  have hp : (0 : ℝ) < (1 + |t + (m : ℝ)|) ^ N₀ := by positivity
                  field_simp [hp.ne'] <;> ring
              _ ≤ (C_dζ * (3 + |(m : ℝ)|) ^ N₀ * C_Φ) *
                    ((2 * Real.pi * (2 + |(m : ℝ)|) ^ 2) *
                      _root_.RHTower.halfPlanePoissonKernel 1 t) :=
                  mul_le_mul_of_nonneg_left hP_shift (by positivity)
              _ = A_m * _root_.RHTower.halfPlanePoissonKernel 1 t := by
                  dsimp only [A_m]; ring
          calc (‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                  ‖jetClearedMoebiusDirichletPoly (3 * X)
                    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
                ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖
              = (‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                  ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) *
                ‖jetClearedMoebiusDirichletPoly (3 * X)
                  (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by ring
            _ ≤ (A_m * _root_.RHTower.halfPlanePoissonKernel 1 t) *
                  ‖jetClearedMoebiusDirichletPoly (3 * X)
                    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
                mul_le_mul_of_nonneg_right hkern (norm_nonneg _)
            _ = _ := by ring
        -- AM–GM Cauchy–Schwarz against `P₁`:
        set B_X : ℝ := Real.sqrt (C_E * ((3 * X : ℕ) : ℝ) ^ (2 * θ₀ + 2 * Δ))
        have hBX_pos : 0 < B_X := Real.sqrt_pos.mpr (by positivity)
        have hBX_sq : B_X ^ 2 = C_E * ((3 * X : ℕ) : ℝ) ^ (2 * θ₀ + 2 * Δ) :=
          Real.sq_sqrt (by positivity)
        have hF_cont : Continuous (fun t : ℝ =>
            jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          ((show Differentiable ℂ (jetClearedMoebiusDirichletPoly (3 * X)) from
              fun z => (analyticAt_jetClearedMoebiusDirichletPoly (3 * X) z).differentiableAt).continuous).comp
            (by fun_prop)
        -- Uniform height-independent bound on `‖F_{3 X}(1 / 2 + i t)‖` for integrability against `P₁`:
        set M_unif : ℝ := ∑ d ∈ Finset.Icc 1 (32 * (3 * X)), |jetClearedMoebius (3 * X) d|
        have hF_unif : ∀ t : ℝ,
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              M_unif := by
          intro t
          unfold jetClearedMoebiusDirichletPoly
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
          have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
          rw [hre]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1)
              (by norm_num))
        have hF2_P1_int : Integrable (fun t : ℝ =>
            ‖jetClearedMoebiusDirichletPoly (3 * X)
                (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
              _root_.RHTower.halfPlanePoissonKernel 1 t) := by
          refine (hP1_integrable.const_mul (M_unif ^ 2)).mono'
            ((hF_cont.norm.pow 2).mul
              (by
                have heq : _root_.RHTower.halfPlanePoissonKernel 1 =
                    fun t : ℝ => 1 / (2 * Real.pi * (1 / 4 + t ^ 2)) := funext hP1_eq
                rw [heq]
                exact continuous_const.div (by fun_prop) fun _ => by positivity)).aestronglyMeasurable
            (Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hP1_nn t))]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hF_unif t) 2) (hP1_nn t)
        have hdom_amgm : Integrable (fun t : ℝ =>
            A_m * ((B_X / 2) * _root_.RHTower.halfPlanePoissonKernel 1 t +
              (1 / (2 * B_X)) *
                (‖jetClearedMoebiusDirichletPoly (3 * X)
                    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
                  _root_.RHTower.halfPlanePoissonKernel 1 t))) :=
          ((hP1_integrable.const_mul (B_X / 2)).add
            (hF2_P1_int.const_mul (1 / (2 * B_X)))).const_mul A_m
        have hpt_amgm : ∀ t : ℝ,
            ‖g_m t‖ ≤
              A_m * ((B_X / 2) * _root_.RHTower.halfPlanePoissonKernel 1 t +
                (1 / (2 * B_X)) *
                  (‖jetClearedMoebiusDirichletPoly (3 * X)
                      (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
                    _root_.RHTower.halfPlanePoissonKernel 1 t)) := by
          intro t
          refine (hpt_P1 t).trans ?_
          set u_t : ℝ := ‖jetClearedMoebiusDirichletPoly (3 * X)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          have ham : u_t ≤ B_X / 2 + (1 / (2 * B_X)) * u_t ^ 2 := by
            have hsq : 0 ≤ (u_t - B_X) ^ 2 := sq_nonneg (u_t - B_X)
            have hmul : 2 * B_X * u_t ≤ B_X ^ 2 + u_t ^ 2 := by nlinarith only [hsq]
            have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * B_X)).mpr hmul
            have heq : (B_X ^ 2 + u_t ^ 2) / (2 * B_X) =
                B_X / 2 + (1 / (2 * B_X)) * u_t ^ 2 := by
              field_simp [hBX_pos.ne'] <;> ring
            linarith
          have hP_t := hP1_nn t
          have hAm_nn : 0 ≤ A_m := by dsimp only [A_m]; positivity
          calc A_m * u_t * _root_.RHTower.halfPlanePoissonKernel 1 t
              = A_m * (u_t * _root_.RHTower.halfPlanePoissonKernel 1 t) := by ring
            _ ≤ A_m * ((B_X / 2 + (1 / (2 * B_X)) * u_t ^ 2) *
                  _root_.RHTower.halfPlanePoissonKernel 1 t) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ham hP_t) hAm_nn
            _ = _ := by ring
        have hgm_cont : Continuous g_m := by
          have hHB1_eq : (fun t : ℝ =>
              jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
              fun t : ℝ =>
                -deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                  jetClearedMoebiusDirichletPoly (3 * X)
                    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            funext t; unfold jetClearedHeathBrownSeries; simp
          have hHB1_cont : Continuous (fun t : ℝ =>
              jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
            rw [hHB1_eq]; exact (hdζ_cont.neg).mul hF_cont
          exact (hHB1_cont.mul (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
            (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
        have hgm_int : Integrable g_m :=
          Integrable.mono' hdom_amgm hgm_cont.aestronglyMeasurable (Eventually.of_forall hpt_amgm)
        have hint_bd : ‖∫ t : ℝ, g_m t‖ ≤ A_m * B_X := by
          calc ‖∫ t : ℝ, g_m t‖
              ≤ ∫ t : ℝ, ‖g_m t‖ := MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ,
                  A_m * ((B_X / 2) * _root_.RHTower.halfPlanePoissonKernel 1 t +
                    (1 / (2 * B_X)) *
                      (‖jetClearedMoebiusDirichletPoly (3 * X)
                          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
                        _root_.RHTower.halfPlanePoissonKernel 1 t)) :=
                MeasureTheory.integral_mono hgm_int.norm hdom_amgm hpt_amgm
            _ = A_m * ((B_X / 2) * (∫ t : ℝ, _root_.RHTower.halfPlanePoissonKernel 1 t) +
                  (1 / (2 * B_X)) * jetClearedCriticalLinePoissonEnergy (3 * X)) := by
                rw [MeasureTheory.integral_const_mul,
                  MeasureTheory.integral_add (hP1_integrable.const_mul _)
                    (hF2_P1_int.const_mul _),
                  MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
                rfl
            _ ≤ A_m * ((B_X / 2) * 1 + (1 / (2 * B_X)) * B_X ^ 2) := by
                rw [hP1_int1]
                refine mul_le_mul_of_nonneg_left
                  (add_le_add_left
                    (mul_le_mul_of_nonneg_left
                      ((hCE_bd (3 * X) h3X1).trans_eq hBX_sq.symm) (by positivity)) _)
                  (by dsimp only [A_m]; positivity)
            _ = A_m * B_X := by field_simp [hBX_pos.ne'] <;> ring
        have hBX_eval :
            B_X = Real.sqrt C_E * (3 : ℝ) ^ (θ₀ + Δ) * (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α) := by
          dsimp only [B_X]
          rw [Real.sqrt_mul hCE_pos.le]
          have hpow_sq : ((3 * X : ℕ) : ℝ) ^ (2 * θ₀ + 2 * Δ) =
              ((3 : ℝ) ^ (θ₀ + Δ) * (X : ℝ) ^ (θ₀ + Δ)) ^ 2 := by
            push_cast
            rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _) 2,
              ← Real.rpow_natCast ((X : ℝ) ^ _) 2,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hX_pos.le,
              show (θ₀ + Δ) * ((2 : ℕ) : ℝ) = 2 * θ₀ + 2 * Δ by push_cast; ring,
              Real.mul_rpow (by norm_num) hX_pos.le]
          rw [hpow_sq, Real.sqrt_sq (by positivity),
            show 1 - 2 * (1 / 4 : ℝ) - α = θ₀ + Δ by dsimp only [α]; ring]
          ring
        rw [hBX_eval] at hint_bd
        have hX_nn : 0 ≤ (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α) := Real.rpow_nonneg hX_pos.le _
        calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g_m t‖
            ≤ (1 / (2 * Real.pi)) *
                (A_m * (Real.sqrt C_E * (3 : ℝ) ^ (θ₀ + Δ) *
                  (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α))) :=
              mul_le_mul_of_nonneg_left hint_bd (by positivity)
          _ = ((A_m / (2 * Real.pi)) * Real.sqrt C_E * (3 : ℝ) ^ (θ₀ + Δ)) *
                (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α) := by ring
          _ ≤ K_m * (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α) := by
              dsimp only [K_m]; linarith
    linarith only [hsup_le, hsup_gt]

/-- **Theorem 3b-ii (Single-Measure Unshifted Critical-Line Poisson `L²(P₁)` Equivalence for
`RiemannHypothesis`):**
`RiemannHypothesis` holds if and only if for every `ε > 0`, there exists `C > 0` such that for all
`Z ≥ 1`, `∫ t : ℝ, ‖jetClearedMoebiusDirichletPoly Z (1 / 2 + i t)‖² P₁(t) dt ≤ C * Z^ε`. -/
theorem riemannHypothesis_iff_criticalLine_poissonL2_jetClearedMoebius :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ, 1 ≤ Z →
        jetClearedCriticalLinePoissonEnergy Z ≤ C * (Z : ℝ) ^ ε := by
  have hrh_iff_sup : RiemannHypothesis ↔ _root_.RHTower.zeroReSup ≤ 1 / 2 + 0 := by
    rw [add_zero, riemannHypothesis_iff_zetaZeroWidth_eq_zero]
    constructor
    · intro hw0
      have h0 : zetaZeroWidth ≤ 0 := le_of_eq hw0
      rwa [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
        add_zero] at h0
    · intro hsup
      apply le_antisymm _ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
        add_zero]
      exact hsup
  rw [hrh_iff_sup,
    zeroReSup_le_iff_criticalLine_poissonL2_jetClearedMoebius le_rfl (by norm_num)]
  simp only [mul_zero, zero_add]

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.vonMangoldt_eq_jetClearedHeathBrownCoeff_add_orderKTypeII
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.smoothedDyadicVonMangoldtMode_eq_orderKTypeI_add_typeII
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.jetClearedOrderKTypeIICoeff_eq_zero_of_lt_two_mul_pow
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.smoothedOrderKTypeIMode_sub_smoothMode_eq_any_leftLine_integral
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.integral_principalPole_smoothDyadicMellinSymbol_eq_zero_of_lt_one
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.exists_norm_smoothedOrderKTypeIMode_sub_smoothMode_voronoi_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.exists_norm_smoothedOrderKTypeIMode_superPolynomial_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.exists_jetClearedOctaveCoeffs_zetaZeroWidth_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_zetaZeroWidth_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.unconditional_stage3_jetClearedMoebius_criticalLine_subSqrt
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.exists_norm_smoothedDyadicMode_le_zetaZeroWidth_allHeight
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.zeroReSup_le_iff_integerLattice_smoothedDyadicMode
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.zeroReSup_le_iff_integerLattice_balancedOrderKTypeII
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.riemannHypothesis_iff_integerLattice_balancedOrderKTypeII
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.zeroReSup_le_iff_criticalLine_poissonL2_jetClearedMoebius
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.riemannHypothesis_iff_criticalLine_poissonL2_jetClearedMoebius


