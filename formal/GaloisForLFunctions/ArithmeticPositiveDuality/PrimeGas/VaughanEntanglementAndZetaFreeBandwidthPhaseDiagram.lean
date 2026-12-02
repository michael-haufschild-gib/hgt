import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.SingleModeCorrectionRigidityAndLorentzianAnnihilation
import GaloisForLFunctions.RHTower.Sieve.VaughanBlockDecomposition
import GaloisForLFunctions.RHTower.DampedMobiusSumsZeroFree
import GaloisForLFunctions.RHTower.Sieve.DirichletPolyAffineMeanSquare

/-!
# Fixed-Mode Vaughan Type-I/Type-II Entanglement, Bounded-Clock Ruler Rigidity, and the Zeta-Free Bandwidth-Truncation Phase Diagram

At a fixed strip abscissa `0 < σ < 1 / 2` and nonzero frequency `ω = k₀ t ≠ 0`, `BornModeWidthReading σ t k₀`
is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)` (`isRuler_bornModeWidthReading`,
`bornModeWidthReading_zero_iff_riemannHypothesis`). This module establishes three unconditional laws
governing every direct `ζ`-free method for corrected prime-mode power decay across `0 < α < 1 / 2`:

1. **Vaughan double-dyadic Möbius extraction, strip magnification (`zeroReSup ≤ 1 - α / v`), and the
   unconditional `α = 1 / 3` Type-I/Type-II entanglement barrier
   (`dyadicVonMangoldtMode_eq_typeI_add_typeII`, `vaughanDyadicTypeI_double_step_moebius_extraction`,
   `sum_moebius_eq_abel_harmonic`, `zeroReSup_le_of_moebiusHarmonicSum_rpow_bound`,
   `vaughan_decoupled_decay_forces_magnified_zeroFree_strip`,
   `vaughan_decoupled_decay_impossible_above_one_third`,
   `rh_vaughan_dyadic_typeII_unbounded_above_one_third`)**:
   - On any dyadic block `[X, 2X)` with `1 ≤ U < X` and `U V ≤ X`, comparing the normalized Vaughan
     Type-I residual at `2X` and `X` for fixed `(U, V)` cancels `∑_{r ≤ U} Λ(r)/r` and
     `-∑_{d ≤ V} μ(d)(log d)/d - 1` identically, isolating `(log 2) ∑_{d ≤ V} μ(d)/d` up to
     `O_{σ,ω}(U V X⁻¹ log(4X))`.
   - Along any power-scale family `(U_V, V) ≍ (X_V^u, X_V^v)` (`u ≥ 0`, `v > 0`, `u + v ≤ 1 - α`),
     joint `O(Y^{1 - 2σ - α})` bounds on the dyadic prime-power mode error and the Vaughan Type-II
     bilinear sum force `α / v ≤ 1 / 2` and `_root_.RHTower.zeroReSup ≤ 1 - α / v` (magnifying the
     required zero-free strip width by `1 / v > 1`).
   - Whenever `1 / 3 < α < 1 / 2`, every admissible `(u, v)` satisfies `v ≤ 1 - α < 2α` (`α / v > 1 / 2`),
     so decoupled `O(Y^{1 - 2σ - α})` Type-I/Type-II bounds are **unconditionally impossible**. Under
     `RiemannHypothesis`, the total dyadic mode error is `O(Y^{1 - 2σ - α})`, forcing the Vaughan
     Type-II bilinear sum itself to oscillate unboundedly relative to `Y^{1 - 2σ - α}`.

2. **Bounded-bandwidth clock rigidity (`BoundedClockL1WidthReading`, `BoundedClockL2WidthReading`,
   `zeroReSup_le_one_sub_of_boundedClockL1`, `isRuler_boundedClockL1WidthReading`,
   `isRuler_boundedClockL2WidthReading`, `boundedClockL2WidthReading_zero_iff_riemannHypothesis`,
   `boundedClockL2WidthReading_stage2_seed`)**:
   - Averaging `‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖` in `L¹`
     or `L²` over any compact clock interval `[t₁, t₂] ⊂ ℝ \ {0}` (`t₁ < t₂`, `0 ∉ [t₁, t₂]`) with
     bounded shift `‖c₁ t‖ ≤ B` remains an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`,
     with `β = 0 ↔ RiemannHypothesis` and unconditional Stage-2 seed `β = 59987 / 160000`.

3. **Zeta-free two-parameter bandwidth-truncation phase diagram across all `0 < α < 1 / 2`
   (`fejer_positivity_window_mean_square_ge_half_diag`, `zetaFree_bornMass_chebyshev_bounds`,
   `zetaFree_unshifted_rms_power_tendsto_zero_le_quarter`,
   `zetaFree_headTruncated_rms_power_tendsto_zero`,
   `zetaFree_headTruncated_rms_power_tendsto_atTop_of_le_crit`,
   `zetaFree_headTruncated_rms_power_tendsto_zero_iff`)**:
   - Proved **completely without `riemannZeta`, `zeroReSup`, or PNT** (using only elementary Chebyshev
     inequalities, the affine Dirichlet-polynomial mean-square theorem, and Fejér kernel positivity):
     * On `0 < σ ≤ 1 / 4`, for **every** `0 < α < 1 / 2` and every bandwidth exponent `θ > 2α`
       (`T_N = (N + 2)^θ`, in particular `θ = 1`), `(N + 2)^α · clockWindowRMS T_N` converges to `0`
       with **zero head subtraction**, both for `headTruncatedBornResidual σ · k₀ 1 N` and for
       `bornCoefficient σ · k₀ N - smoothBornCoefficient σ · k₀ N`.
     * Across all `0 < σ < 1 / 2` and **every** `0 < α < 1 / 2`, subtracting primes `p ≤ ⌊(N + 2)^η⌋₊`
       gives `(N + 2)^α · clockWindowRMS ((N + 2)^θ) → 0` whenever `θ > 2α` and
       `η > criticalHeadExponent σ α := max(0, 1 - (1 - 2α)/(4σ - 1)) < 1`.
     * Conversely, on `1 / 4 < σ < 1 / 2` with `1 - 2σ ≤ α < 1 / 2` and `θ > 2α`, Fejér positivity
       forces `(N + 2)^α · clockWindowRMS ((N + 2)^θ) → +∞` for every `0 ≤ η ≤ criticalHeadExponent σ α`
       (including at the critical boundary `η = criticalHeadExponent σ α` itself), yielding an exact
       necessary-and-sufficient `ζ`-free decay threshold.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

open Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.HTGeometry
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Section 1: Fixed-Mode Vaughan Double-Dyadic Möbius Extraction, Strip Magnification, and the `α = 1 / 3` Entanglement Barrier -/

/-- Dyadic von Mangoldt Dirichlet-mode sum `∑_{X ≤ n < 2X} Λ(n) n^{-s}`. -/
def dyadicVonMangoldtMode (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- Smooth Euler–Maclaurin main term `∫_X^{2X} u^{-s} du = ((2^{1-s} - 1) X^{1-s}) / (1 - s)`. -/
def dyadicSmoothMode (s : ℂ) (X : ℕ) : ℂ :=
  ((2 : ℂ) ^ (1 - s) - 1) * (X : ℂ) ^ (1 - s) / (1 - s)

/-- Vaughan's combined dyadic Type-I sum on `[X, 2X)` at cutoffs `(U, V)` (`U < X`):
`-∑_{X ≤ n < 2X} (1 * Λ_{≤ U} * μ_{≤ V})(n) n^{-s} + ∑_{X ≤ n < 2X} (log * μ_{≤ V})(n) n^{-s}`. -/
def vaughanDyadicTypeI (U V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  -(∑ n ∈ Finset.Ico X (2 * X),
      ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
        (n : ℂ) ^ (-s)) +
    ∑ n ∈ Finset.Ico X (2 * X),
      (((ArithmeticFunction.log *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
        (n : ℂ) ^ (-s)

/-- Vaughan's dyadic Type-II bilinear sum on `[X, 2X)` at cutoffs `(U, V)`:
`∑_{X ≤ n < 2X} ((Λ - Λ_{≤ U}) * (1 - 1 * μ_{≤ V}))(n) n^{-s}`. -/
def vaughanDyadicTypeII (U V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico X (2 * X),
    ((((ArithmeticFunction.vonMangoldt -
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
        (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V)) n : ℝ) : ℂ) *
      (n : ℂ) ^ (-s)

/-- Normalized dyadic Vaughan Type-I discrepancy relative to `dyadicSmoothMode s X`. -/
def vaughanNormalizedTypeIDiscrepancy (U V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  (1 - s) / (((2 : ℂ) ^ (1 - s) - 1) * (X : ℂ) ^ (1 - s)) *
    (vaughanDyadicTypeI U V s X - dyadicSmoothMode s X)

/-- Truncated harmonic Möbius sum `M₀(V) = ∑_{1 ≤ d ≤ V} μ(d) / d`. -/
def moebiusHarmonicSum (V : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- **Exact dyadic Vaughan block decomposition (`U < X`):** on `[X, 2X)`, `dyadicVonMangoldtMode s X`
splits identically into `vaughanDyadicTypeI U V s X + vaughanDyadicTypeII U V s X`. -/
theorem dyadicVonMangoldtMode_eq_typeI_add_typeII {U V X : ℕ} (hUX : U < X) (s : ℂ) :
    dyadicVonMangoldtMode s X = vaughanDyadicTypeI U V s X + vaughanDyadicTypeII U V s X := by
  unfold dyadicVonMangoldtMode vaughanDyadicTypeI vaughanDyadicTypeII
  exact _root_.RHTower.Sieve.sum_vonMangoldt_block_decomp hUX (fun n : ℕ => (n : ℂ) ^ (-s))

private lemma ofReal_mul_cpow_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1
  ring

private lemma ofReal_div_cpow_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_eq hq hy z, div_mul_cancel₀ x hy.ne']

private lemma nat_mul_cpow_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h := ofReal_mul_cpow_eq ha0 hb0 z
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul] using h

private lemma two_cpow_one_sub_sub_one_ne_zero {s : ℂ} (hs : s.re < 1) :
    (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := by
  intro h
  have heq : (2 : ℂ) ^ (1 - s) = 1 := sub_eq_zero.mp h
  have hn := congrArg norm heq
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re] at hn
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow one_lt_two (by linarith only [hs])
  linarith only [hn, hgt]

private lemma norm_two_cpow_one_sub_sub_one_ge {s : ℂ} (_hs : s.re < 1) :
    (2 : ℝ) ^ (1 - s.re) - 1 ≤ ‖(2 : ℂ) ^ (1 - s) - 1‖ := by
  have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have h := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) (1 : ℂ)
  rw [norm_one, ← h2, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
    Complex.sub_re, Complex.one_re, h2] at h
  linarith only [h]

private lemma fibreStart_bounds {Y k : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y) :
    let M := (Y - 1) / k + 1
    1 ≤ M ∧ (Y : ℝ) / (k : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) ≤ (Y : ℝ) / (k : ℝ) + 1 := by
  intro M
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hY1 : 1 ≤ Y := le_trans hk hkY
  have hdiv_mod := Nat.div_add_mod (Y - 1) k
  have hmod_lt : (Y - 1) % k < k := Nat.mod_lt (Y - 1) hk
  have hmul : k * M = k * ((Y - 1) / k) + k := by dsimp only [M]; ring
  have hlo_nat : Y ≤ k * M := by omega
  have hhi_nat : k * M ≤ Y + k := by omega
  have hlo_r : (Y : ℝ) ≤ (k : ℝ) * (M : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : (k : ℝ) * (M : ℝ) ≤ (Y : ℝ) + (k : ℝ) := by exact_mod_cast hhi_nat
  refine ⟨Nat.le_add_left 1 _, ?_, ?_⟩
  · exact (div_le_iff₀' hk_pos).mpr hlo_r
  · rw [div_add_one hk_pos.ne', le_div_iff₀' hk_pos]
    linarith only [hhi_r]

private lemma sum_Ico_rpow_neg_one_sub_le {σ : ℝ} (hσ : 0 < σ) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) :
    ∑ m ∈ Finset.Ico M₁ M₂, (m : ℝ) ^ (-(2 * σ) - 1) ≤
      (1 + 1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) := by
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  rcases lt_or_ge M₂ (M₁ + 1) with hlt | hge
  · have heq : Finset.Ico M₁ M₂ = ∅ := Finset.Ico_eq_empty (by omega)
    rw [heq, Finset.sum_empty]
    positivity
  · have hsplit_ico : Finset.Ico M₁ M₂ = insert M₁ (Finset.Ico (M₁ + 1) M₂) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : M₁ ∉ Finset.Ico (M₁ + 1) M₂ := by simp
    rw [hsplit_ico, Finset.sum_insert hnot]
    have hfirst : (M₁ : ℝ) ^ (-(2 * σ) - 1) ≤ (M₁ : ℝ) ^ (-(2 * σ)) :=
      Real.rpow_le_rpow_of_exponent_le hM1_ge1 (by linarith)
    have hstep : ∀ m ∈ Finset.Ico (M₁ + 1) M₂,
        (m : ℝ) ^ (-(2 * σ) - 1) ≤ ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (-(2 * σ) - 1) := by
      intro m hm
      have hm_ge : M₁ + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume ((m - 1 : ℕ) : ℝ) (m : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hm1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_m
      have hmono := intervalIntegral.integral_mono_on hle_m
        (intervalIntegrable_const (c := (m : ℝ) ^ (-(2 * σ) - 1))) hint fun u hu =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm1_pos hu.1) hu.2 (by linarith only [hσ])
      simpa only [intervalIntegral.integral_const,
        show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring,
        one_smul] using hmono
    have hadj : ∀ K : ℕ, M₁ + 1 ≤ K →
        (∑ m ∈ Finset.Ico (M₁ + 1) K, ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (-(2 * σ) - 1)) =
          ∫ u in (M₁ : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (-(2 * σ) - 1) := by
      intro K hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      induction d with
      | zero =>
        rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty,
          show M₁ + 1 - 1 = M₁ by omega, intervalIntegral.integral_same]
      | succ d ih =>
        have hmd : M₁ + 1 ≤ M₁ + 1 + d := by omega
        rw [show M₁ + 1 + (d + 1) = (M₁ + 1 + d) + 1 by omega,
          Finset.sum_Ico_succ_top hmd, ih hmd]
        have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume
            (M₁ : ℝ) ((M₁ + 1 + d - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hM1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : M₁ ≤ M₁ + 1 + d - 1))
        have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume
            ((M₁ + 1 + d - 1 : ℕ) : ℝ) ((M₁ + 1 + d : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by have : (0 : ℝ) < ((M₁ + 1 + d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M₁ + 1 + d - 1)
                       linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : M₁ + 1 + d - 1 ≤ M₁ + 1 + d))
        rw [show (M₁ + 1 + d + 1 - 1 : ℕ) = M₁ + 1 + d by omega]
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hint_tot : (∫ u in (M₁ : ℝ)..((M₂ - 1 : ℕ) : ℝ), u ^ (-(2 * σ) - 1)) ≤
        (1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) := by
      have hle_M : (M₁ : ℝ) ≤ ((M₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₁ ≤ M₂ - 1)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume (M₁ : ℝ) ((M₂ - 1 : ℕ) : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hM1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_M
      have hd : ∀ u ∈ Set.uIcc (M₁ : ℝ) ((M₂ - 1 : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ => y ^ (-(2 * σ)) / (-(2 * σ))) (u ^ (-(2 * σ) - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hle_M] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu.1
        exact ((Real.hasDerivAt_rpow_const (p := -(2 * σ)) (Or.inl hu0.ne')).div_const (-(2 * σ))).congr_deriv
          (mul_div_cancel_left₀ _ (by linarith only [hσ]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have htop_nonpos : (((M₂ - 1 : ℕ) : ℝ)) ^ (-(2 * σ)) / (-(2 * σ)) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith only [hσ])
      have hbot_eq : -((M₁ : ℝ) ^ (-(2 * σ)) / (-(2 * σ))) = (1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) := by
        field_simp [hσ.ne']
      linarith only [htop_nonpos, hbot_eq]
    have htail_le : ∑ m ∈ Finset.Ico (M₁ + 1) M₂, (m : ℝ) ^ (-(2 * σ) - 1) ≤
        (1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) :=
      (Finset.sum_le_sum hstep).trans ((hadj M₂ hge).le.trans hint_tot)
    linarith only [hfirst, htail_le,
      show (M₁ : ℝ) ^ (-(2 * σ)) + (1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) =
        (1 + 1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) by ring]

private lemma continuousOn_ofReal_cpow_Icc_ge_one (w : ℂ) {A B : ℝ} (hA : 1 ≤ A) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ w) (Set.Icc A B) := fun u hu =>
  (Complex.continuousAt_ofReal_cpow_const u w (Or.inr (by linarith only [hA, hu.1]))).continuousWithinAt

private lemma continuousOn_ofReal_log_Icc_ge_one {A B : ℝ} (hA : 1 ≤ A) :
    ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Icc A B) := fun u hu =>
  (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_log (by linarith only [hA, hu.1]))).continuousWithinAt

private lemma hasDerivAt_ofReal_cpow_const_pos {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma fiber_cpow_sum_approx {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    ‖(b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)‖ ≤
      (2 + ‖s‖ * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb2X : b ≤ 2 * X := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  obtain ⟨hM1_ge1, hM1_lo, hM1_hi⟩ := fibreStart_bounds hb1 hbX
  obtain ⟨hM2_ge1, hM2_lo, hM2_hi⟩ := fibreStart_bounds hb1 hb2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hYb1 : (1 : ℝ) ≤ (X : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hbX)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM1_ge1
  have hcont_s : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume A B := fun A B hA hAB =>
    (continuousOn_ofReal_cpow_Icc_ge_one (-s) hA).intervalIntegrable_of_Icc hAB
  have hstep_sum : ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
      ∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)‖ ≤
      ‖s‖ * (1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
    have hadj_c : ∀ K : ℕ, M₁ ≤ K →
        (∑ m ∈ Finset.Ico M₁ K, ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)) =
          ∫ u in (M₁ : ℝ)..(K : ℝ), (u : ℂ) ^ (-s) := by
      intro K hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      induction d with
      | zero => simp
      | succ d ih =>
        have hmd : M₁ ≤ M₁ + d := by omega
        rw [show M₁ + (d + 1) = (M₁ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ih hmd]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_s (M₁ : ℝ) ((M₁ + d : ℕ) : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hmd))
          (hcont_s ((M₁ + d : ℕ) : ℝ) (((M₁ + d) + 1 : ℕ) : ℝ)
            (by exact_mod_cast (le_trans hM1_ge1 hmd)) (by exact_mod_cast (Nat.le_succ _)))
    have hunit : ∀ m ∈ Finset.Ico M₁ M₂,
        ‖(m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ ≤
          ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := by
      intro m hm
      have hm_ge1 : 1 ≤ m := le_trans hM1_ge1 (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ m)
      have hconst_int : (m : ℂ) ^ (-s) = ∫ _u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (m : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const,
          show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_smul]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_s (m : ℝ) ((m + 1 : ℕ) : ℝ) (by exact_mod_cast hm_ge1) hm_le)]
      have hdiff_u : ∀ u ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := by
        intro u hu
        have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) volume (m : ℝ) u := by
          have hc : ContinuousOn (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) (Icc (m : ℝ) u) :=
            continuousOn_const.mul (continuousOn_ofReal_cpow_Icc_ge_one (-s - 1) (by exact_mod_cast hm_ge1))
          exact hc.intervalIntegrable_of_Icc hu.1
        have hd_v : ∀ v ∈ Set.uIcc (m : ℝ) u,
            HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
          intro v hv; rw [Set.uIcc_of_le hu.1] at hv
          exact hasDerivAt_ofReal_cpow_const_pos (lt_of_lt_of_le hm_pos hv.1)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
        rw [← neg_sub ((u : ℂ) ^ (-s)) ((m : ℂ) ^ (-s)), norm_neg,
          show (m : ℂ) = ((m : ℝ) : ℂ) from (Complex.ofReal_natCast m).symm, ← hftc]
        have hf_v : ∀ v ∈ Set.uIoc (m : ℝ) u,
            ‖-s * (v : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := fun v hv => by
          rw [Set.uIoc_of_le hu.1] at hv
          have hv0 : 0 < v := lt_of_lt_of_le hm_pos hv.1.le
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
            Complex.sub_re, Complex.neg_re, Complex.one_re, hs_re]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hm_pos hv.1.le (by linarith only [hσ0])) (norm_nonneg s)
        have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hm_v
        have hlen : u - (m : ℝ) ≤ 1 := by have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
                                          linarith only [hu.2, this]
        calc ‖∫ v in (m : ℝ)..u, -s * (v : ℂ) ^ (-s - 1)‖
            ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) * (u - (m : ℝ)) := hm_v
          _ ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) * 1 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := mul_one _
      have hm_int := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1)) fun u hu => by
          rw [Set.uIoc_of_le hm_le] at hu
          exact hdiff_u u ⟨hu.1.le, hu.2⟩
      rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_int
      exact hm_int
    rw [← hadj_c M₂ hM12, ← Finset.sum_sub_distrib]
    have hM1_rpow : (M₁ : ℝ) ^ (-(2 * σ)) ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM1_lo (by linarith only [hσ0])
    calc ‖∑ m ∈ Finset.Ico M₁ M₂, ((m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s))‖
        ≤ ∑ m ∈ Finset.Ico M₁ M₂, ‖(m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico M₁ M₂, (‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1)) := Finset.sum_le_sum hunit
      _ = ‖s‖ * ∑ m ∈ Finset.Ico M₁ M₂, (m : ℝ) ^ (-(2 * σ) - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖s‖ * ((1 + 1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_one_sub_le hσ0 hM1_ge1) (norm_nonneg s)
      _ ≤ ‖s‖ * ((1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1_rpow (by positivity)) (norm_nonneg s)
      _ = ‖s‖ * (1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by ring
  have hend_bound : ∀ (Y : ℕ), X ≤ Y →
      let M := (Y - 1) / b + 1
      ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖ ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds hb1 (le_trans hbX hXY)
    have hYb_ge : (X : ℝ) / (b : ℝ) ≤ (Y : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hb_pos.le
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) fun u hu => by
        rw [Set.uIoc_of_le hM_lo] at hu
        have hu_ge : (X : ℝ) / (b : ℝ) ≤ u := hYb_ge.trans hu.1.le
        have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith only [hσ0])
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    calc ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖
        ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) * ((M : ℝ) - (Y : ℝ) / (b : ℝ)) := hm
      _ ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [hM_hi]) (by positivity)
      _ = ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := mul_one _
  have hle_2 : (X : ℝ) / (b : ℝ) ≤ (2 * X : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hX_pos]) hb_pos.le
  have hint_exact : (b : ℂ) ^ (-s) * (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) =
      dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) := by
    have hd : ∀ u ∈ Set.uIcc ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have hd0 := (hasDerivAt_ofReal_cpow_const_pos (c := 1 - s) hu0).div_const (1 - s)
      exact hd0.congr_deriv (by
        rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_s ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)) hYb1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hq1 := ofReal_div_cpow_eq hX_pos hb_pos (1 - s)
    have hq2 := ofReal_div_cpow_eq h2X_pos hb_pos (1 - s)
    have hm2 := ofReal_mul_cpow_eq zero_lt_two hX_pos (1 - s)
    rw [hq1, hq2, hm2]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have hb_cancel : (b : ℂ) ^ (1 - s) = (b : ℂ) ^ (-s) * (b : ℂ) := by
      have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hbc_ne, Complex.cpow_one]
    have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hb_ns_ne : (b : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos] at hn
      exact (Real.rpow_pos_of_pos hb_pos _).ne' hn
    rw [hb_cancel, dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp [hbc_ne, hb_ns_ne, h1s_ne]
  have h2Xb_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (b : ℝ) := hYb1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals
    (hcont_s ((X : ℝ) / (b : ℝ)) (M₁ : ℝ) hYb1 hM1_lo)
    (hcont_s (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals
    (hcont_s ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)) hYb1 hle_2)
    (hcont_s ((2 * X : ℝ) / (b : ℝ)) (M₂ : ℝ) h2Xb_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
      (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) =
      (∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by
    have hab := hsplit_a.trans hsplit_b.symm
    calc (∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s))
        = ((∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) +
            ∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by abel
      _ = ((∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) +
            ∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by rw [hab]
      _ = (∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
          (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s)) := by abel
  have htot_inner : ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
      ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)‖ ≤
      (2 + ‖s‖ * (1 + 1 / (2 * σ))) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
    have he1 := hend_bound X le_rfl
    have he2 := hend_bound (2 * X) (by omega)
    dsimp only at he1 he2
    rw [Nat.cast_mul, Nat.cast_ofNat] at he2
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s))
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), (u : ℂ) ^ (-s)) -
        ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * X : ℝ) / (b : ℝ))..(M₂ : ℝ), (u : ℂ) ^ (-s))
      (∫ u in ((X : ℝ) / (b : ℝ))..(M₁ : ℝ), (u : ℂ) ^ (-s))
    rw [← hint_diff] at htri2
    linarith only [htri1, htri2, hstep_sum, he1, he2,
      show ‖s‖ * (1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) +
          (((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) + ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) =
        (2 + ‖s‖ * (1 + 1 / (2 * σ))) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) by ring]
  have hlhs_eq : (b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
      dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) =
      (b : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)) := by
    rw [mul_sub, hint_exact]
  have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos,
      Complex.neg_re, hs_re]
  have hprod_rpow : (b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) =
      (X : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.mul_rpow hb_pos.le (div_nonneg hX_pos.le hb_pos.le), mul_div_cancel₀ _ hb_pos.ne']
  rw [hlhs_eq, norm_mul, hb_norm]
  calc (b : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
          ∫ u in ((X : ℝ) / (b : ℝ))..((2 * X : ℝ) / (b : ℝ)), (u : ℂ) ^ (-s)‖
      ≤ (b : ℝ) ^ (-(2 * σ)) *
          ((2 + ‖s‖ * (1 + 1 / (2 * σ))) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hb_pos.le _)
    _ = (2 + ‖s‖ * (1 + 1 / (2 * σ))) *
          ((b : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) := by ring
    _ = (2 + ‖s‖ * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ)) := by rw [hprod_rpow]

private lemma fiber_log_cpow_sum_approx {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / d + 1
    let M₂ := (2 * X - 1) / d + 1
    let c_mode : ℂ := -1 / (1 - s) +
      (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
    ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
        dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤
      (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂ c_mode
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have h2s_ne : (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := two_cpow_one_sub_sub_one_ne_zero hs_lt1
  have hX1 : 1 ≤ X := le_trans hd1 hdX
  have hd2X : d ≤ 2 * X := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  obtain ⟨hM1_ge1, hM1_lo, hM1_hi⟩ := fibreStart_bounds hd1 hdX
  obtain ⟨hM2_ge1, hM2_lo, hM2_hi⟩ := fibreStart_bounds hd1 hd2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM2_le_4X : (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
    have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) ≤ 2 * (X : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_self (by positivity) (by exact_mod_cast hd1)
    linarith only [hM2_hi, h2Xd, hX_ge1]
  have hXd1 : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdX)
  let fn : ℝ → ℂ := fun u => (Real.log u : ℂ) * (u : ℂ) ^ (-s)
  have hcont_fn : ∀ A B : ℝ, 1 ≤ A → A ≤ B → IntervalIntegrable fn volume A B := fun A B hA hAB => by
    have hc : ContinuousOn fn (Icc A B) :=
      (continuousOn_ofReal_log_Icc_ge_one hA).mul (continuousOn_ofReal_cpow_Icc_ge_one (-s) hA)
    exact hc.intervalIntegrable_of_Icc hAB
  have hstep_sum : ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u‖ ≤
      ((1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
    have hadj_c : ∀ K : ℕ, M₁ ≤ K →
        (∑ m ∈ Finset.Ico M₁ K, ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), fn u) =
          ∫ u in (M₁ : ℝ)..(K : ℝ), fn u := by
      intro K hK
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hK
      induction k with
      | zero => simp
      | succ k ih =>
        have hmk : M₁ ≤ M₁ + k := by omega
        rw [show M₁ + (k + 1) = (M₁ + k) + 1 by omega, Finset.sum_Ico_succ_top hmk, ih hmk]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_fn (M₁ : ℝ) ((M₁ + k : ℕ) : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hmk))
          (hcont_fn ((M₁ + k : ℕ) : ℝ) (((M₁ + k) + 1 : ℕ) : ℝ)
            (by exact_mod_cast (le_trans hM1_ge1 hmk)) (by exact_mod_cast (Nat.le_succ _)))
    set K_lip : ℝ := (1 + ‖s‖) * Real.log (4 * (X : ℝ))
    have hK_lip_nn : 0 ≤ K_lip := by dsimp only [K_lip]; positivity
    have hunit : ∀ m ∈ Finset.Ico M₁ M₂,
        ‖fn (m : ℝ) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), fn u‖ ≤
          K_lip * (m : ℝ) ^ (-(2 * σ) - 1) := by
      intro m hm
      have hm_ge1 : 1 ≤ m := le_trans hM1_ge1 (Finset.mem_Ico.mp hm).1
      have hm_lt_M2 : m + 1 ≤ M₂ := (Finset.mem_Ico.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ m)
      have hm1_le_4X : ((m + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) :=
        (by exact_mod_cast hm_lt_M2 : ((m + 1 : ℕ) : ℝ) ≤ (M₂ : ℝ)).trans hM2_le_4X
      have hconst_int : fn (m : ℝ) = ∫ _u in (m : ℝ)..((m + 1 : ℕ) : ℝ), fn (m : ℝ) := by
        rw [intervalIntegral.integral_const,
          show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_smul]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_fn (m : ℝ) ((m + 1 : ℕ) : ℝ) (by exact_mod_cast hm_ge1) hm_le)]
      let dfn : ℝ → ℂ := fun v => (v : ℂ) ^ (-s - 1) * (1 - s * (Real.log v : ℂ))
      have hdiff_u : ∀ u ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖fn (m : ℝ) - fn u‖ ≤ K_lip * (m : ℝ) ^ (-(2 * σ) - 1) := by
        intro u hu
        have hm_ge1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hint_v : IntervalIntegrable dfn volume (m : ℝ) u := by
          have hc : ContinuousOn dfn (Icc (m : ℝ) u) :=
            (continuousOn_ofReal_cpow_Icc_ge_one (-s - 1) hm_ge1_r).mul
              (continuousOn_const.sub (continuousOn_const.mul
                (continuousOn_ofReal_log_Icc_ge_one hm_ge1_r)))
          exact hc.intervalIntegrable_of_Icc hu.1
        have hd_v : ∀ v ∈ Set.uIcc (m : ℝ) u, HasDerivAt fn (dfn v) v := by
          intro v hv; rw [Set.uIcc_of_le hu.1] at hv
          have hv0 : 0 < v := lt_of_lt_of_le hm_pos hv.1
          have hvc_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
          have hd1 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((v⁻¹ : ℝ) : ℂ) v :=
            (Real.hasDerivAt_log hv0.ne').ofReal_comp
          have hd2 := hasDerivAt_ofReal_cpow_const_pos (c := -s) hv0
          refine (hd1.mul hd2).congr_deriv ?_
          have hcp : (v : ℂ) ^ (-s) = (v : ℂ) ^ (-s - 1) * (v : ℂ) := by
            conv_lhs => rw [show (-s : ℂ) = (-s - 1) + 1 by ring]
            rw [Complex.cpow_add _ _ hvc_ne, Complex.cpow_one]
          dsimp only [dfn]
          rw [hcp, Complex.ofReal_inv]
          field_simp [hvc_ne]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
        rw [← neg_sub (fn u) (fn (m : ℝ)), norm_neg, ← hftc]
        have hf_v : ∀ v ∈ Set.uIoc (m : ℝ) u,
            ‖dfn v‖ ≤ K_lip * (m : ℝ) ^ (-(2 * σ) - 1) := fun v hv => by
          rw [Set.uIoc_of_le hu.1] at hv
          have hv0 : 0 < v := lt_of_lt_of_le hm_pos hv.1.le
          have hv_ge1 : 1 ≤ v := le_trans hm_ge1_r hv.1.le
          have hv_le_4X : v ≤ 4 * (X : ℝ) := (hv.2.trans hu.2).trans hm1_le_4X
          have hlog_v_nn : 0 ≤ Real.log v := Real.log_nonneg hv_ge1
          have hlog_v_le : Real.log v ≤ Real.log (4 * (X : ℝ)) := Real.log_le_log hv0 hv_le_4X
          have h1_s_log : ‖(1 : ℂ) - s * (Real.log v : ℂ)‖ ≤ K_lip := by
            have htri := norm_sub_le (1 : ℂ) (s * (Real.log v : ℂ))
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_v_nn] at htri
            dsimp only [K_lip]
            nlinarith only [htri, hlog_v_le, hlog4X_ge1, norm_nonneg s]
          dsimp only [dfn]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
            Complex.sub_re, Complex.neg_re, Complex.one_re, hs_re, mul_comm K_lip]
          exact mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hm_pos hv.1.le (by linarith only [hσ0]))
            h1_s_log (norm_nonneg _) (Real.rpow_nonneg hm_pos.le _)
        have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hm_v
        have hlen : u - (m : ℝ) ≤ 1 := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith only [hu.2, this]
        calc ‖∫ v in (m : ℝ)..u, dfn v‖
            ≤ K_lip * (m : ℝ) ^ (-(2 * σ) - 1) * (u - (m : ℝ)) := hm_v
          _ ≤ K_lip * (m : ℝ) ^ (-(2 * σ) - 1) * 1 :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = K_lip * (m : ℝ) ^ (-(2 * σ) - 1) := mul_one _
      have hm_int := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := K_lip * (m : ℝ) ^ (-(2 * σ) - 1)) fun u hu => by
          rw [Set.uIoc_of_le hm_le] at hu
          exact hdiff_u u ⟨hu.1.le, hu.2⟩
      rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_int
      exact hm_int
    rw [← hadj_c M₂ hM12, ← Finset.sum_sub_distrib]
    have hM1_rpow : (M₁ : ℝ) ^ (-(2 * σ)) ≤ ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM1_lo (by linarith only [hσ0])
    calc ‖∑ m ∈ Finset.Ico M₁ M₂, (fn (m : ℝ) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), fn u)‖
        ≤ ∑ m ∈ Finset.Ico M₁ M₂, ‖fn (m : ℝ) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), fn u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico M₁ M₂, (K_lip * (m : ℝ) ^ (-(2 * σ) - 1)) := Finset.sum_le_sum hunit
      _ = K_lip * ∑ m ∈ Finset.Ico M₁ M₂, (m : ℝ) ^ (-(2 * σ) - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ K_lip * ((1 + 1 / (2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_one_sub_le hσ0 hM1_ge1) hK_lip_nn
      _ ≤ K_lip * ((1 + 1 / (2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1_rpow (by positivity)) hK_lip_nn
      _ = ((1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by dsimp only [K_lip]; ring
  have hend_bound : ∀ (Y : ℕ), X ≤ Y → Y ≤ 2 * X →
      let M := (Y - 1) / d + 1
      ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖ ≤
        Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY hY2X M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds hd1 (le_trans hdX hXY)
    have hYd_ge : (X : ℝ) / (d : ℝ) ≤ (Y : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hXY) hd_pos.le
    have hM_le_M2 : M ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    have hM_le_4X : (M : ℝ) ≤ 4 * (X : ℝ) :=
      (by exact_mod_cast hM_le_M2 : (M : ℝ) ≤ (M₂ : ℝ)).trans hM2_le_4X
    have hf_u : ∀ u ∈ Set.uIoc ((Y : ℝ) / (d : ℝ)) (M : ℝ),
        ‖fn u‖ ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := fun u hu => by
      rw [Set.uIoc_of_le hM_lo] at hu
      have hu_ge : (X : ℝ) / (d : ℝ) ≤ u := hYd_ge.trans hu.1.le
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
      have hu_ge1 : 1 ≤ u := hXd1.trans hu_ge
      have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
      have hlog_u_le : Real.log u ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log hu0 (hu.2.trans hM_le_4X)
      dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_u_nn,
        Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact mul_le_mul hlog_u_le
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu_ge (by linarith only [hσ0]))
        (Real.rpow_nonneg hu0.le _) (by positivity)
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const hf_u
    rw [abs_of_nonneg (sub_nonneg.mpr hM_lo)] at hm
    calc ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖
        ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) *
            ((M : ℝ) - (Y : ℝ) / (d : ℝ)) := hm
      _ ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith only [hM_hi]) (by positivity)
      _ = Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := mul_one _
  have hle_2 : (X : ℝ) / (d : ℝ) ≤ (2 * X : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hX_pos]) hd_pos.le
  have hint_exact : (d : ℂ) ^ (-s) * (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) =
      dyadicSmoothMode s X *
        ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
          ((1 / (d : ℝ) : ℝ) : ℂ))) := by
    let H_prim : ℝ → ℂ := fun y =>
      (y : ℂ) ^ (1 - s) * (Real.log y : ℂ) / (1 - s) - (y : ℂ) ^ (1 - s) / (1 - s) ^ 2
    have hd_prim : ∀ u ∈ Set.uIcc ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)),
        HasDerivAt H_prim (fn u) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      have hd_pow := hasDerivAt_ofReal_cpow_const_pos (c := 1 - s) hu0
      have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
        (Real.hasDerivAt_log hu0.ne').ofReal_comp
      have hd_a := (hd_pow.mul hd_log).div_const (1 - s)
      have hd_b := hd_pow.div_const ((1 - s) ^ 2)
      refine (hd_a.sub hd_b).congr_deriv ?_
      have hcp : (u : ℂ) ^ (1 - s) = (u : ℂ) ^ (-s) * (u : ℂ) := by
        rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ huc_ne, Complex.cpow_one]
      dsimp only [fn]
      rw [show (1 : ℂ) - s - 1 = -s by ring, hcp, Complex.ofReal_inv]
      field_simp [h1s_ne, huc_ne]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
      (hcont_fn ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)) hXd1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hq1 := ofReal_div_cpow_eq hX_pos hd_pos (1 - s)
    have hq2 := ofReal_div_cpow_eq h2X_pos hd_pos (1 - s)
    have hm2 := ofReal_mul_cpow_eq zero_lt_two hX_pos (1 - s)
    have hlog_q1 : Real.log ((X : ℝ) / (d : ℝ)) = Real.log (X : ℝ) - Real.log (d : ℝ) :=
      Real.log_div hX_pos.ne' hd_pos.ne'
    have hlog_q2 : Real.log ((2 * X : ℝ) / (d : ℝ)) =
        Real.log 2 + Real.log (X : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div h2X_pos.ne' hd_pos.ne', Real.log_mul two_ne_zero hX_pos.ne']
    have hd_cancel : (d : ℂ) ^ (1 - s) = (d : ℂ) ^ (-s) * (d : ℂ) := by
      have hdc_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hdc_ne, Complex.cpow_one]
    have hdc_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hd_ns_ne : (d : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos] at hn
      exact (Real.rpow_pos_of_pos hd_pos _).ne' hn
    dsimp only [H_prim, c_mode]
    rw [hlog_q1, hlog_q2, hq1, hq2, hm2]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    rw [hd_cancel, dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    push_cast
    field_simp [hdc_ne, hd_ns_ne, h1s_ne, h2s_ne]
    ring
  have h2Xd_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (d : ℝ) := hXd1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals
    (hcont_fn ((X : ℝ) / (d : ℝ)) (M₁ : ℝ) hXd1 hM1_lo)
    (hcont_fn (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals
    (hcont_fn ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)) hXd1 hle_2)
    (hcont_fn ((2 * X : ℝ) / (d : ℝ)) (M₂ : ℝ) h2Xd_ge1
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hM2_lo))
  have hint_diff : (∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
      (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) =
      (∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u) -
        (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) := by
    have hab := hsplit_a.trans hsplit_b.symm
    calc (∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u)
        = ((∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) +
            ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) := by abel
      _ = ((∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) +
            ∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) := by rw [hab]
      _ = (∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u) -
          (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u) := by abel
  have htot_inner : ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
      ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u‖ ≤
      (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
        ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
    have he1 := hend_bound X le_rfl (by omega)
    have he2 := hend_bound (2 * X) (by omega) le_rfl
    dsimp only at he1 he2
    rw [Nat.cast_mul, Nat.cast_ofNat] at he2
    have htri1 := norm_add_le
      ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - ∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u)
      ((∫ u in (M₁ : ℝ)..(M₂ : ℝ), fn u) -
        ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_sub_le
      (∫ u in ((2 * X : ℝ) / (d : ℝ))..(M₂ : ℝ), fn u)
      (∫ u in ((X : ℝ) / (d : ℝ))..(M₁ : ℝ), fn u)
    rw [← hint_diff] at htri2
    have hpad : 0 ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by positivity
    linarith only [htri1, htri2, hstep_sum, he1, he2, hpad,
      show ((1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) +
          3 * (Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) =
        (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
          ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) by ring]
  have hlhs_eq : (d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
      dyadicSmoothMode s X *
        ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
          ((1 / (d : ℝ) : ℝ) : ℂ))) =
      (d : ℂ) ^ (-s) * ((∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
        ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u) := by
    rw [mul_sub, hint_exact]
  have hd_norm : ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-(2 * σ)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos,
      Complex.neg_re, hs_re]
  have hprod_rpow : (d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) =
      (X : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.mul_rpow hd_pos.le (div_nonneg hX_pos.le hd_pos.le), mul_div_cancel₀ _ hd_pos.ne']
  change ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) - _‖ ≤ _
  rw [hlhs_eq, norm_mul, hd_norm]
  calc (d : ℝ) ^ (-(2 * σ)) *
        ‖(∑ m ∈ Finset.Ico M₁ M₂, fn (m : ℝ)) -
          ∫ u in ((X : ℝ) / (d : ℝ))..((2 * X : ℝ) / (d : ℝ)), fn u‖
      ≤ (d : ℝ) ^ (-(2 * σ)) *
          ((3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_left htot_inner (Real.rpow_nonneg hd_pos.le _)
    _ = (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
          ((d : ℝ) ^ (-(2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) := by ring
    _ = (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
          (X : ℝ) ^ (-(2 * σ)) := by rw [hprod_rpow]


private lemma vaughanDyadicTypeI_single_step_approx {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let c_mode : ℂ := -1 / (1 - s) +
      (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → U < X → U * V ≤ X →
      let L₀ : ℝ := ∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) / (r : ℝ)
      let M₁_log : ℝ := -(∑ d ∈ Finset.Icc 1 V,
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ))
      ‖vaughanNormalizedTypeIDiscrepancy U V s X -
          ((((Real.log (X : ℝ) : ℂ) - (L₀ : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) +
            ((M₁_log - 1 : ℝ) : ℂ)))‖ ≤
        C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) := by
  intro s c_mode
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have h2s_ne : (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := two_cpow_one_sub_sub_one_ne_zero hs_lt1
  have h2s_ge : (2 : ℝ) ^ (1 - 2 * σ) - 1 ≤ ‖(2 : ℂ) ^ (1 - s) - 1‖ := by
    simpa only [hs_re] using norm_two_cpow_one_sub_sub_one_ge hs_lt1
  have h2s_pos : 0 < (2 : ℝ) ^ (1 - 2 * σ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith only [hσ1]))
  set C_f1 : ℝ := 2 + ‖s‖ * (1 + 1 / (2 * σ))
  set C_f2 : ℝ := 3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))
  set C_raw : ℝ := C_f1 + C_f2
  set C₁ : ℝ := ‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1) * C_raw + 1
  refine ⟨C₁, by dsimp only [C₁, C_raw, C_f1, C_f2]; positivity, ?_⟩
  intro U V X hU1 hV1 hUX hUVX L₀ M₁_log
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  have hVX : V ≤ X := le_trans (Nat.le_mul_of_pos_left V hU1) hUVX
  -- Expand Term 1 via `sum_conv_mul_Ico_eq`
  let G : ArithmeticFunction ℝ :=
    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
      _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V
  have hG_supp : ∀ b : ℕ, U * V < b → G b = 0 := by
    intro b hb
    dsimp only [G]
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hprod : p.1 * p.2 = b := Nat.mem_divisorsAntidiagonal.mp hp |>.1
    rw [_root_.RHTower.Sieve.truncAF_apply, _root_.RHTower.Sieve.truncAF_apply]
    by_cases hp1 : p.1 ≤ U
    · by_cases hp2 : p.2 ≤ V
      · exfalso; exact hb.not_ge (hprod ▸ Nat.mul_le_mul hp1 hp2)
      · simp [hp2]
    · simp [hp1]
  have hterm1_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ b ∈ Finset.Icc 1 (U * V), (G b : ℂ) *
        ((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) := by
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
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : U * V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply]; omega
      rw [hzeta, Complex.ofReal_one, one_mul, nat_mul_cpow_eq hm1 hb1 (-s), mul_comm ((m : ℂ) ^ (-s))]
    · intro b hb hnot
      have hb_gt : U * V < b := by
        rw [Finset.mem_Icc] at hb hnot; omega
      rw [hG_supp b hb_gt, Complex.ofReal_zero, zero_mul]
  -- Evaluate `∑ b ∈ Icc 1 (U * V), G b / b = L₀ * moebiusHarmonicSum V` and `∑ |G b| ≤ U V log(4X)`
  have hG_prod_id : ∀ φ : ℕ → ℝ,
      (∑ b ∈ Finset.Icc 1 (U * V), G b * φ b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
          (ArithmeticFunction.vonMangoldt r : ℝ) * (ArithmeticFunction.moebius d : ℝ) * φ (r * d) := by
    intro φ
    have hbij : (∑ b ∈ Finset.Icc 1 (U * V), G b * φ b) =
        ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 V,
          (ArithmeticFunction.vonMangoldt p.1 : ℝ) * (ArithmeticFunction.moebius p.2 : ℝ) * φ (p.1 * p.2) := by
      dsimp only [G]
      simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      rw [Finset.sum_sigma']
      let S_sig := ((Finset.Icc 1 (U * V)).sigma fun b => b.divisorsAntidiagonal).filter
        fun x => x.2.1 ≤ U ∧ x.2.2 ≤ V
      let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1 *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V x.2.2 *
          φ x.1
      have hfilt : (∑ x ∈ (Finset.Icc 1 (U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) =
          ∑ x ∈ S_sig, f_sig x := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        rw [Finset.mem_filter] at hnot
        have h_or : ¬(x.2.1 ≤ U ∧ x.2.2 ≤ V) := fun hc => hnot ⟨hx, hc⟩
        dsimp only [f_sig]
        rw [_root_.RHTower.Sieve.truncAF_apply, _root_.RHTower.Sieve.truncAF_apply]
        by_cases h1 : x.2.1 ≤ U
        · have h2 : ¬x.2.2 ≤ V := fun hc => h_or ⟨h1, hc⟩
          simp [h2]
        · simp [h1]
      change (∑ x ∈ (Finset.Icc 1 (U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
      rw [hfilt]
      symm
      refine Finset.sum_bij'
        (fun p _ => ⟨p.1 * p.2, p⟩)
        (fun x _ => x.2)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
          rw [Finset.mem_Icc] at hr hd
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hr.1 hd.1, Nat.mul_le_mul hr.2 hd.2⟩,
              Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hr.1 hd.1).ne'⟩⟩, hr.2, hd.2⟩)
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hsig, h1U, h2V⟩
          rcases Finset.mem_sigma.mp hsig with ⟨hb, hanti⟩
          have hb1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb).1
          have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
          have hx1_pos : 1 ≤ x.2.1 := by
            rcases eq_or_ne x.2.1 0 with h0 | hne
            · exfalso; rw [h0, zero_mul] at hprod; omega
            · omega
          have hx2_pos : 1 ≤ x.2.2 := by
            rcases eq_or_ne x.2.2 0 with h0 | hne
            · exfalso; rw [h0, mul_zero] at hprod; omega
            · omega
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1_pos, h1U⟩, Finset.mem_Icc.mpr ⟨hx2_pos, h2V⟩⟩)
        (fun _ _ => rfl)
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
          rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
          have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
          cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
          rw [Finset.mem_Icc] at hr hd
          dsimp only [f_sig]
          rw [_root_.RHTower.Sieve.truncAF_apply, _root_.RHTower.Sieve.truncAF_apply,
            if_pos hr.2, if_pos hd.2]
          rfl)
    rw [hbij, Finset.sum_product]
  have hG_div_sum : (∑ b ∈ Finset.Icc 1 (U * V), G b * (1 / (b : ℝ))) = L₀ * moebiusHarmonicSum V := by
    rw [hG_prod_id (fun b => 1 / (b : ℝ))]
    dsimp only [L₀, moebiusHarmonicSum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  have hG_abs_sum : (∑ b ∈ Finset.Icc 1 (U * V), |G b|) ≤
      ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    have habs_le : ∀ b ∈ Finset.Icc 1 (U * V),
        |G b| ≤ ∑ p ∈ b.divisorsAntidiagonal,
          |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1| *
            |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V p.2| := by
      intro b _
      dsimp only [G]
      rw [ArithmeticFunction.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun p _ => abs_mul _ _)
    let G_abs : ArithmeticFunction ℝ :=
      ⟨fun r => |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U r|, by simp⟩ *
        ⟨fun d => |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d|, by simp⟩
    have hsum_abs_eq : (∑ b ∈ Finset.Icc 1 (U * V), G_abs b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
          |ArithmeticFunction.vonMangoldt r| * |(ArithmeticFunction.moebius d : ℝ)| := by
      have hbij_abs : (∑ b ∈ Finset.Icc 1 (U * V), G_abs b) =
          ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 V,
            |ArithmeticFunction.vonMangoldt p.1| * |(ArithmeticFunction.moebius p.2 : ℝ)| := by
        dsimp only [G_abs]
        simp_rw [ArithmeticFunction.mul_apply]
        rw [Finset.sum_sigma']
        let S_sig := ((Finset.Icc 1 (U * V)).sigma fun b => b.divisorsAntidiagonal).filter
          fun x => x.2.1 ≤ U ∧ x.2.2 ≤ V
        let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
          |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1| *
            |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V x.2.2|
        have hfilt : (∑ x ∈ (Finset.Icc 1 (U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) =
            ∑ x ∈ S_sig, f_sig x := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
          rw [Finset.mem_filter] at hnot
          have h_or : ¬(x.2.1 ≤ U ∧ x.2.2 ≤ V) := fun hc => hnot ⟨hx, hc⟩
          dsimp only [f_sig]
          rw [_root_.RHTower.Sieve.truncAF_apply, _root_.RHTower.Sieve.truncAF_apply]
          by_cases h1 : x.2.1 ≤ U
          · have h2 : ¬x.2.2 ≤ V := fun hc => h_or ⟨h1, hc⟩
            simp [h2]
          · simp [h1]
        change (∑ x ∈ (Finset.Icc 1 (U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
        rw [hfilt]
        symm
        refine Finset.sum_bij'
          (fun p _ => ⟨p.1 * p.2, p⟩)
          (fun x _ => x.2)
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
            rw [Finset.mem_Icc] at hr hd
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hr.1 hd.1, Nat.mul_le_mul hr.2 hd.2⟩,
                Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hr.1 hd.1).ne'⟩⟩, hr.2, hd.2⟩)
          (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hsig, h1U, h2V⟩
            rcases Finset.mem_sigma.mp hsig with ⟨hb, hanti⟩
            have hb1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb).1
            have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
            have hx1_pos : 1 ≤ x.2.1 := by
              rcases eq_or_ne x.2.1 0 with h0 | hne
              · exfalso; rw [h0, zero_mul] at hprod; omega
              · omega
            have hx2_pos : 1 ≤ x.2.2 := by
              rcases eq_or_ne x.2.2 0 with h0 | hne
              · exfalso; rw [h0, mul_zero] at hprod; omega
              · omega
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1_pos, h1U⟩, Finset.mem_Icc.mpr ⟨hx2_pos, h2V⟩⟩)
          (fun _ _ => rfl)
          (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hsig, _⟩
            rcases Finset.mem_sigma.mp hsig with ⟨_, hanti⟩
            have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
            cases x with | mk b pair => dsimp only at hprod ⊢; subst hprod; rfl)
          (fun p hp => by
            rcases Finset.mem_product.mp hp with ⟨hr, hd⟩
            rw [Finset.mem_Icc] at hr hd
            dsimp only [f_sig]
            rw [_root_.RHTower.Sieve.truncAF_apply, _root_.RHTower.Sieve.truncAF_apply,
              if_pos hr.2, if_pos hd.2]
            rfl)
      rw [hbij_abs, Finset.sum_product]
    have hmu_le1 : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      intro d
      rcases eq_or_ne d 0 with rfl | _
      · simp
      · by_cases hsq : Squarefree d
        · simp [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        · have h0 : ArithmeticFunction.moebius d = 0 := by
            by_contra hne
            exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
          simp [h0]
    have hvm_le_log : ∀ r ∈ Finset.Icc 1 U,
        |ArithmeticFunction.vonMangoldt r| ≤ Real.log (4 * (X : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrU : r ≤ U := (Finset.mem_Icc.mp hr).2
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hr1) (by
          have : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans hrU hUX.le)
          linarith only [this, hX_ge1]))
    calc (∑ b ∈ Finset.Icc 1 (U * V), |G b|)
        ≤ ∑ b ∈ Finset.Icc 1 (U * V), G_abs b := Finset.sum_le_sum habs_le
      _ = ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 V,
            |ArithmeticFunction.vonMangoldt r| * |(ArithmeticFunction.moebius d : ℝ)| := hsum_abs_eq
      _ ≤ ∑ _r ∈ Finset.Icc 1 U, ∑ _d ∈ Finset.Icc 1 V, (Real.log (4 * (X : ℝ)) * 1) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun d _ =>
            mul_le_mul (hvm_le_log r hr) (hmu_le1 d) (abs_nonneg _) (by positivity)
      _ = ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
          simp only [mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul]
          ring
  -- Bound Term 1 error
  have hterm1_approx :
      ‖-(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
        dyadicSmoothMode s X * ((L₀ * moebiusHarmonicSum V : ℝ) : ℂ)‖ ≤
      C_f1 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hterm1_conv, ← hG_div_sum, Complex.ofReal_sum, Finset.mul_sum]
    have hcomb : -(∑ b ∈ Finset.Icc 1 (U * V), (G b : ℂ) *
          ((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s))) +
        ∑ b ∈ Finset.Icc 1 (U * V), dyadicSmoothMode s X * (((G b * (1 / (b : ℝ)) : ℝ) : ℂ)) =
        -(∑ b ∈ Finset.Icc 1 (U * V), (G b : ℂ) *
          (((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) -
            dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.ofReal_mul]
      ring
    rw [hcomb, norm_neg]
    calc ‖∑ b ∈ Finset.Icc 1 (U * V), (G b : ℂ) *
            (((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) -
              dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ))‖
        ≤ ∑ b ∈ Finset.Icc 1 (U * V),
            |G b| * (C_f1 * (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb_mem := Finset.mem_Icc.mp hb
          exact mul_le_mul_of_nonneg_left
            (fiber_cpow_sum_approx hσ0 hσ1 ω hb_mem.1 (le_trans hb_mem.2 hUVX)) (abs_nonneg _)
      _ = (∑ b ∈ Finset.Icc 1 (U * V), |G b|) * (C_f1 * (X : ℝ) ^ (-(2 * σ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ))) * (C_f1 * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hG_abs_sum (by dsimp only [C_f1]; positivity)
      _ = C_f1 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Expand and bound Term 2 via `sum_conv_mul_Ico_eq`
  have hterm2_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
          (n : ℂ) ^ (-s)) =
      ∑ d ∈ Finset.Icc 1 V, ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
        ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
          (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) := by
    have h1 : (∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
            (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (∑ p ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.log p.1 : ℂ) *
              (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V p.2 : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
      (fun a => (ArithmeticFunction.log a : ℂ))
      (fun b => (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℂ))
      (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdV : d ≤ V := (Finset.mem_Icc.mp hd).2
      rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hdV]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      rw [ArithmeticFunction.log_apply, nat_mul_cpow_eq hm1 hd1 (-s)]
      ring
    · intro d hd hnot
      have hd_gt : V < d := by rw [Finset.mem_Icc] at hd hnot; omega
      rw [_root_.RHTower.Sieve.truncAF_apply_of_gt hd_gt, Complex.ofReal_zero, zero_mul]
  have hmu_le1 : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    intro d
    rcases eq_or_ne d 0 with rfl | _
    · simp
    · by_cases hsq : Squarefree d
      · simp [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      · have h0 : ArithmeticFunction.moebius d = 0 := by
          by_contra hne
          exact hsq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
        simp [h0]
  have hterm2_approx :
      ‖(∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
            (n : ℂ) ^ (-s)) -
        dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) + (M₁_log : ℂ)))‖ ≤
      C_f2 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hterm2_conv]
    have hmain2_eq : dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) + (M₁_log : ℂ))) =
        ∑ d ∈ Finset.Icc 1 V, ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
          (dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
              ((1 / (d : ℝ) : ℝ) : ℂ)))) := by
      dsimp only [moebiusHarmonicSum, M₁_log]
      rw [Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_sum,
        mul_add, mul_comm ((Real.log (X : ℝ) : ℂ) + c_mode), Finset.sum_mul, Finset.mul_sum,
        mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast
      ring
    rw [hmain2_eq, ← Finset.sum_sub_distrib]
    have hV_le_UV : (V : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left V hU1
    calc ‖∑ d ∈ Finset.Icc 1 V, (((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
                (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              (dyadicSmoothMode s X *
                ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
                  ((1 / (d : ℝ) : ℝ) : ℂ)))))‖
        ≤ ∑ d ∈ Finset.Icc 1 V,
            (C_f2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hd_mem := Finset.mem_Icc.mp hd
          have hf := fiber_log_cpow_sum_approx hσ0 hσ1 ω hd_mem.1 (le_trans hd_mem.2 hVX)
          calc |(ArithmeticFunction.moebius d : ℝ)| * _
              ≤ 1 * (C_f2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
                mul_le_mul (hmu_le1 d) hf (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (V : ℝ) * (C_f2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ((U * V : ℕ) : ℝ) * (C_f2 * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hV_le_UV (by dsimp only [C_f2]; positivity)
      _ = C_f2 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Combine Term 1 + Term 2 and normalize by `dyadicSmoothMode s X`
  have hX1s_ne : (X : ℂ) ^ (1 - s) ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos] at hn
    exact (Real.rpow_pos_of_pos hX_pos _).ne' hn
  have hnorm_eq :
      vaughanNormalizedTypeIDiscrepancy U V s X -
        ((((Real.log (X : ℝ) : ℂ) - (L₀ : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) +
          ((M₁_log - 1 : ℝ) : ℂ))) =
      ((1 - s) / (((2 : ℂ) ^ (1 - s) - 1) * (X : ℂ) ^ (1 - s))) *
        ((-(∑ n ∈ Finset.Ico X (2 * X),
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
            dyadicSmoothMode s X * ((L₀ * moebiusHarmonicSum V : ℝ) : ℂ)) +
          ((∑ n ∈ Finset.Ico X (2 * X),
              (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
                (n : ℂ) ^ (-s)) -
            dyadicSmoothMode s X *
              ((((Real.log (X : ℝ) : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) + (M₁_log : ℂ))))) := by
    unfold vaughanNormalizedTypeIDiscrepancy vaughanDyadicTypeI dyadicSmoothMode
    dsimp only [G]
    push_cast
    field_simp [h1s_ne, h2s_ne, hX1s_ne]
    ring
  rw [hnorm_eq, norm_mul, norm_div, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.sub_re, Complex.one_re, hs_re]
  have htot_unnorm :
      ‖(-(∑ n ∈ Finset.Ico X (2 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          dyadicSmoothMode s X * ((L₀ * moebiusHarmonicSum V : ℝ) : ℂ)) +
        ((∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.log *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
              (n : ℂ) ^ (-s)) -
          dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) + (M₁_log : ℂ))))‖ ≤
      C_raw * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    refine (norm_add_le _ _).trans ?_
    dsimp only [C_raw]
    linarith only [hterm1_approx, hterm2_approx,
      show C_f1 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) +
          C_f2 * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) =
        (C_f1 + C_f2) * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) by ring]
  have hpre_le : ‖(1 : ℂ) - s‖ / (‖(2 : ℂ) ^ (1 - s) - 1‖ * (X : ℝ) ^ (1 - 2 * σ)) ≤
      (‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1)) / (X : ℝ) ^ (1 - 2 * σ) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (mul_pos h2s_pos (Real.rpow_pos_of_pos hX_pos _))
      (mul_le_mul_of_nonneg_right h2s_ge (Real.rpow_nonneg hX_pos.le _))
  have hrpow_div : (X : ℝ) ^ (-(2 * σ)) / (X : ℝ) ^ (1 - 2 * σ) = 1 / (X : ℝ) := by
    rw [← Real.rpow_sub hX_pos, show -(2 * σ) - (1 - 2 * σ) = (-1 : ℝ) by ring,
      Real.rpow_neg_one, one_div]
  calc (‖(1 : ℂ) - s‖ / (‖(2 : ℂ) ^ (1 - s) - 1‖ * (X : ℝ) ^ (1 - 2 * σ))) *
        ‖(-(∑ n ∈ Finset.Ico X (2 * X),
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
            dyadicSmoothMode s X * ((L₀ * moebiusHarmonicSum V : ℝ) : ℂ)) +
          ((∑ n ∈ Finset.Ico X (2 * X),
              (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
                (n : ℂ) ^ (-s)) -
            dyadicSmoothMode s X *
              ((((Real.log (X : ℝ) : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) + (M₁_log : ℂ))))‖
      ≤ ((‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1)) / (X : ℝ) ^ (1 - 2 * σ)) *
          (C_raw * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
        mul_le_mul hpre_le htot_unnorm (norm_nonneg _) (by positivity)
    _ = (‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1) * C_raw) * ((U * V : ℕ) : ℝ) *
          Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (-(2 * σ)) / (X : ℝ) ^ (1 - 2 * σ)) := by ring
    _ = (‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1) * C_raw) * ((U * V : ℕ) : ℝ) *
          Real.log (4 * (X : ℝ)) / (X : ℝ) := by rw [hrpow_div]; ring
    _ ≤ C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp only [C₁]; linarith only

/-- **Double-dyadic Vaughan Möbius extraction identity (`1 ≤ U < X`, `U * V ≤ X`):**
comparing `vaughanNormalizedTypeIDiscrepancy U V s (2 * X)` and
`vaughanNormalizedTypeIDiscrepancy U V s X` at the **same** `(U, V)` cancels `∑_{r ≤ U} Λ(r)/r`,
`-∑_{d ≤ V} μ(d)(log d)/d - 1`, and the `s`-dependent constants identically, isolating
`(log 2) · moebiusHarmonicSum V` up to `C_EM · U V log(4X) / X`. -/
theorem vaughanDyadicTypeI_double_step_moebius_extraction
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ∃ C_EM : ℝ, 0 < C_EM ∧ ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → U < X → U * V ≤ X →
      ‖(vaughanNormalizedTypeIDiscrepancy U V s (2 * X) -
          vaughanNormalizedTypeIDiscrepancy U V s X) -
        ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ)‖ ≤
        C_EM * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) := by
  intro s
  obtain ⟨C₁, hC₁, hstep⟩ := vaughanDyadicTypeI_single_step_approx hσ0 hσ1 ω
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro U V X hU1 hV1 hUX hUVX
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hb1 := hstep hU1 hV1 hUX hUVX
  have hb2 := hstep hU1 hV1 (by omega : U < 2 * X) (by omega : U * V ≤ 2 * X)
  dsimp only at hb1 hb2
  set L₀ : ℝ := ∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ) / (r : ℝ)
  set M₁_log : ℝ := -(∑ d ∈ Finset.Icc 1 V,
    (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ))
  set c_mode : ℂ := -1 / (1 - s) +
    (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
  set A₁ : ℂ := ((Real.log (X : ℝ) : ℂ) - (L₀ : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) +
    ((M₁_log - 1 : ℝ) : ℂ)
  set A₂ : ℂ := ((Real.log ((2 * X : ℕ) : ℝ) : ℂ) - (L₀ : ℂ) + c_mode) * (moebiusHarmonicSum V : ℂ) +
    ((M₁_log - 1 : ℝ) : ℂ)
  have hA_diff : A₂ - A₁ = ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ) := by
    dsimp only [A₁, A₂]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hX_pos.ne']
    push_cast
    ring
  have hsplit_diff :
      (vaughanNormalizedTypeIDiscrepancy U V s (2 * X) -
          vaughanNormalizedTypeIDiscrepancy U V s X) -
        ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ) =
      (vaughanNormalizedTypeIDiscrepancy U V s (2 * X) - A₂) -
        (vaughanNormalizedTypeIDiscrepancy U V s X - A₁) := by
    rw [← hA_diff]; ring
  have hlog8_le : Real.log (4 * ((2 * X : ℕ) : ℝ)) / ((2 * X : ℕ) : ℝ) ≤
      Real.log (4 * (X : ℝ)) / (X : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show (4 : ℝ) * (2 * (X : ℝ)) = 2 * (4 * (X : ℝ)) by ring,
      Real.log_mul two_ne_zero (by positivity)]
    have hlog2_le : Real.log 2 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log zero_lt_two (by linarith only [hX_ge2])
    rw [div_le_div_iff₀ (by positivity) hX_pos]
    nlinarith only [hlog2_le, hX_pos]
  have hb2_le : C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * ((2 * X : ℕ) : ℝ)) / ((2 * X : ℕ) : ℝ) ≤
      C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlog8_le (by positivity)
  rw [hsplit_diff]
  calc ‖(vaughanNormalizedTypeIDiscrepancy U V s (2 * X) - A₂) -
          (vaughanNormalizedTypeIDiscrepancy U V s X - A₁)‖
      ≤ ‖vaughanNormalizedTypeIDiscrepancy U V s (2 * X) - A₂‖ +
          ‖vaughanNormalizedTypeIDiscrepancy U V s X - A₁‖ := norm_sub_le _ _
    _ ≤ C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) +
          C₁ * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) :=
        add_le_add (hb2.trans hb2_le) hb1
    _ = (2 * C₁) * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) / (X : ℝ) := by ring

/-- **Exact discrete Abel identity between Mertens `M(N)` and `moebiusHarmonicSum`:**
for every `N ≥ 1`, `∑_{1 ≤ d ≤ N} μ(d) = N · M₀(N) - ∑_{1 ≤ k ≤ N - 1} M₀(k)`. -/
theorem sum_moebius_eq_abel_harmonic {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ)) =
      (N : ℝ) * moebiusHarmonicSum N - ∑ k ∈ Finset.Icc 1 (N - 1), moebiusHarmonicSum k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction m with
  | zero =>
    simp [moebiusHarmonicSum]
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := by omega
    have h_ih := ih hm1
    have hsplit_lhs : Finset.Icc 1 (1 + (m + 1)) = insert (1 + (m + 1)) (Finset.Icc 1 (1 + m)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_lhs : 1 + (m + 1) ∉ Finset.Icc 1 (1 + m) := by simp
    have hsplit_rhs : Finset.Icc 1 (1 + (m + 1) - 1) = insert (1 + m) (Finset.Icc 1 (1 + m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_rhs : 1 + m ∉ Finset.Icc 1 (1 + m - 1) := by simp
    have hharm_succ : moebiusHarmonicSum (1 + (m + 1)) =
        moebiusHarmonicSum (1 + m) +
          (ArithmeticFunction.moebius (1 + (m + 1)) : ℝ) / ((1 + (m + 1) : ℕ) : ℝ) := by
      unfold moebiusHarmonicSum
      rw [hsplit_lhs, Finset.sum_insert hnot_lhs, add_comm]
    rw [hsplit_lhs, Finset.sum_insert hnot_lhs, hsplit_rhs, Finset.sum_insert hnot_rhs,
      hharm_succ, h_ih]
    have hne : ((1 + (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
    ring

private lemma dampedMobius_one_eq_moebius (n : ℕ) :
    _root_.RHTower.DampedMobius.dampedMobius (fun _ => 1) n =
      (ArithmeticFunction.moebius n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [_root_.RHTower.DampedMobius.dampedMobius]
  · rw [_root_.RHTower.DampedMobius.dampedMobius, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.intCoe_apply, ArithmeticFunction.prodPrimeFactors_apply hn]
    simp

private lemma isBigO_mertens_of_moebiusHarmonicSum_rpow {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 < C) {V₀ : ℕ}
    (hbnd : ∀ V : ℕ, V₀ ≤ V → |moebiusHarmonicSum V| ≤ C * (V : ℝ) ^ (-β)) :
    (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      _root_.RHTower.DampedMobius.dampedMobius (fun _ => 1) n) =O[atTop]
      fun x : ℝ => x ^ (1 - β) := by
  set M₀ := max V₀ 1
  set C_init : ℝ := ∑ k ∈ Finset.Icc 1 M₀, |moebiusHarmonicSum k|
  set C_tot : ℝ := C_init + C + C / (1 - β) + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  filter_upwards [eventually_ge_atTop ((M₀ + 1 : ℕ) : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set N : ℕ := ⌊x⌋₊
  have hN_ge : M₀ + 1 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_V0 : V₀ ≤ N := le_trans (le_max_left V₀ 1) (by omega : M₀ ≤ N)
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have h1_le_xpow : 1 ≤ x ^ (1 - β) :=
    Real.one_le_rpow (le_trans (by exact_mod_cast (by omega : 1 ≤ M₀ + 1)) hx) (by linarith only [hβ1])
  have hsum_damped : (∑ n ∈ Finset.Icc 1 N,
        _root_.RHTower.DampedMobius.dampedMobius (fun _ => 1) n) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) :=
    Finset.sum_congr rfl fun n _ => dampedMobius_one_eq_moebius n
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), hsum_damped,
    sum_moebius_eq_abel_harmonic hN1]
  have hterm1 : |(N : ℝ) * moebiusHarmonicSum N| ≤ C * x ^ (1 - β) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [abs_mul, abs_of_pos hN_pos]
    calc (N : ℝ) * |moebiusHarmonicSum N|
        ≤ (N : ℝ) * (C * (N : ℝ) ^ (-β)) :=
          mul_le_mul_of_nonneg_left (hbnd N hN_V0) hN_pos.le
      _ = C * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-β)) := by rw [Real.rpow_one]; ring
      _ = C * (N : ℝ) ^ (1 - β) := by
          rw [← Real.rpow_add hN_pos, show (1 : ℝ) + -β = 1 - β by ring]
      _ ≤ C * x ^ (1 - β) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN_pos.le hN_le_x (by linarith only [hβ1])) hC.le
  have hterm2 : |∑ k ∈ Finset.Icc 1 (N - 1), moebiusHarmonicSum k| ≤
      (C_init + C / (1 - β)) * x ^ (1 - β) := by
    have hsub_split : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 M₀ ∪ Finset.Ico (M₀ + 1) N := by
      intro k hk; rw [Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have htail_int : ∑ k ∈ Finset.Ico (M₀ + 1) N, (k : ℝ) ^ (-β) ≤ x ^ (1 - β) / (1 - β) := by
      have hstep : ∀ k ∈ Finset.Ico (M₀ + 1) N,
          (k : ℝ) ^ (-β) ≤ ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), u ^ (-β) := by
        intro k hk
        have hk_ge : M₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          have : 1 ≤ M₀ := le_max_right V₀ 1
          exact_mod_cast (by omega : 0 < k - 1)
        have hle_k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hk1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_k
        have hm := intervalIntegral.integral_mono_on hle_k
          (intervalIntegrable_const (c := (k : ℝ) ^ (-β))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hu.1) hu.2 (by linarith only [hβ0])
        simpa only [intervalIntegral.integral_const,
          show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring,
          one_smul] using hm
      have hadj : ∀ K : ℕ, M₀ + 1 ≤ K →
          (∑ k ∈ Finset.Ico (M₀ + 1) K, ∫ u in ((k - 1 : ℕ) : ℝ)..(k : ℝ), u ^ (-β)) =
            ∫ u in (M₀ : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (-β) := by
        intro K hK
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
        induction d with
        | zero =>
          rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty,
            show M₀ + 1 - 1 = M₀ by omega, intervalIntegral.integral_same]
        | succ d ih =>
          have hmd : M₀ + 1 ≤ M₀ + 1 + d := by omega
          rw [show M₀ + 1 + (d + 1) = (M₀ + 1 + d) + 1 by omega,
            Finset.sum_Ico_succ_top hmd, ih hmd]
          have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by have := le_max_right V₀ 1; exact_mod_cast (by omega : 0 < M₀)
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              (M₀ : ℝ) ((M₀ + 1 + d - 1 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hM0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : M₀ ≤ M₀ + 1 + d - 1))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              ((M₀ + 1 + d - 1 : ℕ) : ℝ) ((M₀ + 1 + d : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by have : (0 : ℝ) < ((M₀ + 1 + d - 1 : ℕ) : ℝ) := by
                           have := le_max_right V₀ 1; exact_mod_cast (by omega : 0 < M₀ + 1 + d - 1)
                         linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : M₀ + 1 + d - 1 ≤ M₀ + 1 + d))
          rw [show (M₀ + 1 + d + 1 - 1 : ℕ) = M₀ + 1 + d by omega]
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by have := le_max_right V₀ 1; exact_mod_cast (by omega : 0 < M₀)
      have hle_MN : (M₀ : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ ≤ N - 1)
      have hint_tot : (∫ u in (M₀ : ℝ)..((N - 1 : ℕ) : ℝ), u ^ (-β)) ≤ x ^ (1 - β) / (1 - β) := by
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - β) - 1)) volume (M₀ : ℝ) ((N - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hM0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_MN
        have hd : ∀ u ∈ Set.uIcc (M₀ : ℝ) ((N - 1 : ℕ) : ℝ),
            HasDerivAt (fun y : ℝ => y ^ (1 - β) / (1 - β)) (u ^ ((1 - β) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hle_MN] at hu
          have hu0 : 0 < u := lt_of_lt_of_le hM0_pos hu.1
          exact ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu0.ne')).div_const (1 - β)).congr_deriv
            (mul_div_cancel_left₀ _ (by linarith only [hβ1]))
        rw [show (-β : ℝ) = (1 - β) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have htop_le : (((N - 1 : ℕ) : ℝ)) ^ (1 - β) ≤ x ^ (1 - β) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _)
            ((by exact_mod_cast (Nat.sub_le N 1) : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le_x)
            (by linarith only [hβ1])
        have hbot_nn : 0 ≤ (M₀ : ℝ) ^ (1 - β) / (1 - β) :=
          div_nonneg (Real.rpow_nonneg hM0_pos.le _) (by linarith only [hβ1])
        have hdiv_le : (((N - 1 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) ≤ x ^ (1 - β) / (1 - β) :=
          div_le_div_of_nonneg_right htop_le (by linarith only [hβ1])
        linarith only [hdiv_le, hbot_nn]
      exact (Finset.sum_le_sum hstep).trans ((hadj N hN_ge).le.trans hint_tot)
    have hdisj_split : Disjoint (Finset.Icc 1 M₀) (Finset.Ico (M₀ + 1) N) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have h1 := (Finset.mem_Icc.mp hk1).2
        have h2 := (Finset.mem_Ico.mp hk2).1
        omega
    calc |∑ k ∈ Finset.Icc 1 (N - 1), moebiusHarmonicSum k|
        ≤ ∑ k ∈ Finset.Icc 1 (N - 1), |moebiusHarmonicSum k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 M₀ ∪ Finset.Ico (M₀ + 1) N, |moebiusHarmonicSum k| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_split fun _ _ _ => abs_nonneg _
      _ = (∑ k ∈ Finset.Icc 1 M₀, |moebiusHarmonicSum k|) +
            ∑ k ∈ Finset.Ico (M₀ + 1) N, |moebiusHarmonicSum k| :=
          Finset.sum_union hdisj_split
      _ ≤ C_init * x ^ (1 - β) + C * (x ^ (1 - β) / (1 - β)) := by
          refine add_le_add ?_ ?_
          · have hC0 : 0 ≤ C_init := Finset.sum_nonneg fun _ _ => abs_nonneg _
            exact (mul_one C_init).symm.le.trans (mul_le_mul_of_nonneg_left h1_le_xpow hC0)
          · calc ∑ k ∈ Finset.Ico (M₀ + 1) N, |moebiusHarmonicSum k|
                ≤ ∑ k ∈ Finset.Ico (M₀ + 1) N, (C * (k : ℝ) ^ (-β)) :=
                  Finset.sum_le_sum fun k hk =>
                    hbnd k (le_trans (le_max_left V₀ 1) (by have := (Finset.mem_Ico.mp hk).1; omega))
              _ = C * ∑ k ∈ Finset.Ico (M₀ + 1) N, (k : ℝ) ^ (-β) := (Finset.mul_sum _ _ _).symm
              _ ≤ C * (x ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left htail_int hC.le
      _ = (C_init + C / (1 - β)) * x ^ (1 - β) := by ring
  have hsub := abs_sub ((N : ℝ) * moebiusHarmonicSum N) (∑ k ∈ Finset.Icc 1 (N - 1), moebiusHarmonicSum k)
  have hpad : 0 ≤ x ^ (1 - β) := Real.rpow_nonneg hx_pos.le _
  dsimp only [C_tot]
  linarith only [hsub, hterm1, hterm2, hpad,
    show C * x ^ (1 - β) + (C_init + C / (1 - β)) * x ^ (1 - β) =
      (C_init + C + C / (1 - β)) * x ^ (1 - β) by ring]

/-- **Power decay of `moebiusHarmonicSum` forces `β ≤ 1 / 2` and `zeroReSup ≤ 1 - β`:**
if `|moebiusHarmonicSum V| ≤ C · V^{-β}` for all `V ≥ V₀` (`0 < β < 1`), then `β ≤ 1 / 2`,
`riemannZeta z ≠ 0` for all `1 - β < Re z`, and `_root_.RHTower.zeroReSup ≤ 1 - β`. -/
theorem zeroReSup_le_of_moebiusHarmonicSum_rpow_bound {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hC : 0 < C) {V₀ : ℕ}
    (hbnd : ∀ V : ℕ, V₀ ≤ V → |moebiusHarmonicSum V| ≤ C * (V : ℝ) ^ (-β)) :
    β ≤ 1 / 2 ∧
      (∀ z : ℂ, 1 - β < z.re → riemannZeta z ≠ 0) ∧
      _root_.RHTower.zeroReSup ≤ 1 - β := by
  have hf1 : ∀ p : ℕ, p.Prime → |(1 : ℝ)| ≤ 1 := fun _ _ => by simp
  have hsum0 : Summable ({p : ℕ | p.Prime}.indicator fun p : ℕ => (1 - (1 : ℝ)) / (p : ℝ)) := by
    refine (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr fun p => ?_
    simp
  have hbigO := isBigO_mertens_of_moebiusHarmonicSum_rpow hβ0 hβ1 hC hbnd
  have hβ_le_half : β ≤ 1 / 2 := by
    by_contra hgt
    have hlt : 1 - β < 1 / 2 := by linarith [not_le.mp hgt]
    exact _root_.RHTower.DampedMobius.not_isBigO_dampedMobius_of_summable
      (f := fun _ => 1) hf1 hsum0 hlt hbigO
  have hzf : ∀ z : ℂ, 1 - β < z.re → riemannZeta z ≠ 0 := fun z hz =>
    _root_.RHTower.DampedMobius.riemannZeta_ne_zero_of_isBigO_of_summable
      (f := fun _ => 1) hf1 hsum0 (by linarith only [hβ1]) (by linarith only [hβ0]) hbigO hz
  have hsup : _root_.RHTower.zeroReSup ≤ 1 - β := by
    refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
    by_contra hgt
    exact hzf (q.1 : ℂ) (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q)
  exact ⟨hβ_le_half, hzf, hsup⟩

/-- **Unconditional `β = 1 / 2` barrier on `moebiusHarmonicSum`:** no exponent `β > 1 / 2` can
satisfy `|moebiusHarmonicSum V| ≤ C · V^{-β}` eventually. -/
theorem moebiusHarmonicSum_not_rpow_above_half {β C : ℝ} (hβ : 1 / 2 < β) (hC : 0 < C) {V₀ : ℕ}
    (hbnd : ∀ V : ℕ, V₀ ≤ V → |moebiusHarmonicSum V| ≤ C * (V : ℝ) ^ (-β)) : False := by
  set β' : ℝ := min β (3 / 4)
  have hβ'_gt : 1 / 2 < β' := lt_min hβ (by norm_num)
  have hβ'_lt1 : β' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hbnd' : ∀ V : ℕ, max V₀ 1 ≤ V → |moebiusHarmonicSum V| ≤ C * (V : ℝ) ^ (-β') := by
    intro V hV
    have hV_V0 : V₀ ≤ V := le_trans (le_max_left _ _) hV
    have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hV)
    exact (hbnd V hV_V0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (min_le_left _ _))) hC.le)
  have hle := (zeroReSup_le_of_moebiusHarmonicSum_rpow_bound
    (by linarith only [hβ'_gt]) hβ'_lt1 hC hbnd').1
  linarith only [hle, hβ'_gt]

/-- **Vaughan decoupled-decay strip-magnification law:** at any fixed `0 < σ < 1 / 2`, `ω ∈ ℝ`
(`s = 2σ + iω`), and scale exponents `u ≥ 0`, `v > 0`, `α > 0` with `u + v ≤ 1 - α`, suppose
along `U_V = max 1 ⌊V^{u/v}⌋₊` and `X_V = ⌈V^{1/v}⌉₊ + 2` both `dyadicVonMangoldtMode s Y -
dyadicSmoothMode s Y` and `vaughanDyadicTypeII U_V V s Y` (`Y ∈ {X_V, 2 X_V}`) are bounded by
`K · Y^{1 - 2σ - α}` for `V ≥ V₀`. Then **`α / v ≤ 1 / 2`**, **`_root_.RHTower.zeroReSup ≤ 1 - α / v`**,
and `1 - α / v < 1 - α`. -/
theorem vaughan_decoupled_decay_forces_magnified_zeroFree_strip
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {u v α K : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 < v) (hα0 : 0 < α) (huv : u + v ≤ 1 - α)
    (hK : 0 < K) {V₀ : ℕ}
    (hmode : ∀ V : ℕ, V₀ ≤ V →
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V) -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α))
    (htypeII : ∀ V : ℕ, V₀ ≤ V →
      let U_V := max 1 ⌊(V : ℝ) ^ (u / v)⌋₊
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α)) :
    α / v ≤ 1 / 2 ∧ _root_.RHTower.zeroReSup ≤ 1 - α / v ∧ 1 - α / v < 1 - α := by
  set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have h2s_ge : (2 : ℝ) ^ (1 - 2 * σ) - 1 ≤ ‖(2 : ℂ) ^ (1 - s) - 1‖ := by
    simpa only [hs_re] using norm_two_cpow_one_sub_sub_one_ge hs_lt1
  have h2s_pos : 0 < (2 : ℝ) ^ (1 - 2 * σ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith only [hσ1]))
  have hv_lt1 : v < 1 := by linarith only [hu0, hα0, huv]
  have hαv_gt_α : α < α / v := (lt_div_iff₀ hv0).mpr (by nlinarith only [hα0, hv_lt1])
  obtain ⟨C_EM, hC_EM, hextr⟩ := vaughanDyadicTypeI_double_step_moebius_extraction hσ0 hσ1 ω
  have hfor_beta : ∀ β : ℝ, 0 < β → β < min 1 (α / v) →
      β ≤ 1 / 2 ∧ _root_.RHTower.zeroReSup ≤ 1 - β := by
    intro β hβ0 hβ_lt
    have hβ1 : β < 1 := lt_of_lt_of_le hβ_lt (min_le_left _ _)
    have hβ_αv : β < α / v := lt_of_lt_of_le hβ_lt (min_le_right _ _)
    set δ_gap : ℝ := α / v - β with hδ_def
    have hδ_pos : 0 < δ_gap := by linarith only [hδ_def, hβ_αv]
    have hlim1 : Tendsto (fun V : ℕ => (2 : ℝ) / (V : ℝ) ^ (α / v)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (div_pos hα0 hv0)).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_zero]
        using h0.const_mul 2
    have hlim2 : Tendsto (fun V : ℕ =>
        Real.log (16 * ((V : ℝ) ^ (1 / v) + 3)) / (V : ℝ) ^ δ_gap) atTop (𝓝 0) := by
      have hdom : Tendsto (fun V : ℕ =>
          (Real.log 64 + (1 / v) * Real.log (V : ℝ)) / (V : ℝ) ^ δ_gap) atTop (𝓝 0) := by
        have ha := (tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
        have hb := ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
        have hsum := (ha.const_mul (Real.log 64)).add (hb.const_mul (1 / v))
        rw [mul_zero, mul_zero, add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with V _
        dsimp only [Function.comp_apply]
        rw [Real.rpow_neg (Nat.cast_nonneg V)]
        ring
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards [eventually_ge_atTop 1] with V hV
        have hV1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
        have hVv_nn : 0 ≤ (V : ℝ) ^ (1 / v) := Real.rpow_nonneg (by positivity) _
        exact div_nonneg (Real.log_nonneg (by linarith only [hVv_nn])) (Real.rpow_nonneg (by positivity) _)
      · filter_upwards [eventually_ge_atTop 2] with V hV
        have hV2 : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
        have hVv_ge1 : (1 : ℝ) ≤ (V : ℝ) ^ (1 / v) :=
          Real.one_le_rpow (by linarith only [hV2]) (by positivity)
        have harg_le : 16 * ((V : ℝ) ^ (1 / v) + 3) ≤ 64 * (V : ℝ) ^ (1 / v) := by
          linarith only [hVv_ge1]
        have hlog_le : Real.log (16 * ((V : ℝ) ^ (1 / v) + 3)) ≤
            Real.log 64 + (1 / v) * Real.log (V : ℝ) := by
          calc Real.log (16 * ((V : ℝ) ^ (1 / v) + 3))
              ≤ Real.log (64 * (V : ℝ) ^ (1 / v)) :=
                Real.log_le_log (by positivity) harg_le
            _ = Real.log 64 + Real.log ((V : ℝ) ^ (1 / v)) :=
                Real.log_mul (by norm_num) (by positivity)
            _ = Real.log 64 + (1 / v) * Real.log (V : ℝ) := by
                rw [Real.log_rpow (by positivity)]
        exact div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg (by positivity) _)
    have hev := ((eventually_ge_atTop (max V₀ 2)).and
      (hlim1.eventually (Iic_mem_nhds zero_lt_one))).and
      (hlim2.eventually (Iic_mem_nhds zero_lt_one))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨V₁, hV₁⟩ := hev
    set C_norm : ℝ := ‖1 - s‖ / ((2 : ℝ) ^ (1 - 2 * σ) - 1)
    set C_harm : ℝ := (4 * C_norm * K + 2 * C_EM + 1) / Real.log 2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC_harm_pos : 0 < C_harm := by dsimp only [C_harm, C_norm]; positivity
    have hbnd_V : ∀ V : ℕ, V₁ ≤ V → |moebiusHarmonicSum V| ≤ C_harm * (V : ℝ) ^ (-β) := by
      intro V hV
      obtain ⟨⟨hV_max, h2_Vv⟩, hlog_Vv⟩ := hV₁ V hV
      have hV_V0 : V₀ ≤ V := le_trans (le_max_left _ _) hV_max
      have hV2 : 2 ≤ V := le_trans (le_max_right _ _) hV_max
      have hV1 : 1 ≤ V := by omega
      have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
      have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
      change 2 / (V : ℝ) ^ (α / v) ≤ 1 at h2_Vv
      change Real.log (16 * ((V : ℝ) ^ (1 / v) + 3)) / (V : ℝ) ^ δ_gap ≤ 1 at hlog_Vv
      set U_V : ℕ := max 1 ⌊(V : ℝ) ^ (u / v)⌋₊
      set X_V : ℕ := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      have hU1 : 1 ≤ U_V := le_max_left _ _
      have hXV_ge_pow : (V : ℝ) ^ (1 / v) ≤ (X_V : ℝ) := by
        dsimp only [X_V]; push_cast
        linarith only [Nat.le_ceil ((V : ℝ) ^ (1 / v))]
      have hXV_le_pow3 : (X_V : ℝ) ≤ (V : ℝ) ^ (1 / v) + 3 := by
        dsimp only [X_V]; push_cast
        linarith only [(Nat.ceil_lt_add_one (Real.rpow_nonneg hV_pos.le (1 / v))).le]
      have hUV_le_2pow : (U_V : ℝ) ≤ 2 * (V : ℝ) ^ (u / v) := by
        dsimp only [U_V]
        rcases le_total 1 ⌊(V : ℝ) ^ (u / v)⌋₊ with hfl | hfl
        · rw [max_eq_right hfl]
          have h1 := Nat.floor_le (Real.rpow_nonneg hV_pos.le (u / v))
          have hnn : 0 ≤ (V : ℝ) ^ (u / v) := Real.rpow_nonneg hV_pos.le _
          linarith only [h1, hnn]
        · rw [max_eq_left hfl, Nat.cast_one]
          have hge1 : 1 ≤ (V : ℝ) ^ (u / v) := Real.one_le_rpow hV_ge1 (div_nonneg hu0 hv0.le)
          linarith only [hge1]
      have hprod_UV_le : ((U_V * V : ℕ) : ℝ) ≤ 2 * (V : ℝ) ^ ((1 - α) / v) := by
        rw [Nat.cast_mul]
        calc (U_V : ℝ) * (V : ℝ)
            ≤ (2 * (V : ℝ) ^ (u / v)) * (V : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hUV_le_2pow hV_pos.le
          _ = 2 * ((V : ℝ) ^ (u / v) * (V : ℝ) ^ (1 : ℝ)) := by ring
          _ = 2 * (V : ℝ) ^ ((u + v) / v) := by
              rw [← Real.rpow_add hV_pos, show u / v + 1 = (u + v) / v by field_simp [hv0.ne']]
          _ ≤ 2 * (V : ℝ) ^ ((1 - α) / v) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hV_ge1 (div_le_div_of_nonneg_right huv hv0.le))
                zero_le_two
      have hUV_le_XV_real : ((U_V * V : ℕ) : ℝ) ≤ (X_V : ℝ) := by
        have hpow_split : (V : ℝ) ^ (1 / v) = (V : ℝ) ^ ((1 - α) / v) * (V : ℝ) ^ (α / v) := by
          rw [← Real.rpow_add hV_pos, show (1 - α) / v + α / v = 1 / v by ring]
        have h2_le : 2 ≤ (V : ℝ) ^ (α / v) :=
          (div_le_one (Real.rpow_pos_of_pos hV_pos _)).mp h2_Vv
        calc ((U_V * V : ℕ) : ℝ)
            ≤ (V : ℝ) ^ ((1 - α) / v) * 2 := by linarith only [hprod_UV_le]
          _ ≤ (V : ℝ) ^ ((1 - α) / v) * (V : ℝ) ^ (α / v) :=
              mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg hV_pos.le _)
          _ = (V : ℝ) ^ (1 / v) := hpow_split.symm
          _ ≤ (X_V : ℝ) := hXV_ge_pow
      have hUVX : U_V * V ≤ X_V := by exact_mod_cast hUV_le_XV_real
      have hUX : U_V < X_V := by
        have : U_V * 2 ≤ U_V * V := Nat.mul_le_mul_left U_V hV2
        omega
      have hex := hextr hU1 hV1 hUX hUVX
      obtain ⟨hm1, hm2⟩ := hmode V hV_V0
      obtain ⟨ht1, ht2⟩ := htypeII V hV_V0
      have hdisc_bd : ∀ {Y : ℕ}, X_V ≤ Y → U_V < Y →
          ‖dyadicVonMangoldtMode s Y - dyadicSmoothMode s Y‖ ≤ K * (Y : ℝ) ^ (1 - 2 * σ - α) →
          ‖vaughanDyadicTypeII U_V V s Y‖ ≤ K * (Y : ℝ) ^ (1 - 2 * σ - α) →
          ‖vaughanNormalizedTypeIDiscrepancy U_V V s Y‖ ≤ 2 * C_norm * K * (V : ℝ) ^ (-β) := by
        intro Y hXY hUY hmY htY
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hUY)
        have htypeI_eq : vaughanDyadicTypeI U_V V s Y - dyadicSmoothMode s Y =
            (dyadicVonMangoldtMode s Y - dyadicSmoothMode s Y) - vaughanDyadicTypeII U_V V s Y := by
          rw [dyadicVonMangoldtMode_eq_typeI_add_typeII hUY s]; ring
        have htypeI_bd : ‖vaughanDyadicTypeI U_V V s Y - dyadicSmoothMode s Y‖ ≤
            2 * K * (Y : ℝ) ^ (1 - 2 * σ - α) := by
          rw [htypeI_eq]
          exact (norm_sub_le _ _).trans (by linarith only [hmY, htY])
        unfold vaughanNormalizedTypeIDiscrepancy
        rw [norm_mul, norm_div, norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, Complex.sub_re, Complex.one_re, hs_re]
        have hpre : ‖(1 : ℂ) - s‖ / (‖(2 : ℂ) ^ (1 - s) - 1‖ * (Y : ℝ) ^ (1 - 2 * σ)) ≤
            C_norm / (Y : ℝ) ^ (1 - 2 * σ) := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _)
            (mul_pos h2s_pos (Real.rpow_pos_of_pos hY_pos _))
            (mul_le_mul_of_nonneg_right h2s_ge (Real.rpow_nonneg hY_pos.le _))
        have hY_neg_α : (Y : ℝ) ^ (-α) ≤ (V : ℝ) ^ (-β) := by
          have hY_ge_pow : (V : ℝ) ^ (1 / v) ≤ (Y : ℝ) :=
            hXV_ge_pow.trans (by exact_mod_cast hXY)
          calc (Y : ℝ) ^ (-α)
              ≤ ((V : ℝ) ^ (1 / v)) ^ (-α) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hV_pos _) hY_ge_pow (by linarith only [hα0])
            _ = (V : ℝ) ^ (-(α / v)) := by
                rw [← Real.rpow_mul hV_pos.le, show (1 / v) * (-α) = -(α / v) by ring]
            _ ≤ (V : ℝ) ^ (-β) :=
                Real.rpow_le_rpow_of_exponent_le hV_ge1 (by linarith only [hβ_αv])
        have hrpow_id : (Y : ℝ) ^ (1 - 2 * σ - α) / (Y : ℝ) ^ (1 - 2 * σ) = (Y : ℝ) ^ (-α) := by
          rw [← Real.rpow_sub hY_pos, show (1 - 2 * σ - α) - (1 - 2 * σ) = -α by ring]
        calc (‖(1 : ℂ) - s‖ / (‖(2 : ℂ) ^ (1 - s) - 1‖ * (Y : ℝ) ^ (1 - 2 * σ))) *
              ‖vaughanDyadicTypeI U_V V s Y - dyadicSmoothMode s Y‖
            ≤ (C_norm / (Y : ℝ) ^ (1 - 2 * σ)) * (2 * K * (Y : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul hpre htypeI_bd (norm_nonneg _) (by dsimp only [C_norm]; positivity)
          _ = 2 * C_norm * K * ((Y : ℝ) ^ (1 - 2 * σ - α) / (Y : ℝ) ^ (1 - 2 * σ)) := by ring
          _ = 2 * C_norm * K * (Y : ℝ) ^ (-α) := by rw [hrpow_id]
          _ ≤ 2 * C_norm * K * (V : ℝ) ^ (-β) :=
              mul_le_mul_of_nonneg_left hY_neg_α (by dsimp only [C_norm]; positivity)
      have hd1 := hdisc_bd le_rfl hUX hm1 ht1
      have hd2 := hdisc_bd (by omega : X_V ≤ 2 * X_V) (by omega : U_V < 2 * X_V) hm2 ht2
      have hEM_bd : C_EM * ((U_V * V : ℕ) : ℝ) * Real.log (4 * (X_V : ℝ)) / (X_V : ℝ) ≤
          2 * C_EM * (V : ℝ) ^ (-β) := by
        have hXV_pos : (0 : ℝ) < (X_V : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hV_pos _) hXV_ge_pow
        have hlog4X_le : Real.log (4 * (X_V : ℝ)) ≤ Real.log (16 * ((V : ℝ) ^ (1 / v) + 3)) :=
          Real.log_le_log (by positivity) (by linarith only [hXV_le_pow3, hXV_pos])
        have hlog_le_pow : Real.log (4 * (X_V : ℝ)) ≤ (V : ℝ) ^ δ_gap :=
          hlog4X_le.trans ((div_le_one (Real.rpow_pos_of_pos hV_pos _)).mp hlog_Vv)
        have hdiv_V : (V : ℝ) ^ ((1 - α) / v) / (X_V : ℝ) ≤ (V : ℝ) ^ (-(α / v)) := by
          calc (V : ℝ) ^ ((1 - α) / v) / (X_V : ℝ)
              ≤ (V : ℝ) ^ ((1 - α) / v) / (V : ℝ) ^ (1 / v) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hV_pos.le _)
                  (Real.rpow_pos_of_pos hV_pos _) hXV_ge_pow
            _ = (V : ℝ) ^ (-(α / v)) := by
                rw [← Real.rpow_sub hV_pos, show (1 - α) / v - 1 / v = -(α / v) by ring]
        have hlog4X_nn : 0 ≤ Real.log (4 * (X_V : ℝ)) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ (X_V : ℝ) := by dsimp only [X_V]; exact_mod_cast (by omega : 1 ≤ ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2)
                              linarith only [this])
        calc C_EM * ((U_V * V : ℕ) : ℝ) * Real.log (4 * (X_V : ℝ)) / (X_V : ℝ)
            ≤ C_EM * (2 * (V : ℝ) ^ ((1 - α) / v)) * (V : ℝ) ^ δ_gap / (X_V : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hXV_pos.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hprod_UV_le hC_EM.le) hlog_le_pow
                hlog4X_nn (by positivity)
          _ = 2 * C_EM * (((V : ℝ) ^ ((1 - α) / v) / (X_V : ℝ)) * (V : ℝ) ^ δ_gap) := by ring
          _ ≤ 2 * C_EM * ((V : ℝ) ^ (-(α / v)) * (V : ℝ) ^ δ_gap) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiv_V (Real.rpow_nonneg hV_pos.le _)) (by positivity)
          _ = 2 * C_EM * (V : ℝ) ^ (-β) := by
              rw [← Real.rpow_add hV_pos, show -(α / v) + δ_gap = -β by linarith only [hδ_def]]
      have hlog2_moeb : Real.log 2 * |moebiusHarmonicSum V| ≤
          (4 * C_norm * K + 2 * C_EM + 1) * (V : ℝ) ^ (-β) := by
        have hnorm_lhs : ‖((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ)‖ =
            Real.log 2 * |moebiusHarmonicSum V| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hlog2_pos]
        have htri1 := norm_sub_norm_le
          ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ)
          (vaughanNormalizedTypeIDiscrepancy U_V V s (2 * X_V) -
            vaughanNormalizedTypeIDiscrepancy U_V V s X_V)
        rw [norm_sub_rev ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ)] at htri1
        have htri2 := norm_sub_le
          (vaughanNormalizedTypeIDiscrepancy U_V V s (2 * X_V))
          (vaughanNormalizedTypeIDiscrepancy U_V V s X_V)
        have hpad : 0 ≤ (V : ℝ) ^ (-β) := Real.rpow_nonneg hV_pos.le _
        rw [hnorm_lhs] at htri1
        change ‖(vaughanNormalizedTypeIDiscrepancy U_V V s (2 * X_V) -
            vaughanNormalizedTypeIDiscrepancy U_V V s X_V) -
          ((Real.log 2 * moebiusHarmonicSum V : ℝ) : ℂ)‖ ≤ _ at hex
        linarith only [htri1, htri2, hex, hd1, hd2, hEM_bd, hpad,
          show 2 * C_norm * K * (V : ℝ) ^ (-β) + 2 * C_norm * K * (V : ℝ) ^ (-β) +
              2 * C_EM * (V : ℝ) ^ (-β) =
            (4 * C_norm * K + 2 * C_EM) * (V : ℝ) ^ (-β) by ring]
      dsimp only [C_harm]
      rw [div_mul_eq_mul_div, le_div_iff₀' hlog2_pos]
      exact hlog2_moeb
    have hres := zeroReSup_le_of_moebiusHarmonicSum_rpow_bound hβ0 hβ1 hC_harm_pos hbnd_V
    exact ⟨hres.1, hres.2.2⟩
  have hαv_le_half : α / v ≤ 1 / 2 := by
    by_contra hgt
    replace hgt : 1 / 2 < α / v := not_le.mp hgt
    set β₀ : ℝ := (1 / 2 + min (3 / 4) (α / v)) / 2
    have hβ0_pos : 0 < β₀ := by dsimp only [β₀]; positivity
    have hβ0_gt_half : 1 / 2 < β₀ := by
      have hm : 1 / 2 < min (3 / 4) (α / v) := lt_min (by norm_num) hgt
      dsimp only [β₀]; linarith only [hm]
    have hβ0_lt : β₀ < min 1 (α / v) := by
      have hm1 : min (3 / 4) (α / v) ≤ 3 / 4 := min_le_left _ _
      have hm2 : min (3 / 4) (α / v) ≤ α / v := min_le_right _ _
      refine lt_min ?_ ?_
      · dsimp only [β₀]; linarith only [hm1]
      · dsimp only [β₀]; linarith only [hm2, hgt]
    have hle := (hfor_beta β₀ hβ0_pos hβ0_lt).1
    linarith only [hle, hβ0_gt_half]
  have hsup_le : _root_.RHTower.zeroReSup ≤ 1 - α / v := by
    by_contra hgt
    replace hgt : 1 - α / v < _root_.RHTower.zeroReSup := not_le.mp hgt
    set β₁ : ℝ := max (α / (2 * v)) (1 - (1 - α / v + _root_.RHTower.zeroReSup) / 2)
    have hβ1_pos : 0 < β₁ := lt_of_lt_of_le (div_pos hα0 (by positivity)) (le_max_left _ _)
    have hβ1_lt_αv : β₁ < α / v := max_lt
      (div_lt_div_of_pos_left hα0 hv0 (by linarith only [hv0]))
      (by linarith only [hgt])
    have hβ1_lt : β₁ < min 1 (α / v) := lt_min (by linarith only [hβ1_lt_αv, hαv_le_half]) hβ1_lt_αv
    have hsup_β1 := (hfor_beta β₁ hβ1_pos hβ1_lt).2
    have hm_ge : 1 - (1 - α / v + _root_.RHTower.zeroReSup) / 2 ≤ β₁ := le_max_right _ _
    linarith only [hsup_β1, hm_ge, hgt]
  exact ⟨hαv_le_half, hsup_le, by linarith only [hαv_gt_α]⟩

/-- **Unconditional `α = 1 / 3` Vaughan entanglement no-go (`1 / 3 < α < 1 / 2`):**
for **every** `1 / 3 < α < 1 / 2` and **every** Vaughan cutoff pair `(u, v)` with `u ≥ 0`, `v > 0`,
`u + v ≤ 1 - α`, it is unconditionally impossible for both `dyadicVonMangoldtMode - dyadicSmoothMode`
and `vaughanDyadicTypeII` to satisfy `O(Y^{1 - 2σ - α})` along `U_V = max 1 ⌊V^{u/v}⌋₊`,
`X_V = ⌈V^{1/v}⌉₊ + 2`. -/
theorem vaughan_decoupled_decay_impossible_above_one_third
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {u v α K : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 < v)
    (hα_lo : 1 / 3 < α) (_hα_hi : α < 1 / 2) (huv : u + v ≤ 1 - α)
    (hK : 0 < K) {V₀ : ℕ}
    (hmode : ∀ V : ℕ, V₀ ≤ V →
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V) -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α))
    (htypeII : ∀ V : ℕ, V₀ ≤ V →
      let U_V := max 1 ⌊(V : ℝ) ^ (u / v)⌋₊
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α)) : False := by
  have hα0 : 0 < α := by linarith only [hα_lo]
  have hle := (vaughan_decoupled_decay_forces_magnified_zeroFree_strip
    hσ0 hσ1 ω hu0 hv0 hα0 huv hK hmode htypeII).1
  have hv_lt_2α : v < 2 * α := by linarith only [hu0, huv, hα_lo]
  have hgt : 1 / 2 < α / v := (div_lt_div_iff₀ zero_lt_two hv0).mpr (by linarith only [hv_lt_2α])
  linarith only [hle, hgt]

private lemma rh_dyadicVonMangoldtMode_sub_smooth_bound (hRH : RiemannHypothesis)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {α : ℝ} (_hα0 : 0 < α) (hα_half : α < 1 / 2) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    ∃ K_rh : ℝ, 0 < K_rh ∧ ∀ Y : ℕ, 2 ≤ Y →
      ‖dyadicVonMangoldtMode s Y - dyadicSmoothMode s Y‖ ≤ K_rh * (Y : ℝ) ^ (1 - 2 * σ - α) := by
  intro s
  have hs_re : s.re = 2 * σ := by simp [s]
  have hΘ_le : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun q => ?_
    have hζ := _root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q
    have htriv : ¬∃ n : ℕ, (q.1 : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre : 0 < (q.1 : ℂ).re := _root_.RHTower.xiZeroCopy_re_pos q
      rw [hn] at hre; simp at hre; linarith
    have hne1 : (q.1 : ℂ) ≠ 1 := fun h1 => by
      have hlt : (q.1 : ℂ).re < 1 := _root_.RHTower.xiZeroCopy_re_lt_one q
      rw [h1] at hlt; norm_num at hlt
    exact (hRH (q.1 : ℂ) hζ htriv hne1).le
  set θ : ℝ := (1 / 2 + (1 - α)) / 2 with hθ_def
  have hθ_gt_sup : _root_.RHTower.zeroReSup < θ := by linarith only [hΘ_le, hθ_def, hα_half]
  have hθ_lt_1α : θ < 1 - α := by linarith only [hθ_def, hα_half]
  have hθ_pos : 0 < θ := by linarith only [hθ_def, hα_half]
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ_gt_sup
  set C_f1 : ℝ := 2 + ‖s‖ * (1 + 1 / (2 * σ))
  set K_rh : ℝ := 4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) + C_f1 + 1
  refine ⟨K_rh, by dsimp only [K_rh, C_f1]; positivity, fun Y hY2 => ?_⟩
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
  let E_psi : ℕ → ℝ := fun k => Chebyshev.psi (k : ℝ) - (k : ℝ)
  have hvm_step : ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.vonMangoldt n : ℝ) = 1 + (E_psi n - E_psi (n - 1)) := by
    intro n hn1
    dsimp only [E_psi]
    have hpsi_step : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
      have h_ioc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Ioc 0 (n - 1) := by simp
      rw [h_ioc, Finset.sum_insert hnot]
      ring
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; push_cast; ring
    linarith only [hpsi_step, hcast]
  have hE_psi_bd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Y → |E_psi k| ≤ C_psi * (2 * (Y : ℝ)) ^ θ := by
    intro k hk1 hk2Y
    dsimp only [E_psi]
    exact (hC_psi (k : ℝ) (by exact_mod_cast hk1)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk2Y) hθ_pos.le) hC_psi0)
  have hsbp_E :
      (∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        (E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s) -
          (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s) +
          ∑ n ∈ Finset.Ico Y (2 * Y - 1),
            (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hgen : ∀ K : ℕ, Y ≤ K →
        (∑ n ∈ Finset.Ico Y (K + 1), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
          (E_psi K : ℂ) * (K : ℂ) ^ (-s) -
            (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s) +
            ∑ n ∈ Finset.Ico Y K,
              (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
      intro K hYK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hYK
      induction d with
      | zero => simp; ring
      | succ d ih =>
        have hYd : Y ≤ Y + d := by omega
        rw [show Y + (d + 1) + 1 = (Y + d + 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : Y ≤ Y + d + 1), ih hYd,
          show Y + (d + 1) = (Y + d) + 1 by omega,
          Finset.sum_Ico_succ_top hYd,
          show (Y + d + 1 - 1 : ℕ) = Y + d by omega]
        push_cast
        ring
    have h2Y : 2 * Y = (2 * Y - 1) + 1 := by omega
    rw [h2Y]
    exact hgen (2 * Y - 1) (by omega)
  have hstep_cpow : ∀ n : ℕ, Y ≤ n →
      ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1) := by
    intro n hnY
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hY_ge1.trans (by exact_mod_cast hnY)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hY_pos (by exact_mod_cast hnY)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      have hc : ContinuousOn (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) (Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        continuousOn_const.mul (continuousOn_ofReal_cpow_Icc_ge_one (-s - 1) hn_ge1)
      exact hc.intervalIntegrable_of_Icc hn_le
    have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
      intro v hv; rw [Set.uIcc_of_le hn_le] at hv
      exact hasDerivAt_ofReal_cpow_const_pos (lt_of_lt_of_le hn_pos hv.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
    rw [← neg_sub (((n + 1 : ℕ) : ℂ) ^ (-s)) ((n : ℂ) ^ (-s)), norm_neg,
      show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) from (Complex.ofReal_natCast (n + 1)).symm,
      show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
    have hf_v : ∀ v ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖-s * (v : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1) := fun v hv => by
      rw [Set.uIoc_of_le hn_le] at hv
      have hv_ge_Y : (Y : ℝ) ≤ v := le_trans (by exact_mod_cast hnY) hv.1.le
      have hv0 : 0 < v := lt_of_lt_of_le hY_pos hv_ge_Y
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
        Complex.sub_re, Complex.neg_re, Complex.one_re, hs_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hY_pos hv_ge_Y (by linarith only [hσ0])) (norm_nonneg s)
    have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
    rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_v
  have hE_part_bd :
      ‖∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    rw [hsbp_E]
    have hb1 : ‖(E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s)‖ ≤
        C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ) := by
      have hpos1 : (0 : ℝ) < ((2 * Y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * Y - 1)
      have hge_Y : (Y : ℝ) ≤ ((2 * Y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ 2 * Y - 1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos1, Complex.neg_re, hs_re]
      calc |E_psi (2 * Y - 1)| * ((2 * Y - 1 : ℕ) : ℝ) ^ (-(2 * σ))
          ≤ (C_psi * (2 * (Y : ℝ)) ^ θ) * (Y : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul (hE_psi_bd (2 * Y - 1) (by omega) (by omega))
              (Real.rpow_le_rpow_of_nonpos hY_pos hge_Y (by linarith only [hσ0]))
              (Real.rpow_nonneg hpos1.le _) (by positivity)
        _ = C_psi * (2 : ℝ) ^ θ * ((Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ))) := by
            rw [Real.mul_rpow zero_le_two hY_pos.le]; ring
        _ = C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ) := by
            rw [← Real.rpow_add hY_pos, show θ + -(2 * σ) = θ - 2 * σ by ring]
    have hb2 : ‖(E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s)‖ ≤
        C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, Complex.neg_re, hs_re]
      calc |E_psi (Y - 1)| * (Y : ℝ) ^ (-(2 * σ))
          ≤ (C_psi * (2 * (Y : ℝ)) ^ θ) * (Y : ℝ) ^ (-(2 * σ)) :=
            mul_le_mul (hE_psi_bd (Y - 1) (by omega) (by omega)) le_rfl
              (Real.rpow_nonneg hY_pos.le _) (by positivity)
        _ = C_psi * (2 : ℝ) ^ θ * ((Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ))) := by
            rw [Real.mul_rpow zero_le_two hY_pos.le]; ring
        _ = C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ) := by
            rw [← Real.rpow_add hY_pos, show θ + -(2 * σ) = θ - 2 * σ by ring]
    have hsum_mid : ‖∑ n ∈ Finset.Ico Y (2 * Y - 1),
          (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        C_psi * (2 : ℝ) ^ θ * ‖s‖ * (Y : ℝ) ^ (θ - 2 * σ) := by
      have hcard_le : ((Finset.Ico Y (2 * Y - 1)).card : ℝ) ≤ (Y : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * Y - 1 - Y ≤ Y)
      calc ‖∑ n ∈ Finset.Ico Y (2 * Y - 1),
              (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _n ∈ Finset.Ico Y (2 * Y - 1),
              (C_psi * (2 * (Y : ℝ)) ^ θ * (‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hn_mem := Finset.mem_Ico.mp hn
            exact mul_le_mul (hE_psi_bd n (by omega) (by omega)) (hstep_cpow n hn_mem.1)
              (norm_nonneg _) (by positivity)
        _ ≤ (Y : ℝ) * (C_psi * (2 * (Y : ℝ)) ^ θ * (‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_psi * (2 : ℝ) ^ θ * ‖s‖ * ((Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ) - 1)) := by
            rw [Real.mul_rpow zero_le_two hY_pos.le, Real.rpow_one]; ring
        _ = C_psi * (2 : ℝ) ^ θ * ‖s‖ * (Y : ℝ) ^ (θ - 2 * σ) := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos,
              show (1 : ℝ) + θ + (-(2 * σ) - 1) = θ - 2 * σ by ring]
    have hexp_le : (Y : ℝ) ^ (θ - 2 * σ) ≤ (Y : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith only [hθ_lt_1α])
    have htri1 := norm_add_le
      ((E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s) - (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
      (∑ n ∈ Finset.Ico Y (2 * Y - 1), (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))
    have htri2 := norm_sub_le
      ((E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s))
      ((E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
    have htot_θ : ‖(E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s) -
          (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s) +
          ∑ n ∈ Finset.Ico Y (2 * Y - 1),
            (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) * (Y : ℝ) ^ (θ - 2 * σ) := by
      have hpad : 0 ≤ C_psi * (2 : ℝ) ^ θ * (2 + 3 * ‖s‖) * (Y : ℝ) ^ (θ - 2 * σ) := by positivity
      linarith only [htri1, htri2, hb1, hb2, hsum_mid, hpad,
        show 2 * (C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ)) +
            C_psi * (2 : ℝ) ^ θ * ‖s‖ * (Y : ℝ) ^ (θ - 2 * σ) +
            C_psi * (2 : ℝ) ^ θ * (2 + 3 * ‖s‖) * (Y : ℝ) ^ (θ - 2 * σ) =
          4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) * (Y : ℝ) ^ (θ - 2 * σ) by ring]
    exact htot_θ.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have h1_part_bd :
      ‖(∑ n ∈ Finset.Ico Y (2 * Y), (n : ℂ) ^ (-s)) - dyadicSmoothMode s Y‖ ≤
        C_f1 * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    have hf1 := fiber_cpow_sum_approx hσ0 hσ1 ω (b := 1) le_rfl hY1
    dsimp only at hf1
    have hM1_eq : (Y - 1) / 1 + 1 = Y := by omega
    have hM2_eq : (2 * Y - 1) / 1 + 1 = 2 * Y := by omega
    have h1_inv : (((1 / (1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by norm_num
    rw [hM1_eq, hM2_eq, Nat.cast_one, Complex.one_cpow, one_mul, h1_inv, mul_one] at hf1
    exact hf1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith only [hα_half]))
      (by positivity))
  have hsplit_vm : dyadicVonMangoldtMode s Y - dyadicSmoothMode s Y =
      ((∑ n ∈ Finset.Ico Y (2 * Y), (n : ℂ) ^ (-s)) - dyadicSmoothMode s Y) +
        ∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold dyadicVonMangoldtMode
    have hsum_split : (∑ n ∈ Finset.Ico Y (2 * Y),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        (∑ n ∈ Finset.Ico Y (2 * Y), (n : ℂ) ^ (-s)) +
          ∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hY1 (Finset.mem_Ico.mp hn).1
      rw [hvm_step n hn1]
      push_cast
      ring
    rw [hsum_split]
    ring
  rw [hsplit_vm]
  have htri := norm_add_le
    ((∑ n ∈ Finset.Ico Y (2 * Y), (n : ℂ) ^ (-s)) - dyadicSmoothMode s Y)
    (∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s))
  have hpad : 0 ≤ (Y : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_nonneg hY_pos.le _
  dsimp only [K_rh]
  linarith only [htri, h1_part_bd, hE_part_bd, hpad,
    show C_f1 * (Y : ℝ) ^ (1 - 2 * σ - α) +
        4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) * (Y : ℝ) ^ (1 - 2 * σ - α) +
        (Y : ℝ) ^ (1 - 2 * σ - α) =
      (4 * C_psi * (2 : ℝ) ^ θ * (1 + ‖s‖) + C_f1 + 1) * (Y : ℝ) ^ (1 - 2 * σ - α) by ring]

/-- **Under `RiemannHypothesis`, Vaughan's dyadic Type-II bilinear sum is forced to oscillate
unboundedly relative to `Y^{1 - 2σ - α}` across all `1 / 3 < α < 1 / 2`:**
because `dyadicVonMangoldtMode - dyadicSmoothMode` IS `O(Y^{1 - 2σ - α})` under `RiemannHypothesis`,
`vaughanDyadicTypeII` must carry an equal-and-opposite unbounded oscillation cancelling the
`ζ`-zero oscillations inside `moebiusHarmonicSum V` from Type I. -/
theorem rh_vaughan_dyadic_typeII_unbounded_above_one_third
    (hRH : RiemannHypothesis)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {u v α : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 < v)
    (hα_lo : 1 / 3 < α) (hα_hi : α < 1 / 2) (huv : u + v ≤ 1 - α)
    {K : ℝ} (hK : 0 < K) (V₀ : ℕ) :
    ∃ V : ℕ, V₀ ≤ V ∧
      let U_V := max 1 ⌊(V : ℝ) ^ (u / v)⌋₊
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
      K * (X_V : ℝ) ^ (1 - 2 * σ - α) < ‖vaughanDyadicTypeII U_V V s X_V‖ ∨
        K * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α) < ‖vaughanDyadicTypeII U_V V s (2 * X_V)‖ := by
  by_contra hnot
  obtain ⟨K_rh, hK_rh, hm_rh⟩ := rh_dyadicVonMangoldtMode_sub_smooth_bound hRH hσ0 hσ1 ω
    (by linarith only [hα_lo]) hα_hi
  set K_max : ℝ := max K K_rh
  have hK_max : 0 < K_max := lt_of_lt_of_le hK (le_max_left _ _)
  have hmode_all : ∀ V : ℕ, V₀ ≤ V →
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K_max * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V) -
          dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K_max * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α) := by
    intro V _
    set X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
    exact ⟨(hm_rh X_V (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
      (hm_rh (2 * X_V) (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have htypeII_all : ∀ V : ℕ, V₀ ≤ V →
      let U_V := max 1 ⌊(V : ℝ) ^ (u / v)⌋₊
      let X_V := ⌈(V : ℝ) ^ (1 / v)⌉₊ + 2
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X_V‖ ≤
        K_max * (X_V : ℝ) ^ (1 - 2 * σ - α) ∧
      ‖vaughanDyadicTypeII U_V V (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * X_V)‖ ≤
        K_max * ((2 * X_V : ℕ) : ℝ) ^ (1 - 2 * σ - α) := by
    intro V hV
    have hnV : ¬(K * ((⌈(V : ℝ) ^ (1 / v)⌉₊ + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - α) <
          ‖vaughanDyadicTypeII (max 1 ⌊(V : ℝ) ^ (u / v)⌋₊) V
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (⌈(V : ℝ) ^ (1 / v)⌉₊ + 2)‖ ∨
        K * ((2 * (⌈(V : ℝ) ^ (1 / v)⌉₊ + 2) : ℕ) : ℝ) ^ (1 - 2 * σ - α) <
          ‖vaughanDyadicTypeII (max 1 ⌊(V : ℝ) ^ (u / v)⌋₊) V
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) (2 * (⌈(V : ℝ) ^ (1 / v)⌉₊ + 2))‖) :=
      fun hor => hnot ⟨V, hV, hor⟩
    obtain ⟨ht1, ht2⟩ := not_or.mp hnV
    exact ⟨(not_lt.mp ht1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
      (not_lt.mp ht2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  exact vaughan_decoupled_decay_impossible_above_one_third
    hσ0 hσ1 ω hu0 hv0 hα_lo hα_hi huv hK_max hmode_all htypeII_all

/-! ### Section 2: Bounded-Bandwidth Clock Averaging Rigidity (`BoundedClockL1WidthReading` and `BoundedClockL2WidthReading`) -/

/-- Bounded-shift `L¹([t₁, t₂])` clock-averaged width reading at `(σ, [t₁, t₂], k₀)`:
for every `0 < α < 1 / 2 - β`, there exist a bounded shift profile `c₁ : ℝ → ℂ` (`‖c₁ t‖ ≤ B` on
`[t₁, t₂]`) and constant `c₀ : ℝ` whose normalized `L¹([t₁, t₂])` mode discrepancy is `O((N + 2)^{-α})`. -/
def BoundedClockL1WidthReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ (c₁ : ℝ → ℂ) (c₀ B C : ℝ), 0 ≤ B ∧ 0 < C ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      (∀ N : ℕ, IntervalIntegrable
        (fun t : ℝ => ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖)
        volume t₁ t₂) ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          ((1 / (t₂ - t₁)) *
            ∫ t in t₁..t₂,
              ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖) ≤ C

/-- Bounded-shift `L²([t₁, t₂])` root-mean-square clock-averaged width reading at `(σ, [t₁, t₂], k₀)`. -/
def BoundedClockL2WidthReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ (c₁ : ℝ → ℂ) (c₀ B C : ℝ), 0 ≤ B ∧ 0 < C ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      (∀ N : ℕ, IntervalIntegrable
        (fun t : ℝ => ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖)
        volume t₁ t₂) ∧
      (∀ N : ℕ, IntervalIntegrable
        (fun t : ℝ => ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2)
        volume t₁ t₂) ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          Real.sqrt ((1 / (t₂ - t₁)) *
            ∫ t in t₁..t₂,
              ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2) ≤ C

/-- Normalized Cauchy–Schwarz (`L² → L¹`) monotonicity for bounded-clock width readings on `[t₁, t₂]`. -/
theorem boundedClockL2WidthReading_imp_l1
    {σ t₁ t₂ : ℝ} (ht : t₁ < t₂) (k₀ : ℤ) (β : ℝ)
    (hL2 : BoundedClockL2WidthReading σ t₁ t₂ k₀ β) :
    BoundedClockL1WidthReading σ t₁ t₂ k₀ β := by
  intro α hα0 hα_lt
  obtain ⟨c₁, c₀, B, C, hB, hC, hc₁B, hint1, hint2, hbnd⟩ := hL2 α hα0 hα_lt
  refine ⟨c₁, c₀, B, C, hB, hC, hc₁B, hint1, fun N => ?_⟩
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  let f : ℝ → ℝ := fun t =>
    ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖
  set I₁ : ℝ := (1 / (t₂ - t₁)) * ∫ t in t₁..t₂, f t
  set I₂ : ℝ := (1 / (t₂ - t₁)) * ∫ t in t₁..t₂, (f t) ^ 2
  have hI₂_nn : 0 ≤ I₂ :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht.le fun t _ => sq_nonneg (f t))
  have hcs : I₁ ≤ Real.sqrt I₂ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set R : ℝ := Real.sqrt I₂ + ε with hR_def
    have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg I₂) hε
    have hpt : ∀ t ∈ Set.Icc t₁ t₂, f t ≤ (1 / (2 * R)) * (f t) ^ 2 + R / 2 := by
      intro t _
      have hsq : 0 ≤ (f t - R) ^ 2 := sq_nonneg (f t - R)
      have hid_sq : (f t - R) ^ 2 = (f t) ^ 2 - 2 * R * f t + R ^ 2 := by ring
      have hmul : 2 * R * f t ≤ (f t) ^ 2 + R ^ 2 := by linarith only [hsq, hid_sq]
      have hdiv := (le_div_iff₀' (mul_pos zero_lt_two hR_pos)).mpr hmul
      refine hdiv.trans (le_of_eq ?_)
      field_simp [hR_pos.ne']
    have hint_rhs : IntervalIntegrable (fun t : ℝ => (1 / (2 * R)) * (f t) ^ 2 + R / 2) volume t₁ t₂ :=
      ((hint2 N).const_mul (1 / (2 * R))).add intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on ht.le (hint1 N) hint_rhs hpt
    rw [intervalIntegral.integral_add ((hint2 N).const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul_dt := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hdt.le)
    have hrhs_eq : (1 / (t₂ - t₁)) *
        ((1 / (2 * R)) * (∫ t in t₁..t₂, (f t) ^ 2) + (t₂ - t₁) * (R / 2)) =
        I₂ / (2 * R) + R / 2 := by
      dsimp only [I₂]
      field_simp [hdt.ne', hR_pos.ne']
    rw [hrhs_eq] at hmul_dt
    have hI₂_le_R2 : I₂ ≤ R ^ 2 := by
      have hs : Real.sqrt I₂ ≤ R := by linarith only [hR_def, hε]
      calc I₂ = (Real.sqrt I₂) ^ 2 := (Real.sq_sqrt hI₂_nn).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg I₂) hs 2
    have hdiv_le : I₂ / (2 * R) ≤ R / 2 := by
      calc I₂ / (2 * R) ≤ R ^ 2 / (2 * R) :=
            div_le_div_of_nonneg_right hI₂_le_R2 (by positivity)
        _ = R / 2 := by field_simp [hR_pos.ne']
    linarith only [hmul_dt, hdiv_le, hR_def]
  exact (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg (by positivity) α)).trans (hbnd N)

private theorem clock_window_abs_bounds {t₁ t₂ : ℝ} (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) :
    0 < min |t₁| |t₂| ∧ 0 < max |t₁| |t₂| ∧
      ∀ t ∈ Set.Icc t₁ t₂, min |t₁| |t₂| ≤ |t| ∧ |t| ≤ max |t₁| |t₂| ∧ t ≠ 0 := by
  by_cases ht₁_pos : 0 < t₁
  · have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos ht
    have ha1 : |t₁| = t₁ := abs_of_pos ht₁_pos
    have ha2 : |t₂| = t₂ := abs_of_pos ht₂_pos
    refine ⟨?_, ?_, fun t ht_mem => ?_⟩
    · rw [ha1, ha2]; exact lt_min ht₁_pos ht₂_pos
    · rw [ha1, ha2]; exact lt_of_lt_of_le ht₁_pos (le_max_left _ _)
    · have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht_mem.1
      rw [ha1, ha2, abs_of_pos ht_pos, min_eq_left ht.le, max_eq_right ht.le]
      exact ⟨ht_mem.1, ht_mem.2, ht_pos.ne'⟩
  · have ht₁_le : t₁ ≤ 0 := not_lt.mp ht₁_pos
    have ht₂_neg : t₂ < 0 := by
      by_contra h_nn
      exact h0 ⟨ht₁_le, not_lt.mp h_nn⟩
    have ht₁_neg : t₁ < 0 := lt_trans ht ht₂_neg
    have ha1 : |t₁| = -t₁ := abs_of_neg ht₁_neg
    have ha2 : |t₂| = -t₂ := abs_of_neg ht₂_neg
    have hle_neg : -t₂ ≤ -t₁ := neg_le_neg ht.le
    refine ⟨?_, ?_, fun t ht_mem => ?_⟩
    · rw [ha1, ha2]; exact lt_min (neg_pos.mpr ht₁_neg) (neg_pos.mpr ht₂_neg)
    · rw [ha1, ha2]; exact lt_of_lt_of_le (neg_pos.mpr ht₁_neg) (le_max_left _ _)
    · have ht_neg : t < 0 := lt_of_le_of_lt ht_mem.2 ht₂_neg
      rw [ha1, ha2, abs_of_neg ht_neg, min_eq_right hle_neg, max_eq_left hle_neg]
      exact ⟨neg_le_neg ht_mem.2, neg_le_neg ht_mem.1, ht_neg.ne⟩

private theorem ofReal_smoothBornMass_s2 {σ : ℝ} (_hσ1 : σ < 1 / 2) {x : ℝ} (hx2 : 2 ≤ x) :
    (smoothBornMass σ x : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x ∧
      smoothBornMass σ x =
        (2 : ℝ) ^ (-(2 * σ)) +
          x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
          ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
          (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
          1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) := by
  set H : ℝ :=
    (2 : ℝ) ^ (-(2 * σ)) +
      x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
      ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
      (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
      1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2)
  have hcpow : ∀ (y r : ℝ), 0 < y → ((y ^ r : ℝ) : ℂ) = (y : ℂ) ^ (r : ℂ) :=
    fun y r hy => Complex.ofReal_cpow hy.le r
  have hx_pos : 0 < x := by linarith only [hx2]
  have hint_eq : ((∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 : ℝ) : ℂ) =
      ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ) ^ 2 := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    rw [Complex.ofReal_div, hcpow u (-(2 * σ)) hu_pos, Complex.ofReal_neg, Complex.ofReal_pow]
  have hc : (H : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x := by
    dsimp only [H]
    unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
      _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
    push_cast
    rw [hint_eq, hcpow 2 (-(2 * σ)) zero_lt_two, hcpow 2 (1 - 2 * σ) zero_lt_two,
      hcpow x (1 - 2 * σ) hx_pos]
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hre : smoothBornMass σ x = H := by
    rw [smoothBornMass, ← hc, Complex.ofReal_re]
  exact ⟨hre ▸ hc, hre⟩

private theorem smoothPrimeSum_two_eq {s : ℂ} (hs1 : s ≠ 1) :
    smoothPrimeSum s 2 = (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hth2 : Chebyshev.theta 2 = Real.log 2 := by
    rw [Chebyshev.theta, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    have hf : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
    rw [hf, Finset.sum_singleton]; norm_num
  have hlg2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
    _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
  rw [intervalIntegral.integral_same, mul_zero, add_zero, hth2,
    show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
  field_simp [h1s, hlg2_ne]
  ring

private theorem smoothPrimeSum_sub_eq_integral_s2 {s : ℂ} (hs1 : s ≠ 1) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothPrimeSum s y - smoothPrimeSum s x =
      ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hI1 : IntervalIntegrable (fun u : ℝ =>
      (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume x y := by
    have hc : ContinuousOn (fun u : ℝ =>
        (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
          (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) (Icc 2 y) :=
      (continuousOn_const.mul _root_.RHTower.continuousOn_cpow_div_log).sub
        _root_.RHTower.continuousOn_cpow_div_log_sq
    exact (hc.mono (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI_main : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x y :=
    (_root_.RHTower.continuousOn_cpow_div_log.mono
      (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI2_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume a b :=
    fun a b ha hab =>
      (_root_.RHTower.continuousOn_cpow_div_log_sq.mono
        (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => _root_.RHTower.hasDerivAt_primeCpowAbelPrimitive hs1
      (by rw [Set.uIcc_of_le hxy] at hu; linarith only [hx2, hu.1])) hI1
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (hI2_all 2 x le_rfl hx2) (hI2_all x y hx2 hxy)
  have hsub_int : (∫ u in x..y,
      ((1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2)) =
      (1 - s) * (∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2 := by
    rw [intervalIntegral.integral_sub (hI_main.const_mul (1 - s)) (hI2_all x y hx2 hxy),
      intervalIntegral.integral_const_mul]
  rw [hsub_int] at hftc
  unfold smoothPrimeSum _root_.RHTower.primeCpowLogSqIntegral
  rw [← hsplit_int]
  have hpy : (y : ℂ) ^ (1 - s) / ((1 - s) * (Real.log y : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s y / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log y : ℂ) (1 - s)]
  have hpx : (x : ℂ) ^ (1 - s) / ((1 - s) * (Real.log x : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s x / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log x : ℂ) (1 - s)]
  rw [hpy, hpx]
  field_simp [h1s]
  linear_combination -hftc

private theorem smoothPrimeSum_eq_two_add_integral {s : ℂ} (hs1 : s ≠ 1) {x : ℝ} (hx2 : 2 ≤ x) :
    smoothPrimeSum s x =
      (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
        ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have hsub := smoothPrimeSum_sub_eq_integral_s2 hs1 le_rfl hx2
  rw [smoothPrimeSum_two_eq hs1] at hsub
  linear_combination hsub

private theorem smoothBornMass_sub_eq_integral_s2 {σ : ℝ} (hσ1 : σ < 1 / 2) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothBornMass σ y - smoothBornMass σ x =
      ∫ u in x..y, u ^ (-(2 * σ)) / Real.log u := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have hs0_ne1 : ((2 * σ : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hσ1]
  have hc := smoothPrimeSum_sub_eq_integral_s2 hs0_ne1 hx2 hxy
  rw [← (ofReal_smoothBornMass_s2 hσ1 hy2).1, ← (ofReal_smoothBornMass_s2 hσ1 hx2).1,
    ← Complex.ofReal_sub] at hc
  have hint_c : (∫ u in x..y, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ)) =
      ((∫ u in x..y, u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hxy] at hu
    have hu_pos : 0 < u := by linarith only [hx2, hu.1]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_neg]
  rw [hint_c] at hc
  exact Complex.ofReal_inj.mp hc

private theorem logSq_rpow_integral_bound_s2 {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {x : ℝ} (hx16 : 16 ≤ x) :
    (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ ((1 - 2 * σ) / 2) / (1 - 2 * σ)) +
        (4 / (Real.log x) ^ 2) * (x ^ (1 - 2 * σ) / (1 - 2 * σ)) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith only [hx16])
  have hsqrt_le : Real.sqrt x ≤ x := by
    have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx16])
    rwa [Real.sqrt_sq hx_pos.le] at h1
  have hI_int : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / (Real.log u) ^ 2) volume p q :=
    fun p q hp hpq =>
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hp, hu.1] : u ≠ 0))
        ((ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc p q)) fun u hu =>
          (by linarith only [hp, hu.1] : u ≠ 0)).pow 2)
        fun u hu => pow_ne_zero 2 (Real.log_pos
          (by linarith only [hp, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hpq
  have hrpow_bound : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q ∧
        (∫ u in p..q, u ^ (a - 1)) ≤ q ^ a / a := by
    intro p q hp hpq
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
        Or.inl (by linarith only [hp, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hpq
    refine ⟨hint, ?_⟩
    have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun y : ℝ => y ^ a / a) (t ^ (a - 1)) t := by
      intro t ht; rw [Set.uIcc_of_le hpq] at ht
      have ht0 : 0 < t := by linarith only [hp, ht.1]
      exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht0.ne')).div_const a).congr_deriv
        (mul_div_cancel_left₀ _ ha.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp_nn : 0 ≤ p ^ a / a := div_nonneg (Real.rpow_nonneg (by linarith only [hp]) a) ha.le
    linarith only [hp_nn]
  obtain ⟨hr1_int, hr1_le⟩ := hrpow_bound 2 (Real.sqrt x) le_rfl hsqrt_ge2
  obtain ⟨hr2_int, hr2_le⟩ := hrpow_bound (Real.sqrt x) x hsqrt_ge2 hsqrt_le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2) (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le)
  have hJ1 : (∫ u in (2 : ℝ)..(Real.sqrt x), u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_ge2
      (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2) (hr1_int.const_mul (1 / (Real.log 2) ^ 2))
      fun u hu => by
        have hinv : 1 / (Real.log u) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hlog2_pos 2)
            (pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hu.1) 2)
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (by linarith only [hu.1]) _)
    rw [intervalIntegral.integral_const_mul] at hm
    have hsq_pow : (Real.sqrt x) ^ a = x ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
    rw [hsq_pow] at hr1_le
    exact hm.trans (mul_le_mul_of_nonneg_left hr1_le (by positivity))
  have hJ2 : (∫ u in (Real.sqrt x)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_le
      (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le) (hr2_int.const_mul (4 / (Real.log x) ^ 2))
      fun u hu => by
        have hlg_ge : Real.log x / 2 ≤ Real.log u := by
          rw [← Real.log_sqrt hx_pos.le]
          exact Real.log_le_log (by linarith only [hsqrt_ge2]) hu.1
        have hsq_le : (Real.log x / 2) ^ 2 ≤ (Real.log u) ^ 2 :=
          pow_le_pow_left₀ (half_pos hlogx_pos).le hlg_ge 2
        have hinv_le : 1 / (Real.log u) ^ 2 ≤ 4 / (Real.log x) ^ 2 := by
          have h := one_div_le_one_div_of_le (pow_pos (half_pos hlogx_pos) 2) hsq_le
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_div] at h
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (by linarith only [hsqrt_ge2, hu.1]) _)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hr2_le (by positivity))
  linarith only [hsplit, hJ1, hJ2]

private theorem smoothBornMass_add_const_asymptotic_s2 (c₀ : ℝ) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Tendsto (fun x : ℝ =>
      (smoothBornMass σ x + c₀) * ((1 - 2 * σ) * Real.log x / x ^ (1 - 2 * σ))) atTop (𝓝 1) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  set K₀ : ℝ := (2 : ℝ) ^ (-(2 * σ)) -
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
    (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) + c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaj : Tendsto (fun x : ℝ =>
      |K₀| * a * (Real.log x / x ^ a) +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
        (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
    have h1 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha)).const_mul (|K₀| * a)
    have h2 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha)).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 : Tendsto (fun x : ℝ => (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4 / a)
      rw [mul_zero] at h0
      exact h0.congr fun x => by dsimp only [Function.comp_apply]; rw [one_div]
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16
  have hx2 : 2 ≤ x := by linarith only [hx16]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  set J : ℝ := ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hx2 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _) (sq_nonneg _)
  have hJ_le := logSq_rpow_integral_bound_s2 hσ0 hσ1 hx16
  have hid : (smoothBornMass σ x + c₀) * (a * Real.log x / x ^ a) - 1 =
      K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by
    have hsm : smoothBornMass σ x + c₀ = x ^ a / (a * Real.log x) + K₀ + (1 / a) * J := by
      rw [(ofReal_smoothBornMass_s2 hσ1 hx2).2]
      dsimp only [K₀, J, a]
      ring
    rw [hsm]
    field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne']
    ring
  rw [Real.norm_eq_abs, hid]
  have hxa_half : x ^ (a / 2) / x ^ a = 1 / x ^ (a / 2) := by
    rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
      eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
  have hJ_mul : J * (Real.log x / x ^ a) ≤
      (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) + (4 / a) * (1 / Real.log x) := by
    have hm := mul_le_mul_of_nonneg_right hJ_le (div_nonneg hlogx_pos.le hxa_pos.le)
    have hrhs : ((1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) +
        (4 / (Real.log x) ^ 2) * (x ^ a / a)) * (Real.log x / x ^ a) =
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x * (x ^ (a / 2) / x ^ a)) +
          (4 / a) * (1 / Real.log x) := by
      field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne', hlog2_pos.ne']
    rw [hrhs, hxa_half, mul_one_div] at hm
    exact hm
  have hK_abs : |K₀ * (a * Real.log x / x ^ a)| = |K₀| * a * (Real.log x / x ^ a) := by
    rw [abs_mul, abs_of_pos (div_pos (mul_pos ha hlogx_pos) hxa_pos)]; ring
  have hJ_abs : |J * (Real.log x / x ^ a)| = J * (Real.log x / x ^ a) :=
    abs_of_nonneg (mul_nonneg hJ_nn (div_nonneg hlogx_pos.le hxa_pos.le))
  calc |K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a)|
      ≤ |K₀ * (a * Real.log x / x ^ a)| + |J * (Real.log x / x ^ a)| := abs_add_le _ _
    _ = |K₀| * a * (Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by rw [hK_abs, hJ_abs]
    _ ≤ |K₀| * a * (Real.log x / x ^ a) +
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
          (4 / a) * (1 / Real.log x) := by linarith only [hJ_mul]

private theorem norm_exp_I_sub_le_s2 (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  wlog hle : θ₂ ≤ θ₁ generalizing θ₁ θ₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this θ₂ θ₁ (le_of_not_ge hle)
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) * Complex.I)
      volume θ₂ θ₁ := (by fun_prop : Continuous _).intervalIntegrable θ₂ θ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => by
      have hid_c : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
        simpa only [id, Complex.real_smul, mul_one, one_smul] using
          (hasDerivAt_id y).smul_const (1 : ℂ)
      simpa only [one_mul] using (hid_c.mul_const Complex.I).cexp) hint
  rw [← hftc]
  have hnorm1 : ∀ y ∈ Set.uIoc θ₂ θ₁,
      ‖Complex.exp ((y : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun y _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm1
  rwa [one_mul] at hb

private theorem log_sub_log_le_div_s2 {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.log v - Real.log u ≤ (v - u) / u := by
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v :=
    (ContinuousOn.inv₀ (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc u v)) fun t ht =>
      (by linarith only [hu, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_log
      (by rw [Set.uIcc_of_le huv] at ht; exact (by linarith only [hu, ht.1] : t ≠ 0))) hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on huv hint
    (intervalIntegrable_const (c := u⁻¹)) fun t ht => inv_anti₀ hu ht.1
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono

private theorem sum_Ico_diff_mul_eq_s2 {α : Type*} [CommRing α]
    (f g : ℕ → α) {m K : ℕ} (hmK : m ≤ K) :
    ∑ n ∈ Finset.Ico m K, (f (n + 1) - f n) * g n =
      f K * g K - f m * g m - ∑ n ∈ Finset.Ico m K, f (n + 1) * (g (n + 1) - g n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : m ≤ m + d := by omega
    rw [show m + (d + 1) = (m + d) + 1 by omega,
      Finset.sum_Ico_succ_top hmd, Finset.sum_Ico_succ_top hmd, ih hmd]
    ring

private theorem neg_log_one_sub_sub_le_sq_s2 {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u| ≤ u ^ 2 := by
  have hint1 : IntervalIntegrable (fun y : ℝ => y / (1 - y)) volume 0 u := by
    refine (ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable_of_Icc hu0
    intro y hy; dsimp only [Pi.sub_apply, id]; linarith only [hy.2, hu_half]
  have hint2 : IntervalIntegrable (fun y : ℝ => 2 * y) volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  have hderiv1 : ∀ y ∈ Set.uIcc 0 u,
      HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x) (y / (1 - y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hu0] at hy
    have h1y : 0 < 1 - y := by linarith only [hy.2, hu_half]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
    exact (((hd_sub.log h1y.ne').neg).sub (hasDerivAt_id' y)).congr_deriv (by field_simp [h1y.ne']; ring)
  have hval1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint1
  simp only [sub_zero, Real.log_one, neg_zero] at hval1
  have hderiv2 : ∀ y ∈ Set.uIcc 0 u, HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y :=
    fun y _ => ((hasDerivAt_id' y).pow 2).congr_deriv (by norm_num)
  have hval2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hval2
  have hnonneg : 0 ≤ -Real.log (1 - u) - u := by
    rw [← hval1]
    exact intervalIntegral.integral_nonneg hu0 fun y hy =>
      div_nonneg hy.1 (by linarith only [hy.2, hu_half])
  have hle : -Real.log (1 - u) - u ≤ u ^ 2 := by
    rw [← hval1, ← hval2]
    refine intervalIntegral.integral_mono_on hu0 hint1 hint2 fun y hy => ?_
    have h1y : 1 / 2 ≤ 1 - y := by linarith only [hy.2, hu_half]
    calc y / (1 - y) ≤ y / (1 / 2) := div_le_div_of_nonneg_left hy.1 (by norm_num) h1y
      _ = 2 * y := by ring
  rw [abs_of_nonneg hnonneg]
  exact hle

private theorem abs_exp_sub_one_le_two_abs_s2 {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  have hexp_half_lt2 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      have := Real.exp_one_lt_d9
      linarith only [this]
    nlinarith only [hsq, Real.exp_pos (1 / 2)]
  rcases le_total 0 r with hr0 | hr0
  · have hr_half : r ≤ 1 / 2 := (le_abs_self r).trans hr
    have hint1 : IntervalIntegrable Real.exp volume 0 r := Real.continuous_exp.intervalIntegrable 0 r
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Real.hasDerivAt_exp y) hint1
    rw [Real.exp_zero] at hval
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr0)), abs_of_nonneg hr0, ← hval]
    have hmono := intervalIntegral.integral_mono_on hr0 hint1
      (intervalIntegrable_const (c := (2 : ℝ))) fun y hy =>
        (Real.exp_le_exp.mpr (hy.2.trans hr_half)).trans hexp_half_lt2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  · set u : ℝ := -r
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hr0]
    have hint1 : IntervalIntegrable (fun y : ℝ => Real.exp (-y)) volume 0 u :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -Real.exp (-x)) (f' := fun x : ℝ => Real.exp (-x))
      (fun y _ => (((hasDerivAt_neg y).exp).neg).congr_deriv (by ring)) hint1
    simp only [neg_zero, Real.exp_zero] at hval
    have h1_sub : 1 - Real.exp r = ∫ y in (0 : ℝ)..u, Real.exp (-y) := by
      dsimp only [u] at hval; rw [neg_neg] at hval; linarith only [hval]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hr0)),
      show |r| = u by dsimp only [u]; rw [abs_of_nonpos hr0], h1_sub]
    have hmono := intervalIntegral.integral_mono_on hu0 hint1
      (intervalIntegrable_const (c := (1 : ℝ))) fun y hy =>
        Real.exp_le_one_iff.mpr (by linarith only [hy.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
    linarith only [hmono, hu0]

private theorem bornCoefficient_step_linear_eq (σ t : ℝ) (k₀ : ℤ) (n : ℕ) :
    bornCoefficient σ t k₀ (n + 1) - bornCoefficient σ t k₀ n =
      ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) *
        ((phase t (n + 3) : ℂ) ^ (-k₀) - bornCoefficient σ t k₀ n) := by
  have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
    apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
  have hm0_ne : (bornMass σ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hbm_pos n).ne'
  have hm1_ne : (bornMass σ (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hbm_pos (n + 1)).ne'
  by_cases hp : (n + 3).Prime
  · have hins : primes (n + 1) = insert (n + 3) (primes n) := by
      ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
      exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
        fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
    have hnot : n + 3 ∉ primes n := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
    have hmass_succ : bornMass σ (n + 1) = bornWeight σ (n + 3) + bornMass σ n := by
      rw [bornMass, hins, Finset.sum_insert hnot, bornMass]
    rw [bornCoefficient_eq_sum, bornCoefficient_eq_sum, hins, Finset.sum_insert hnot]
    set S₀ : ℂ := ∑ p ∈ primes n, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)
    set w₃ : ℝ := bornWeight σ (n + 3)
    set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
    have h1_sub : ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ) =
        (w₃ : ℂ) / (bornMass σ (n + 1) : ℂ) := by
      rw [hmass_succ] at hm1_ne ⊢
      push_cast at hm1_ne ⊢
      field_simp [hm1_ne]
      ring
    rw [h1_sub]
    rw [hmass_succ] at hm1_ne ⊢
    push_cast at hm1_ne ⊢
    field_simp [hm0_ne, hm1_ne]
    ring
  · have heq_pr : primes (n + 1) = primes n := by
      ext p; simp only [primes, Nat.mem_primesBelow]
      exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
        fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
    have hm_eq : bornMass σ (n + 1) = bornMass σ n := by rw [bornMass, bornMass, heq_pr]
    rw [bornCoefficient_eq_sum, bornCoefficient_eq_sum, heq_pr, hm_eq, sub_self,
      div_self (hbm_pos n).ne', sub_self, Complex.ofReal_zero, zero_mul]

private theorem theta_deficit_bound_of_shifted_smoothBornMass_diff
    (c₀ : ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {M₂ : ℕ} {C_HM : ℝ} (hC_HM : 0 < C_HM)
    (hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |(smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ)) :
    ∃ (m₀ : ℕ) (C_fin : ℝ), 0 < C_fin ∧
      ∀ N : ℕ, m₀ ≤ N →
        ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
          C_fin * ((N + 2 : ℕ) : ℝ) ^ (1 - β) := by
  set m₀ : ℕ := max M₂ 4
  let G : ℕ → ℝ := fun j => (smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀) - bornMass σ j
  let w : ℕ → ℝ := fun j => ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ)
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  have htheta_step : ∀ j : ℕ, 4 ≤ j →
      w j * (bornMass σ (j + 1) - bornMass σ j) =
        Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) := by
    intro j _
    have hth_eq : Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) =
        if (j + 3).Prime then Real.log ((j + 3 : ℕ) : ℝ) else 0 := by
      rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
        Finset.sum_filter, Finset.sum_filter,
        show j + 3 = (j + 2) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.zero_le _)]; ring
    have hbm_eq : bornMass σ (j + 1) - bornMass σ j =
        if (j + 3).Prime then ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ)) else 0 := by
      by_cases hp : (j + 3).Prime
      · have hins : primes (j + 1) = insert (j + 3) (primes j) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : j + 3 ∉ primes j := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
        rw [if_pos hp, bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]; ring
      · have heq_pr : primes (j + 1) = primes j := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        rw [if_neg hp, bornMass, bornMass, heq_pr, sub_self]
    rw [hth_eq, hbm_eq]; split_ifs with hp
    · dsimp only [w]
      have hpos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      calc ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))
          = (((j + 3 : ℕ) : ℝ) ^ (2 * σ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))) * Real.log ((j + 3 : ℕ) : ℝ) := by ring
        _ = Real.log ((j + 3 : ℕ) : ℝ) := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    · ring
  have hsmooth_step_ge1 : ∀ j : ℕ, 4 ≤ j →
      1 ≤ w j * (smoothBornMass σ ((j + 3 : ℕ) : ℝ) - smoothBornMass σ ((j + 2 : ℕ) : ℝ)) := by
    intro j _
    set x0 : ℝ := ((j + 2 : ℕ) : ℝ)
    set x1 : ℝ := ((j + 3 : ℕ) : ℝ)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ j + 2)
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hx1_pos : 0 < x1 := by linarith only [hx0_2, hx01]
    have hlog1_pos : 0 < Real.log x1 := Real.log_pos (by linarith only [hx0_2, hx1_eq])
    rw [smoothBornMass_sub_eq_integral_s2 hσ1 hx0_2 hx01]
    have hcont : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm := intervalIntegral.integral_mono_on hx01
      (intervalIntegrable_const (c := x1 ^ (-(2 * σ)) / Real.log x1)) hcont fun u hu =>
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by linarith only [hx0_2, hu.1]) hu.2 (by linarith only [hσ0]))
          hlog1_pos.le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
            (Real.log_pos (by linarith only [hx0_2, hu.1]))
            (Real.log_le_log (by linarith only [hx0_2, hu.1]) hu.2))
    rw [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] at hm
    have hw_pos : 0 < w j := mul_pos (Real.rpow_pos_of_pos hx1_pos _) hlog1_pos
    have hprod := mul_le_mul_of_nonneg_left hm hw_pos.le
    have hlhs : w j * (x1 ^ (-(2 * σ)) / Real.log x1) = 1 := by
      dsimp only [w]
      change (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1) = 1
      have h1 : x1 ^ (2 * σ) * x1 ^ (-(2 * σ)) = 1 := by
        rw [← Real.rpow_add hx1_pos, add_neg_cancel, Real.rpow_zero]
      calc (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1)
          = (x1 ^ (2 * σ) * x1 ^ (-(2 * σ))) * (Real.log x1 / Real.log x1) := by ring
        _ = 1 := by rw [h1, div_self hlog1_pos.ne', one_mul]
    rwa [hlhs] at hprod
  have hw_diff_bound : ∀ j : ℕ, 4 ≤ j →
      |w (j + 1) - w j| ≤ 3 * ((j + 3 : ℕ) : ℝ) ^ (2 * σ - 1) * Real.log ((j + 3 : ℕ) : ℝ) := by
    intro j _
    set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
    set u1 : ℝ := ((j + 4 : ℕ) : ℝ)
    have hu0_ge7 : (7 : ℝ) ≤ u0 := by dsimp only [u0]; exact_mod_cast (by omega : 7 ≤ j + 3)
    have hu0_pos : 0 < u0 := by linarith only [hu0_ge7]
    have hu1_eq : u1 = u0 + 1 := by dsimp only [u0, u1]; push_cast; ring
    have hu01 : u0 ≤ u1 := by linarith only [hu1_eq]
    have hlog_u0_ge1 : 1 ≤ Real.log u0 := by
      have hexp_lt7 : Real.exp 1 ≤ 7 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt7.trans hu0_ge7)
      rwa [Real.log_exp] at h
    have hlog_u1_le : Real.log u1 ≤ 2 * Real.log u0 := by
      have h := log_sub_log_le_div_s2 hu0_pos hu01
      rw [show u1 - u0 = 1 by linarith only [hu1_eq]] at h
      have hinv : 1 / u0 ≤ 1 := div_le_one_of_le₀ (by linarith only [hu0_ge7]) hu0_pos.le
      linarith only [h, hinv, hlog_u0_ge1]
    let d_fn : ℝ → ℝ := fun u => u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
    have hint : IntervalIntegrable d_fn volume u0 u1 :=
      (ContinuousOn.mul
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu0_ge7, hu.1] : u ≠ 0))
        ((continuousOn_const.mul (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc u0 u1))
          fun u hu => (by linarith only [hu0_ge7, hu.1] : u ≠ 0))).add
          continuousOn_const)).intervalIntegrable_of_Icc hu01
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hu01] at hu
        have hu_pos : 0 < u := by linarith only [hu0_ge7, hu.1]
        have hd1 := Real.hasDerivAt_rpow_const (x := u) (p := 2 * σ) (Or.inl hu_pos.ne')
        have hd2 := Real.hasDerivAt_log hu_pos.ne'
        refine (hd1.mul hd2).congr_deriv ?_
        have hpow_inv : u ^ (2 * σ) * u⁻¹ = u ^ (2 * σ - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos, show 2 * σ + -1 = 2 * σ - 1 by ring]
        dsimp only [d_fn]; rw [hpow_inv]; ring) hint
    simp only [Pi.mul_apply] at hftc
    have hd_nn : ∀ u ∈ Icc u0 u1, 0 ≤ d_fn u := fun u hu =>
      mul_nonneg (Real.rpow_nonneg (by linarith only [hu0_ge7, hu.1]) _)
        (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
    have hdiff_nn : 0 ≤ w (j + 1) - w j := by
      dsimp only [w]
      change 0 ≤ u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0
      rw [← hftc]; exact intervalIntegral.integral_nonneg hu01 hd_nn
    rw [abs_of_nonneg hdiff_nn]
    dsimp only [w]
    change u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0 ≤ 3 * u0 ^ (2 * σ - 1) * Real.log u0
    rw [← hftc]
    have hm := intervalIntegral.integral_mono_on hu01 hint
      (intervalIntegrable_const (c := 3 * u0 ^ (2 * σ - 1) * Real.log u0)) fun u hu => by
        have hrp : u ^ (2 * σ - 1) ≤ u0 ^ (2 * σ - 1) :=
          Real.rpow_le_rpow_of_nonpos hu0_pos hu.1 (by linarith only [hσ1])
        have hlg : 2 * σ * Real.log u + 1 ≤ 3 * Real.log u0 := by
          have hlu : Real.log u ≤ 2 * Real.log u0 :=
            (Real.log_le_log (by linarith only [hu0_ge7, hu.1]) hu.2).trans hlog_u1_le
          nlinarith only [hσ0, hσ1, hlu, hlog_u0_ge1]
        dsimp only [d_fn]
        calc u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
            ≤ u0 ^ (2 * σ - 1) * (3 * Real.log u0) :=
              mul_le_mul hrp hlg
                (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
                (Real.rpow_nonneg hu0_pos.le _)
          _ = 3 * u0 ^ (2 * σ - 1) * Real.log u0 := by ring
    simpa only [intervalIntegral.integral_const, show u1 - u0 = 1 by linarith only [hu1_eq], one_smul] using hm
  set C₀ : ℝ := |((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ) - G m₀ * w m₀|
  set C_fin : ℝ := C₀ + 4 * C_HM + 3 * C_HM / (1 - β) + 1
  refine ⟨m₀, C_fin, by dsimp only [C_fin, C₀]; positivity, fun N hN => ?_⟩
  have hm0_M2 : M₂ ≤ m₀ := le_max_left M₂ 4
  have hm0_4 : 4 ≤ m₀ := le_max_right M₂ 4
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge6 : (6 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 6 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge6]
  have h1_le_xN_pow : 1 ≤ xN ^ (1 - β) := Real.one_le_rpow (by linarith only [hxN_ge6]) h1_sub_β.le
  have hstep_le : ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
      (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) +
        (G N * w N - G m₀ * w m₀ - ∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) := by
    have htel_lhs : (((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ)) -
        (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
      have htel_gen : ∀ k : ℕ, m₀ ≤ k →
          (((k + 2 : ℕ) : ℝ) - Chebyshev.theta ((k + 2 : ℕ) : ℝ)) -
            (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
            ∑ j ∈ Finset.Ico m₀ k,
              (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd]
          have hih := ih hmd
          have hc1 : (((m₀ + d) + 1 + 2 : ℕ) : ℝ) = (((m₀ + d) + 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (m₀ + d) + 1 + 2 = (m₀ + d) + 3)
          have hc2 : (((m₀ + d) + 3 : ℕ) : ℝ) = (((m₀ + d) + 2 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          rw [hc1]; linarith only [hih, hc2]
      exact htel_gen N hN
    have hsum_le : ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.Ico m₀ N, (G (j + 1) - G j) * w j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hs1 := hsmooth_step_ge1 j hj4
      have ht1 := htheta_step j hj4
      dsimp only [G]
      rw [show ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) by push_cast; ring]
      linarith only [hs1, ht1,
        show ((smoothBornMass σ ((j + 3 : ℕ) : ℝ) + c₀) - bornMass σ (j + 1) -
            ((smoothBornMass σ ((j + 2 : ℕ) : ℝ) + c₀) - bornMass σ j)) * w j =
          w j * (smoothBornMass σ ((j + 3 : ℕ) : ℝ) - smoothBornMass σ ((j + 2 : ℕ) : ℝ)) -
            w j * (bornMass σ (j + 1) - bornMass σ j) by ring]
    rw [sum_Ico_diff_mul_eq_s2 G w hN] at hsum_le
    linarith only [htel_lhs, hsum_le]
  have hGN_wN : |G N * w N| ≤ 4 * C_HM * xN ^ (1 - β) := by
    have hGN := hmass_diff N (le_trans hm0_M2 hN)
    set xN1 : ℝ := ((N + 3 : ℕ) : ℝ)
    have hxN_le1 : xN ≤ xN1 := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 2 ≤ N + 3)
    have hxN1_le2 : xN1 ≤ 2 * xN := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 3 ≤ 2 * (N + 2))
    have hlog_xN_ge1 : 1 ≤ Real.log xN := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxN_ge6)
      rwa [Real.log_exp] at h
    have hlog_xN_pos : 0 < Real.log xN := lt_of_lt_of_le zero_lt_one hlog_xN_ge1
    have hlog_xN1_le : Real.log xN1 ≤ 2 * Real.log xN := by
      have h := log_sub_log_le_div_s2 hxN_pos hxN_le1
      rw [show xN1 - xN = 1 by dsimp only [xN, xN1]; push_cast; ring] at h
      have hinv : 1 / xN ≤ 1 := div_le_one_of_le₀ (by linarith only [hxN_ge6]) hxN_pos.le
      linarith only [h, hinv, hlog_xN_ge1]
    have hrp_2σ : xN1 ^ (2 * σ) ≤ 2 * xN ^ (2 * σ) := by
      calc xN1 ^ (2 * σ) ≤ (2 * xN) ^ (2 * σ) :=
            Real.rpow_le_rpow (hxN_pos.trans_le hxN_le1).le hxN1_le2 (by linarith only [hσ0])
        _ = (2 : ℝ) ^ (2 * σ) * xN ^ (2 * σ) := Real.mul_rpow zero_le_two hxN_pos.le
        _ ≤ 2 * xN ^ (2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hσ1])).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hxN_pos.le _)
    have hwN_le : |w N| ≤ 4 * xN ^ (2 * σ) * Real.log xN := by
      dsimp only [w]
      have hpos : 0 ≤ xN1 ^ (2 * σ) * Real.log xN1 :=
        mul_nonneg (Real.rpow_nonneg (hxN_pos.trans_le hxN_le1).le _)
          (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1]))
      change |xN1 ^ (2 * σ) * Real.log xN1| ≤ 4 * xN ^ (2 * σ) * Real.log xN
      rw [abs_of_nonneg hpos]
      calc xN1 ^ (2 * σ) * Real.log xN1
          ≤ (2 * xN ^ (2 * σ)) * (2 * Real.log xN) :=
            mul_le_mul hrp_2σ hlog_xN1_le
              (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1])) (by positivity)
        _ = 4 * xN ^ (2 * σ) * Real.log xN := by ring
    rw [abs_mul]
    calc |G N| * |w N|
        ≤ (C_HM * xN ^ (1 - 2 * σ - β) / Real.log xN) * (4 * xN ^ (2 * σ) * Real.log xN) :=
          mul_le_mul hGN hwN_le (abs_nonneg _) (by positivity)
      _ = 4 * C_HM * (xN ^ (1 - 2 * σ - β) * xN ^ (2 * σ)) := by field_simp [hlog_xN_pos.ne']
      _ = 4 * C_HM * xN ^ (1 - β) := by
          rw [← Real.rpow_add hxN_pos, show 1 - 2 * σ - β + 2 * σ = 1 - β by ring]
  have hsbp_bound : |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)| ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    have hsum_rpow : ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ xN ^ (1 - β) / (1 - β) := by
      have hstep_int : ∀ j : ℕ, 4 ≤ j →
          ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) := by
        intro j _
        set a0 : ℝ := ((j + 2 : ℕ) : ℝ)
        set a1 : ℝ := ((j + 3 : ℕ) : ℝ)
        have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
        have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; exact_mod_cast (by omega : j + 2 ≤ j + 3)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume a0 a1 :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [ha0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc ha01
        have hm := intervalIntegral.integral_mono_on ha01
          (intervalIntegrable_const (c := a1 ^ (-β))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0_pos hu.1) hu.2 (by linarith only [hβ0])
        simpa only [intervalIntegral.integral_const,
          show a1 - a0 = 1 by dsimp only [a0, a1]; push_cast; ring, one_smul] using hm
      have hadj_int : ∀ k : ℕ, m₀ ≤ k →
          (∑ j ∈ Finset.Ico m₀ k, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β)) =
            ∫ u in ((m₀ + 2 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-β) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ih hmd]
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              ((m₀ + 2 : ℕ) : ℝ) (((m₀ + d) + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + 2 ≤ m₀ + d + 2))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              (((m₀ + d) + 2 : ℕ) : ℝ) (((m₀ + d) + 3 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ (((m₀ + d) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + d + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + d + 2 ≤ m₀ + d + 3))
          rw [show (((m₀ + d) + 1 + 2 : ℕ) : ℝ) = (((m₀ + d) + 3 : ℕ) : ℝ) by push_cast; ring]
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have htot_int : (∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β)) ≤ xN ^ (1 - β) / (1 - β) := by
        have hm2 : 2 ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
        have hmN : ((m₀ + 2 : ℕ) : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : m₀ + 2 ≤ N + 2)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - β) - 1)) volume ((m₀ + 2 : ℕ) : ℝ) xN :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hm2, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hmN
        have hd : ∀ u ∈ Set.uIcc ((m₀ + 2 : ℕ) : ℝ) xN,
            HasDerivAt (fun y : ℝ => y ^ (1 - β) / (1 - β)) (u ^ ((1 - β) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hmN] at hu
          have hu0 : 0 < u := by linarith only [hm2, hu.1]
          exact ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu0.ne')).div_const (1 - β)).congr_deriv
            (mul_div_cancel_left₀ _ h1_sub_β.ne')
        rw [show (-β : ℝ) = (1 - β) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hnn : 0 ≤ (((m₀ + 2 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
          div_nonneg (Real.rpow_nonneg (by positivity) _) h1_sub_β.le
        linarith only [hnn]
      calc ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β)
          ≤ ∑ j ∈ Finset.Ico m₀ N, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) :=
            Finset.sum_le_sum fun j hj => hstep_int j (le_trans hm0_4 (Finset.mem_Ico.mp hj).1)
        _ = ∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β) := hadj_int N hN
        _ ≤ xN ^ (1 - β) / (1 - β) := htot_int
    have hterm : ∀ j ∈ Finset.Ico m₀ N,
        |G (j + 1) * (w (j + 1) - w j)| ≤ 3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β) := by
      intro j hj
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hGj1 := hmass_diff (j + 1) (by have := le_trans hm0_M2 (Finset.mem_Ico.mp hj).1; omega)
      have hc3 : ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
      dsimp only [G]
      rw [hc3] at hGj1 ⊢
      set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
      have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
      have hlog_u0_pos : 0 < Real.log u0 :=
        Real.log_pos (by dsimp only [u0]; exact_mod_cast (by omega : 1 < j + 3))
      rw [abs_mul]
      calc |(smoothBornMass σ u0 + c₀) - bornMass σ (j + 1)| * |w (j + 1) - w j|
          ≤ (C_HM * u0 ^ (1 - 2 * σ - β) / Real.log u0) * (3 * u0 ^ (2 * σ - 1) * Real.log u0) :=
            mul_le_mul hGj1 (hw_diff_bound j hj4) (abs_nonneg _) (by positivity)
        _ = 3 * C_HM * (u0 ^ (1 - 2 * σ - β) * u0 ^ (2 * σ - 1)) := by field_simp [hlog_u0_pos.ne']
        _ = 3 * C_HM * u0 ^ (-β) := by
            rw [← Real.rpow_add hu0_pos, show 1 - 2 * σ - β + (2 * σ - 1) = -β by ring]
    calc |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)|
        ≤ ∑ j ∈ Finset.Ico m₀ N, |G (j + 1) * (w (j + 1) - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m₀ N, (3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β)) := Finset.sum_le_sum hterm
      _ = 3 * C_HM * ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) := by rw [← Finset.mul_sum]
      _ ≤ 3 * C_HM * (xN ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by ring
  have hC0_le : (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) - G m₀ * w m₀ ≤
      C₀ * xN ^ (1 - β) :=
    (le_abs_self _).trans ((mul_one C₀).symm.le.trans
      (mul_le_mul_of_nonneg_left h1_le_xN_pow (by dsimp only [C₀]; positivity)))
  have hGN_le : G N * w N ≤ 4 * C_HM * xN ^ (1 - β) := (le_abs_self _).trans hGN_wN
  have hsbp_le : -(∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := (neg_le_abs _).trans hsbp_bound
  have htot : xN - Chebyshev.theta xN ≤ (C₀ + 4 * C_HM + 3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    linarith only [hstep_le, hC0_le, hGN_le, hsbp_le]
  exact htot.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C_fin]; linarith only) (Real.rpow_nonneg hxN_pos.le _))

private theorem boundedClock_renormSmooth_unif_lt_one
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (c₁ : ℝ → ℂ) (c₀ B : ℝ)
    (hc₁B : ∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc t₁ t₂,
        ‖renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n‖ ≤ 1 - δ := by
  obtain ⟨ht_min_pos, _ht_max_pos, ht_bounds⟩ := clock_window_abs_bounds ht h0
  set t_min : ℝ := min |t₁| |t₂|
  set t_max : ℝ := max |t₁| |t₂|
  have hk₀_abs_pos : (0 : ℝ) < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set ω_min : ℝ := |(k₀ : ℝ)| * t_min
  set ω_max : ℝ := |(k₀ : ℝ)| * t_max
  have hω_min_pos : 0 < ω_min := mul_pos hk₀_abs_pos ht_min_pos
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let F : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n
  set L_max : ℝ := a / Real.sqrt (a ^ 2 + ω_min ^ 2)
  have hL_max_lt1 : L_max < 1 := by
    dsimp only [L_max]
    have hsq_gt : a ^ 2 < a ^ 2 + ω_min ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hω_min_pos)
    have hsqrt_gt : a < Real.sqrt (a ^ 2 + ω_min ^ 2) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg a) hsq_gt
      rwa [Real.sqrt_sq ha0.le] at h1
    exact (div_lt_one (lt_trans ha0 hsqrt_gt)).mpr hsqrt_gt
  set δ : ℝ := (1 - L_max) / 3 with hδ_def
  have hδ_pos : 0 < δ := by linarith only [hδ_def, hL_max_lt1]
  refine ⟨δ, hδ_pos, ?_⟩
  have hH_asymp : Tendsto (fun n : ℕ => H n * sc n) atTop (𝓝 1) :=
    (smoothBornMass_add_const_asymptotic_s2 c₀ hσ0 hσ1).comp hx_top
  set S_max : ℝ := 2 * σ + ω_max
  set C_rem0 : ℝ := (2 : ℝ) ^ (-(2 * σ)) +
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 +
    (S_max / a) * ((2 : ℝ) ^ a / Real.log 2) + B
  have hrem_tendsto : Tendsto (fun n : ℕ =>
      C_rem0 * sc n +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) / (xseq n) ^ (a / 2)) +
        (4 / a) * (1 / Real.log (xseq n))) atTop (𝓝 0) := by
    have h1 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top).const_mul (C_rem0 * a)
    have h2 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha0)).comp hx_top).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 : Tendsto (fun n : ℕ => (4 / a) * (1 / Real.log (xseq n))) atTop (𝓝 0) := by
      have h0' := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hx_top)).const_mul (4 / a)
      rw [mul_zero] at h0'
      exact h0'.congr fun n => by dsimp only [Function.comp_apply]; rw [one_div]
    have hsum := (h1.add h2).add h3
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun n => by dsimp only [Function.comp_apply, sc]; ring
  have hL_nn : 0 ≤ L_max := by dsimp only [L_max]; positivity
  have h1d_pos : 0 < 1 - δ := by linarith only [hδ_def, hL_max_lt1, hL_nn]
  have hrat_lt : (L_max + δ) / (1 - δ) < 1 - δ := by
    rw [div_lt_iff₀ h1d_pos]
    have h3d : L_max = 1 - 3 * δ := by linarith only [hδ_def]
    rw [h3d]
    nlinarith only [hδ_pos]
  filter_upwards [
    eventually_ge_atTop 16,
    hH_asymp.eventually (Ici_mem_nhds (by linarith only [hδ_pos] : 1 - δ < 1)),
    hrem_tendsto.eventually (Iic_mem_nhds hδ_pos)] with n hn16 hH_lo hrem_le t ht_mem
  have hx16 : (16 : ℝ) ≤ xseq n := by dsimp only [xseq]; exact_mod_cast (by omega : 16 ≤ n + 2)
  have hx2 : (2 : ℝ) ≤ xseq n := by linarith only [hx16]
  have hx_pos : 0 < xseq n := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log (xseq n) := Real.log_pos (by linarith only [hx16])
  have hsc_pos : 0 < sc n :=
    div_pos (mul_pos ha0 hlogx_pos) (Real.rpow_pos_of_pos hx_pos a)
  have hHn_pos : 0 < H n :=
    lt_of_lt_of_le (div_pos h1d_pos hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
  obtain ⟨ht_lo, ht_hi, _⟩ := ht_bounds t ht_mem
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  have hs_re : s.re = 2 * σ := by simp [s]
  have h1s_re : (1 - s).re = a := by simp only [Complex.sub_re, Complex.one_re, hs_re, ha_def]
  have h1s_im : (1 - s).im = (k₀ : ℝ) * t := by simp [s]
  have hω_lo : ω_min ≤ |(k₀ : ℝ) * t| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht_lo (abs_nonneg _)
  have hω_hi : |(k₀ : ℝ) * t| ≤ ω_max := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht_hi (abs_nonneg _)
  have h1s_norm_ge_a : a ≤ ‖1 - s‖ := by
    have h := Complex.abs_re_le_norm (1 - s)
    rw [h1s_re, abs_of_pos ha0] at h; exact h
  have h1s_norm_ge_sq : Real.sqrt (a ^ 2 + ω_min ^ 2) ≤ ‖1 - s‖ := by
    have hnsq : a ^ 2 + ω_min ^ 2 ≤ ‖1 - s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1s_re, h1s_im]
      have hsq_ω : ω_min ^ 2 ≤ ((k₀ : ℝ) * t) ^ 2 := by
        have := pow_le_pow_left₀ hω_min_pos.le hω_lo 2
        rwa [sq_abs] at this
      linarith only [hsq_ω, pow_two a, pow_two ((k₀ : ℝ) * t)]
    exact (Real.sqrt_le_sqrt hnsq).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hs_norm_le : ‖s‖ ≤ S_max := by
    have htri := norm_sub_le ((2 * σ : ℝ) : ℂ) ((((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at htri
    dsimp only [S_max]; linarith only [htri, hω_hi]
  have hmain_norm : ‖(xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))‖ * sc n ≤ L_max := by
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, h1s_re,
      Complex.norm_real, Real.norm_of_nonneg hlogx_pos.le]
    dsimp only [sc, L_max]
    have hxa_ne : (xseq n) ^ a ≠ 0 := (Real.rpow_pos_of_pos hx_pos a).ne'
    have h1s_pos : 0 < ‖1 - s‖ := lt_of_lt_of_le ha0 h1s_norm_ge_a
    have hsimp : (xseq n) ^ a / (‖1 - s‖ * Real.log (xseq n)) *
        (a * Real.log (xseq n) / (xseq n) ^ a) = a / ‖1 - s‖ := by
      field_simp [h1s_pos.ne', hlogx_pos.ne', hxa_ne]
    rw [hsimp]
    exact div_le_div_of_nonneg_left ha0.le (Real.sqrt_pos.mpr (by positivity)) h1s_norm_ge_sq
  have hrem_norm : ‖(smoothPrimeSum s (xseq n) + c₁ t) -
      (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))‖ * sc n ≤ δ := by
    have hsp_decomp : (smoothPrimeSum s (xseq n) + c₁ t) -
        (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ)) =
        ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
          s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2 + c₁ t) +
          1 / (1 - s) * _root_.RHTower.primeCpowLogSqIntegral s (xseq n) := by
      unfold smoothPrimeSum; ring
    rw [hsp_decomp]
    have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2_neg_s : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-(2 * σ)) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.neg_re, hs_re]
    have hw2_norm : ‖_root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ)‖ =
        ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 := by
      rw [norm_mul, _root_.RHTower.primeCpowAbelWeight, norm_div,
        show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, h2_neg_s, Complex.norm_real,
        Real.norm_of_nonneg hlg2_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Chebyshev.theta_nonneg 2)]
    have hp2_norm : ‖s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2‖ ≤
        (S_max / a) * ((2 : ℝ) ^ a / Real.log 2) := by
      have hS_nn : 0 ≤ S_max := by
        dsimp only [S_max, ω_max, t_max]
        exact add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg t₁) (le_max_left _ _)))
      rw [norm_mul, norm_div, _root_.RHTower.norm_primeCpowAbelPrimitive one_lt_two,
        show 1 - s.re = a by linarith only [hs_re, ha_def]]
      exact mul_le_mul
        ((div_le_div_of_nonneg_right hs_norm_le (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left hS_nn ha0 h1s_norm_ge_a))
        le_rfl (by positivity) (div_nonneg hS_nn ha0.le)
    have hc0_part : ‖(2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
        s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2 + c₁ t‖ ≤ C_rem0 := by
      have ht1 := norm_add_le
        ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
          s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2) (c₁ t)
      have ht2 := norm_sub_le
        ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ))
        (s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2)
      have ht3 := norm_sub_le ((2 : ℂ) ^ (-s))
        (_root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ))
      rw [h2_neg_s, hw2_norm] at ht3
      have hc1_le := hc₁B t ht_mem
      dsimp only [C_rem0]
      linarith only [ht1, ht2, ht3, hp2_norm, hc1_le]
    have hJ_part : ‖1 / (1 - s) * _root_.RHTower.primeCpowLogSqIntegral s (xseq n)‖ * sc n ≤
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) / (xseq n) ^ (a / 2)) +
          (4 / a) * (1 / Real.log (xseq n)) := by
      rw [norm_mul, norm_div, norm_one]
      have h1_inv : 1 / ‖1 - s‖ ≤ 1 / a := one_div_le_one_div_of_le ha0 h1s_norm_ge_a
      have hJ_int : ‖_root_.RHTower.primeCpowLogSqIntegral s (xseq n)‖ ≤
          ∫ u in (2 : ℝ)..(xseq n), u ^ (-(2 * σ)) / (Real.log u) ^ 2 := by
        have hb := _root_.RHTower.norm_primeCpowLogSqIntegral_le (s := s) hx2
        rw [HTGeometry.logSqRpowIntegral] at hb
        refine hb.trans_eq (intervalIntegral.integral_congr fun u _ => ?_)
        rw [show 1 - s.re - 1 = -(2 * σ) by linarith only [hs_re]]
      have hJ_le := hJ_int.trans (logSq_rpow_integral_bound_s2 hσ0 hσ1 hx16)
      have hprod_le : (1 / ‖1 - s‖ * ‖_root_.RHTower.primeCpowLogSqIntegral s (xseq n)‖) * sc n ≤
          (1 / a) * ((1 / (Real.log 2) ^ 2) * ((xseq n) ^ (a / 2) / a) +
            (4 / (Real.log (xseq n)) ^ 2) * ((xseq n) ^ a / a)) * sc n :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1_inv hJ_le (norm_nonneg _) (by positivity)) hsc_pos.le
      have hxa_pos : 0 < (xseq n) ^ a := Real.rpow_pos_of_pos hx_pos a
      have hxa_half : (xseq n) ^ (a / 2) / (xseq n) ^ a = 1 / (xseq n) ^ (a / 2) := by
        rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
          eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
      refine hprod_le.trans (le_of_eq ?_)
      dsimp only [sc]
      have hsimp2 : (1 / a) * ((1 / (Real.log 2) ^ 2) * ((xseq n) ^ (a / 2) / a) +
          (4 / (Real.log (xseq n)) ^ 2) * ((xseq n) ^ a / a)) *
          (a * Real.log (xseq n) / (xseq n) ^ a) =
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log (xseq n) * ((xseq n) ^ (a / 2) / (xseq n) ^ a)) +
            (4 / a) * (1 / Real.log (xseq n)) := by
        field_simp [ha0.ne', hlogx_pos.ne', hxa_pos.ne', hlg2_pos.ne']
      rw [hsimp2, hxa_half, mul_one_div]
    have htri_sum := norm_add_le
      ((2 : ℂ) ^ (-s) - _root_.RHTower.primeCpowAbelWeight s 2 * (Chebyshev.theta 2 : ℂ) -
        s / (1 - s) * _root_.RHTower.primeCpowAbelPrimitive s 2 + c₁ t)
      (1 / (1 - s) * _root_.RHTower.primeCpowLogSqIntegral s (xseq n))
    have hm_tri := mul_le_mul_of_nonneg_right htri_sum hsc_pos.le
    rw [add_mul] at hm_tri
    have hc0_sc := mul_le_mul_of_nonneg_right hc0_part hsc_pos.le
    linarith only [hm_tri, hc0_sc, hJ_part, hrem_le]
  have hnum_tot : ‖smoothPrimeSum s (xseq n) + c₁ t‖ * sc n ≤ L_max + δ := by
    have hsplit : smoothPrimeSum s (xseq n) + c₁ t =
        (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ)) +
          ((smoothPrimeSum s (xseq n) + c₁ t) -
            (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))) := by ring
    rw [hsplit]
    have hm := mul_le_mul_of_nonneg_right
      (norm_add_le
        ((xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ)))
        ((smoothPrimeSum s (xseq n) + c₁ t) -
          (xseq n : ℂ) ^ (1 - s) / ((1 - s) * (Real.log (xseq n) : ℂ))))
      hsc_pos.le
    rw [add_mul] at hm
    linarith only [hm, hmain_norm, hrem_norm]
  have hF0 : F t n = (smoothPrimeSum s (xseq n) + c₁ t) / (H n : ℂ) := by
    dsimp only [F, renormSmoothBornCoefficient, H, xseq]
    rw [← (ofReal_smoothBornMass_s2 hσ1 hx2).1, ← Complex.ofReal_add]
  have hF_eq : F t n = ((smoothPrimeSum s (xseq n) + c₁ t) * (sc n : ℂ)) / ((H n * sc n : ℝ) : ℂ) := by
    rw [hF0, Complex.ofReal_mul (H n) (sc n),
      mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
  change ‖F t n‖ ≤ 1 - δ
  rw [hF_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (mul_pos hHn_pos hsc_pos).le]
  calc (‖smoothPrimeSum s (xseq n) + c₁ t‖ * sc n) / (H n * sc n)
      ≤ (L_max + δ) / (1 - δ) :=
        (div_le_div_of_nonneg_right hnum_tot (mul_pos hHn_pos hsc_pos).le).trans
          (div_le_div_of_nonneg_left (by positivity) h1d_pos hH_lo)
    _ ≤ 1 - δ := hrat_lt.le

private theorem boundedClock_renorm_step_bounds
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (k₀ : ℤ) (c₁_val : ℂ) (c₀ : ℝ)
    {ω_max δ : ℝ} (hω_max_pos : 0 < ω_max) (hδ_pos : 0 < δ)
    {n : ℕ} (_hn4 : 4 ≤ n) {t : ℝ} (hω_hi : |(k₀ : ℝ) * t| ≤ ω_max)
    (hH0_lo : 1 / 2 ≤ (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (_hH1_lo : 1 / 2 ≤ (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀) *
      ((1 - 2 * σ) * Real.log ((n + 1 + 2 : ℕ) : ℝ) / ((n + 1 + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hFn : ‖renormSmoothBornCoefficient c₁_val c₀ σ t k₀ n‖ ≤ 1 - δ)
    (hFn1 : ‖renormSmoothBornCoefficient c₁_val c₀ σ t k₀ (n + 1)‖ ≤ 1 - δ) :
    ‖((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁_val c₀ σ t k₀ n)⁻¹‖ ≤ 1 / δ ∧
      ‖((phase t (n + 1 + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁_val c₀ σ t k₀ (n + 1))⁻¹ -
          ((phase t (n + 3) : ℂ) ^ (-k₀) - renormSmoothBornCoefficient c₁_val c₀ σ t k₀ n)⁻¹‖ ≤
        ((ω_max + 4 * (1 - 2 * σ)) / δ ^ 2) / ((n + 2 : ℕ) : ℝ) ∧
      ‖seqStepExtraction t k₀ (renormSmoothBornCoefficient c₁_val c₀ σ t k₀) n -
          ((1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
            (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀) : ℝ) : ℂ)‖ ≤
        (2 * (1 - 2 * σ) * ω_max / δ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let xseq : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun k => a * Real.log (xseq k) / (xseq k) ^ a
  let H : ℕ → ℝ := fun k => smoothBornMass σ (xseq k) + c₀
  let F_seq : ℕ → ℂ := renormSmoothBornCoefficient c₁_val c₀ σ t k₀
  set L_step : ℝ := 4 * a
  set C_g : ℝ := (ω_max + L_step) / δ ^ 2
  set C_rot : ℝ := 2 * a * ω_max / δ
  set x0 : ℝ := xseq n
  set x1 : ℝ := xseq (n + 1)
  have hx0_2 : 2 ≤ x0 := by dsimp only [x0, xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
  have hx0_pos : 0 < x0 := by linarith only [hx0_2]
  have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1, xseq]; push_cast; ring
  have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
  have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
  have hsc0_pos : 0 < sc n := div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
  have hH0_pos : 0 < H n :=
    lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc0_pos) ((div_le_iff₀ hsc0_pos).mpr hH0_lo)
  have hH1_ge_x0 : x0 ^ a / (2 * a * Real.log x0) ≤ H (n + 1) := by
    have hΔH_nn : 0 ≤ H (n + 1) - H n := by
      change 0 ≤ (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀)
      have hsub : (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) =
          smoothBornMass σ x1 - smoothBornMass σ x0 := by ring
      rw [hsub, smoothBornMass_sub_eq_integral_s2 hσ1 hx0_2 hx01]
      exact intervalIntegral.integral_nonneg hx01 fun u hu =>
        div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le
    have hH0_bound : x0 ^ a / (2 * a * Real.log x0) ≤ H n := by
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc0_pos).mpr hH0_lo)
      dsimp only [sc, x0]
      field_simp [ha0.ne', hlog0_pos.ne', (Real.rpow_pos_of_pos hx0_pos a).ne']
    linarith only [hH0_bound, hΔH_nn]
  have hH1_pos : 0 < H (n + 1) :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0
  set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
  set z₄ : ℂ := (phase t (n + 4) : ℂ) ^ (-k₀)
  have hz3 : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
  have hz4 : ‖z₄‖ = 1 := by dsimp only [z₄]; rw [norm_zpow, Circle.norm_coe, one_zpow]
  have hden0 : δ ≤ ‖z₃ - F_seq n‖ := by
    have h := norm_sub_norm_le z₃ (F_seq n); rw [hz3] at h; linarith only [h, hFn]
  have hden1 : δ ≤ ‖z₄ - F_seq (n + 1)‖ := by
    have h := norm_sub_norm_le z₄ (F_seq (n + 1)); rw [hz4] at h; linarith only [h, hFn1]
  have hden0_ne : z₃ - F_seq n ≠ 0 := fun h => by rw [h, norm_zero] at hden0; linarith only [hδ_pos, hden0]
  have hden1_ne : z₄ - F_seq (n + 1) ≠ 0 := fun h => by rw [h, norm_zero] at hden1; linarith only [hδ_pos, hden1]
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  have hs_ne1 : s ≠ 1 := fun h => by
    have hr := congrArg Complex.re h
    simp [s] at hr
    linarith only [hr, hσ1]
  set ΔU : ℂ := ∫ u in x0..x1, (u : ℂ) ^ (-s) / (Real.log u : ℂ)
  set ΔH : ℝ := ∫ u in x0..x1, u ^ (-(2 * σ)) / Real.log u
  have hΔH_eq : H (n + 1) - H n = ΔH := by
    change (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) = ΔH
    dsimp only [ΔH]
    have hsub : (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) =
        smoothBornMass σ x1 - smoothBornMass σ x0 := by ring
    rw [hsub, smoothBornMass_sub_eq_integral_s2 hσ1 hx0_2 hx01]
  have hΔH_le : ΔH ≤ x0 ^ (-(2 * σ)) / Real.log x0 := by
    have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm := intervalIntegral.integral_mono_on hx01 hI_r
      (intervalIntegrable_const (c := x0 ^ (-(2 * σ)) / Real.log x0)) fun u hu =>
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1 (by linarith only [hσ0]))
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le).trans
          (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
            (Real.log_le_log hx0_pos hu.1))
    simpa only [ΔH, intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq],
      one_smul] using hm
  have hΔH_nn : 0 ≤ ΔH :=
    intervalIntegral.integral_nonneg hx01 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
        (Real.log_pos (by linarith only [hx0_2, hu.1])).le
  have hΔU_norm : ‖ΔU‖ ≤ ΔH := by
    have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x0 x1 :=
      (_root_.RHTower.continuousOn_cpow_div_log.mono
        (Set.Icc_subset_Icc hx0_2 le_rfl)).intervalIntegrable_of_Icc hx01
    have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    refine (intervalIntegral.norm_integral_le_integral_norm hx01).trans
      (intervalIntegral.integral_mono_on hx01 hI_c.norm hI_r fun u hu => le_of_eq ?_)
    have hu_pos : 0 < u := by linarith only [hx0_2, hu.1]
    have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hx0_2, hu.1])
    have hs_re : (-s).re = -(2 * σ) := by simp [s]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
      Real.norm_of_nonneg hlg_pos.le]
  have hF_step_eq : F_seq (n + 1) - F_seq n = (ΔU - F_seq n * (ΔH : ℂ)) / (H (n + 1) : ℂ) := by
    have hU_sub : (smoothPrimeSum s x1 + c₁_val) - (smoothPrimeSum s x0 + c₁_val) = ΔU := by
      rw [add_sub_add_right_eq_sub]; exact smoothPrimeSum_sub_eq_integral_s2 hs_ne1 hx0_2 hx01
    have hF0 : F_seq n = (smoothPrimeSum s x0 + c₁_val) / (H n : ℂ) := by
      dsimp only [F_seq, renormSmoothBornCoefficient, H, x0, xseq]
      rw [← (ofReal_smoothBornMass_s2 hσ1 hx0_2).1, ← Complex.ofReal_add]
    have hF1 : F_seq (n + 1) = (smoothPrimeSum s x1 + c₁_val) / (H (n + 1) : ℂ) := by
      dsimp only [F_seq, renormSmoothBornCoefficient, H, x1, xseq]
      rw [← (ofReal_smoothBornMass_s2 hσ1 (hx0_2.trans hx01)).1, ← Complex.ofReal_add]
    have hHn_ne : (H n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH0_pos.ne'
    have hHn1_ne : (H (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
    rw [hF1, hF0, ← hU_sub, ← hΔH_eq]
    push_cast
    field_simp [hHn_ne, hHn1_ne]
    ring
  have hF_step_le : ‖F_seq (n + 1) - F_seq n‖ ≤ L_step / x0 := by
    rw [hF_step_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hH1_pos.le]
    have hFn_le1 : ‖F_seq n‖ ≤ 1 := hFn.trans (by linarith only [hδ_pos])
    have hnum : ‖ΔU - F_seq n * (ΔH : ℂ)‖ ≤ 2 * (x0 ^ (-(2 * σ)) / Real.log x0) := by
      have ht1 := norm_sub_le ΔU (F_seq n * (ΔH : ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔH_nn] at ht1
      have hm1 : ‖F_seq n‖ * ΔH ≤ ΔH := mul_le_of_le_one_left hΔH_nn hFn_le1
      linarith only [ht1, hΔU_norm, hm1, hΔH_le]
    calc ‖ΔU - F_seq n * (ΔH : ℂ)‖ / H (n + 1)
        ≤ (2 * (x0 ^ (-(2 * σ)) / Real.log x0)) / (x0 ^ a / (2 * a * Real.log x0)) :=
          (div_le_div_of_nonneg_right hnum hH1_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity)
              (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
      _ = L_step / x0 := by
          have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
            rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
          rw [hxa_split]
          dsimp only [L_step]
          have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
          field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne']
          ring
  have hph_exp : ∀ q : ℕ, (phase t q : ℂ) ^ (-k₀) =
      Complex.exp (((((k₀ : ℝ) * t) * Real.log (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro q
    rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hδ_pos hden0
  · change ‖(z₄ - F_seq (n + 1))⁻¹ - (z₃ - F_seq n)⁻¹‖ ≤ C_g / x0
    have hinv_sub : (z₄ - F_seq (n + 1))⁻¹ - (z₃ - F_seq n)⁻¹ =
        ((z₃ - z₄) + (F_seq (n + 1) - F_seq n)) / ((z₄ - F_seq (n + 1)) * (z₃ - F_seq n)) := by
      field_simp [hden0_ne, hden1_ne]; ring
    rw [hinv_sub, norm_div, norm_mul]
    have hz_diff : ‖z₃ - z₄‖ ≤ ω_max / x0 := by
      dsimp only [z₃, z₄]
      rw [hph_exp (n + 3), hph_exp (n + 4), norm_sub_rev]
      have hexp_b := norm_exp_I_sub_le_s2 (((k₀ : ℝ) * t) * Real.log ((n + 4 : ℕ) : ℝ))
        (((k₀ : ℝ) * t) * Real.log ((n + 3 : ℕ) : ℝ))
      have h3_pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
      have h34 : ((n + 3 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ n + 4)
      rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h3_pos h34))] at hexp_b
      have hlg : Real.log ((n + 4 : ℕ) : ℝ) - Real.log ((n + 3 : ℕ) : ℝ) ≤ 1 / x0 := by
        have h1 := log_sub_log_le_div_s2 h3_pos h34
        rw [show ((n + 4 : ℕ) : ℝ) - ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring] at h1
        exact h1.trans (one_div_le_one_div_of_le hx0_pos
          (by dsimp only [x0, xseq]; exact_mod_cast (by omega : n + 2 ≤ n + 3)))
      exact hexp_b.trans
        ((mul_le_mul hω_hi hlg (sub_nonneg.mpr (Real.log_le_log h3_pos h34)) hω_max_pos.le).trans_eq
          (mul_one_div _ _))
    have hnum_le : ‖(z₃ - z₄) + (F_seq (n + 1) - F_seq n)‖ ≤ (ω_max + L_step) / x0 :=
      (norm_add_le _ _).trans ((add_le_add hz_diff hF_step_le).trans_eq (by ring))
    calc ‖(z₃ - z₄) + (F_seq (n + 1) - F_seq n)‖ / (‖z₄ - F_seq (n + 1)‖ * ‖z₃ - F_seq n‖)
        ≤ ((ω_max + L_step) / x0) / (δ * δ) :=
          (div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
            (div_le_div_of_nonneg_left (by dsimp only [L_step]; positivity)
              (mul_pos hδ_pos hδ_pos) (mul_le_mul hden1 hden0 hδ_pos.le (norm_nonneg _)))
      _ = C_g / x0 := by dsimp only [C_g]; field_simp [hδ_pos.ne', hx0_pos.ne']
  · set u_s_n : ℝ := 1 - H n / H (n + 1)
    have hus_eq : (u_s_n : ℂ) = (ΔH : ℂ) / (H (n + 1) : ℂ) := by
      dsimp only [u_s_n]
      have h1 : 1 - H n / H (n + 1) = (H (n + 1) - H n) / H (n + 1) := by field_simp [hH1_pos.ne']
      rw [h1, hΔH_eq]; push_cast; rfl
    have hrot_id : seqStepExtraction t k₀ F_seq n - (u_s_n : ℂ) =
        (ΔU - z₃ * (ΔH : ℂ)) / ((H (n + 1) : ℂ) * (z₃ - F_seq n)) := by
      dsimp only [seqStepExtraction]
      change (F_seq (n + 1) - F_seq n) / (z₃ - F_seq n) - (u_s_n : ℂ) = _
      rw [hF_step_eq, hus_eq]
      have hHn1_ne : (H (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH1_pos.ne'
      field_simp [hHn1_ne, hden0_ne]
      ring
    change ‖seqStepExtraction t k₀ F_seq n - (u_s_n : ℂ)‖ ≤ C_rot / x0 ^ 2
    rw [hrot_id, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH1_pos.le]
    have hnum_rot : ‖ΔU - z₃ * (ΔH : ℂ)‖ ≤ (ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0) := by
      have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x0 x1 :=
        (_root_.RHTower.continuousOn_cpow_div_log.mono
          (Set.Icc_subset_Icc hx0_2 le_rfl)).intervalIntegrable_of_Icc hx01
      have hI_r : IntervalIntegrable (fun u : ℝ => ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ)) volume x0 x1 :=
        (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.div
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
            (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
              (by linarith only [hx0_2, hu.1] : u ≠ 0))
            fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne')).intervalIntegrable_of_Icc hx01
      have hΔH_c : (ΔH : ℂ) = ∫ u in x0..x1, ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
        dsimp only [ΔH]; exact (intervalIntegral.integral_ofReal).symm
      have hdiff_int : ΔU - z₃ * (ΔH : ℂ) =
          ∫ u in x0..x1,
            ((u : ℂ) ^ (-s) / (Real.log u : ℂ) - z₃ * ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ)) := by
        rw [hΔH_c, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hI_c (hI_r.const_mul z₃)]
      rw [hdiff_int]
      have hpt_rot : ∀ u ∈ Set.uIoc x0 x1,
          ‖(u : ℂ) ^ (-s) / (Real.log u : ℂ) - z₃ * ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ)‖ ≤
            (ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0) := by
        intro u hu
        rw [Set.uIoc_of_le hx01] at hu
        have hu_pos : 0 < u := by linarith only [hx0_pos, hu.1]
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hx0_2, hu.1])
        have hcpow_u : (u : ℂ) ^ (-s) =
            ((u ^ (-(2 * σ)) : ℝ) : ℂ) *
              Complex.exp (((((k₀ : ℝ) * t) * Real.log u : ℝ) : ℂ) * Complex.I) := by
          rw [Real.rpow_def_of_pos hu_pos, Complex.ofReal_exp, ← Complex.exp_add,
            Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_log hu_pos.le]
          congr 1; dsimp only [s]; push_cast; ring
        have hz3_x1 : z₃ =
            Complex.exp (((((k₀ : ℝ) * t) * Real.log x1 : ℝ) : ℂ) * Complex.I) := by
          dsimp only [z₃, x1, xseq]
          rw [hph_exp (n + 3), show n + 1 + 2 = n + 3 by omega]
        have hrew : (u : ℂ) ^ (-s) / (Real.log u : ℂ) - z₃ * ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) =
            ((u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) *
              (Complex.exp (((((k₀ : ℝ) * t) * Real.log u : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((((k₀ : ℝ) * t) * Real.log x1 : ℝ) : ℂ) * Complex.I)) := by
          rw [hcpow_u, hz3_x1]; push_cast; ring
        rw [hrew, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hu_pos.le _) hlg_pos.le)]
        have hexp_u := norm_exp_I_sub_le_s2 (((k₀ : ℝ) * t) * Real.log u) (((k₀ : ℝ) * t) * Real.log x1)
        rw [abs_sub_comm, ← mul_sub, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hu_pos hu.2))] at hexp_u
        have hlg_diff : Real.log x1 - Real.log u ≤ 1 / x0 := by
          have h1 := log_sub_log_le_div_s2 hu_pos hu.2
          have h2 : x1 - u ≤ 1 := by linarith only [hx1_eq, hu.1]
          exact h1.trans ((div_le_div_of_nonneg_right h2 hu_pos.le).trans
            (one_div_le_one_div_of_le hx0_pos hu.1.le))
        have hph_le : ‖Complex.exp (((((k₀ : ℝ) * t) * Real.log u : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((((k₀ : ℝ) * t) * Real.log x1 : ℝ) : ℂ) * Complex.I)‖ ≤ ω_max / x0 :=
          hexp_u.trans ((mul_le_mul hω_hi hlg_diff
            (sub_nonneg.mpr (Real.log_le_log hu_pos hu.2)) hω_max_pos.le).trans_eq (mul_one_div _ _))
        have hw_le : u ^ (-(2 * σ)) / Real.log u ≤ x0 ^ (-(2 * σ)) / Real.log x0 :=
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1.le (by linarith only [hσ0])) hlg_pos.le).trans
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
              (Real.log_le_log hx0_pos hu.1.le))
        rw [mul_comm (ω_max / x0)]
        exact mul_le_mul hw_le hph_le (norm_nonneg _)
          (div_nonneg (Real.rpow_nonneg hx0_pos.le _) hlog0_pos.le)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt_rot
      rwa [abs_of_pos (by linarith only [hx1_eq] : 0 < x1 - x0),
        show x1 - x0 = 1 by linarith only [hx1_eq], mul_one] at hb
    calc ‖ΔU - z₃ * (ΔH : ℂ)‖ / (H (n + 1) * ‖z₃ - F_seq n‖)
        ≤ ((ω_max / x0) * (x0 ^ (-(2 * σ)) / Real.log x0)) /
            ((x0 ^ a / (2 * a * Real.log x0)) * δ) :=
          (div_le_div_of_nonneg_right hnum_rot (mul_nonneg hH1_pos.le (norm_nonneg _))).trans
            (div_le_div_of_nonneg_left (by positivity)
              (mul_pos (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hδ_pos)
              (mul_le_mul hH1_ge_x0 hden0 hδ_pos.le hH1_pos.le))
      _ = C_rot / x0 ^ 2 := by
          have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
            rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
          rw [hxa_split]
          dsimp only [C_rot]
          have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
          field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne', hδ_pos.ne']

private theorem dyadic_octave_sum_to_zeroReSup_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {β' : ℝ} (hβ'0 : 0 < β') (hβ'_half : β' < 1 / 2)
    (c₀ : ℝ) {C_oct : ℝ} (hC_oct_pos : 0 < C_oct) {M₁ : ℕ}
    (hoct : ∀ m : ℕ, M₁ ≤ m →
      |Real.log (bornMass σ (2 * m + 2) / (smoothBornMass σ ((2 * m + 2 + 2 : ℕ) : ℝ) + c₀)) -
          Real.log (bornMass σ m / (smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀))| ≤
        C_oct * ((m + 2 : ℕ) : ℝ) ^ (-β')) :
    _root_.RHTower.zeroReSup ≤ 1 - β' := by
  by_contra h1β'_lt_sup
  replace h1β'_lt_sup : 1 - β' < _root_.RHTower.zeroReSup := not_le.mp h1β'_lt_sup
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let r' : ℕ → ℝ := fun n => Real.log (bornMass σ n / H n)
  have hH_asymp : Tendsto (fun n : ℕ => H n * sc n) atTop (𝓝 1) :=
    (smoothBornMass_add_const_asymptotic_s2 c₀ hσ0 hσ1).comp hx_top
  have hM_asymp : Tendsto (fun n : ℕ => bornMass σ n * sc n) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq, sc]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes n, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes n, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hr'_lim : Tendsto r' atTop (𝓝 0) := by
    have hquot := hM_asymp.div hH_asymp one_ne_zero
    rw [div_one] at hquot
    have hlog_lim := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply, Pi.div_apply, r', sc, xseq]
    have hxn_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hsc_ne : a * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ a ≠ 0 :=
      (div_pos (mul_pos ha0 (Real.log_pos hxn_gt1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hxn_gt1) a)).ne'
    rw [mul_div_mul_right _ _ hsc_ne]
  let τ : ℕ → ℕ := fun k => 2 * k + 2
  have hτ_ge : ∀ (j k : ℕ), k + j ≤ τ^[j] k := by
    intro j; induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k; have h := ih k; rw [Function.iterate_succ_apply']
      change k + (j + 1) ≤ 2 * (τ^[j] k) + 2; omega
  have hτ_x : ∀ (j k : ℕ), xseq (τ^[j] k) = (2 : ℝ) ^ j * xseq k := by
    intro j; induction j with
    | zero => intro k; simp [xseq]
    | succ j ih =>
      intro k; rw [Function.iterate_succ_apply', pow_succ']
      have hk := ih k; dsimp only [xseq, τ] at hk ⊢; push_cast at hk ⊢; linarith only [hk]
  set q_r : ℝ := (2 : ℝ) ^ (-β')
  have hq_pos : 0 < q_r := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q_r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hβ'0])
  have h1q_pos : 0 < 1 - q_r := by linarith only [hq_lt1]
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, q_r ^ j ≤ 1 / (1 - q_r) := by
    intro K
    have hid : (1 - q_r) * ∑ j ∈ Finset.range K, q_r ^ j = 1 - q_r ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    exact (le_div_iff₀' h1q_pos).mpr (by rw [hid]; linarith only [pow_nonneg hq_pos.le K])
  set C_r : ℝ := C_oct / (1 - q_r)
  have hC_r_pos : 0 < C_r := div_pos hC_oct_pos h1q_pos
  have hr'_bound : ∀ m : ℕ, M₁ ≤ m → |r' m| ≤ C_r * (xseq m) ^ (-β') := by
    intro m hm
    have hK_bound : ∀ K : ℕ, |r' m - r' (τ^[K] m)| ≤ C_r * (xseq m) ^ (-β') := by
      intro K
      have htel : r' m - r' (τ^[K] m) = ∑ j ∈ Finset.range K, (r' (τ^[j] m) - r' (τ (τ^[j] m))) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, Function.iterate_succ_apply', ← ih]; ring
      rw [htel]
      have hterm : ∀ j ∈ Finset.range K,
          |r' (τ^[j] m) - r' (τ (τ^[j] m))| ≤ C_oct * (xseq m) ^ (-β') * q_r ^ j := by
        intro j _
        have hkj : M₁ ≤ τ^[j] m := le_trans hm (le_trans (Nat.le_add_right m j) (hτ_ge j m))
        have ho := hoct (τ^[j] m) hkj
        change |r' (τ (τ^[j] m)) - r' (τ^[j] m)| ≤ C_oct * (xseq (τ^[j] m)) ^ (-β') at ho
        rw [abs_sub_comm] at ho
        have hx_pow : (xseq (τ^[j] m)) ^ (-β') = (xseq m) ^ (-β') * q_r ^ j := by
          rw [hτ_x j m, Real.mul_rpow (pow_nonneg zero_le_two j) (by dsimp only [xseq]; positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            mul_comm (j : ℝ) (-β'), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          dsimp only [q_r]; ring
        rwa [hx_pow, ← mul_assoc] at ho
      calc |∑ j ∈ Finset.range K, (r' (τ^[j] m) - r' (τ (τ^[j] m)))|
          ≤ ∑ j ∈ Finset.range K, |r' (τ^[j] m) - r' (τ (τ^[j] m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range K, (C_oct * (xseq m) ^ (-β') * q_r ^ j) := Finset.sum_le_sum hterm
        _ = C_oct * (xseq m) ^ (-β') * ∑ j ∈ Finset.range K, q_r ^ j := by rw [← Finset.mul_sum]
        _ ≤ C_oct * (xseq m) ^ (-β') * (1 / (1 - q_r)) :=
            mul_le_mul_of_nonneg_left (hgeom K)
              (mul_nonneg hC_oct_pos.le (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _))
        _ = C_r * (xseq m) ^ (-β') := by dsimp only [C_r]; ring
    have hτ_top : Tendsto (fun K : ℕ => τ^[K] m) atTop atTop :=
      tendsto_atTop_mono (fun K => le_trans (Nat.le_add_left K m) (hτ_ge K m)) tendsto_id
    have hlim_K : Tendsto (fun K : ℕ => |r' m - r' (τ^[K] m)|) atTop (𝓝 |r' m|) := by
      have hs := ((tendsto_const_nhds (x := r' m)).sub (hr'_lim.comp hτ_top)).abs
      rwa [sub_zero] at hs
    exact le_of_tendsto hlim_K (Eventually.of_forall hK_bound)
  have hev_M2 : ∀ᶠ m : ℕ in atTop,
      (1 / 2 ≤ H m * sc m ∧ H m * sc m ≤ 2) ∧ C_r * (xseq m) ^ (-β') ≤ 1 / 2 := by
    have h0' : Tendsto (fun m : ℕ => C_r * (xseq m) ^ (-β')) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop hβ'0).comp hx_top).const_mul C_r
      rwa [mul_zero] at hm
    exact (hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))).and
      (h0'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [Filter.eventually_atTop] at hev_M2
  obtain ⟨N_m2, hN_m2⟩ := hev_M2
  set M₂ : ℕ := max M₁ N_m2
  set C_HM : ℝ := 4 * C_r / a
  have hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |(smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β') / Real.log ((m + 2 : ℕ) : ℝ) := by
    intro m hm
    have hm_M1 : M₁ ≤ m := le_trans (le_max_left M₁ N_m2) hm
    obtain ⟨⟨hH_lo, hH_hi⟩, hCr_half⟩ := hN_m2 m (le_trans (le_max_right M₁ N_m2) hm)
    set xm : ℝ := xseq m
    have hxm_pos : 0 < xm := by dsimp only [xm, xseq]; positivity
    have hlog_pos : 0 < Real.log xm := Real.log_pos (by dsimp only [xm, xseq]; exact_mod_cast (by omega : 1 < m + 2))
    have hxa_pos : 0 < xm ^ a := Real.rpow_pos_of_pos hxm_pos a
    have hsc_pos : 0 < sc m := div_pos (mul_pos ha0 hlog_pos) hxa_pos
    have hH_pos : 0 < H m :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    have hH_upper : H m ≤ 2 * xm ^ a / (a * Real.log xm) := by
      refine ((le_div_iff₀ hsc_pos).mpr hH_hi).trans (le_of_eq ?_)
      dsimp only [sc, xm]
      field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
    have hM_pos : 0 < bornMass σ m := by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hrm_le : |r' m| ≤ C_r * xm ^ (-β') := hr'_bound m hm_M1
    have hrm_half : |r' m| ≤ 1 / 2 := hrm_le.trans hCr_half
    have hexp_rm : Real.exp (r' m) = bornMass σ m / H m := Real.exp_log (div_pos hM_pos hH_pos)
    have hdiff_eq : |H m - bornMass σ m| = H m * |Real.exp (r' m) - 1| := by
      rw [hexp_rm, show H m - bornMass σ m = -(H m * (bornMass σ m / H m - 1)) by
        field_simp [hH_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hH_pos]
    change |H m - bornMass σ m| ≤ C_HM * xm ^ (1 - 2 * σ - β') / Real.log xm
    rw [hdiff_eq]
    calc H m * |Real.exp (r' m) - 1|
        ≤ (2 * xm ^ a / (a * Real.log xm)) * (2 * (C_r * xm ^ (-β'))) :=
          mul_le_mul hH_upper
            ((abs_exp_sub_one_le_two_abs_s2 hrm_half).trans (mul_le_mul_of_nonneg_left hrm_le zero_le_two))
            (abs_nonneg _) (by positivity)
      _ = (4 * C_r / a) * (xm ^ a * xm ^ (-β')) / Real.log xm := by ring
      _ = C_HM * xm ^ (1 - 2 * σ - β') / Real.log xm := by
          rw [← Real.rpow_add hxm_pos, show a + -β' = 1 - 2 * σ - β' by linarith only [ha_def]]
  obtain ⟨m₀, C_fin, _, hth_upper⟩ :=
    theta_deficit_bound_of_shifted_smoothBornMass_diff c₀ hσ0 hσ1 hβ'0 hβ'_half
      (by dsimp only [C_HM]; positivity) hmass_diff
  set b : ℝ := ((1 - β') + _root_.RHTower.zeroReSup) / 2 with hb_def
  have hb_lt_sup : b < _root_.RHTower.zeroReSup := by linarith only [hb_def, h1β'_lt_sup]
  have hb_gt_1β : 1 - β' < b := by linarith only [hb_def, h1β'_lt_sup]
  have hb_pos : 0 < b := by linarith only [hb_gt_1β, hβ'_half]
  set η_gap : ℝ := b - (1 - β') with hη_gap
  have hη_pos : 0 < η_gap := by linarith only [hη_gap, hb_gt_1β]
  have hgrow : Tendsto (fun y : ℝ => (y - 1) ^ η_gap) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hlow := _root_.RHTower.frequently_chebyshevPsi_sub_lt_neg_rpow hb_lt_sup
  have hev_y := (eventually_ge_atTop (((m₀ + 6 : ℕ) : ℝ))).and
    (hgrow.eventually_gt_atTop (C_fin + 1))
  obtain ⟨y, hy_lt, hy_ge_m0, hy_gt_C⟩ := (hlow.and_eventually hev_y).exists
  have hy_ge6 : (6 : ℝ) ≤ y := le_trans (by exact_mod_cast (by omega : 6 ≤ m₀ + 6)) hy_ge_m0
  set M : ℕ := ⌊y⌋₊
  have hy_pos : 0 < y := by linarith only [hy_ge6]
  have hM_le_y : (M : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_M1 : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM_ge : m₀ + 6 ≤ M := Nat.le_floor hy_ge_m0
  set N : ℕ := M - 2
  have hN_ge_m0 : m₀ ≤ N := by omega
  have hN2_eq : N + 2 = M := by omega
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 4 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
  have htheta_fl : Chebyshev.theta y = Chebyshev.theta xN := by
    dsimp only [xN]; rw [hN2_eq, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  have hth_le_psi : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hdiff_gt : y ^ b - 1 < xN - Chebyshev.theta xN := by
    rw [← htheta_fl]; dsimp only [xN]; rw [hN2_eq]
    linarith only [hy_lt, hth_le_psi, hy_lt_M1]
  have hxb_le_yb : xN ^ b ≤ y ^ b := by
    dsimp only [xN]; rw [hN2_eq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_y hb_pos.le
  have hxN_up : xN - Chebyshev.theta xN ≤ C_fin * xN ^ (1 - β') := hth_upper N hN_ge_m0
  have h1_le_pow : 1 ≤ xN ^ (1 - β') :=
    Real.one_le_rpow (by linarith only [hxN_ge4]) (by linarith only [hβ'_half])
  have hxb_lt : xN ^ b < (C_fin + 1) * xN ^ (1 - β') := by
    linarith only [hxb_le_yb, hdiff_gt, hxN_up, h1_le_pow]
  have hxb_split : xN ^ b = xN ^ η_gap * xN ^ (1 - β') := by
    rw [← Real.rpow_add hxN_pos]; congr 1; linarith only [hη_gap]
  rw [hxb_split] at hxb_lt
  have hpow_1β_pos : 0 < xN ^ (1 - β') := Real.rpow_pos_of_pos hxN_pos _
  have hxN_η_lt : xN ^ η_gap < C_fin + 1 := by nlinarith only [hxb_lt, hpow_1β_pos]
  have hy1_le_xN : y - 1 ≤ xN := by dsimp only [xN]; rw [hN2_eq]; linarith only [hy_lt_M1]
  have hy1_pow_le : (y - 1) ^ η_gap ≤ xN ^ η_gap :=
    Real.rpow_le_rpow (by linarith only [hy_ge6]) hy1_le_xN hη_pos.le
  linarith only [hy_gt_C, hy1_pow_le, hxN_η_lt]

private theorem dyadic_octave_log_ratio_quad_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β' : ℝ} (_hβ'0 : 0 < β') (_hβ'_half : β' < 1 / 2)
    (c₀ : ℝ) {m : ℕ} (hm4 : 4 ≤ m)
    (hHm_lo : ∀ b : ℕ, m ≤ b →
      1 / 2 ≤ (smoothBornMass σ ((b + 2 : ℕ) : ℝ) + c₀) *
        ((1 - 2 * σ) * Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hMm_lo : ∀ b : ℕ, m ≤ b →
      1 / 2 ≤ bornMass σ b *
        ((1 - 2 * σ) * Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ) ^ (1 - 2 * σ)))
    (hstep_half : ∀ b : ℕ, m ≤ b →
      2 * (1 - 2 * σ) * (Real.log ((b + 2 : ℕ) : ℝ) / ((b + 2 : ℕ) : ℝ)) ≤ 1 / 2)
    (hlog2_xm : (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ (1 - β') ≤ 1) :
    (∀ n ∈ Finset.Ico m (2 * m + 2),
      0 ≤ 1 - bornMass σ n / bornMass σ (n + 1) ∧
      1 - bornMass σ n / bornMass σ (n + 1) ≤
        4 * (1 - 2 * σ) * Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ∧
    |Real.log (bornMass σ (2 * m + 2) / (smoothBornMass σ ((2 * m + 2 + 2 : ℕ) : ℝ) + c₀)) -
        Real.log (bornMass σ m / (smoothBornMass σ ((m + 2 : ℕ) : ℝ) + c₀))| ≤
      32 * (1 - 2 * σ) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ (-β') +
        |∑ n ∈ Finset.Ico m (2 * m + 2),
          ((1 - bornMass σ n / bornMass σ (n + 1)) -
            (1 - (smoothBornMass σ ((n + 2 : ℕ) : ℝ) + c₀) /
              (smoothBornMass σ ((n + 1 + 2 : ℕ) : ℝ) + c₀)))| := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
  let u_s : ℕ → ℝ := fun n => 1 - H n / H (n + 1)
  let r' : ℕ → ℝ := fun n => Real.log (bornMass σ n / H n)
  set K : ℕ := 2 * m + 2
  have hmK : m ≤ K := by omega
  set xm : ℝ := xseq m
  have hxm_ge6 : (6 : ℝ) ≤ xm := by dsimp only [xm, xseq]; exact_mod_cast (by omega : 6 ≤ m + 2)
  have hxm_pos : 0 < xm := by linarith only [hxm_ge6]
  have hlog_xm_ge1 : 1 ≤ Real.log xm := by
    have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxm_ge6)
    rwa [Real.log_exp] at h
  have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
    rw [Nat.card_Ico]; dsimp only [K, xm, xseq]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
  have hud_info : ∀ n ∈ Finset.Ico m K,
      0 ≤ u_d n ∧ u_d n ≤ 1 / 2 ∧ u_d n ≤ 4 * a * Real.log xm / xm := by
    intro n hn
    have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
    have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hud_nn_le : 0 ≤ u_d n ∧ u_d n ≤ ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
      dsimp only [u_d]
      by_cases hp : (n + 3).Prime
      · have hins : primes (n + 1) = insert (n + 3) (primes n) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : n + 3 ∉ primes n := fun hm' => (Nat.mem_primesBelow.mp hm').1.ne rfl
        have hsucc : bornMass σ (n + 1) = ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) + bornMass σ n := by
          rw [bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]
        have h1 : 1 - bornMass σ n / bornMass σ (n + 1) =
            ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
          have hm1_ne := (hbm_pos (n + 1)).ne'
          rw [hsucc] at hm1_ne ⊢; field_simp [hm1_ne]; ring
        rw [h1]; exact ⟨div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos (n + 1)).le, le_rfl⟩
      · have heq_pr : primes (n + 1) = primes n := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        have h1 : bornMass σ (n + 1) = bornMass σ n := by rw [bornMass, bornMass, heq_pr]
        rw [h1, div_self (hbm_pos n).ne', sub_self]
        exact ⟨le_rfl, div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos n).le⟩
    have hM_n1_lo : 1 / 2 ≤ bornMass σ (n + 1) * sc (n + 1) := hMm_lo (n + 1) (by omega)
    have hud_half_raw : 2 * a * (Real.log (xseq (n + 1)) / xseq (n + 1)) ≤ 1 / 2 :=
      hstep_half (n + 1) (by omega)
    set xn1 : ℝ := xseq (n + 1)
    have hxn1_eq : xn1 = ((n + 3 : ℕ) : ℝ) := rfl
    have hxn1_pos : 0 < xn1 := by rw [hxn1_eq]; positivity
    have hlog_xn1_pos : 0 < Real.log xn1 :=
      Real.log_pos (by rw [hxn1_eq]; exact_mod_cast (by omega : 1 < n + 3))
    have hsc1_pos : 0 < sc (n + 1) :=
      div_pos (mul_pos ha0 hlog_xn1_pos) (Real.rpow_pos_of_pos hxn1_pos a)
    have hM1_bound : xn1 ^ a / (2 * a * Real.log xn1) ≤ bornMass σ (n + 1) := by
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc1_pos).mpr hM_n1_lo)
      dsimp only [sc, xn1]
      field_simp [ha0.ne', hlog_xn1_pos.ne', (Real.rpow_pos_of_pos hxn1_pos a).ne']
    have hud_le_xn1 : u_d n ≤ 2 * a * (Real.log xn1 / xn1) := by
      calc u_d n ≤ xn1 ^ (-(2 * σ)) / bornMass σ (n + 1) := by rw [hxn1_eq]; exact hud_nn_le.2
        _ ≤ xn1 ^ (-(2 * σ)) / (xn1 ^ a / (2 * a * Real.log xn1)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hxn1_pos.le _)
              (div_pos (Real.rpow_pos_of_pos hxn1_pos a) (by positivity)) hM1_bound
        _ = 2 * a * (Real.log xn1 / xn1) := by
            have hxa_split : xn1 ^ a = xn1 ^ (-(2 * σ)) * xn1 := by
              rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hxn1_pos, Real.rpow_one]
            rw [hxa_split]
            have hrp_ne : xn1 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hxn1_pos _).ne'
            field_simp [hrp_ne, hlog_xn1_pos.ne', hxn1_pos.ne', ha0.ne']
    have hxn1_le_2xm : xn1 ≤ 2 * xm := by
      rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : n + 3 ≤ 2 * (m + 2))
    have hlog_xn1_le : Real.log xn1 ≤ 2 * Real.log xm := by
      have h1 := Real.log_le_log hxn1_pos hxn1_le_2xm
      rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      linarith only [h1, hlog2_le1, hlog_xm_ge1]
    have hud_xm : u_d n ≤ 4 * a * Real.log xm / xm := by
      calc u_d n ≤ (2 * a * Real.log xn1) / xn1 := by linarith only [hud_le_xn1,
            show 2 * a * (Real.log xn1 / xn1) = (2 * a * Real.log xn1) / xn1 by ring]
        _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_xn1_le (by positivity)) hxn1_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hxm_pos
                (by rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 3)))
        _ = 4 * a * Real.log xm / xm := by ring
    exact ⟨hud_nn_le.1, hud_le_xn1.trans hud_half_raw, hud_xm⟩
  have hus_info : ∀ n ∈ Finset.Ico m K,
      0 ≤ u_s n ∧ u_s n ≤ 1 / 2 ∧ u_s n ≤ 4 * a * Real.log xm / xm := by
    intro n hn
    have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
    set x0 : ℝ := xseq n
    set x1 : ℝ := xseq (n + 1)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0, xseq]; exact_mod_cast (by omega : 2 ≤ n + 2)
    have hx0_pos : 0 < x0 := by linarith only [hx0_2]
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1, xseq]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hlog0_pos : 0 < Real.log x0 := Real.log_pos (by linarith only [hx0_2])
    have hsc0_pos : 0 < sc n :=
      div_pos (mul_pos ha0 hlog0_pos) (Real.rpow_pos_of_pos hx0_pos a)
    have hH0_lo : 1 / 2 ≤ H n * sc n := hHm_lo n hn_m
    have hH0_bound : x0 ^ a / (2 * a * Real.log x0) ≤ H n := by
      refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc0_pos).mpr hH0_lo)
      dsimp only [sc, x0]
      field_simp [ha0.ne', hlog0_pos.ne', (Real.rpow_pos_of_pos hx0_pos a).ne']
    have hΔH_eq : H (n + 1) - H n = ∫ u in x0..x1, u ^ (-(2 * σ)) / Real.log u := by
      change (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) = _
      have hsub : (smoothBornMass σ x1 + c₀) - (smoothBornMass σ x0 + c₀) =
          smoothBornMass σ x1 - smoothBornMass σ x0 := by ring
      rw [hsub, smoothBornMass_sub_eq_integral_s2 hσ1 hx0_2 hx01]
    have hΔH_nn : 0 ≤ H (n + 1) - H n := by
      rw [hΔH_eq]
      exact intervalIntegral.integral_nonneg hx01 fun u hu =>
        div_nonneg (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
          (Real.log_pos (by linarith only [hx0_2, hu.1])).le
    have hΔH_le : H (n + 1) - H n ≤ x0 ^ (-(2 * σ)) / Real.log x0 := by
      rw [hΔH_eq]
      have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
        (ContinuousOn.div
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
          (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
            (by linarith only [hx0_2, hu.1] : u ≠ 0))
          fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
      have hm' := intervalIntegral.integral_mono_on hx01 hI_r
        (intervalIntegrable_const (c := x0 ^ (-(2 * σ)) / Real.log x0)) fun u hu =>
          (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hx0_pos hu.1 (by linarith only [hσ0]))
            (Real.log_pos (by linarith only [hx0_2, hu.1])).le).trans
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0_pos.le _) hlog0_pos
              (Real.log_le_log hx0_pos hu.1))
      simpa only [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq],
        one_smul] using hm'
    have hH1_ge_x0 : x0 ^ a / (2 * a * Real.log x0) ≤ H (n + 1) := by linarith only [hH0_bound, hΔH_nn]
    have hH1_pos : 0 < H (n + 1) :=
      lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0
    have hus_eq : u_s n = (H (n + 1) - H n) / H (n + 1) := by
      dsimp only [u_s]; field_simp [hH1_pos.ne']
    have hus_nn : 0 ≤ u_s n := by rw [hus_eq]; exact div_nonneg hΔH_nn hH1_pos.le
    have hlog0_ge1 : 1 ≤ Real.log x0 :=
      hlog_xm_ge1.trans (Real.log_le_log hxm_pos
        (by dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
    have hus_le_x0 : u_s n ≤ 2 * a * (Real.log x0 / x0) := by
      rw [hus_eq]
      calc (H (n + 1) - H n) / H (n + 1)
          ≤ (x0 ^ (-(2 * σ)) / Real.log x0) / (x0 ^ a / (2 * a * Real.log x0)) :=
            (div_le_div_of_nonneg_right hΔH_le hH1_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity)
                (div_pos (Real.rpow_pos_of_pos hx0_pos a) (by positivity)) hH1_ge_x0)
        _ = 2 * a * (1 / x0) := by
            have hxa_split : x0 ^ a = x0 ^ (-(2 * σ)) * x0 := by
              rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hx0_pos, Real.rpow_one]
            rw [hxa_split]
            have hrp_ne : x0 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hx0_pos _).ne'
            field_simp [hrp_ne, hlog0_pos.ne', hx0_pos.ne', ha0.ne']
        _ ≤ 2 * a * (Real.log x0 / x0) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog0_ge1 hx0_pos.le) (by positivity)
    have hus_half : u_s n ≤ 1 / 2 := hus_le_x0.trans (hstep_half n hn_m)
    have hx0_le_2xm : x0 ≤ 2 * xm := by
      dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : n + 2 ≤ 2 * (m + 2))
    have hlog_x0_le : Real.log x0 ≤ 2 * Real.log xm := by
      have h1 := Real.log_le_log hx0_pos hx0_le_2xm
      rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      linarith only [h1, hlog2_le1, hlog_xm_ge1]
    have hus_xm : u_s n ≤ 4 * a * Real.log xm / xm := by
      calc u_s n ≤ (2 * a * Real.log x0) / x0 := by linarith only [hus_le_x0,
            show 2 * a * (Real.log x0 / x0) = (2 * a * Real.log x0) / x0 by ring]
        _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog_x0_le (by positivity)) hx0_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hxm_pos
                (by dsimp only [x0, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
        _ = 4 * a * Real.log xm / xm := by ring
    exact ⟨hus_nn, hus_half, hus_xm⟩
  have hquad_bound : ∀ u_fn : ℕ → ℝ,
      (∀ n ∈ Finset.Ico m K, 0 ≤ u_fn n ∧ u_fn n ≤ 1 / 2 ∧ u_fn n ≤ 4 * a * Real.log xm / xm) →
      |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_fn n) - u_fn n)| ≤ 16 * a ^ 2 * xm ^ (-β') := by
    intro u_fn hu_fn
    have hterm : ∀ n ∈ Finset.Ico m K,
        |-Real.log (1 - u_fn n) - u_fn n| ≤ 16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 := by
      intro n hn
      obtain ⟨hu0, hu_half, hu_xm⟩ := hu_fn n hn
      calc |-Real.log (1 - u_fn n) - u_fn n|
          ≤ (u_fn n) ^ 2 := neg_log_one_sub_sub_le_sq_s2 hu0 hu_half
        _ ≤ (4 * a * Real.log xm / xm) ^ 2 := pow_le_pow_left₀ hu0 hu_xm 2
        _ = 16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 := by ring
    have hsum1 : |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_fn n) - u_fn n)| ≤
        16 * a ^ 2 * (Real.log xm) ^ 2 / xm := by
      calc |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_fn n) - u_fn n)|
          ≤ ∑ n ∈ Finset.Ico m K, |-Real.log (1 - u_fn n) - u_fn n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, (16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) := Finset.sum_le_sum hterm
        _ = xm * (16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
        _ = 16 * a ^ 2 * (Real.log xm) ^ 2 / xm := by field_simp [hxm_pos.ne']
    have hlg2 : (Real.log xm) ^ 2 ≤ xm ^ (1 - β') :=
      (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog2_xm
    have hpow_split : xm = xm ^ (1 - β') * xm ^ β' := by
      rw [← Real.rpow_add hxm_pos, show 1 - β' + β' = 1 by ring, Real.rpow_one]
    calc |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_fn n) - u_fn n)|
        ≤ 16 * a ^ 2 * xm ^ (1 - β') / (xm ^ (1 - β') * xm ^ β') := by
          refine hsum1.trans ?_; rw [← hpow_split]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlg2 (by positivity)) hxm_pos.le
      _ = 16 * a ^ 2 * xm ^ (-β') := by
          rw [Real.rpow_neg hxm_pos.le]
          field_simp [(Real.rpow_pos_of_pos hxm_pos (1 - β')).ne',
            (Real.rpow_pos_of_pos hxm_pos β').ne']
  have hquad_d := hquad_bound u_d hud_info
  have hquad_s := hquad_bound u_s hus_info
  have htel_log : ∀ f_pos : ℕ → ℝ, (∀ k : ℕ, m ≤ k → 0 < f_pos k) →
      Real.log (f_pos K / f_pos m) =
        ∑ n ∈ Finset.Ico m K, (-Real.log (1 - (1 - f_pos n / f_pos (n + 1)))) := by
    intro f_pos hf_pos
    have htel : ∀ k : ℕ, m ≤ k →
        Real.log (f_pos k) - Real.log (f_pos m) =
          ∑ n ∈ Finset.Ico m k, (Real.log (f_pos (n + 1)) - Real.log (f_pos n)) := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih =>
        have hmd : m ≤ m + d := by omega
        rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ← ih hmd]; ring
    rw [Real.log_div (hf_pos K hmK).ne' (hf_pos m le_rfl).ne', htel K hmK]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_m := (Finset.mem_Ico.mp hn).1
    rw [show 1 - (1 - f_pos n / f_pos (n + 1)) = f_pos n / f_pos (n + 1) by ring,
      Real.log_div (hf_pos n hn_m).ne' (hf_pos (n + 1) (by omega)).ne']
    ring
  have hbm_pos : ∀ k : ℕ, m ≤ k → 0 < bornMass σ k := fun k _ => by
    apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
  have hH_pos : ∀ k : ℕ, m ≤ k → 0 < H k := fun k hk => by
    have hlo : 1 / 2 ≤ H k * sc k := hHm_lo k hk
    have hxk_pos : 0 < xseq k := by dsimp only [xseq]; positivity
    have hlg_pos : 0 < Real.log (xseq k) :=
      Real.log_pos (by dsimp only [xseq]; exact_mod_cast (by omega : 1 < k + 2))
    have hsc_pos : 0 < sc k := div_pos (mul_pos ha0 hlg_pos) (Real.rpow_pos_of_pos hxk_pos a)
    exact lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hlo)
  have hr'_eq : r' K - r' m =
      (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)) -
        (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_s n) - u_s n)) +
        ∑ n ∈ Finset.Ico m K, (u_d n - u_s n) := by
    dsimp only [r']
    rw [Real.log_div (hbm_pos K hmK).ne' (hH_pos K hmK).ne',
      Real.log_div (hbm_pos m le_rfl).ne' (hH_pos m le_rfl).ne']
    have hb_tel := htel_log (bornMass σ) hbm_pos
    have hs_tel := htel_log H hH_pos
    rw [Real.log_div (hbm_pos K hmK).ne' (hbm_pos m le_rfl).ne'] at hb_tel
    rw [Real.log_div (hH_pos K hmK).ne' (hH_pos m le_rfl).ne'] at hs_tel
    have hcomb : (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)) -
        (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_s n) - u_s n)) +
        ∑ n ∈ Finset.Ico m K, (u_d n - u_s n) =
        (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n))) -
          ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_s n)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcomb]; dsimp only [u_d, u_s]; linarith only [hb_tel, hs_tel]
  refine ⟨fun n hn => ⟨(hud_info n hn).1, (hud_info n hn).2.2⟩, ?_⟩
  change |r' K - r' m| ≤ 32 * a ^ 2 * xm ^ (-β') + |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)|
  rw [hr'_eq]
  set Q_d : ℝ := ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)
  set Q_s : ℝ := ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_s n) - u_s n)
  set S_lin : ℝ := ∑ n ∈ Finset.Ico m K, (u_d n - u_s n)
  have ht1 := abs_add_le (Q_d - Q_s) S_lin
  have ht2 : |Q_d - Q_s| ≤ |Q_d| + |Q_s| := by
    rw [sub_eq_add_neg]; exact (abs_add_le Q_d (-Q_s)).trans_eq (by rw [abs_neg])
  linarith only [ht1, ht2, hquad_d, hquad_s,
    show 16 * a ^ 2 * xm ^ (-β') + 16 * a ^ 2 * xm ^ (-β') = 32 * a ^ 2 * xm ^ (-β') by ring]

/-- **Bounded-clock `L¹([t₁, t₂])` extraction theorem:** if `BoundedClockL1WidthReading σ t₁ t₂ k₀ β`
holds on any compact clock interval `[t₁, t₂] ⊂ ℝ \ {0}` (`t₁ < t₂`, `0 ∉ [t₁, t₂]`) with `0 < σ < 1 / 2`,
`k₀ ≠ 0`, and `β ∈ [0, 1 / 2)`, then `_root_.RHTower.zeroReSup ≤ 1 / 2 + β`. -/
theorem zeroReSup_le_one_sub_of_boundedClockL1
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) {β : ℝ} (_hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hL1 : BoundedClockL1WidthReading σ t₁ t₂ k₀ β) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
  by_contra hgt_sup
  replace hgt_sup : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt_sup
  set α₀ : ℝ := 1 / 2 - β with hα₀_def
  have hα₀_pos : 0 < α₀ := by linarith only [hα₀_def, hβ_half]
  set β' : ℝ := max (α₀ / 4) (1 - ((1 - α₀) + _root_.RHTower.zeroReSup) / 2) with hβ'_def
  have hβ'0 : 0 < β' := lt_of_lt_of_le (by linarith only [hα₀_pos]) (le_max_left _ _)
  have hβ'_lt_α₀ : β' < α₀ :=
    max_lt (by linarith only [hα₀_pos]) (by linarith only [hgt_sup, hα₀_def])
  set α : ℝ := (β' + α₀) / 2 with hα_def
  have hβα : β' < α := by linarith only [hα_def, hβ'_lt_α₀]
  have hα_lt_α₀ : α < α₀ := by linarith only [hα_def, hβ'_lt_α₀]
  have hα0 : 0 < α := lt_trans hβ'0 hβα
  have hα_half : α < 1 / 2 := by linarith only [hα_lt_α₀, hα₀_def, _hβ0]
  have hβ'_half : β' < 1 / 2 := lt_trans hβα hα_half
  have h1β'_lt_sup : 1 - β' < _root_.RHTower.zeroReSup := by
    have hm : 1 - ((1 - α₀) + _root_.RHTower.zeroReSup) / 2 ≤ β' := le_max_right _ _
    linarith only [hm, hgt_sup, hα₀_def]
  obtain ⟨c₁, c₀, B, C, _hB0, hC0, hc₁B, hint_E, hbnd_E⟩ := hL1 α hα0 hα_lt_α₀
  obtain ⟨_, ht_max_pos, ht_bounds⟩ := clock_window_abs_bounds ht h0
  set t_max : ℝ := max |t₁| |t₂|
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hk₀_abs_pos : (0 : ℝ) < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set ω_max : ℝ := |(k₀ : ℝ)| * t_max
  have hω_max_pos : 0 < ω_max := mul_pos hk₀_abs_pos ht_max_pos
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun n => a * Real.log (xseq n) / (xseq n) ^ a
  let H : ℕ → ℝ := fun n => smoothBornMass σ (xseq n) + c₀
  let F : ℝ → ℕ → ℂ := fun t n => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ n
  let E : ℝ → ℕ → ℂ := fun t n => bornCoefficient σ t k₀ n - F t n
  have hIE_bound : ∀ n : ℕ,
      (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, ‖E t n‖) ≤ C * (xseq n) ^ (-α) := by
    intro n
    have hxn_pos : 0 < xseq n := by dsimp only [xseq]; positivity
    have hm := mul_le_mul_of_nonneg_left (hbnd_E n) (Real.rpow_nonneg hxn_pos.le (-α))
    have h1 : (xseq n) ^ (-α) *
        ((xseq n) ^ α * ((1 / (t₂ - t₁)) * ∫ t in t₁..t₂, ‖E t n‖)) =
        (1 / (t₂ - t₁)) * ∫ t in t₁..t₂, ‖E t n‖ := by
      rw [← mul_assoc, ← Real.rpow_add hxn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h1, mul_comm ((xseq n) ^ (-α)) C] at hm
    exact hm
  obtain ⟨δ, hδ_pos, hF_unif_ev⟩ :=
    boundedClock_renormSmooth_unif_lt_one hσ0 hσ1 ht h0 hk₀ c₁ c₀ B hc₁B
  have hH_asymp : Tendsto (fun n : ℕ => H n * sc n) atTop (𝓝 1) :=
    (smoothBornMass_add_const_asymptotic_s2 c₀ hσ0 hσ1).comp hx_top
  have hM_asymp : Tendsto (fun n : ℕ => bornMass σ n * sc n) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq, sc]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes n, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes n, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hev_base : ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ H n * sc n ∧
      H n * sc n ≤ 2 ∧
      1 / 2 ≤ bornMass σ n * sc n ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖F t n‖ ≤ 1 - δ) ∧
      2 * a * (Real.log (xseq n) / xseq n) ≤ 1 / 2 ∧
      (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β') ≤ 1 ∧
      Real.log (xseq n) / (xseq n) ^ (α - β') ≤ 1 := by
    have h1_sub_β' : 0 < 1 - β' := by linarith only [hβ'_half]
    have hl1 : Tendsto (fun n : ℕ => 2 * a * (Real.log (xseq n) / xseq n)) atTop (𝓝 0) := by
      have h0' := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := zero_lt_one)).comp hx_top).const_mul (2 * a)
      rw [mul_zero] at h0'
      exact h0'.congr fun n => by dsimp only [Function.comp_apply]; rw [Real.rpow_one]
    have hl2 : Tendsto (fun n : ℕ => (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β')) atTop (𝓝 0) := by
      have hhalf : 0 < (1 - β') / 2 := half_pos h1_sub_β'
      have h0' := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := hhalf)).comp hx_top).pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at h0'
      refine h0'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((xseq n) ^ ((1 - β') / 2)) 2,
        ← Real.rpow_mul (by dsimp only [xseq]; positivity : 0 ≤ xseq n),
        show (1 - β') / 2 * (2 : ℕ) = 1 - β' by push_cast; ring]
    have hl3 : Tendsto (fun n : ℕ => Real.log (xseq n) / (xseq n) ^ (α - β')) atTop (𝓝 0) :=
      (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := sub_pos.mpr hβα)).comp hx_top
    filter_upwards [
      hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hM_asymp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hF_unif_ev,
      hl1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hl2.eventually (Iic_mem_nhds zero_lt_one),
      hl3.eventually (Iic_mem_nhds zero_lt_one)] with n h1 h2 h3 h4 h5 h6
    exact ⟨h1.1, h1.2, h2, h3, h4, h5, h6⟩
  rw [Filter.eventually_atTop] at hev_base
  obtain ⟨N_b, hN_b⟩ := hev_base
  set M₁ : ℕ := max 4 N_b
  let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
  let u_s : ℕ → ℝ := fun n => 1 - H n / H (n + 1)
  let r' : ℕ → ℝ := fun n => Real.log (bornMass σ n / H n)
  let g : ℝ → ℕ → ℂ := fun t n => ((phase t (n + 3) : ℂ) ^ (-k₀) - F t n)⁻¹
  set L_step : ℝ := 4 * a
  set C_g : ℝ := (ω_max + L_step) / δ ^ 2
  set C_rot : ℝ := 2 * a * ω_max / δ
  have hC_g_pos : 0 < C_g := by dsimp only [C_g, L_step]; positivity
  have hC_rot_pos : 0 < C_rot := by dsimp only [C_rot]; positivity
  have hF_and_g_bounds : ∀ n : ℕ, M₁ ≤ n → ∀ t ∈ Set.Icc t₁ t₂,
      ‖g t n‖ ≤ 1 / δ ∧
      ‖g t (n + 1) - g t n‖ ≤ C_g / xseq n ∧
      ‖seqStepExtraction t k₀ (F t) n - (u_s n : ℂ)‖ ≤ C_rot / (xseq n) ^ 2 := by
    intro n hn t ht_mem
    have hn4 : 4 ≤ n := le_trans (le_max_left 4 N_b) hn
    have hn_Nb : N_b ≤ n := le_trans (le_max_right 4 N_b) hn
    obtain ⟨_, ht_hi, _⟩ := ht_bounds t ht_mem
    have hω_hi : |(k₀ : ℝ) * t| ≤ ω_max := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht_hi (abs_nonneg _)
    exact boundedClock_renorm_step_bounds hσ0 hσ1 k₀ (c₁ t) c₀ hω_max_pos hδ_pos hn4 hω_hi
      (hN_b n hn_Nb).1 (hN_b (n + 1) (by omega)).1
      ((hN_b n hn_Nb).2.2.2.1 t ht_mem) ((hN_b (n + 1) (by omega)).2.2.2.1 t ht_mem)
  set C_oct : ℝ := 32 * a ^ 2 + 4 * a * C / δ + 2 * C / δ + C * C_g + C_rot
  have hC_oct_pos : 0 < C_oct := by dsimp only [C_oct]; positivity
  have hoct : ∀ m : ℕ, M₁ ≤ m →
      |r' (2 * m + 2) - r' m| ≤ C_oct * (xseq m) ^ (-β') := by
    intro m hm
    have hm4 : 4 ≤ m := le_trans (le_max_left 4 N_b) hm
    have hm_Nb : N_b ≤ m := le_trans (le_max_right 4 N_b) hm
    set K : ℕ := 2 * m + 2
    have hmK : m ≤ K := by omega
    set xm : ℝ := xseq m
    have hxm_ge6 : (6 : ℝ) ≤ xm := by dsimp only [xm, xseq]; exact_mod_cast (by omega : 6 ≤ m + 2)
    have hxm_pos : 0 < xm := by linarith only [hxm_ge6]
    have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
      rw [Nat.card_Ico]; dsimp only [K, xm, xseq]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
    obtain ⟨_, _, _, _, _, hlog2_xm, hlog_αβ_xm⟩ := hN_b m hm_Nb
    obtain ⟨hud_xm_info, hr'_quad⟩ := dyadic_octave_log_ratio_quad_bound hσ0 hσ1 hβ'0 hβ'_half c₀ hm4
      (fun b hb => (hN_b b (le_trans hm_Nb hb)).1)
      (fun b hb => (hN_b b (le_trans hm_Nb hb)).2.2.1)
      (fun b hb => (hN_b b (le_trans hm_Nb hb)).2.2.2.2.1)
      hlog2_xm
    set D_lin : ℝ := |∑ n ∈ Finset.Ico m K, (u_d n - u_s n)|
    let rhs_fn : ℝ → ℝ := fun t =>
      (1 / δ) * ‖E t K‖ + (1 / δ) * ‖E t m‖ +
        (∑ n ∈ Finset.Ico m K, (C_g / xm) * ‖E t (n + 1)‖) +
        (∑ n ∈ Finset.Ico m K, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) +
        C_rot * xm ^ (-β')
    have hpt_t : ∀ t ∈ Set.Icc t₁ t₂, D_lin ≤ rhs_fn t := by
      intro t ht_mem
      have hdecomp_t : ∀ n ∈ Finset.Ico m K,
          (u_d n : ℂ) - seqStepExtraction t k₀ (F t) n =
            (E t (n + 1) - E t n) * g t n + (u_d n : ℂ) * E t n * g t n := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        have hFn : ‖F t n‖ ≤ 1 - δ := (hN_b n (le_trans hm_Nb hn_m)).2.2.2.1 t ht_mem
        set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
        have hz3 : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
        have hden_F : z₃ - F t n ≠ 0 := fun h => by
          have hge := norm_sub_norm_le z₃ (F t n); rw [h, norm_zero, hz3] at hge
          linarith only [hge, hFn, hδ_pos]
        have hB_lin := bornCoefficient_step_linear_eq σ t k₀ n
        dsimp only [u_d] at *
        dsimp only [seqStepExtraction, E, g]
        set B₀ : ℂ := bornCoefficient σ t k₀ n
        set B₁ : ℂ := bornCoefficient σ t k₀ (n + 1)
        set F₀ : ℂ := F t n
        set F₁ : ℂ := F t (n + 1)
        set u_c : ℂ := ((1 - bornMass σ n / bornMass σ (n + 1) : ℝ) : ℂ)
        change u_c - (F₁ - F₀) / (z₃ - F₀) =
          ((B₁ - F₁) - (B₀ - F₀)) * (z₃ - F₀)⁻¹ + u_c * (B₀ - F₀) * (z₃ - F₀)⁻¹
        have hB_sub : B₁ - B₀ = u_c * (z₃ - B₀) := hB_lin
        field_simp [hden_F]
        linear_combination -hB_sub
      have hsbp_t : ‖∑ n ∈ Finset.Ico m K, (E t (n + 1) - E t n) * g t n‖ ≤
          (1 / δ) * ‖E t K‖ + (1 / δ) * ‖E t m‖ +
            ∑ n ∈ Finset.Ico m K, (C_g / xm) * ‖E t (n + 1)‖ := by
        rw [sum_Ico_diff_mul_eq_s2 (E t) (g t) hmK]
        have hgK : ‖E t K * g t K‖ ≤ (1 / δ) * ‖E t K‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hF_and_g_bounds K (le_trans hm hmK) t ht_mem).1 (norm_nonneg _)
        have hgm : ‖E t m * g t m‖ ≤ (1 / δ) * ‖E t m‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hF_and_g_bounds m hm t ht_mem).1 (norm_nonneg _)
        have hsum_gd : ‖∑ n ∈ Finset.Ico m K, E t (n + 1) * (g t (n + 1) - g t n)‖ ≤
            ∑ n ∈ Finset.Ico m K, (C_g / xm) * ‖E t (n + 1)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          rw [norm_mul, mul_comm]
          have hgd_xm : ‖g t (n + 1) - g t n‖ ≤ C_g / xm :=
            (hF_and_g_bounds n (le_trans hm hn_m) t ht_mem).2.1.trans
              (div_le_div_of_nonneg_left hC_g_pos.le hxm_pos
                (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
          exact mul_le_mul_of_nonneg_right hgd_xm (norm_nonneg _)
        have ht1 := norm_sub_le (E t K * g t K - E t m * g t m)
          (∑ n ∈ Finset.Ico m K, E t (n + 1) * (g t (n + 1) - g t n))
        have ht2 := norm_sub_le (E t K * g t K) (E t m * g t m)
        linarith only [ht1, ht2, hgK, hgm, hsum_gd]
      have hcross_t : ‖∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E t n * g t n‖ ≤
          ∑ n ∈ Finset.Ico m K, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        obtain ⟨hud0, hud_xm⟩ := hud_xm_info n hn
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hud0]
        calc u_d n * ‖E t n‖ * ‖g t n‖
            ≤ (4 * a * Real.log xm / xm) * ‖E t n‖ * (1 / δ) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right hud_xm (norm_nonneg _))
                (hF_and_g_bounds n (le_trans hm hn_m) t ht_mem).1 (norm_nonneg _) (by positivity)
          _ = (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖ := by ring
      have hrot_t : |∑ n ∈ Finset.Ico m K, ((seqStepExtraction t k₀ (F t) n).re - u_s n)| ≤
          C_rot * xm ^ (-β') := by
        have hterm : ∀ n ∈ Finset.Ico m K,
            |(seqStepExtraction t k₀ (F t) n).re - u_s n| ≤ C_rot / xm ^ 2 := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          have hb := (hF_and_g_bounds n (le_trans hm hn_m) t ht_mem).2.2
          have hre_b : |(seqStepExtraction t k₀ (F t) n).re - u_s n| ≤
              ‖seqStepExtraction t k₀ (F t) n - (u_s n : ℂ)‖ := by
            simpa only [Complex.sub_re, Complex.ofReal_re] using
              Complex.abs_re_le_norm (seqStepExtraction t k₀ (F t) n - (u_s n : ℂ))
          exact hre_b.trans (hb.trans (div_le_div_of_nonneg_left hC_rot_pos.le (pow_pos hxm_pos 2)
            (pow_le_pow_left₀ hxm_pos.le
              (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)) 2)))
        have hsum1 : |∑ n ∈ Finset.Ico m K, ((seqStepExtraction t k₀ (F t) n).re - u_s n)| ≤
            C_rot * xm ^ (-1 : ℝ) := by
          calc |∑ n ∈ Finset.Ico m K, ((seqStepExtraction t k₀ (F t) n).re - u_s n)|
              ≤ ∑ n ∈ Finset.Ico m K, |(seqStepExtraction t k₀ (F t) n).re - u_s n| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Finset.Ico m K, (C_rot / xm ^ 2) := Finset.sum_le_sum hterm
            _ = xm * (C_rot / xm ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
            _ = C_rot * xm ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp [hxm_pos.ne']
        exact hsum1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_ge6]) (by linarith only [hβ'_half]))
          hC_rot_pos.le)
      have hsplit_sum : (∑ n ∈ Finset.Ico m K, (u_d n - u_s n)) =
          (∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - seqStepExtraction t k₀ (F t) n)).re +
            ∑ n ∈ Finset.Ico m K, ((seqStepExtraction t k₀ (F t) n).re - u_s n) := by
        rw [Complex.re_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by simp
      have hre_1 : |(∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - seqStepExtraction t k₀ (F t) n)).re| ≤
          (1 / δ) * ‖E t K‖ + (1 / δ) * ‖E t m‖ +
            (∑ n ∈ Finset.Ico m K, (C_g / xm) * ‖E t (n + 1)‖) +
            (∑ n ∈ Finset.Ico m K, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) := by
        rw [Finset.sum_congr rfl hdecomp_t, Finset.sum_add_distrib]
        have hr := Complex.abs_re_le_norm
          ((∑ n ∈ Finset.Ico m K, (E t (n + 1) - E t n) * g t n) +
            ∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E t n * g t n)
        have htri := norm_add_le
          (∑ n ∈ Finset.Ico m K, (E t (n + 1) - E t n) * g t n)
          (∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E t n * g t n)
        linarith only [hr, htri, hsbp_t, hcross_t]
      dsimp only [D_lin, rhs_fn]
      rw [hsplit_sum]
      have htri_abs := abs_add_le
        ((∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - seqStepExtraction t k₀ (F t) n)).re)
        (∑ n ∈ Finset.Ico m K, ((seqStepExtraction t k₀ (F t) n).re - u_s n))
      linarith only [htri_abs, hre_1, hrot_t]
    have hint_finsetSum : ∀ (g_int : ℕ → ℝ → ℝ),
        (∀ n ∈ Finset.Ico m K, IntervalIntegrable (g_int n) volume t₁ t₂) →
        IntervalIntegrable (fun t : ℝ => ∑ n ∈ Finset.Ico m K, g_int n t) volume t₁ t₂ := by
      intro g_int hg_int
      refine Finset.induction_on (Finset.Ico m K)
        (by intro _; simpa only [Finset.sum_empty] using (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))))
        ?_ hg_int
      intro k s hk ih hg_s
      have h1 := hg_s k (Finset.mem_insert_self k s)
      have h2 := ih fun n hn => hg_s n (Finset.mem_insert_of_mem hn)
      simpa only [Finset.sum_insert hk] using h1.add h2
    have hint_s1 : IntervalIntegrable
        (fun t : ℝ => ∑ n ∈ Finset.Ico m K, (C_g / xm) * ‖E t (n + 1)‖) volume t₁ t₂ :=
      hint_finsetSum (fun n t => (C_g / xm) * ‖E t (n + 1)‖) fun n _ => (hint_E (n + 1)).const_mul (C_g / xm)
    have hint_s2 : IntervalIntegrable
        (fun t : ℝ => ∑ n ∈ Finset.Ico m K, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) volume t₁ t₂ :=
      hint_finsetSum (fun n t => (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) fun n _ =>
        (hint_E n).const_mul (4 * a * Real.log xm / (δ * xm))
    have hint_rhs : IntervalIntegrable rhs_fn volume t₁ t₂ :=
      (((((hint_E K).const_mul (1 / δ)).add ((hint_E m).const_mul (1 / δ))).add hint_s1).add hint_s2).add
        intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hint_rhs hpt_t
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have havg_le := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hdt_pos.le)
    rw [show (1 / (t₂ - t₁)) * ((t₂ - t₁) * D_lin) = D_lin by field_simp [hdt_pos.ne']] at havg_le
    have hrhs_int : (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, rhs_fn t) ≤
        (4 * a * C / δ + 2 * C / δ + C * C_g + C_rot) * xm ^ (-β') := by
      dsimp only [rhs_fn]
      rw [intervalIntegral.integral_add
            ((((hint_E K).const_mul _).add ((hint_E m).const_mul _)).add hint_s1 |>.add hint_s2)
            intervalIntegrable_const,
        intervalIntegral.integral_add
            (((hint_E K).const_mul _).add ((hint_E m).const_mul _) |>.add hint_s1) hint_s2,
        intervalIntegral.integral_add
            (((hint_E K).const_mul _).add ((hint_E m).const_mul _)) hint_s1,
        intervalIntegral.integral_add ((hint_E K).const_mul _) ((hint_E m).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum fun n _ => (hint_E (n + 1)).const_mul _,
        intervalIntegral.integral_finsetSum fun n _ => (hint_E n).const_mul _,
        intervalIntegral.integral_const, smul_eq_mul]
      have hxm_β_le : xm ^ (-α) ≤ xm ^ (-β') :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_ge6]) (by linarith only [hβα])
      have hIK : (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, ‖E t K‖) ≤ C * xm ^ (-β') :=
        (hIE_bound K).trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_nonpos hxm_pos
            (by dsimp only [K, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ 2 * m + 2 + 2))
            (by linarith only [hα0])).trans hxm_β_le) hC0.le)
      have hIm : (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, ‖E t m‖) ≤ C * xm ^ (-β') :=
        (hIE_bound m).trans (mul_le_mul_of_nonneg_left hxm_β_le hC0.le)
      have hIs1 : (1 / (t₂ - t₁)) *
          (∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (C_g / xm) * ‖E t (n + 1)‖) ≤
          C * C_g * xm ^ (-β') := by
        rw [Finset.mul_sum]
        have hterm : ∀ n ∈ Finset.Ico m K,
            (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, (C_g / xm) * ‖E t (n + 1)‖) ≤
              (C_g / xm) * (C * xm ^ (-β')) := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (t₂ - t₁)), mul_assoc]
          have hp1 : (xseq (n + 1)) ^ (-α) ≤ xm ^ (-β') :=
            (Real.rpow_le_rpow_of_nonpos hxm_pos
              (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 1 + 2))
              (by linarith only [hα0])).trans hxm_β_le
          exact mul_le_mul_of_nonneg_left
            ((hIE_bound (n + 1)).trans (mul_le_mul_of_nonneg_left hp1 hC0.le)) (by positivity)
        calc ∑ n ∈ Finset.Ico m K, (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, (C_g / xm) * ‖E t (n + 1)‖)
            ≤ ∑ _n ∈ Finset.Ico m K, ((C_g / xm) * (C * xm ^ (-β'))) := Finset.sum_le_sum hterm
          _ = C * C_g * xm ^ (-β') := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]; field_simp [hxm_pos.ne']
      have hIs2 : (1 / (t₂ - t₁)) *
          (∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) ≤
          (4 * a * C / δ) * xm ^ (-β') := by
        rw [Finset.mul_sum]
        have hterm : ∀ n ∈ Finset.Ico m K,
            (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖) ≤
              (4 * a * Real.log xm / (δ * xm)) * (C * xm ^ (-α)) := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (t₂ - t₁)), mul_assoc]
          have hp0 : (xseq n) ^ (-α) ≤ xm ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hxm_pos
              (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2))
              (by linarith only [hα0])
          exact mul_le_mul_of_nonneg_left
            ((hIE_bound n).trans (mul_le_mul_of_nonneg_left hp0 hC0.le)) (by positivity)
        have hlog_le : Real.log xm ≤ xm ^ (α - β') :=
          (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog_αβ_xm
        calc ∑ n ∈ Finset.Ico m K,
              (1 / (t₂ - t₁)) * (∫ t in t₁..t₂, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖)
            ≤ ∑ _n ∈ Finset.Ico m K, ((4 * a * Real.log xm / (δ * xm)) * (C * xm ^ (-α))) :=
              Finset.sum_le_sum hterm
          _ = (4 * a * C / δ) * Real.log xm * xm ^ (-α) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]; field_simp [hxm_pos.ne', hδ_pos.ne']
          _ ≤ (4 * a * C / δ) * xm ^ (α - β') * xm ^ (-α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
                (Real.rpow_nonneg hxm_pos.le _)
          _ = (4 * a * C / δ) * xm ^ (-β') := by
              rw [mul_assoc, ← Real.rpow_add hxm_pos, show α - β' + -α = -β' by ring]
      set IK_v : ℝ := ∫ t in t₁..t₂, ‖E t K‖
      set Im_v : ℝ := ∫ t in t₁..t₂, ‖E t m‖
      set IS1_v : ℝ := ∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (C_g / xm) * ‖E t (n + 1)‖
      set IS2_v : ℝ := ∑ n ∈ Finset.Ico m K, ∫ t in t₁..t₂, (4 * a * Real.log xm / (δ * xm)) * ‖E t n‖
      have hexp_dist : (1 / (t₂ - t₁)) *
          ((1 / δ * IK_v) + (1 / δ * Im_v) + IS1_v + IS2_v +
            (t₂ - t₁) * (C_rot * xm ^ (-β'))) =
          (1 / δ) * ((1 / (t₂ - t₁)) * IK_v) +
            (1 / δ) * ((1 / (t₂ - t₁)) * Im_v) +
            (1 / (t₂ - t₁)) * IS1_v +
            (1 / (t₂ - t₁)) * IS2_v +
            C_rot * xm ^ (-β') := by
        have hdt_inv : (1 / (t₂ - t₁)) * (t₂ - t₁) = 1 := one_div_mul_cancel hdt_pos.ne'
        linear_combination (C_rot * xm ^ (-β')) * hdt_inv
      rw [hexp_dist]
      have hmK_d := mul_le_mul_of_nonneg_left hIK (by positivity : 0 ≤ 1 / δ)
      have hmm_d := mul_le_mul_of_nonneg_left hIm (by positivity : 0 ≤ 1 / δ)
      linarith only [hmK_d, hmm_d, hIs1, hIs2,
        show (1 / δ) * (C * xm ^ (-β')) + (1 / δ) * (C * xm ^ (-β')) +
            C * C_g * xm ^ (-β') + (4 * a * C / δ) * xm ^ (-β') + C_rot * xm ^ (-β') =
          (4 * a * C / δ + 2 * C / δ + C * C_g + C_rot) * xm ^ (-β') by ring]
    have hD_lin_le : D_lin ≤ (4 * a * C / δ + 2 * C / δ + C * C_g + C_rot) * xm ^ (-β') :=
      havg_le.trans hrhs_int
    change |r' K - r' m| ≤ C_oct * xm ^ (-β')
    have hr'_q : |r' K - r' m| ≤ 32 * a ^ 2 * xm ^ (-β') + D_lin := hr'_quad
    dsimp only [C_oct]
    linarith only [hr'_q, hD_lin_le,
      show 32 * a ^ 2 * xm ^ (-β') +
          (4 * a * C / δ + 2 * C / δ + C * C_g + C_rot) * xm ^ (-β') =
        (32 * a ^ 2 + 4 * a * C / δ + 2 * C / δ + C * C_g + C_rot) * xm ^ (-β') by ring]
  have hsup_le := dyadic_octave_sum_to_zeroReSup_le hσ0 hσ1 hβ'0 hβ'_half c₀ hC_oct_pos hoct
  linarith only [hsup_le, h1β'_lt_sup]

private theorem continuous_smoothPrimeSum_line {σ : ℝ} (hσ1 : σ < 1 / 2) (k₀ : ℤ)
    {x : ℝ} (hx2 : 2 ≤ x) :
    Continuous (fun t : ℝ =>
      smoothPrimeSum (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) x) := by
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  have hs_cont : Continuous s_fn := by fun_prop
  have hs_ne1 : ∀ t : ℝ, s_fn t ≠ 1 := fun t h => by
    have hr := congrArg Complex.re h
    simp [s_fn] at hr
    linarith only [hr, hσ1]
  have hfun : (fun t : ℝ => smoothPrimeSum (s_fn t) x) =
      fun t : ℝ =>
        Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ) +
          ∫ u in (2 : ℝ)..x,
            Complex.exp ((Real.log (max 2 u) : ℂ) * (-s_fn t)) / (Real.log (max 2 u) : ℂ) := by
    ext t
    rw [smoothPrimeSum_eq_two_add_integral (hs_ne1 t) hx2,
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [max_eq_right hu.1, Complex.cpow_def_of_ne_zero hu_ne, Complex.ofReal_log hu_pos.le]
  rw [hfun]
  have hc1 : Continuous (fun t : ℝ =>
      Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) := by fun_prop
  let G : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp ((Real.log (max 2 u) : ℂ) * (-s_fn t)) / (Real.log (max 2 u) : ℂ)
  have hG_cont : Continuous (Function.uncurry G) := by
    have hmax_ne : ∀ p : ℝ × ℝ, max (2 : ℝ) p.2 ≠ 0 := fun p => by
      have : (2 : ℝ) ≤ max 2 p.2 := le_max_left 2 p.2; linarith only [this]
    have hlog_ne : ∀ p : ℝ × ℝ, (Real.log (max 2 p.2) : ℂ) ≠ 0 := fun p =>
      Complex.ofReal_ne_zero.mpr (Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 p.2))).ne'
    have hlog_cont : Continuous (fun p : ℝ × ℝ => (Real.log (max 2 p.2) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.max continuous_snd).log hmax_ne)
    have hs_p : Continuous (fun p : ℝ × ℝ => -s_fn p.1) := (hs_cont.comp continuous_fst).neg
    exact (Complex.continuous_exp.comp (hlog_cont.mul hs_p)).div hlog_cont hlog_ne
  exact hc1.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG_cont 2 x)

private theorem continuous_bornCoefficient_line (σ : ℝ) (k₀ : ℤ) (N : ℕ) :
    Continuous (fun t : ℝ => bornCoefficient σ t k₀ N) := by
  have hfun : (fun t : ℝ => bornCoefficient σ t k₀ N) =
      fun t : ℝ =>
        (∑ p ∈ primes N,
          (bornWeight σ p : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
          (bornMass σ N : ℂ) := by
    ext t
    rw [bornCoefficient_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [hfun]
  refine (continuous_finsetSum _ fun p _ => ?_).div_const _
  fun_prop

private theorem exists_thetaError_rpow_bound_s2 {θ : ℝ}
    (hθ : _root_.RHTower.zeroReSup < θ) :
    ∃ K_e : ℝ, 0 < K_e ∧ ∀ u : ℝ, 2 ≤ u → |_root_.RHTower.thetaError u| ≤ K_e * u ^ (θ - 1) := by
  have hθ_gt_half : 1 / 2 < θ := lt_of_le_of_lt _root_.RHTower.half_le_zeroReSup hθ
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ
  obtain ⟨C_pt, hC_pt⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set K_e : ℝ := C_psi + max C_pt 0 + 1
  have hK_pos : 0 < K_e := by
    have : 0 ≤ max C_pt 0 := le_max_right _ _
    linarith only [hC_psi0, this]
  refine ⟨K_e, hK_pos, fun u hu2 => ?_⟩
  have hu1 : 1 ≤ u := by linarith only [hu2]
  have hu_pos : 0 < u := by linarith only [hu2]
  have hpt_b : |Chebyshev.psi u - Chebyshev.theta u| ≤ max C_pt 0 * u ^ θ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi u))]
    calc Chebyshev.psi u - Chebyshev.theta u
        ≤ C_pt * Real.sqrt u := hC_pt u
      _ ≤ max C_pt 0 * u ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
      _ ≤ max C_pt 0 * u ^ θ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hu1 hθ_gt_half.le) (le_max_right _ _)
  have hth_b : |Chebyshev.theta u - u| ≤ K_e * u ^ θ := by
    have htri : |Chebyshev.theta u - u| ≤
        |Chebyshev.psi u - u| + |Chebyshev.psi u - Chebyshev.theta u| := by
      rw [show Chebyshev.theta u - u =
          (Chebyshev.psi u - u) - (Chebyshev.psi u - Chebyshev.theta u) by ring]
      exact abs_sub _ _
    have huθ_nn : 0 ≤ u ^ θ := Real.rpow_nonneg hu_pos.le θ
    have hpsi_b := hC_psi u hu1
    dsimp only [K_e]
    linarith only [htri, hpsi_b, hpt_b, huθ_nn,
      show (C_psi + max C_pt 0 + 1) * u ^ θ = C_psi * u ^ θ + max C_pt 0 * u ^ θ + u ^ θ by ring]
  have herr_eq : _root_.RHTower.thetaError u = (Chebyshev.theta u - u) / u := by
    have ht := _root_.RHTower.theta_eq_mul_thetaError hu_pos
    field_simp [hu_pos.ne']
    linarith only [ht]
  rw [herr_eq, abs_div, abs_of_pos hu_pos]
  calc |Chebyshev.theta u - u| / u
      ≤ (K_e * u ^ θ) / u := div_le_div_of_nonneg_right hth_b hu_pos.le
    _ = K_e * (u ^ θ * u ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
    _ = K_e * u ^ (θ - 1) := by rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]

private theorem primeSum_sub_smoothPrimeSum_eq_abel_s2 {σ t : ℝ} (k : ℤ) {N : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    let xN : ℝ := ((N + 2 : ℕ) : ℝ)
    let s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
    let s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
    ((∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) - smoothPrimeSum s xN =
      _root_.RHTower.primeCpowAbelPrimitive s xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s u) ∧
    ((bornMass σ N : ℂ) - smoothPrimeSum s₀ xN =
      _root_.RHTower.primeCpowAbelPrimitive s₀ xN * (_root_.RHTower.thetaError xN : ℂ) -
        ∫ u in (2 : ℝ)..xN, (_root_.RHTower.thetaError u : ℂ) *
          _root_.RHTower.primeCpowAbelKernel s₀ u) := by
  intro xN s s₀
  have hx2 : 2 ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 2 ≤ N + 2)
  have hs_re : s.re = 2 * σ := by
    simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; ring
  have hs0_re : s₀.re = 2 * σ := by simp [s₀]
  have hs_ne0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs_ne1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs_re] at this; linarith
  have hs0_ne0 : s₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hs0_ne1 : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have hpr : primes N = insert 2 ((Finset.Ioc 2 (N + 2)).filter Nat.Prime) := by
    ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩; by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨_, hle⟩, hp⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, hp⟩
  constructor
  · have hsum_cpow : ∀ p : ℕ, 0 < p →
        (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k) = (p : ℂ) ^ (-s) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, phase, Circle.coe_exp,
        ← Complex.exp_int_mul, ← Complex.exp_add, Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s]; push_cast; ring
    have hps_eq : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k)) =
        (2 : ℂ) ^ (-s) + _root_.RHTower.primeCpowSumIoc s xN := by
      rw [hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs_ne0 hs_ne1 hx2
    linear_combination hm
  · have hsum_cpow0 : ∀ p : ℕ, 0 < p → (bornWeight σ p : ℂ) = (p : ℂ) ^ (-s₀) := by
      intro p hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le]
      rw [bornWeight, Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp,
        Complex.cpow_def_of_ne_zero hp_ne, hlog]
      congr 1; dsimp only [s₀]; push_cast; ring
    have hps0_eq : (bornMass σ N : ℂ) =
        (2 : ℂ) ^ (-s₀) + _root_.RHTower.primeCpowSumIoc s₀ xN := by
      rw [bornMass, Complex.ofReal_sum, hpr, Finset.sum_insert (by simp)]
      congr 1
      · exact hsum_cpow0 2 (by norm_num)
      · rw [_root_.RHTower.primeCpowSumIoc, show ⌊xN⌋₊ = N + 2 by dsimp only [xN]; exact Nat.floor_natCast _,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.Prime
        · rw [if_pos hp, if_pos hp]; exact hsum_cpow0 p hp.pos
        · rw [if_neg hp, if_neg hp]
    rw [hps0_eq, smoothPrimeSum]
    have hm := _root_.RHTower.primeCpowSumIoc_sub_main hs0_ne0 hs0_ne1 hx2
    linear_combination hm

private theorem abelError_tail_bound_with_Ke {z : ℂ} {θ K_e : ℝ}
    (_hK : 0 < K_e)
    (htheta_err : ∀ u : ℝ, 2 ≤ u → |_root_.RHTower.thetaError u| ≤ K_e * u ^ (θ - 1))
    (hzθ : θ < z.re) :
    IntegrableOn (fun u : ℝ =>
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume ∧
    ∀ x : ℝ, 2 ≤ x →
      ‖abelErrorIntegral z -
          ∫ u in (2 : ℝ)..x,
            (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        (K_e * (‖z‖ + 1 / Real.log 2) / (Real.log 2 * (z.re - θ))) * x ^ (θ - z.re) := by
  set q : ℝ := z.re - θ with hq_def
  have hq_pos : 0 < q := by linarith only [hq_def, hzθ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cz : ℝ := ‖z‖ + 1 / Real.log 2
  have hCz_pos : 0 < Cz := add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos zero_lt_one hlog2_pos)
  set C_maj : ℝ := K_e * Cz / Real.log 2
  have hCmaj_pos : 0 < C_maj := by dsimp only [C_maj]; positivity
  have hmeas_2 : AEStronglyMeasurable
      (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (volume.restrict (Ioi (2 : ℝ))) := by
    have hth_m : Measurable (fun u : ℝ => (_root_.RHTower.thetaError u : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp _root_.RHTower.measurable_thetaError
    have hK_cont : ContinuousOn (_root_.RHTower.primeCpowAbelKernel z) (Ioi (2 : ℝ)) := by
      intro u hu
      have hu2 : 2 < u := hu
      have hu0 : u ≠ 0 := by linarith only [hu2]
      have hlg_ne : (Real.log u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith only [hu2])).ne'
      have hc1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-z)) u :=
        Complex.continuousAt_ofReal_cpow_const u (-z) (Or.inr hu0)
      have hc2 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) u :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0)
      exact (((continuousAt_const.mul (hc1.div hc2 hlg_ne)).sub
        (hc1.div (hc2.pow 2) (pow_ne_zero 2 hlg_ne)))).continuousWithinAt
    exact (hth_m.aestronglyMeasurable.restrict).mul
      (hK_cont.aestronglyMeasurable measurableSet_Ioi)
  have hpt_bound : ∀ u : ℝ, 2 < u →
      ‖(_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u‖ ≤
        C_maj * u ^ (-q - 1) := by
    intro u hu
    have hu2 : 2 ≤ u := hu.le
    have hu_pos : 0 < u := by linarith only [hu2]
    have hlog_ge : Real.log 2 ≤ Real.log u := Real.log_le_log zero_lt_two hu2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have he := htheta_err u hu2
    have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu2
    have hlog_div : u ^ (-z.re) / Real.log u ≤ u ^ (-z.re) / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos hlog_ge
    calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
        ≤ (K_e * u ^ (θ - 1)) * (Cz * (u ^ (-z.re) / Real.log 2)) :=
          mul_le_mul he (hK.trans (mul_le_mul_of_nonneg_left hlog_div hCz_pos.le))
            (norm_nonneg _) (by positivity)
      _ = C_maj * (u ^ (θ - 1) * u ^ (-z.re)) := by dsimp only [C_maj]; ring
      _ = C_maj * u ^ (-q - 1) := by
          rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hq_def]
  have hint_2 : IntegrableOn (fun u : ℝ =>
      (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u)
      (Ioi (2 : ℝ)) volume := by
    have hmaj : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi (2 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) zero_lt_two).const_mul C_maj
    refine Integrable.mono' hmaj hmeas_2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u hu
  refine ⟨hint_2, fun x hx2 => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx2]
  have hsub_ioi : abelErrorIntegral z -
      (∫ u in (2 : ℝ)..x,
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u) =
      ∫ u in Ioi x,
        (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel z u := by
    rw [abelErrorIntegral, intervalIntegral.integral_of_le hx2]
    have hadd := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_2.mono_set Ioc_subset_Ioi_self) (hint_2.mono_set (Ioi_subset_Ioi hx2))
    rw [Ioc_union_Ioi_eq_Ioi hx2] at hadd
    rw [hadd, add_sub_cancel_left]
  rw [hsub_ioi]
  have hmaj_x : IntegrableOn (fun u : ℝ => C_maj * u ^ (-q - 1)) (Ioi x) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos).const_mul C_maj
  have hb := norm_integral_le_of_norm_le hmaj_x (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpt_bound u (lt_of_le_of_lt hx2 hu))
  have hval : (∫ u in Ioi x, C_maj * u ^ (-q - 1)) =
      (K_e * (‖z‖ + 1 / Real.log 2) / (Real.log 2 * (z.re - θ))) * x ^ (θ - z.re) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hq_pos]) hx_pos,
      show -q - 1 + 1 = -q by ring, neg_div_neg_eq,
      show (-q : ℝ) = θ - z.re by linarith only [hq_def]]
    dsimp only [C_maj, Cz, q]
    field_simp [hlog2_pos.ne', hq_pos.ne']
  exact hb.trans_eq hval

/-- **Uniform `L²([t₁, t₂])` forward bound from `_root_.RHTower.zeroReSup ≤ 1 / 2 + β`:**
for every `0 < σ < 1 / 2`, `t₁ < t₂`, `k₀ : ℤ`, and `β ∈ [0, 1 / 2)`, `_root_.RHTower.zeroReSup ≤ 1 / 2 + β`
implies `BoundedClockL2WidthReading σ t₁ t₂ k₀ β` with continuous bounded shift `c₁`. -/
theorem boundedClockL2WidthReading_of_zeroReSup_le
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (k₀ : ℤ) {β : ℝ} (hβ : _root_.RHTower.zeroReSup ≤ 1 / 2 + β) :
    BoundedClockL2WidthReading σ t₁ t₂ k₀ β := by
  intro α hα0 hα_lt
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hα_lt_sup : α < 1 - _root_.RHTower.zeroReSup := by linarith only [hα_lt, hβ]
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  set T_abs : ℝ := max |t₁| |t₂|
  have hT_abs_nn : 0 ≤ T_abs := le_trans (abs_nonneg t₁) (le_max_left _ _)
  set S_max : ℝ := 2 * σ + |(k₀ : ℝ)| * T_abs
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  let sc : ℕ → ℝ := fun N => a * Real.log (xseq N) / (xseq N) ^ a
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
  have hs_norm_le : ∀ t ∈ Set.Icc t₁ t₂, ‖s_fn t‖ ≤ S_max := by
    intro t ht_mem
    have ht_abs : |t| ≤ T_abs := abs_le.mpr
      ⟨by have := neg_le_abs t₁; linarith only [ht_mem.1, this, le_max_left |t₁| |t₂|],
       by have := le_abs_self t₂; linarith only [ht_mem.2, this, le_max_right |t₁| |t₂|]⟩
    have htri := norm_sub_le ((2 * σ : ℝ) : ℂ) ((((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_I, mul_one] at htri
    have hm := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg (k₀ : ℝ))
    dsimp only [S_max]; linarith only [htri, hm]
  -- Helper reducing `BoundedClockL2WidthReading` to a continuous `c₁` and uniform pointwise bound on `[t₁, t₂]`.
  suffices h_unif : ∃ (c₁ : ℝ → ℂ) (c₀ B C : ℝ), 0 ≤ B ∧ 0 < C ∧
      ContinuousOn c₁ (Set.Icc t₁ t₂) ∧
      (∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B) ∧
      ∀ N : ℕ, ∀ t ∈ Set.Icc t₁ t₂,
        (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤ C by
    obtain ⟨c₁, c₀, B, C, hB, hC, hc₁_cont, hc₁B, hunif⟩ := h_unif
    have hcont_diff : ∀ N : ℕ, ContinuousOn
        (fun t : ℝ => bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N)
        (Set.Icc t₁ t₂) := by
      intro N
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have h1 : ContinuousOn (fun t : ℝ => bornCoefficient σ t k₀ N) (Set.Icc t₁ t₂) :=
        (continuous_bornCoefficient_line σ k₀ N).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N) (Set.Icc t₁ t₂) := by
        have hsp : ContinuousOn (fun t : ℝ => smoothPrimeSum (s_fn t) (xseq N)) (Set.Icc t₁ t₂) :=
          (continuous_smoothPrimeSum_line hσ1 k₀ hx2).continuousOn
        have hfun : (fun t : ℝ => renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N) =
            fun t : ℝ => (smoothPrimeSum (s_fn t) (xseq N) + c₁ t) / (smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)) := rfl
        rw [hfun]
        exact (hsp.add hc₁_cont).div_const _
      exact h1.sub h2
    refine ⟨c₁, c₀, B, C, hB, hC, hc₁B,
      fun N => (hcont_diff N).norm.intervalIntegrable_of_Icc ht.le,
      fun N => ((hcont_diff N).norm.pow 2).intervalIntegrable_of_Icc ht.le,
      fun N => ?_⟩
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    set bN : ℝ := C * (xseq N) ^ (-α)
    have hbN_nn : 0 ≤ bN := mul_nonneg hC.le (Real.rpow_nonneg hx_pos.le _)
    have hpt_sq : ∀ t ∈ Set.Icc t₁ t₂,
        ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2 ≤ bN ^ 2 := by
      intro t ht_mem
      have hb := mul_le_mul_of_nonneg_left (hunif N t ht_mem) (Real.rpow_nonneg hx_pos.le (-α))
      have h1 : (xseq N) ^ (-α) * ((xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖) =
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ := by
        rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [h1, mul_comm] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hI_sq : IntervalIntegrable
        (fun t : ℝ => ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2)
        volume t₁ t₂ :=
      ((hcont_diff N).norm.pow 2).intervalIntegrable_of_Icc ht.le
    have hint_le := intervalIntegral.integral_mono_on ht.le hI_sq intervalIntegrable_const hpt_sq
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have havg := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hdt_pos.le)
    rw [show (1 / (t₂ - t₁)) * ((t₂ - t₁) * bN ^ 2) = bN ^ 2 by field_simp [hdt_pos.ne']] at havg
    have hsq_le : Real.sqrt ((1 / (t₂ - t₁)) *
        ∫ t in t₁..t₂,
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2) ≤ bN :=
      (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_sq hbN_nn)
    calc (xseq N) ^ α * Real.sqrt ((1 / (t₂ - t₁)) *
          ∫ t in t₁..t₂,
            ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ^ 2)
        ≤ (xseq N) ^ α * (C * (xseq N) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hsq_le (Real.rpow_nonneg hx_pos.le α)
      _ = C := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Split into `2σ ≤ zeroReSup` (`c₁ = 0, c₀ = 0`) and `zeroReSup < 2σ` (`c₁ = -abelErrorIntegral ∘ s_fn`).
  by_cases h2σ : 2 * σ ≤ _root_.RHTower.zeroReSup
  · set θ : ℝ := (_root_.RHTower.zeroReSup + (1 - α)) / 2 with hθ_def
    have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hα_lt_sup]
    have hθ_lt : θ < 1 - α := by linarith only [hθ_def, hα_lt_sup]
    have hp_pos : 0 < θ - 2 * σ := by linarith only [h2σ, hθ_gt]
    set p : ℝ := θ - 2 * σ with hp_def
    set ε' : ℝ := ((1 - θ) - α) / 2 with hε'_def
    have hε'_pos : 0 < ε' := by linarith only [hε'_def, hθ_lt]
    obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_s2 hθ_gt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set C_ker : ℝ := K_e * (S_max + 1 / Real.log 2) / (Real.log 2 * p)
    set K_tot : ℝ := a * (K_e + C_ker)
    have hmaj_lim : Tendsto (fun N : ℕ =>
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε')) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
      have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
      have hm := h1.mul h2; rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    have hV_lim : Tendsto (fun N : ℕ => bornMass σ N * sc N) atTop (𝓝 1) := by
      have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
      refine hm.congr fun N => ?_
      dsimp only [Function.comp_apply, xseq, sc]
      have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
      rw [powerMass, hcut, bornMass, mul_div_assoc]
      congr 1; exact Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    have hV_sm_lim : Tendsto (fun N : ℕ => smoothBornMass σ (xseq N) * sc N) atTop (𝓝 1) := by
      have hm := (smoothBornMass_add_const_asymptotic_s2 0 hσ0 hσ1).comp hx_top
      exact hm.congr fun N => by dsimp only [Function.comp_apply, sc, a]; rw [add_zero]
    have hev_N : ∀ᶠ N : ℕ in atTop,
        2 ≤ N ∧
        1 / 2 ≤ bornMass σ N * sc N ∧
        bornMass σ N * sc N ≤ 2 ∧
        1 / 2 ≤ smoothBornMass σ (xseq N) * sc N ∧
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') ≤ 1 := by
      filter_upwards [
        eventually_ge_atTop 2,
        hV_lim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
        hV_sm_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hmaj_lim.eventually (Iic_mem_nhds zero_lt_one)] with N h1 h2 h3 h4
      exact ⟨h1, h2.1, h2.2, h3, h4⟩
    rw [Filter.eventually_atTop] at hev_N
    obtain ⟨N_den, hN_den⟩ := hev_N
    -- Uniform bound on `N < N_den` as well.
    let head_cap : ℕ → ℝ := fun N =>
      (xseq N) ^ α * (1 + ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2)) /
        ‖smoothPrimeSum s₀ (xseq N)‖)
    set C_all : ℝ := 25 + ∑ k ∈ Finset.range N_den, head_cap k
    refine ⟨fun _ => 0, 0, 0, C_all, le_rfl,
      by dsimp only [C_all]
         have hnn : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
           dsimp only [head_cap]
           have hx_nn : 0 ≤ xseq k := by dsimp only [xseq]; positivity
           positivity
         linarith only [hnn],
      continuousOn_const, fun _ _ => by simp, fun N t ht_mem => ?_⟩
    by_cases hN_ge : N_den ≤ N
    · obtain ⟨hN2, hV_lo, hV_hi, hVsm_lo, hmaj_le1⟩ := hN_den N hN_ge
      have hx4 : 4 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
      have hx2 : 2 ≤ xseq N := by linarith only [hx4]
      have hx1 : 1 < xseq N := by linarith only [hx4]
      have hx_pos : 0 < xseq N := by linarith only [hx4]
      have hlogx_ge1 : 1 ≤ Real.log (xseq N) := by
        have hexp4 : Real.exp 1 ≤ xseq N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4; rwa [Real.log_exp] at h
      have hsc_pos : 0 < sc N :=
        div_pos (mul_pos ha0 (lt_of_lt_of_le zero_lt_one hlogx_ge1)) (Real.rpow_pos_of_pos hx_pos a)
      -- Bound `(xseq N)^α * ‖(primeSum - smoothPrimeSum) * sc N‖ ≤ 1` for both `s_fn t` and `s₀`.
      have hrem_z : ∀ z : ℂ, z.re = 2 * σ → ‖z‖ ≤ S_max →
          (xseq N) ^ α *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) * (_root_.RHTower.thetaError (xseq N) : ℂ) -
              ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel z u‖ * sc N ≤ 1 := by
        intro z hz_re hz_norm
        have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ)‖ ≤ K_e * (xseq N) ^ p := by
          rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
            Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
          have h1 : (xseq N) ^ a / Real.log (xseq N) * |_root_.RHTower.thetaError (xseq N)| ≤
              (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left (htheta_err (xseq N) hx2) (by positivity)
          have h2 : (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
              K_e * (xseq N) ^ p / Real.log (xseq N) := by
            rw [show (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
                K_e * ((xseq N) ^ a * (xseq N) ^ (θ - 1)) / Real.log (xseq N) by ring,
              ← Real.rpow_add hx_pos, show a + (θ - 1) = p by linarith only [ha_def, hp_def]]
          exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
        have hS_nn : 0 ≤ S_max := add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hT_abs_nn)
        have hbnd2 : ‖∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
            _root_.RHTower.primeCpowAbelKernel z u‖ ≤ C_ker * (xseq N) ^ p := by
          have hI_int := _root_.RHTower.intervalIntegrable_thetaError_mul_primeCpowAbelKernel z hx2
          have hI_maj : IntervalIntegrable
              (fun u : ℝ => (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * u ^ (p - 1))
              volume 2 (xseq N) :=
            ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_int.norm hI_maj fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have he := htheta_err u hu.1
              have hK := _root_.RHTower.norm_primeCpowAbelKernel_le z hu.1
              rw [hz_re] at hK
              have hK' : ‖_root_.RHTower.primeCpowAbelKernel z u‖ ≤
                  (S_max + 1 / Real.log 2) * (u ^ (-(2 * σ)) / Real.log 2) :=
                hK.trans (mul_le_mul (by linarith only [hz_norm])
                  (div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _) hlog2_pos
                    (Real.log_le_log zero_lt_two hu.1))
                  (div_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.log_pos (by linarith only [hu.1])).le)
                  (add_nonneg hS_nn (by positivity)))
              calc |_root_.RHTower.thetaError u| * ‖_root_.RHTower.primeCpowAbelKernel z u‖
                  ≤ (K_e * u ^ (θ - 1)) * ((S_max + 1 / Real.log 2) * (u ^ (-(2 * σ)) / Real.log 2)) :=
                    mul_le_mul he hK' (norm_nonneg _) (by positivity)
                _ = (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * (u ^ (θ - 1) * u ^ (-(2 * σ))) := by ring
                _ = (K_e * (S_max + 1 / Real.log 2) / Real.log 2) * u ^ (p - 1) := by
                    rw [← Real.rpow_add hu_pos]; congr 2; linarith only [hp_def])
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (p - 1)) ≤ (xseq N) ^ p / p := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ p / p) (u ^ (p - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')).div_const p).congr_deriv
                (mul_div_cancel_left₀ _ hp_pos.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ p / p := div_nonneg (Real.rpow_nonneg zero_le_two p) hp_pos.le
            linarith only [h2_nn]
          refine hm.trans ((mul_le_mul_of_nonneg_left hrp_int (by positivity)).trans_eq ?_)
          dsimp only [C_ker]; ring
        have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ) -
            ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ ≤ (K_e + C_ker) * (xseq N) ^ p :=
          (norm_sub_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
        have hpow_id : (xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a =
            (1 / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
          rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
            ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; linarith only [hp_def, ha_def, hε'_def]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) hsc_pos.le).trans ?_
        refine (le_of_eq ?_).trans hmaj_le1
        dsimp only [sc, K_tot]
        calc (xseq N) ^ α * ((K_e + C_ker) * (xseq N) ^ p) * (a * Real.log (xseq N) / (xseq N) ^ a)
            = a * (K_e + C_ker) * Real.log (xseq N) * ((xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a) := by ring
          _ = a * (K_e + C_ker) * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
              rw [hpow_id]; ring
      obtain ⟨hid_U, hid_V⟩ := primeSum_sub_smoothPrimeSum_eq_abel_s2 (σ := σ) (t := t) k₀ (N := N) hσ0 hσ1
      set U_N : ℂ := (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) * (sc N : ℂ)
      set U_sm : ℂ := smoothPrimeSum (s_fn t) (xseq N) * (sc N : ℂ)
      set V_N : ℂ := (bornMass σ N : ℂ) * (sc N : ℂ)
      set V_sm : ℂ := smoothPrimeSum s₀ (xseq N) * (sc N : ℂ)
      have hs_re : (s_fn t).re = 2 * σ := by
        simp only [s_fn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero]; ring
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      have hs0_norm : ‖s₀‖ ≤ S_max := by
        dsimp only [s₀, S_max]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ |(k₀ : ℝ)| * T_abs := mul_nonneg (abs_nonneg _) hT_abs_nn
        linarith only [this]
      have hU_b : (xseq N) ^ α * ‖U_N - U_sm‖ ≤ 1 := by
        dsimp only [U_N, U_sm]
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        rw [show xseq N = ((N + 2 : ℕ) : ℝ) from rfl, hid_U]
        exact hrem_z (s_fn t) hs_re (hs_norm_le t ht_mem)
      have hV_b : (xseq N) ^ α * ‖V_N - V_sm‖ ≤ 1 := by
        dsimp only [V_N, V_sm]
        rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        rw [show xseq N = ((N + 2 : ℕ) : ℝ) from rfl, hid_V]
        exact hrem_z s₀ hs0_re hs0_norm
      have hVN_norm : 1 / 2 ≤ ‖V_N‖ ∧ ‖V_N‖ ≤ 2 := by
        have hbm_nn : 0 ≤ bornMass σ N := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        dsimp only [V_N]
        rw [ ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hbm_nn hsc_pos.le)]
        exact ⟨hV_lo, hV_hi⟩
      have hVsm_norm : 1 / 2 ≤ ‖V_sm‖ := by
        dsimp only [V_sm, s₀]
        rw [← (ofReal_smoothBornMass_s2 hσ1 hx2).1, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hVsm_lo])]
        exact hVsm_lo
      have hUN_le_VN : ‖U_N‖ ≤ ‖V_N‖ := by
        dsimp only [U_N, V_N]; rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [bornMass, Complex.ofReal_sum]
        refine (norm_sum_le _ _).trans ?_
        have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
          Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hVN_ne : V_N ≠ 0 := fun h => by rw [h, norm_zero] at hVN_norm; linarith only [hVN_norm.1]
      have hVsm_ne : V_sm ≠ 0 := fun h => by rw [h, norm_zero] at hVsm_norm; linarith only [hVsm_norm]
      have hbc_q : bornCoefficient σ t k₀ N = U_N / V_N := by
        rw [bornCoefficient_eq_sum]; dsimp only [U_N, V_N]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hrn_q : renormSmoothBornCoefficient 0 0 σ t k₀ N = U_sm / V_sm := by
        rw [renormSmoothBornCoefficient, add_zero, Complex.ofReal_zero, add_zero]
        dsimp only [U_sm, V_sm, s_fn, s₀, xseq]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hquot : U_N / V_N - U_sm / V_sm =
          ((U_N - U_sm) * V_N - U_N * (V_N - V_sm)) / (V_N * V_sm) := by
        field_simp [hVN_ne, hVsm_ne]; ring
      rw [hbc_q, hrn_q, hquot, norm_div, norm_mul, mul_div_assoc']
      have hnum_le : (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤ 4 := by
        have ht1 : ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤
            ‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖ := by
          have h := norm_sub_le ((U_N - U_sm) * V_N) (U_N * (V_N - V_sm))
          rwa [norm_mul (U_N - U_sm) V_N, norm_mul U_N (V_N - V_sm)] at h
        have hp1 : ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ ≤ 1 * 2 :=
          mul_le_mul hU_b hVN_norm.2 (norm_nonneg _) zero_le_one
        have hp2 : ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) ≤ 2 * 1 :=
          mul_le_mul (hUN_le_VN.trans hVN_norm.2) hV_b (by positivity) zero_le_two
        calc (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖
            ≤ (xseq N) ^ α * (‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖) :=
              mul_le_mul_of_nonneg_left ht1 (Real.rpow_nonneg hx_pos.le α)
          _ = ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ + ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) := by ring
          _ ≤ 4 := by linarith only [hp1, hp2]
      have hden_ge : 1 / 4 ≤ ‖V_N‖ * ‖V_sm‖ := by
        nlinarith only [hVN_norm.1, hVsm_norm]
      have h16 : ((xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖) / (‖V_N‖ * ‖V_sm‖) ≤ 16 := by
        calc _ ≤ 4 / (1 / 4) :=
              (div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
                (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
          _ = 16 := by norm_num
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
        dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
        positivity
      dsimp only [C_all]
      linarith only [h16, hnn_sum]
    · -- Finite head `N < N_den`: bound uniformly in `t` via `head_cap N`.
      have hmem : N ∈ Finset.range N_den := Finset.mem_range.mpr (Nat.lt_of_not_ge hN_ge)
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hx_pos : 0 < xseq N := by linarith only [hx2]
      have hbc_le1 : ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
        rw [bornCoefficient_eq_sum, norm_div]
        have hbm_pos : 0 < bornMass σ N := by
          apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
        rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
        refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
        rw [bornMass]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h
        simp [s_fn] at hr
        linarith only [hr, hσ1]
      have hsp_le : ‖smoothPrimeSum (s_fn t) (xseq N)‖ ≤
          (2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) := by
        rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2]
        have h1s_re : (1 - s_fn t).re = a := by simp [s_fn, ha_def]
        have ht1 : ‖(2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a / Real.log 2 := by
          rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_pos one_lt_two).le]
        have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
            volume 2 (xseq N) := _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
        have hI_r : IntervalIntegrable (fun u : ℝ => (1 / Real.log 2) * u ^ (a - 1)) volume 2 (xseq N) :=
          ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
        have ht2 : ‖∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)‖ ≤
            (xseq N) ^ a / (a * Real.log 2) := by
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              have hs_re : (-s_fn t).re = a - 1 := by linarith only [h1s_re,
                show (-s_fn t).re = (1 - s_fn t).re - 1 by simp]
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_pos (by linarith only [hu.1])).le, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
                (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu.1))
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (a - 1)) ≤ (xseq N) ^ a / a := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ a / a) (u ^ (a - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')).div_const a).congr_deriv
                (mul_div_cancel_left₀ _ ha0.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ a / a := div_nonneg (Real.rpow_nonneg zero_le_two a) ha0.le
            linarith only [h2_nn]
          exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int
            (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)).trans_eq (by ring))
        exact (norm_add_le _ _).trans (by rw [ht1]; exact add_le_add le_rfl ht2)
      have hrn_le : ‖renormSmoothBornCoefficient 0 0 σ t k₀ N‖ ≤
          ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2)) / ‖smoothPrimeSum s₀ (xseq N)‖ := by
        rw [renormSmoothBornCoefficient, add_zero, Complex.ofReal_zero, add_zero, norm_div]
        exact div_le_div_of_nonneg_right hsp_le (norm_nonneg _)
      have htot_N : (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient 0 0 σ t k₀ N‖ ≤ head_cap N := by
        dsimp only [head_cap]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hbc_le1 hrn_le))
          (Real.rpow_nonneg hx_pos.le α)
      have hle_sum : head_cap N ≤ ∑ k ∈ Finset.range N_den, head_cap k :=
        Finset.single_le_sum (f := head_cap) (fun k _ => by
          dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
          positivity) hmem
      dsimp only [C_all]
      linarith only [htot_N, hle_sum]
  · -- Case `_root_.RHTower.zeroReSup < 2 * σ`: use continuous `c₁(t) = -abelErrorIntegral (s_fn t)`.
    replace h2σ : _root_.RHTower.zeroReSup < 2 * σ := not_le.mp h2σ
    let c₁ : ℝ → ℂ := fun t => -abelErrorIntegral (s_fn t)
    set c₀ : ℝ := -(abelErrorIntegral s₀).re
    have hc₁_cont : ContinuousOn c₁ (Set.Icc t₁ t₂) := by
      have hs_cont : Continuous s_fn := by fun_prop
      have hmaps : Set.MapsTo s_fn (Set.Icc t₁ t₂) {z : ℂ | _root_.RHTower.zeroReSup < z.re} := by
        intro t _
        change _root_.RHTower.zeroReSup < (s_fn t).re
        rw [show (s_fn t).re = 2 * σ by simp [s_fn]]
        exact h2σ
      exact (differentiableOn_abelErrorIntegral.continuousOn.comp hs_cont.continuousOn hmaps).neg
    set m₁ : ℝ := min (2 * σ) (1 - α) with hm₁_def
    have hm1_gt : _root_.RHTower.zeroReSup < m₁ :=
      lt_min h2σ (by linarith only [hα_lt_sup])
    set θ : ℝ := (_root_.RHTower.zeroReSup + m₁) / 2 with hθ_def
    have hθ_gt : _root_.RHTower.zeroReSup < θ := by linarith only [hθ_def, hm1_gt]
    have hθ_lt_2σ : θ < 2 * σ := by
      have hm_le : m₁ ≤ 2 * σ := min_le_left _ _
      linarith only [hθ_def, hm1_gt, hm_le]
    have hα_lt_1θ : α < 1 - θ := by
      have hm_le : m₁ ≤ 1 - α := min_le_right _ _
      linarith only [hθ_def, hm1_gt, hm_le]
    set ε' : ℝ := ((1 - θ) - α) / 2 with hε'_def
    have hε'_pos : 0 < ε' := by linarith only [hε'_def, hα_lt_1θ]
    obtain ⟨K_e, hK_pos, htheta_err⟩ := exists_thetaError_rpow_bound_s2 hθ_gt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set M_unif : ℝ := K_e * (S_max + 1 / Real.log 2) / (Real.log 2 * (2 * σ - θ))
    have hS_nn : 0 ≤ S_max := add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hT_abs_nn)
    have hM_unif_pos : 0 < M_unif := by
      dsimp only [M_unif]
      have : 0 < 2 * σ - θ := sub_pos.mpr hθ_lt_2σ
      positivity
    set B : ℝ := M_unif * (2 : ℝ) ^ (θ - 2 * σ)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hc₁B : ∀ t ∈ Set.Icc t₁ t₂, ‖c₁ t‖ ≤ B := by
      intro t ht_mem
      have hs_re : (s_fn t).re = 2 * σ := by simp [s_fn]
      obtain ⟨_, htail⟩ := abelError_tail_bound_with_Ke hK_pos htheta_err
        (by rw [hs_re]; exact hθ_lt_2σ : θ < (s_fn t).re)
      have hb2 := htail 2 le_rfl
      rw [intervalIntegral.integral_same, sub_zero, hs_re] at hb2
      dsimp only [c₁, B, M_unif]
      rw [norm_neg]
      refine hb2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hs_norm_le t ht_mem]) hK_pos.le)
        (mul_pos hlog2_pos (sub_pos.mpr hθ_lt_2σ)).le
    -- `(c₀ : ℂ) = -abelErrorIntegral s₀`.
    have hc0_eq : (c₀ : ℂ) = -abelErrorIntegral s₀ := by
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      obtain ⟨hint_s0, _⟩ := abelError_tail_bound_with_Ke hK_pos htheta_err
        (by rw [hs0_re]; exact hθ_lt_2σ : θ < s₀.re)
      have him_eq : (abelErrorIntegral s₀).im =
          ∫ u in Ioi (2 : ℝ),
            ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im :=
        (Complex.imCLM.integral_comp_comm hint_s0).symm
      have him_ae : (fun u : ℝ =>
          ((_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u).im) =ᶠ[ae (volume.restrict (Ioi (2 : ℝ)))]
          fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := by have hu2 : 2 < u := hu; linarith only [hu2]
        have hc : (_root_.RHTower.thetaError u : ℂ) * _root_.RHTower.primeCpowAbelKernel s₀ u =
            ((_root_.RHTower.thetaError u *
              (-2 * σ * (u ^ (-(2 * σ)) / Real.log u) - u ^ (-(2 * σ)) / (Real.log u) ^ 2) : ℝ) : ℂ) := by
          dsimp only [s₀, _root_.RHTower.primeCpowAbelKernel]
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu_pos.le]
          push_cast; ring
        rw [hc, Complex.ofReal_im]
      have hc0_im : (abelErrorIntegral s₀).im = 0 := by
        rw [him_eq, integral_congr_ae him_ae, integral_zero]
      dsimp only [c₀]
      apply Complex.ext
      · simp
      · simp [hc0_im]
    set p : ℝ := θ - 2 * σ with hp_def
    set K_tot : ℝ := a * (K_e + M_unif)
    have hmaj_lim : Tendsto (fun N : ℕ =>
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε')) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε'_pos).tendsto_div_nhds_zero.comp hx_top).const_mul K_tot
      have h2 := (tendsto_rpow_neg_atTop hε'_pos).comp hx_top
      have hm := h1.mul h2; rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    have hV_lim : Tendsto (fun N : ℕ => bornMass σ N * sc N) atTop (𝓝 1) := by
      have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
      refine hm.congr fun N => ?_
      dsimp only [Function.comp_apply, xseq, sc]
      have hcut : cutoff ((N + 2 : ℕ) : ℝ) = N := by unfold cutoff; rw [Nat.floor_natCast]; omega
      rw [powerMass, hcut, bornMass, mul_div_assoc]
      congr 1; exact Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    have hV_sm_lim : Tendsto (fun N : ℕ => (smoothBornMass σ (xseq N) + c₀) * sc N) atTop (𝓝 1) :=
      (smoothBornMass_add_const_asymptotic_s2 c₀ hσ0 hσ1).comp hx_top
    have hev_N : ∀ᶠ N : ℕ in atTop,
        2 ≤ N ∧
        1 / 2 ≤ bornMass σ N * sc N ∧
        bornMass σ N * sc N ≤ 2 ∧
        1 / 2 ≤ (smoothBornMass σ (xseq N) + c₀) * sc N ∧
        K_tot * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') ≤ 1 := by
      filter_upwards [
        eventually_ge_atTop 2,
        hV_lim.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
        hV_sm_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hmaj_lim.eventually (Iic_mem_nhds zero_lt_one)] with N h1 h2 h3 h4
      exact ⟨h1, h2.1, h2.2, h3, h4⟩
    rw [Filter.eventually_atTop] at hev_N
    obtain ⟨N_den, hN_den⟩ := hev_N
    let head_cap : ℕ → ℝ := fun N =>
      (xseq N) ^ α * (1 + ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B) /
        ‖smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)‖)
    set C_all : ℝ := 25 + ∑ k ∈ Finset.range N_den, head_cap k
    refine ⟨c₁, c₀, B, C_all, hB_nn,
      by dsimp only [C_all]
         have hnn : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
           dsimp only [head_cap]
           have hx_nn : 0 ≤ xseq k := by dsimp only [xseq]; positivity
           positivity
         linarith only [hnn],
      hc₁_cont, hc₁B, fun N t ht_mem => ?_⟩
    by_cases hN_ge : N_den ≤ N
    · obtain ⟨_, hV_lo, hV_hi, hVsm_lo, hmaj_le1⟩ := hN_den N hN_ge
      have hx4 : 4 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 4 ≤ N + 2)
      have hx2 : 2 ≤ xseq N := by linarith only [hx4]
      have hx1 : 1 < xseq N := by linarith only [hx4]
      have hx_pos : 0 < xseq N := by linarith only [hx4]
      have hlogx_ge1 : 1 ≤ Real.log (xseq N) := by
        have hexp4 : Real.exp 1 ≤ xseq N := by have := Real.exp_one_lt_d9; linarith only [this, hx4]
        have h := Real.log_le_log (Real.exp_pos 1) hexp4; rwa [Real.log_exp] at h
      have hsc_pos : 0 < sc N :=
        div_pos (mul_pos ha0 (lt_of_lt_of_le zero_lt_one hlogx_ge1)) (Real.rpow_pos_of_pos hx_pos a)
      have hrem_z : ∀ z : ℂ, z.re = 2 * σ → ‖z‖ ≤ S_max →
          (xseq N) ^ α *
            ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) * (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral z -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel z u)‖ * sc N ≤ 1 := by
        intro z hz_re hz_norm
        have hbnd1 : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ)‖ ≤ K_e * (xseq N) ^ p := by
          rw [norm_mul, _root_.RHTower.norm_primeCpowAbelPrimitive hx1, Complex.norm_real,
            Real.norm_eq_abs, show 1 - z.re = a by linarith only [hz_re, ha_def]]
          have h1 : (xseq N) ^ a / Real.log (xseq N) * |_root_.RHTower.thetaError (xseq N)| ≤
              (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) :=
            mul_le_mul_of_nonneg_left (htheta_err (xseq N) hx2) (by positivity)
          have h2 : (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
              K_e * (xseq N) ^ p / Real.log (xseq N) := by
            rw [show (xseq N) ^ a / Real.log (xseq N) * (K_e * (xseq N) ^ (θ - 1)) =
                K_e * ((xseq N) ^ a * (xseq N) ^ (θ - 1)) / Real.log (xseq N) by ring,
              ← Real.rpow_add hx_pos, show a + (θ - 1) = p by linarith only [ha_def, hp_def]]
          exact (h1.trans_eq h2).trans (div_le_self (by positivity) hlogx_ge1)
        obtain ⟨_, htail⟩ := abelError_tail_bound_with_Ke hK_pos htheta_err
          (by rw [hz_re]; exact hθ_lt_2σ : θ < z.re)
        have hbnd2 : ‖abelErrorIntegral z -
            ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
              _root_.RHTower.primeCpowAbelKernel z u‖ ≤ M_unif * (xseq N) ^ p := by
          have hb := htail (xseq N) hx2
          rw [hz_re, ← hp_def] at hb
          refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le p))
          dsimp only [M_unif]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hz_norm]) hK_pos.le)
            (mul_pos hlog2_pos (sub_pos.mpr hθ_lt_2σ)).le
        have htot : ‖_root_.RHTower.primeCpowAbelPrimitive z (xseq N) *
            (_root_.RHTower.thetaError (xseq N) : ℂ) +
            (abelErrorIntegral z -
              ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                _root_.RHTower.primeCpowAbelKernel z u)‖ ≤ (K_e + M_unif) * (xseq N) ^ p :=
          (norm_add_le _ _).trans ((add_le_add hbnd1 hbnd2).trans_eq (by ring))
        have hpow_id : (xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a =
            (1 / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
          rw [← Real.rpow_add hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
            ← Real.rpow_add hx_pos, one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; linarith only [hp_def, ha_def, hε'_def]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htot (Real.rpow_nonneg hx_pos.le _)) hsc_pos.le).trans ?_
        refine (le_of_eq ?_).trans hmaj_le1
        dsimp only [sc, K_tot]
        calc (xseq N) ^ α * ((K_e + M_unif) * (xseq N) ^ p) * (a * Real.log (xseq N) / (xseq N) ^ a)
            = a * (K_e + M_unif) * Real.log (xseq N) * ((xseq N) ^ α * (xseq N) ^ p / (xseq N) ^ a) := by ring
          _ = a * (K_e + M_unif) * (Real.log (xseq N) / (xseq N) ^ ε') * (xseq N) ^ (-ε') := by
              rw [hpow_id]; ring
      obtain ⟨hid_U, hid_V⟩ := primeSum_sub_smoothPrimeSum_eq_abel_s2 (σ := σ) (t := t) k₀ (N := N) hσ0 hσ1
      set U_N : ℂ := (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) * (sc N : ℂ)
      set U_sm : ℂ := (smoothPrimeSum (s_fn t) (xseq N) + c₁ t) * (sc N : ℂ)
      set V_N : ℂ := (bornMass σ N : ℂ) * (sc N : ℂ)
      set V_sm : ℂ := (smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)) * (sc N : ℂ)
      have hs_re : (s_fn t).re = 2 * σ := by
        simp only [s_fn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero]; ring
      have hs0_re : s₀.re = 2 * σ := by simp [s₀]
      have hs0_norm : ‖s₀‖ ≤ S_max := by
        dsimp only [s₀, S_max]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : 0 ≤ |(k₀ : ℝ)| * T_abs := mul_nonneg (abs_nonneg _) hT_abs_nn
        linarith only [this]
      have hU_b : (xseq N) ^ α * ‖U_N - U_sm‖ ≤ 1 := by
        dsimp only [U_N, U_sm, c₁]
        have hid' : (∑ p ∈ primes N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) -
            (smoothPrimeSum (s_fn t) (xseq N) + -abelErrorIntegral (s_fn t)) =
            _root_.RHTower.primeCpowAbelPrimitive (s_fn t) (xseq N) *
              (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral (s_fn t) -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel (s_fn t) u) := by
          dsimp only [s_fn, xseq]; linear_combination hid_U
        rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        exact hrem_z (s_fn t) hs_re (hs_norm_le t ht_mem)
      have hV_b : (xseq N) ^ α * ‖V_N - V_sm‖ ≤ 1 := by
        dsimp only [V_N, V_sm]
        rw [hc0_eq]
        have hid' : (bornMass σ N : ℂ) - (smoothPrimeSum s₀ (xseq N) + -abelErrorIntegral s₀) =
            _root_.RHTower.primeCpowAbelPrimitive s₀ (xseq N) *
              (_root_.RHTower.thetaError (xseq N) : ℂ) +
              (abelErrorIntegral s₀ -
                ∫ u in (2 : ℝ)..(xseq N), (_root_.RHTower.thetaError u : ℂ) *
                  _root_.RHTower.primeCpowAbelKernel s₀ u) := by
          dsimp only [xseq]; linear_combination hid_V
        rw [← sub_mul, hid', norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_pos.le, ← mul_assoc]
        exact hrem_z s₀ hs0_re hs0_norm
      have hVN_norm : 1 / 2 ≤ ‖V_N‖ ∧ ‖V_N‖ ≤ 2 := by
        have hbm_nn : 0 ≤ bornMass σ N := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        dsimp only [V_N]
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hbm_nn hsc_pos.le)]
        exact ⟨hV_lo, hV_hi⟩
      have hVsm_norm : 1 / 2 ≤ ‖V_sm‖ := by
        dsimp only [V_sm, s₀]
        rw [← (ofReal_smoothBornMass_s2 hσ1 hx2).1, ← Complex.ofReal_add, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith only [hVsm_lo])]
        exact hVsm_lo
      have hUN_le_VN : ‖U_N‖ ≤ ‖V_N‖ := by
        dsimp only [U_N, V_N]; rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [bornMass, Complex.ofReal_sum]
        refine (norm_sum_le _ _).trans ?_
        have hpos_sum : 0 ≤ ∑ p ∈ primes N, bornWeight σ p :=
          Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hpos_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hVN_ne : V_N ≠ 0 := fun h => by rw [h, norm_zero] at hVN_norm; linarith only [hVN_norm.1]
      have hVsm_ne : V_sm ≠ 0 := fun h => by rw [h, norm_zero] at hVsm_norm; linarith only [hVsm_norm]
      have hbc_q : bornCoefficient σ t k₀ N = U_N / V_N := by
        rw [bornCoefficient_eq_sum]; dsimp only [U_N, V_N]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hrn_q : renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N = U_sm / V_sm := by
        rw [renormSmoothBornCoefficient]
        dsimp only [U_sm, V_sm, s_fn, s₀, xseq]
        rw [mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
      have hquot : U_N / V_N - U_sm / V_sm =
          ((U_N - U_sm) * V_N - U_N * (V_N - V_sm)) / (V_N * V_sm) := by
        field_simp [hVN_ne, hVsm_ne]; ring
      rw [hbc_q, hrn_q, hquot, norm_div, norm_mul, mul_div_assoc']
      have hnum_le : (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤ 4 := by
        have ht1 : ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖ ≤
            ‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖ := by
          have h := norm_sub_le ((U_N - U_sm) * V_N) (U_N * (V_N - V_sm))
          rwa [norm_mul (U_N - U_sm) V_N, norm_mul U_N (V_N - V_sm)] at h
        have hp1 : ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ ≤ 1 * 2 :=
          mul_le_mul hU_b hVN_norm.2 (norm_nonneg _) zero_le_one
        have hp2 : ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) ≤ 2 * 1 :=
          mul_le_mul (hUN_le_VN.trans hVN_norm.2) hV_b (by positivity) zero_le_two
        calc (xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖
            ≤ (xseq N) ^ α * (‖U_N - U_sm‖ * ‖V_N‖ + ‖U_N‖ * ‖V_N - V_sm‖) :=
              mul_le_mul_of_nonneg_left ht1 (Real.rpow_nonneg hx_pos.le α)
          _ = ((xseq N) ^ α * ‖U_N - U_sm‖) * ‖V_N‖ + ‖U_N‖ * ((xseq N) ^ α * ‖V_N - V_sm‖) := by ring
          _ ≤ 4 := by linarith only [hp1, hp2]
      have hden_ge : 1 / 4 ≤ ‖V_N‖ * ‖V_sm‖ := by
        nlinarith only [hVN_norm.1, hVsm_norm]
      have h16 : ((xseq N) ^ α * ‖(U_N - U_sm) * V_N - U_N * (V_N - V_sm)‖) / (‖V_N‖ * ‖V_sm‖) ≤ 16 := by
        calc _ ≤ 4 / (1 / 4) :=
              (div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
                (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
          _ = 16 := by norm_num
      have hnn_sum : 0 ≤ ∑ k ∈ Finset.range N_den, head_cap k := Finset.sum_nonneg fun k _ => by
        dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
        positivity
      dsimp only [C_all]
      linarith only [h16, hnn_sum]
    · -- Finite head `N < N_den`.
      have hmem : N ∈ Finset.range N_den := Finset.mem_range.mpr (Nat.lt_of_not_ge hN_ge)
      have hx2 : 2 ≤ xseq N := by dsimp only [xseq]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hx_pos : 0 < xseq N := by linarith only [hx2]
      have hbc_le1 : ‖bornCoefficient σ t k₀ N‖ ≤ 1 := by
        rw [bornCoefficient_eq_sum, norm_div]
        have hbm_pos : 0 < bornMass σ N := by
          apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
        rw [Complex.norm_real, Real.norm_of_nonneg hbm_pos.le]
        refine (div_le_one hbm_pos).mpr ((norm_sum_le _ _).trans ?_)
        rw [bornMass]
        refine Finset.sum_le_sum fun p _ => ?_
        have hbw_nn : 0 ≤ bornWeight σ p := Real.rpow_nonneg (Nat.cast_nonneg p) _
        have hph_n : ‖(phase t p : ℂ) ^ (-k₀)‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbw_nn, hph_n, mul_one]
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h
        simp [s_fn] at hr
        linarith only [hr, hσ1]
      have hsp_le : ‖smoothPrimeSum (s_fn t) (xseq N) + c₁ t‖ ≤
          (2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B := by
        rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2]
        have h1s_re : (1 - s_fn t).re = a := by simp [s_fn, ha_def]
        have ht1 : ‖(2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a / Real.log 2 := by
          rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_pos one_lt_two).le]
        have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
            volume 2 (xseq N) := _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
        have hI_r : IntervalIntegrable (fun u : ℝ => (1 / Real.log 2) * u ^ (a - 1)) volume 2 (xseq N) :=
          ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2).const_mul _
        have ht2 : ‖∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)‖ ≤
            (xseq N) ^ a / (a * Real.log 2) := by
          have hm := (intervalIntegral.norm_integral_le_integral_norm hx2).trans
            (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => by
              have hu_pos : 0 < u := by linarith only [hu.1]
              have hs_re : (-s_fn t).re = a - 1 := by linarith only [h1s_re,
                show (-s_fn t).re = (1 - s_fn t).re - 1 by simp]
              rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_pos (by linarith only [hu.1])).le, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le _)
                (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hu.1))
          rw [intervalIntegral.integral_const_mul] at hm
          have hrp_int : (∫ u in (2 : ℝ)..(xseq N), u ^ (a - 1)) ≤ (xseq N) ^ a / a := by
            have hI_rp : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume 2 (xseq N) :=
              (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
                Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hx2
            have hd : ∀ u ∈ Set.uIcc 2 (xseq N), HasDerivAt (fun y : ℝ => y ^ a / a) (u ^ (a - 1)) u := by
              intro u hu; rw [Set.uIcc_of_le hx2] at hu
              have hu0 : 0 < u := by linarith only [hu.1]
              exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hu0.ne')).div_const a).congr_deriv
                (mul_div_cancel_left₀ _ ha0.ne')
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI_rp]
            have h2_nn : 0 ≤ (2 : ℝ) ^ a / a := div_nonneg (Real.rpow_nonneg zero_le_two a) ha0.le
            linarith only [h2_nn]
          exact hm.trans ((mul_le_mul_of_nonneg_left hrp_int
            (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)).trans_eq (by ring))
        have hc_tri := norm_add_le
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ) +
            ∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) (c₁ t)
        have hc_tri2 := norm_add_le
          ((2 : ℂ) ^ (1 - s_fn t) / (Real.log 2 : ℂ))
          (∫ u in (2 : ℝ)..(xseq N), (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ))
        rw [ht1] at hc_tri2
        have hc1_le := hc₁B t ht_mem
        linarith only [hc_tri, hc_tri2, ht2, hc1_le]
      have hrn_le : ‖renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤
          ((2 : ℝ) ^ a / Real.log 2 + (xseq N) ^ a / (a * Real.log 2) + B) /
            ‖smoothPrimeSum s₀ (xseq N) + (c₀ : ℂ)‖ := by
        rw [renormSmoothBornCoefficient, norm_div]
        exact div_le_div_of_nonneg_right hsp_le (norm_nonneg _)
      have htot_N : (xseq N) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient (c₁ t) c₀ σ t k₀ N‖ ≤ head_cap N := by
        dsimp only [head_cap]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hbc_le1 hrn_le))
          (Real.rpow_nonneg hx_pos.le α)
      have hle_sum : head_cap N ≤ ∑ k ∈ Finset.range N_den, head_cap k :=
        Finset.single_le_sum (f := head_cap) (fun k _ => by
          dsimp only [head_cap]; have : 0 ≤ xseq k := by dsimp only [xseq]; positivity
          positivity) hmem
      dsimp only [C_all]
      linarith only [htot_N, hle_sum]

/-- **`BoundedClockL1WidthReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`:**
on any compact clock window `[t₁, t₂] ⊂ ℝ \ {0}` (`t₁ < t₂`, `0 ∉ [t₁, t₂]`), bounded-shift `L¹`
averaging reads the exact global zero width `zetaZeroWidth`. -/
theorem isRuler_boundedClockL1WidthReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth
      (Ico 0 (1 / 2)) (BoundedClockL1WidthReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hc_ge : 1 / 2 ≤ 1 / 2 + β := by linarith only [hβ0]
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hc_ge]
  exact ⟨fun hsup => boundedClockL2WidthReading_imp_l1 ht k₀ β
      (boundedClockL2WidthReading_of_zeroReSup_le hσ0 hσ1 ht k₀ hsup),
    zeroReSup_le_one_sub_of_boundedClockL1 hσ0 hσ1 ht h0 hk₀ hβ0 hβ_half⟩

/-- **`BoundedClockL2WidthReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`.** -/
theorem isRuler_boundedClockL2WidthReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth
      (Ico 0 (1 / 2)) (BoundedClockL2WidthReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hc_ge : 1 / 2 ≤ 1 / 2 + β := by linarith only [hβ0]
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hc_ge]
  exact ⟨boundedClockL2WidthReading_of_zeroReSup_le hσ0 hσ1 ht k₀,
    fun hL2 => zeroReSup_le_one_sub_of_boundedClockL1 hσ0 hσ1 ht h0 hk₀ hβ0 hβ_half
      (boundedClockL2WidthReading_imp_l1 ht k₀ β hL2)⟩

/-- **Bounded-clock `L¹` width reading at `β = 0` is unconditionally equivalent to `RiemannHypothesis`.** -/
theorem boundedClockL1WidthReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BoundedClockL1WidthReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  have ht₁_ne : t₁ ≠ 0 := (clock_window_abs_bounds ht h0).2.2 t₁ ⟨le_rfl, ht.le⟩ |>.2.2
  rw [← bornModeWidthReading_zero_iff_riemannHypothesis hσ0 hσ1 ht₁_ne hk₀]
  exact (isRuler_boundedClockL1WidthReading hσ0 hσ1 ht h0 hk₀).congr
    (isRuler_bornModeWidthReading hσ0 hσ1 ht₁_ne hk₀) ⟨le_rfl, by norm_num⟩

/-- **Bounded-clock `L²` width reading at `β = 0` is unconditionally equivalent to `RiemannHypothesis`.** -/
theorem boundedClockL2WidthReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BoundedClockL2WidthReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  have ht₁_ne : t₁ ≠ 0 := (clock_window_abs_bounds ht h0).2.2 t₁ ⟨le_rfl, ht.le⟩ |>.2.2
  rw [← bornModeWidthReading_zero_iff_riemannHypothesis hσ0 hσ1 ht₁_ne hk₀]
  exact (isRuler_boundedClockL2WidthReading hσ0 hσ1 ht h0 hk₀).congr
    (isRuler_bornModeWidthReading hσ0 hσ1 ht₁_ne hk₀) ⟨le_rfl, by norm_num⟩

/-- **Unconditional Stage-2 seed (`59987 / 160000`) on `BoundedClockL2WidthReading`.** -/
theorem boundedClockL2WidthReading_stage2_seed
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BoundedClockL2WidthReading σ t₁ t₂ k₀ (59987 / 160000) :=
  (isRuler_boundedClockL2WidthReading hσ0 hσ1 ht h0 hk₀ (59987 / 160000) ⟨by norm_num, by norm_num⟩).mp
    zetaZeroWidth_le_stage2_vertex

/-! ### Section 3: Zeta-Free Bandwidth-Truncation Phase Diagram Across All `0 < α < 1 / 2` -/

/-- Prime-head-truncated single-mode Born residual subtracting primes `p ≤ P` and the smooth
integral `(∫_2^{N+2} u^{-(2σ - i k₀ t)} / log u du) / bornMass σ N`. At `P = 1`, no primes are
removed (`(primes N).filter (1 < ·) = primes N`). -/
def headTruncatedBornResidual (σ t : ℝ) (k₀ : ℤ) (P N : ℕ) : ℂ :=
  ((∑ p ∈ (primes N).filter (fun p => P < p), (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) -
    ∫ u in (2 : ℝ)..((N + 2 : ℕ) : ℝ),
      (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) / (Real.log u : ℂ)) /
    (bornMass σ N : ℂ)

/-- Normalized root-mean-square over the symmetric clock window `[-T, T]`. -/
def clockWindowRMS (T : ℝ) (g : ℝ → ℂ) : ℝ :=
  Real.sqrt ((1 / (2 * T)) * ∫ t in (-T)..T, ‖g t‖ ^ 2)

/-- Critical small-prime head-truncation exponent `η_c(σ, α)` governing `ζ`-free root-mean-square
power decay `(N + 2)^α · clockWindowRMS ((N + 2)^θ) → 0`:
`0` on `σ ≤ 1 / 4` or `α ≤ 1 - 2σ`, and `1 - (1 - 2α) / (4σ - 1) ∈ (0, 1)` on `1 / 4 < σ < 1 / 2`,
`1 - 2σ < α < 1 / 2`. -/
def criticalHeadExponent (σ α : ℝ) : ℝ :=
  if σ ≤ 1 / 4 then 0 else max 0 (1 - (1 - 2 * α) / (4 * σ - 1))

/-- Across the entire strip `0 < σ < 1 / 2` and every target exponent `0 < α < 1 / 2`, the critical
head-truncation exponent satisfies `0 ≤ criticalHeadExponent σ α < 1` (strictly sublinear head). -/
theorem criticalHeadExponent_lt_one
    {σ α : ℝ} (_hσ0 : 0 < σ) (_hσ1 : σ < 1 / 2) (_hα0 : 0 < α) (hα_half : α < 1 / 2) :
    0 ≤ criticalHeadExponent σ α ∧ criticalHeadExponent σ α < 1 := by
  unfold criticalHeadExponent
  split_ifs with hσ_q
  · exact ⟨le_rfl, zero_lt_one⟩
  · have h4σ : 0 < 4 * σ - 1 := by linarith only [not_le.mp hσ_q]
    have h12α : 0 < 1 - 2 * α := by linarith only [hα_half]
    have hpos : 0 < (1 - 2 * α) / (4 * σ - 1) := div_pos h12α h4σ
    exact ⟨le_max_left _ _, max_lt zero_lt_one (by linarith only [hpos])⟩

private theorem fejer_cos_integral_eval {T : ℝ} (hT : 0 < T) (Δ : ℝ) :
    0 ≤ (∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * Δ)) ∧
      (Δ = 0 → (∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * Δ)) = T) := by
  have hcont : Continuous (fun t : ℝ => (1 - |t| / T) * Real.cos (t * Δ)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-T) 0) (hcont.intervalIntegrable (μ := volume) 0 T)).symm
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hpos_int : (∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * 0)) = T / 2 := by
      have hcongr : (∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * 0)) =
          ∫ t in (0 : ℝ)..T, (1 - t / T) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [abs_of_nonneg ht.1, mul_zero, Real.cos_zero, mul_one]
      rw [hcongr]
      have hint : IntervalIntegrable (fun t : ℝ => 1 - t / T) volume 0 T := by
        exact (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hd : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt (fun x : ℝ => x - x ^ 2 / (2 * T)) (1 - t / T) t := fun t _ => by
        have hd1 := hasDerivAt_id' t
        have hd2 := ((hasDerivAt_id' t).pow 2).div_const (2 * T)
        exact (hd1.sub hd2).congr_deriv (by field_simp [hT.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      field_simp [hT.ne']; ring
    have hneg_int : (∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos (t * 0)) = T / 2 := by
      have hcongr : (∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos (t * 0)) =
          ∫ t in (-T)..(0 : ℝ), (1 + t / T) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith only [hT])] at ht
        rw [abs_of_nonpos ht.2, mul_zero, Real.cos_zero, mul_one]; ring
      rw [hcongr]
      have hint : IntervalIntegrable (fun t : ℝ => 1 + t / T) volume (-T) 0 :=
        (by fun_prop : Continuous _).intervalIntegrable (-T) 0
      have hd : ∀ t ∈ Set.uIcc (-T) 0,
          HasDerivAt (fun x : ℝ => x + x ^ 2 / (2 * T)) (1 + t / T) t := fun t _ => by
        have hd1 := hasDerivAt_id' t
        have hd2 := ((hasDerivAt_id' t).pow 2).div_const (2 * T)
        exact (hd1.add hd2).congr_deriv (by field_simp [hT.ne']; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      field_simp [hT.ne']; ring
    rw [hsplit, hneg_int, hpos_int, add_halves]
    exact ⟨hT.le, fun _ => rfl⟩
  · have hpos_int : (∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * Δ)) =
        (1 - Real.cos (T * Δ)) / (T * Δ ^ 2) := by
      have hcongr : (∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * Δ)) =
          ∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * Δ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [abs_of_nonneg ht.1]
      rw [hcongr]
      have hint : IntervalIntegrable (fun t : ℝ => (1 - t / T) * Real.cos (t * Δ)) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      let F_pos : ℝ → ℝ := fun x =>
        (1 - x / T) * Real.sin (x * Δ) / Δ - Real.cos (x * Δ) / (T * Δ ^ 2)
      have hd : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt F_pos ((1 - t / T) * Real.cos (t * Δ)) t := fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x / T) (-(1 / T)) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const T)).congr_deriv (by ring)
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * Δ)) (Real.cos (t * Δ) * Δ) t :=
          (((hasDerivAt_id' t).mul_const Δ).sin).congr_deriv (by ring)
        have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * Δ)) (-Real.sin (t * Δ) * Δ) t :=
          (((hasDerivAt_id' t).mul_const Δ).cos).congr_deriv (by ring)
        exact (((hlin.mul hsin).div_const Δ).sub (hcos.div_const (T * Δ ^ 2))).congr_deriv
          (by field_simp [hT.ne', hΔ]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F_pos]
      rw [div_self hT.ne', sub_self, zero_mul, zero_div, zero_sub, zero_mul, Real.sin_zero,
        mul_zero, zero_div, Real.cos_zero]
      field_simp [hT.ne', hΔ]; ring
    have hneg_int : (∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos (t * Δ)) =
        (1 - Real.cos (T * Δ)) / (T * Δ ^ 2) := by
      have hcongr : (∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos (t * Δ)) =
          ∫ t in (-T)..(0 : ℝ), (1 + t / T) * Real.cos (t * Δ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith only [hT])] at ht
        rw [abs_of_nonpos ht.2]; ring
      rw [hcongr]
      have hint : IntervalIntegrable (fun t : ℝ => (1 + t / T) * Real.cos (t * Δ)) volume (-T) 0 :=
        (by fun_prop : Continuous _).intervalIntegrable (-T) 0
      let F_neg : ℝ → ℝ := fun x =>
        (1 + x / T) * Real.sin (x * Δ) / Δ + Real.cos (x * Δ) / (T * Δ ^ 2)
      have hd : ∀ t ∈ Set.uIcc (-T) 0,
          HasDerivAt F_neg ((1 + t / T) * Real.cos (t * Δ)) t := fun t _ => by
        have hlin : HasDerivAt (fun x : ℝ => 1 + x / T) (1 / T) t :=
          ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const T)).congr_deriv (by ring)
        have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * Δ)) (Real.cos (t * Δ) * Δ) t :=
          (((hasDerivAt_id' t).mul_const Δ).sin).congr_deriv (by ring)
        have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * Δ)) (-Real.sin (t * Δ) * Δ) t :=
          (((hasDerivAt_id' t).mul_const Δ).cos).congr_deriv (by ring)
        exact (((hlin.mul hsin).div_const Δ).add (hcos.div_const (T * Δ ^ 2))).congr_deriv
          (by field_simp [hT.ne', hΔ]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F_neg]
      have hcos_even : Real.cos (-T * Δ) = Real.cos (T * Δ) := by
        rw [show -T * Δ = -(T * Δ) by ring, Real.cos_neg]
      rw [zero_mul, Real.sin_zero, Real.cos_zero, hcos_even]
      field_simp [hT.ne', hΔ]; ring
    rw [hsplit, hneg_int, hpos_int]
    have h1cos : 0 ≤ 1 - Real.cos (T * Δ) := sub_nonneg.mpr (Real.cos_le_one (T * Δ))
    have hden_pos : 0 < T * Δ ^ 2 := mul_pos hT (sq_pos_of_ne_zero hΔ)
    exact ⟨add_nonneg (div_nonneg h1cos hden_pos.le) (div_nonneg h1cos hden_pos.le),
      fun h0 => absurd h0 hΔ⟩

/-- **Fejér-kernel positivity lower bound on `[-T, T]` (`T > 0`):** for any finite set `S : Finset ℕ`,
nonnegative real weights `w : ℕ → ℝ` (`0 ≤ w p` on `S`), and arbitrary real frequencies `ξ : ℕ → ℝ`,
the normalized mean square on `[-T, T]` is at least `(1 / 2) ∑_{p ∈ S} w(p)²`, uniformly for **every**
`T > 0` with zero minimum-spacing assumption on `ξ`. -/
theorem fejer_positivity_window_mean_square_ge_half_diag
    {T : ℝ} (hT : 0 < T) (S : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (ξ : ℕ → ℝ) :
    (1 / 2) * (∑ p ∈ S, (w p) ^ 2) ≤
      (1 / (2 * T)) *
        ∫ t in (-T)..T,
          ‖∑ p ∈ S, (w p : ℂ) * Complex.exp (((t * ξ p : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  let Z : ℝ → ℂ := fun t => ∑ p ∈ S, (w p : ℂ) * Complex.exp (((t * ξ p : ℝ) : ℂ) * Complex.I)
  have hZ_cont : Continuous Z := continuous_finsetSum S fun p _ => by fun_prop
  have hle_T : -T ≤ T := by linarith only [hT]
  have hfejer_le : (∫ t in (-T)..T, (1 - |t| / T) * ‖Z t‖ ^ 2) ≤
      ∫ t in (-T)..T, ‖Z t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on hle_T
      (by refine (Continuous.mul (by fun_prop) (hZ_cont.norm.pow 2)).intervalIntegrable (μ := volume) (-T) T)
      ((hZ_cont.norm.pow 2).intervalIntegrable (μ := volume) (-T) T) fun t _ => ?_
    have h1_le : 1 - |t| / T ≤ 1 := sub_le_self 1 (div_nonneg (abs_nonneg t) hT.le)
    exact mul_le_of_le_one_left (sq_nonneg ‖Z t‖) h1_le
  -- Pointwise expansion of `‖Z t‖²` into double cosine sum.
  have hnorm_sq_eq : ∀ t : ℝ,
      ‖Z t‖ ^ 2 = ∑ p ∈ S, ∑ q ∈ S, w p * w q * Real.cos (t * (ξ p - ξ q)) := by
    intro t
    have hnsq : ‖Z t‖ ^ 2 = (Z t * starRingEnd ℂ (Z t)).re := by
      rw [← Complex.normSq_eq_norm_sq]
      have hc := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := Z t))
      rwa [Complex.ofReal_re, mul_comm] at hc
    rw [hnsq]
    have hconj_Z : starRingEnd ℂ (Z t) =
        ∑ q ∈ S, (w q : ℂ) * Complex.exp (((-(t * ξ q) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [Z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    have hprod_re : (Z t * starRingEnd ℂ (Z t)).re =
        ∑ p ∈ S, ∑ q ∈ S, w p * w q * Real.cos (t * (ξ p - ξ q)) := by
      rw [hconj_Z]
      dsimp only [Z]
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hterm : (w p : ℂ) * Complex.exp (((t * ξ p : ℝ) : ℂ) * Complex.I) *
          ((w q : ℂ) * Complex.exp (((-(t * ξ q) : ℝ) : ℂ) * Complex.I)) =
          ((w p * w q : ℝ) : ℂ) * Complex.exp (((t * (ξ p - ξ q) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    exact hprod_re
  have hint_expand : (∫ t in (-T)..T, (1 - |t| / T) * ‖Z t‖ ^ 2) =
      ∑ p ∈ S, ∑ q ∈ S,
        w p * w q * ∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * (ξ p - ξ q)) := by
    have hcongr : (fun t : ℝ => (1 - |t| / T) * ‖Z t‖ ^ 2) =
        fun t : ℝ => ∑ p ∈ S, ∑ q ∈ S,
          (w p * w q) * ((1 - |t| / T) * Real.cos (t * (ξ p - ξ q))) := by
      ext t; rw [hnorm_sq_eq t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _
      · exact fun q _ => (by fun_prop : Continuous _).intervalIntegrable (μ := volume) (-T) T
    · exact fun p _ =>
        (continuous_finsetSum S fun q _ => by fun_prop).intervalIntegrable (μ := volume) (-T) T
  have hdiag_le : T * (∑ p ∈ S, (w p) ^ 2) ≤
      ∑ p ∈ S, ∑ q ∈ S,
        w p * w q * ∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * (ξ p - ξ q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsingle := Finset.single_le_sum
      (f := fun q => w p * w q * ∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * (ξ p - ξ q)))
      (fun q hq => mul_nonneg (mul_nonneg (hw p hp) (hw q hq))
        (fejer_cos_integral_eval hT (ξ p - ξ q)).1) hp
    have hdiag_p : w p * w p * (∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * (ξ p - ξ p))) =
        T * (w p) ^ 2 := by
      rw [sub_self, (fejer_cos_integral_eval hT 0).2 rfl]; ring
    rwa [hdiag_p] at hsingle
  have htot_T : T * (∑ p ∈ S, (w p) ^ 2) ≤ ∫ t in (-T)..T, ‖Z t‖ ^ 2 :=
    hdiag_le.trans (hint_expand.symm.le.trans hfejer_le)
  have hmul := mul_le_mul_of_nonneg_left htot_T (by positivity : 0 ≤ 1 / (2 * T))
  refine le_trans (le_of_eq ?_) hmul
  field_simp [hT.ne']

-- 100% `ζ`-free elementary Chebyshev bounds on `Chebyshev.theta` and `bornMass`.
private theorem zetaFree_theta_four_mul_sub_ge {y : ℝ} (hy : (100 : ℝ) ^ 4 ≤ y) :
    y / 2 ≤ Chebyshev.theta y ∧ y / 2 ≤ Chebyshev.theta (4 * y) - Chebyshev.theta y := by
  have hy1 : 1 ≤ y := by norm_num at hy; linarith only [hy]
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hquarter_ge100 : ∀ z : ℝ, (100 : ℝ) ^ 4 ≤ z → 100 ≤ z ^ (1 / 4 : ℝ) := by
    intro z hz
    have h100_eq : (100 : ℝ) = ((100 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [h100_eq]
    exact Real.rpow_le_rpow (by norm_num) hz (by norm_num)
  have htheta_half : ∀ z : ℝ, (100 : ℝ) ^ 4 ≤ z → z / 2 ≤ Chebyshev.theta z := by
    intro z hz
    have hz1 : 1 ≤ z := by norm_num at hz; linarith only [hz]
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    have hq100 : 100 ≤ z ^ (1 / 4 : ℝ) := hquarter_ge100 z hz
    have hz_split : z = z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hz_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have hz34_le : z ^ (3 / 4 : ℝ) ≤ z / 100 := by
      have hm := mul_le_mul_of_nonneg_right hq100 (Real.rpow_nonneg hz_pos.le (3 / 4 : ℝ))
      rw [← hz_split] at hm
      linarith only [hm]
    have hlog_z : Real.log z ≤ 4 * z ^ (1 / 4 : ℝ) := by
      have hb := Real.log_le_rpow_div hz_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith only [hb, show z ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * z ^ (1 / 4 : ℝ) by ring]
    have hsqrt_log : 2 * Real.sqrt z * Real.log z ≤ (8 / 100) * z := by
      have hlog_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
      rw [Real.sqrt_eq_rpow]
      have hm : z ^ (1 / 2 : ℝ) * Real.log z ≤ 4 * z ^ (3 / 4 : ℝ) := by
        calc z ^ (1 / 2 : ℝ) * Real.log z
            ≤ z ^ (1 / 2 : ℝ) * (4 * z ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_z (Real.rpow_nonneg hz_pos.le _)
          _ = 4 * (z ^ (1 / 2 : ℝ) * z ^ (1 / 4 : ℝ)) := by ring
          _ = 4 * z ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hz_pos, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
      linarith only [hm, hz34_le]
    have hlog_z2 : Real.log (z + 2) ≤ (8 / 100) * z := by
      have hz2_le : z + 2 ≤ 2 * z := by norm_num at hz; linarith only [hz]
      have hb := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * z) (by norm_num : (0 : ℝ) < 1 / 4)
      have h1 : Real.log (z + 2) ≤ 4 * (2 * z) ^ (1 / 4 : ℝ) :=
        (Real.log_le_log (by positivity) hz2_le).trans
          (hb.trans_eq (by ring))
      have h2_rp : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
      have h2z_rp : (2 * z) ^ (1 / 4 : ℝ) ≤ 2 * z ^ (3 / 4 : ℝ) := by
        rw [Real.mul_rpow zero_le_two hz_pos.le]
        exact mul_le_mul h2_rp (Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num))
          (Real.rpow_nonneg hz_pos.le _) zero_le_two
      linarith only [h1, h2z_rp, hz34_le]
    have hge := Chebyshev.theta_ge' hz1
    have hlg2_gt : (693 / 1000 : ℝ) < Real.log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    have hz_ge100 : (100 : ℝ) ≤ z := by norm_num at hz; linarith only [hz]
    have hmain_term : (68 / 100) * z ≤ (z - 1) * Real.log 2 := by
      have hsub_nn : 0 ≤ z - 1 := by linarith only [hz1]
      have hm : (z - 1) * (693 / 1000) ≤ (z - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlg2_gt.le hsub_nn
      linarith only [hm, hz_ge100]
    linarith only [hge, hmain_term, hlog_z2, hsqrt_log, hz_pos]
  refine ⟨htheta_half y hy, ?_⟩
  have h4y : 2 * y ≤ Chebyshev.theta (4 * y) := by
    have h := htheta_half (4 * y) (by linarith only [hy])
    linarith only [h]
  have hy_up : Chebyshev.theta y ≤ (14 / 10) * y := by
    have hb := Chebyshev.theta_le_log4_mul_x hy_pos.le
    have hlg4 : Real.log 4 ≤ 14 / 10 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      linarith only [this]
    exact hb.trans (mul_le_mul_of_nonneg_right hlg4 hy_pos.le)
  linarith only [h4y, hy_up, hy_pos]

private theorem zetaFree_dyadic_shell_prime_card (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      4 * (2 : ℝ) ^ j / (j : ℝ) := by
  set S_j := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < (j : ℝ) * Real.log 2 := mul_pos hj_pos hlg2_pos
  have hsum_lo : (S_j.card : ℝ) * ((j : ℝ) * Real.log 2) ≤ ∑ p ∈ S_j, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_ge : 2 ^ j ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hcast : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hp_ge
    calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := (Real.log_pow 2 j).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (pow_pos zero_lt_two j) hcast
  have hsum_hi : ∑ p ∈ S_j, Real.log (p : ℝ) ≤ 4 * Real.log 2 * (2 : ℝ) ^ j := by
    have hsub : S_j ⊆ (Finset.Ioc 0 (2 ^ (j + 1))).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp_ico, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ico.mp hp_ico
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpp.pos, hp_hi.le⟩, hpp⟩
    have hle_th : ∑ p ∈ S_j, Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le)
    have hth_ub := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (by positivity)
    have hrhs : Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) = 4 * Real.log 2 * (2 : ℝ) ^ j := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      ring
    exact hle_th.trans (hth_ub.trans_eq hrhs)
  have htot := hsum_lo.trans hsum_hi
  refine (le_div_iff₀ hj_pos).mpr ?_
  have hm : (S_j.card : ℝ) * (j : ℝ) * Real.log 2 ≤ 4 * (2 : ℝ) ^ j * Real.log 2 := by
    linarith only [htot]
  exact le_of_mul_le_mul_right hm hlg2_pos

private theorem zetaFree_dyadic_shell_rpow_sum (γ : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hγ_or : 0 ≤ γ) :
    ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-γ) ≤
      4 * ((2 : ℝ) ^ (1 - γ)) ^ j / (j : ℝ) := by
  set S_j := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hterm : ∀ p ∈ S_j, (p : ℝ) ^ (-γ) ≤ ((2 : ℝ) ^ j) ^ (-γ) := fun p hp => by
    have hp_ge : (2 : ℝ) ^ j ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact Real.rpow_le_rpow_of_nonpos (pow_pos zero_lt_two j) hp_ge (neg_nonpos.mpr hγ_or)
  have hpow_id : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-γ) = ((2 : ℝ) ^ (1 - γ)) ^ j := by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - γ)) j,
      ← Real.rpow_mul zero_le_two]
    congr 1; ring
  calc ∑ p ∈ S_j, (p : ℝ) ^ (-γ)
      ≤ ∑ _p ∈ S_j, ((2 : ℝ) ^ j) ^ (-γ) := Finset.sum_le_sum hterm
    _ = (S_j.card : ℝ) * ((2 : ℝ) ^ j) ^ (-γ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (2 : ℝ) ^ j / (j : ℝ)) * ((2 : ℝ) ^ j) ^ (-γ) :=
        mul_le_mul_of_nonneg_right (zetaFree_dyadic_shell_prime_card j hj)
          (Real.rpow_nonneg (pow_nonneg zero_le_two j) _)
    _ = 4 * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-γ)) / (j : ℝ) := by ring
    _ = 4 * ((2 : ℝ) ^ (1 - γ)) ^ j / (j : ℝ) := by rw [hpow_id]

private theorem primes_filter_subset_dyadic_biUnion (P N : ℕ) :
    let j₀ := Nat.log 2 (max 2 P)
    let L := Nat.log 2 (N + 2) + 1
    (primes N).filter (fun p => P < p) ⊆
      (Finset.Ico j₀ L).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
  intro j₀ L p hp
  obtain ⟨hp_pr, hP_lt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp_lt_N3, hpp⟩ := Nat.mem_primesBelow.mp hp_pr
  have hp_ge_max : max 2 P ≤ p := max_le hpp.two_le (by omega)
  set j := Nat.log 2 p
  have hj_lo : j₀ ≤ j := Nat.log_mono_right hp_ge_max
  have hj_hi : j < L := Nat.lt_succ_of_le (Nat.log_mono_right (by omega : p ≤ N + 2))
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨Nat.pow_log_le_self 2 hpp.pos.ne', Nat.lt_pow_succ_log_self one_lt_two p⟩, hpp⟩

private theorem sum_primes_filter_le_dyadic_shells {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (P N : ℕ) :
    let j₀ := Nat.log 2 (max 2 P)
    let L := Nat.log 2 (N + 2) + 1
    ∑ p ∈ (primes N).filter (fun p => P < p), f p ≤
      ∑ j ∈ Finset.Ico j₀ L, ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, f p := by
  intro j₀ L
  have hpw : Set.PairwiseDisjoint (↑(Finset.Ico j₀ L))
      (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg (primes_filter_subset_dyadic_biUnion P N)
    fun p _ _ => hf p).trans_eq (Finset.sum_biUnion hpw)

/-- **100% `ζ`-free explicit Chebyshev bounds on `bornMass σ N` (`0 < σ < 1 / 2`):**
proved purely from `Chebyshev.theta_ge'` and `Chebyshev.theta_le_log4_mul_x` (with zero reference
to `riemannZeta`, `zeroReSup`, or PNT), there exists `C_up > 0` depending only on `σ` such that for
all `N ≥ 400000000`:
`(1 / 8) * (N + 2)^{1 - 2σ} / log(N + 2) ≤ bornMass σ N ≤ C_up * (N + 2)^{1 - 2σ} / log(N + 2)`. -/
theorem zetaFree_bornMass_chebyshev_bounds
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ N : ℕ, 400000000 ≤ N →
        (1 / 8) * ((N + 2 : ℕ) : ℝ) ^ (1 - 2 * σ) / Real.log ((N + 2 : ℕ) : ℝ) ≤ bornMass σ N ∧
          bornMass σ N ≤ C_up * ((N + 2 : ℕ) : ℝ) ^ (1 - 2 * σ) / Real.log ((N + 2 : ℕ) : ℝ) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  set q : ℝ := (2 : ℝ) ^ a
  have hq_gt1 : 1 < q := Real.one_lt_rpow one_lt_two ha0
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  set C_half : ℝ := 2 / a
  set C_up : ℝ := 4 * (q / (q - 1)) * C_half + 12 * Real.log 2 * (q / (q - 1)) + 1
  refine ⟨C_up, by dsimp only [C_up, C_half]; have := Real.log_pos one_lt_two; positivity, fun N hN => ?_⟩
  set x : ℝ := ((N + 2 : ℕ) : ℝ)
  have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
  have hx_pos : 0 < x := by linarith only [hx_ge]
  have hx1 : 1 < x := by linarith only [hx_ge]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  refine ⟨?_, ?_⟩
  · -- Lower bound via `(x / 4, x]` and `zetaFree_theta_four_mul_sub_ge`.
    set y : ℝ := x / 4
    have hy_ge : (100 : ℝ) ^ 4 ≤ y := by dsimp only [y]; norm_num; linarith only [hx_ge]
    have hy_le_N2 : ⌊y⌋₊ ≤ N + 2 := Nat.floor_le_of_le (by dsimp only [y, x]; linarith only [hx_ge])
    set S_hi := (Finset.Ioc ⌊y⌋₊ (N + 2)).filter Nat.Prime
    have hS_sub : S_hi ⊆ primes N := by
      intro p hp
      obtain ⟨hp_ioc, hpp⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by have := (Finset.mem_Ioc.mp hp_ioc).2; omega, hpp⟩
    have htheta_diff : ∑ p ∈ S_hi, Real.log (p : ℝ) = Chebyshev.theta x - Chebyshev.theta y := by
      have htx : Chebyshev.theta x = ∑ p ∈ (Finset.Ioc 0 (N + 2)).filter Nat.Prime, Real.log (p : ℝ) := by
        dsimp only [x]; rw [Chebyshev.theta, Nat.floor_natCast]
      rw [htx, Chebyshev.theta]
      have hunion : (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime ∪ S_hi =
          (Finset.Ioc 0 (N + 2)).filter Nat.Prime := by
        ext p; simp only [S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨fun h => h.elim (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨h0, h1.trans hy_le_N2⟩, hp⟩)
            (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨by omega, h1⟩, hp⟩),
          fun ⟨⟨h0, h1⟩, hp⟩ => by
            by_cases hpy : p ≤ ⌊y⌋₊
            · exact Or.inl ⟨⟨h0, hpy⟩, hp⟩
            · exact Or.inr ⟨⟨Nat.lt_of_not_ge hpy, h1⟩, hp⟩⟩
      have hdisj : Disjoint ((Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime) S_hi :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
          omega
      rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    have h4y_eq : 4 * y = x := by dsimp only [y]; ring
    have hth_ge : x / 8 ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
      have hb := (zetaFree_theta_four_mul_sub_ge hy_ge).2
      rw [h4y_eq] at hb
      rw [htheta_diff]
      dsimp only [y] at hb; linarith only [hb]
    have hbm_ge_hi : ∑ p ∈ S_hi, bornWeight σ p ≤ bornMass σ N :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun p _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hpt_lo : ∀ p ∈ S_hi,
        (x ^ (-(2 * σ)) / Real.log x) * Real.log (p : ℝ) ≤ bornWeight σ p := by
      intro p hp
      obtain ⟨hp_ioc, hpp⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
      have hp_le_x : (p : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (Finset.mem_Ioc.mp hp_ioc).2
      have hlg_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      have hlg_ratio : Real.log (p : ℝ) / Real.log x ≤ 1 :=
        (div_le_one hlogx_pos).mpr (Real.log_le_log hp_pos hp_le_x)
      rw [bornWeight]
      calc (x ^ (-(2 * σ)) / Real.log x) * Real.log (p : ℝ)
          = x ^ (-(2 * σ)) * (Real.log (p : ℝ) / Real.log x) := by ring
        _ ≤ x ^ (-(2 * σ)) * 1 := mul_le_mul_of_nonneg_left hlg_ratio (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (-(2 * σ)) := mul_one _
        _ ≤ (p : ℝ) ^ (-(2 * σ)) := Real.rpow_le_rpow_of_nonpos hp_pos hp_le_x (by linarith only [hσ0])
    have hsum_lo : (x ^ (-(2 * σ)) / Real.log x) * (x / 8) ≤ ∑ p ∈ S_hi, bornWeight σ p := by
      calc (x ^ (-(2 * σ)) / Real.log x) * (x / 8)
          ≤ (x ^ (-(2 * σ)) / Real.log x) * ∑ p ∈ S_hi, Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left hth_ge (by positivity)
        _ = ∑ p ∈ S_hi, (x ^ (-(2 * σ)) / Real.log x) * Real.log (p : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ S_hi, bornWeight σ p := Finset.sum_le_sum hpt_lo
    have hxa_id : (x ^ (-(2 * σ)) / Real.log x) * (x / 8) =
        (1 / 8) * x ^ (1 - 2 * σ) / Real.log x := by
      have h1 : x ^ (1 - 2 * σ) = x ^ (-(2 * σ)) * x := by
        rw [show 1 - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one]
      rw [h1]; ring
    exact (hxa_id ▸ hsum_lo).trans hbm_ge_hi
  · -- Upper bound via dyadic shells `[2^j, 2^{j+1})` split at `L / 2`.
    set L : ℕ := Nat.log 2 (N + 2) + 1
    have hL_ge4 : 4 ≤ L := by
      have hlog_ge3 : 3 ≤ Nat.log 2 (N + 2) :=
        Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 3 ≤ N + 2)
      omega
    have hpr_eq : primes N = (primes N).filter (fun p => 1 < p) :=
      (Finset.filter_eq_self.mpr fun _ hp => (Nat.mem_primesBelow.mp hp).2.one_lt).symm
    have hbm_le_shells : bornMass σ N ≤
        ∑ j ∈ Finset.Ico 1 L, 4 * q ^ j / (j : ℝ) := by
      rw [bornMass, hpr_eq]
      have hsh1 := sum_primes_filter_le_dyadic_shells (f := bornWeight σ)
        (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) 1 N
      dsimp only at hsh1
      rw [show max 2 1 = 2 by omega, show Nat.log 2 2 = 1 by decide] at hsh1
      exact hsh1.trans (Finset.sum_le_sum fun j hj => by
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hb := zetaFree_dyadic_shell_rpow_sum (2 * σ) j hj1 (by positivity)
        rwa [show (2 : ℝ) ^ (1 - 2 * σ) = q from rfl] at hb)
    -- Geometric sum bound `∑_{j < M} q^j ≤ q^M / (q - 1)`.
    have hgeom_q : ∀ M : ℕ, ∑ j ∈ Finset.range M, q ^ j ≤ q ^ M / (q - 1) := by
      intro M
      have hid : (q - 1) * ∑ j ∈ Finset.range M, q ^ j = q ^ M - 1 := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
      exact (le_div_iff₀' hq1_pos).mpr (by rw [hid]; linarith only)
    set M_mid : ℕ := L / 2
    have hM_mid_ge2 : 2 ≤ M_mid := by dsimp only [M_mid]; omega
    have hM_mid_le_L : M_mid ≤ L := Nat.div_le_self L 2
    have hsplit_ico : ∑ j ∈ Finset.Ico 1 L, 4 * q ^ j / (j : ℝ) =
        (∑ j ∈ Finset.Ico 1 M_mid, 4 * q ^ j / (j : ℝ)) +
          ∑ j ∈ Finset.Ico M_mid L, 4 * q ^ j / (j : ℝ) :=
      (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M_mid) hM_mid_le_L).symm
    -- Low shells `1 ≤ j < L / 2`: `q^(L/2) ≤ q * x^(a/2)`.
    have h2_L1_le_x : (2 : ℝ) ^ (L - 1) ≤ x := by
      dsimp only [L, x]
      rw [Nat.add_sub_cancel]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 2 ≠ 0)
    have hq_mid_le : q ^ M_mid ≤ q * x ^ (a / 2) := by
      have h2_mid : ((2 : ℝ) ^ M_mid) ^ (2 : ℝ) ≤ 2 * x := by
        rw [← Real.rpow_natCast (2 : ℝ) M_mid, ← Real.rpow_mul zero_le_two,
          show (M_mid : ℝ) * 2 = ((2 * M_mid : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        have h2m_le : 2 * M_mid ≤ L := Nat.mul_div_le L 2
        have hpow_le : (2 : ℝ) ^ (2 * M_mid) ≤ (2 : ℝ) ^ L :=
          pow_le_pow_right₀ one_le_two h2m_le
        have hpow_L : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        linarith only [hpow_le, hpow_L, h2_L1_le_x]
      have h2_mid_sq : (2 : ℝ) ^ M_mid ≤ (2 * x) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) h2_mid (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_mul (pow_nonneg zero_le_two M_mid),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
      calc q ^ M_mid = ((2 : ℝ) ^ M_mid) ^ a := by
            dsimp only [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ a) M_mid, ← Real.rpow_mul zero_le_two,
              mul_comm a (M_mid : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
        _ ≤ ((2 * x) ^ (1 / 2 : ℝ)) ^ a :=
            Real.rpow_le_rpow (pow_nonneg zero_le_two M_mid) h2_mid_sq ha0.le
        _ = (2 : ℝ) ^ (a / 2) * x ^ (a / 2) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.mul_rpow zero_le_two hx_pos.le]
        _ ≤ q * x ^ (a / 2) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [ha0]))
              (Real.rpow_nonneg hx_pos.le _)
    have hxa_half_le : x ^ (a / 2) ≤ C_half * x ^ a / Real.log x := by
      have hb := Real.log_le_rpow_div hx_pos.le (half_pos ha0)
      have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx_pos.le (a / 2))
      have hrhs : (x ^ (a / 2) / (a / 2)) * x ^ (a / 2) = C_half * x ^ a := by
        dsimp only [C_half]
        have hadd : x ^ (a / 2) * x ^ (a / 2) = x ^ a := by rw [← Real.rpow_add hx_pos, add_halves]
        calc (x ^ (a / 2) / (a / 2)) * x ^ (a / 2)
            = (2 / a) * (x ^ (a / 2) * x ^ (a / 2)) := by ring
          _ = (2 / a) * x ^ a := by rw [hadd]
      rw [hrhs] at hmul
      exact (le_div_iff₀' hlogx_pos).mpr hmul
    have hlow_shells : ∑ j ∈ Finset.Ico 1 M_mid, 4 * q ^ j / (j : ℝ) ≤
        4 * (q / (q - 1)) * C_half * x ^ a / Real.log x := by
      have hsub_r : Finset.Ico 1 M_mid ⊆ Finset.range M_mid :=
        fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      have h1 : ∑ j ∈ Finset.Ico 1 M_mid, 4 * q ^ j / (j : ℝ) ≤
          4 * ∑ j ∈ Finset.range M_mid, q ^ j := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun j _ _ => by positivity)
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        exact div_le_self (by positivity) hj1
      calc ∑ j ∈ Finset.Ico 1 M_mid, 4 * q ^ j / (j : ℝ)
          ≤ 4 * (q ^ M_mid / (q - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left (hgeom_q M_mid) (by norm_num))
        _ ≤ 4 * ((q * x ^ (a / 2)) / (q - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_mid_le hq1_pos.le) (by norm_num)
        _ = 4 * (q / (q - 1)) * x ^ (a / 2) := by ring
        _ ≤ 4 * (q / (q - 1)) * (C_half * x ^ a / Real.log x) :=
            mul_le_mul_of_nonneg_left hxa_half_le (by positivity)
        _ = 4 * (q / (q - 1)) * C_half * x ^ a / Real.log x := by ring
    -- High shells `L / 2 ≤ j < L`: `1 / j ≤ 3 / L`, `L ≥ log x / log 2`, and `q^L ≤ q * x^a`.
    have hL_ge_log : Real.log x / Real.log 2 ≤ (L : ℝ) := by
      have hx_lt_2L : x < (2 : ℝ) ^ L := by
        dsimp only [x, L]
        exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (N + 2)
      have hlg_lt : Real.log x ≤ (L : ℝ) * Real.log 2 := by
        have h := Real.log_le_log hx_pos hx_lt_2L.le
        rwa [Real.log_pow] at h
      exact (div_le_iff₀ (Real.log_pos one_lt_two)).mpr hlg_lt
    have hqL_le : q ^ L ≤ q * x ^ a := by
      have h1 : q ^ (L - 1) ≤ x ^ a := by
        have h2 : q ^ (L - 1) = ((2 : ℝ) ^ (L - 1)) ^ a := by
          dsimp only [q]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ a) (L - 1), ← Real.rpow_mul zero_le_two,
            mul_comm a ((L - 1 : ℕ) : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rw [h2]
        exact Real.rpow_le_rpow (pow_nonneg zero_le_two _) h2_L1_le_x ha0.le
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hhigh_shells : ∑ j ∈ Finset.Ico M_mid L, 4 * q ^ j / (j : ℝ) ≤
        12 * Real.log 2 * (q / (q - 1)) * x ^ a / Real.log x := by
      have hL_le_3mid : (L : ℝ) ≤ 3 * (M_mid : ℝ) := by
        exact_mod_cast (by omega : L ≤ 3 * M_mid)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have hsub_r : Finset.Ico M_mid L ⊆ Finset.range L :=
        fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      have h1 : ∑ j ∈ Finset.Ico M_mid L, 4 * q ^ j / (j : ℝ) ≤
          (12 / (L : ℝ)) * ∑ j ∈ Finset.range L, q ^ j := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun j _ _ => by positivity)
        have hj_ge : (M_mid : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        have hj_pos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le (by positivity) hj_ge
        have hinv : 1 / (j : ℝ) ≤ 3 / (L : ℝ) := by
          rw [div_le_div_iff₀ hj_pos hL_pos]; linarith only [hL_le_3mid, hj_ge]
        calc 4 * q ^ j / (j : ℝ) = 4 * q ^ j * (1 / (j : ℝ)) := by ring
          _ ≤ 4 * q ^ j * (3 / (L : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (12 / (L : ℝ)) * q ^ j := by ring
      have hinv_L : 1 / (L : ℝ) ≤ Real.log 2 / Real.log x := by
        have hpos_div : 0 < Real.log x / Real.log 2 := div_pos hlogx_pos (Real.log_pos one_lt_two)
        have hb := one_div_le_one_div_of_le hpos_div hL_ge_log
        rwa [one_div_div] at hb
      calc ∑ j ∈ Finset.Ico M_mid L, 4 * q ^ j / (j : ℝ)
          ≤ (12 / (L : ℝ)) * (q ^ L / (q - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left (hgeom_q L) (by positivity))
        _ ≤ (12 * (Real.log 2 / Real.log x)) * ((q * x ^ a) / (q - 1)) := by
            rw [show 12 / (L : ℝ) = 12 * (1 / (L : ℝ)) by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_L (by norm_num))
              (div_le_div_of_nonneg_right hqL_le hq1_pos.le) (by positivity)
              (mul_nonneg (by norm_num) (div_nonneg (Real.log_pos one_lt_two).le hlogx_pos.le))
        _ = 12 * Real.log 2 * (q / (q - 1)) * x ^ a / Real.log x := by ring
    have hsum_both : (4 * (q / (q - 1)) * C_half + 12 * Real.log 2 * (q / (q - 1))) * x ^ a / Real.log x ≤
        C_up * x ^ a / Real.log x := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_up]; linarith only) (Real.rpow_nonneg hx_pos.le a))
        hlogx_pos.le
    linarith only [hbm_le_shells, hsplit_ico, hlow_shells, hhigh_shells, hsum_both,
      show 4 * (q / (q - 1)) * C_half * x ^ a / Real.log x +
          12 * Real.log 2 * (q / (q - 1)) * x ^ a / Real.log x =
        (4 * (q / (q - 1)) * C_half + 12 * Real.log 2 * (q / (q - 1))) * x ^ a / Real.log x by ring]

private theorem zetaFree_prime_tail_mean_square_bound
    (σ : ℝ) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (P N : ℕ) {T : ℝ} (hT1 : 1 ≤ T) :
    let S := (primes N).filter (fun p => P < p)
    (1 / (2 * T)) *
        (∫ t in (-T)..T,
          ‖∑ p ∈ S, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2) ≤
      30 * (1 / T) * (∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ)) +
        5 * (∑ p ∈ S, (p : ℝ) ^ (-(4 * σ))) := by
  intro S
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  set c : ℝ := (k₀ : ℝ)
  have hc_ne : c ≠ 0 := Int.cast_ne_zero.mpr hk₀
  have hc_abs_ge1 : 1 ≤ |c| := by
    have h1 : (1 : ℤ) ≤ |k₀| := Int.one_le_abs hk₀
    have h2 : (1 : ℝ) ≤ ((|k₀| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  have hc_abs_pos : 0 < |c| := lt_of_lt_of_le zero_lt_one hc_abs_ge1
  set U : ℝ := |c| * T
  have hU_ge1 : 1 ≤ U := by dsimp only [U]; nlinarith only [hc_abs_ge1, hT1]
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  let a_coeff : Fin (N + 2) → ℂ :=
    fun m => if ((m : ℕ) + 1) ∈ S then (bornWeight σ ((m : ℕ) + 1) : ℂ) else 0
  have hS_sub : S ⊆ Finset.Ico 1 (N + 3) := by
    intro p hp
    obtain ⟨hpp_lt, hpp⟩ := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_Ico.mpr ⟨hpp.one_le, hpp_lt⟩
  have hdir_eq : ∀ t : ℝ,
      _root_.RHTower.Sieve.dirPoly (N + 2) a_coeff (c * t) =
        ∑ p ∈ S, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀) := by
    intro t
    unfold _root_.RHTower.Sieve.dirPoly
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0) *
        Complex.exp (((c * t * Real.log ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I))]
    have hshift : (∑ j ∈ Finset.range (N + 2),
        (if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0) *
          Complex.exp (((c * t * Real.log ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) =
        ∑ p ∈ Finset.Ico 1 (N + 3),
          (if p ∈ S then (bornWeight σ p : ℂ) *
            Complex.exp (((c * t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) else 0) := by
      rw [show N + 3 = 1 + (N + 2) by omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j]
      split_ifs with hmem
      · congr 3; push_cast; ring
      · rw [zero_mul]
    rw [hshift, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; dsimp only [c]; push_cast; ring
  have hplain_sum : (∑ m : Fin (N + 2), ‖a_coeff m‖ ^ 2) = ∑ p ∈ S, (p : ℝ) ^ (-(4 * σ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0‖ ^ 2)]
    have hshift : (∑ j ∈ Finset.range (N + 2),
        ‖if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0‖ ^ 2) =
        ∑ p ∈ Finset.Ico 1 (N + 3), (if p ∈ S then (bornWeight σ p) ^ 2 else 0) := by
      rw [show N + 3 = 1 + (N + 2) by omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j]
      split_ifs with hmem
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp
    rw [hshift, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [bornWeight, ← Real.rpow_natCast ((p : ℝ) ^ (-(2 * σ))) 2,
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; push_cast; ring
  have hweight_sum : (∑ m : Fin (N + 2), (((m : ℕ) : ℝ) + 1) * ‖a_coeff m‖ ^ 2) =
      ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      ((j : ℝ) + 1) * ‖if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0‖ ^ 2)]
    have hshift : (∑ j ∈ Finset.range (N + 2),
        ((j : ℝ) + 1) * ‖if j + 1 ∈ S then (bornWeight σ (j + 1) : ℂ) else 0‖ ^ 2) =
        ∑ p ∈ Finset.Ico 1 (N + 3), (if p ∈ S then (p : ℝ) * (bornWeight σ p) ^ 2 else 0) := by
      rw [show N + 3 = 1 + (N + 2) by omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j]
      split_ifs with hmem
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        push_cast; ring
      · simp
    rw [hshift, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS_sub]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) :=
      Nat.cast_pos.mpr (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.pos
    have hbw2 : (bornWeight σ p) ^ 2 = (p : ℝ) ^ (-(4 * σ)) := by
      rw [bornWeight, ← Real.rpow_natCast ((p : ℝ) ^ (-(2 * σ))) 2, ← Real.rpow_mul hp_pos.le]
      congr 1; push_cast; ring
    calc (p : ℝ) * (bornWeight σ p) ^ 2
        = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(4 * σ)) := by rw [Real.rpow_one, hbw2]
      _ = (p : ℝ) ^ (1 - 4 * σ) := by rw [← Real.rpow_add hp_pos]; congr 1
  -- Change of variables `u = c * t` (`U = |c| * T ≥ 1`) in `integral_Icc_normSq_dirPoly_le_affine`.
  let g_dp : ℝ → ℝ := fun u => ‖_root_.RHTower.Sieve.dirPoly (N + 2) a_coeff u‖ ^ 2
  have hint_scale : (∫ t in (-T)..T,
      ‖∑ p ∈ S, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2) =
      (1 / |c|) * ∫ u in Set.Icc (-U) U, g_dp u := by
    have hcongr : (∫ t in (-T)..T,
        ‖∑ p ∈ S, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2) =
        ∫ t in (-T)..T, g_dp (c * t) :=
      intervalIntegral.integral_congr fun t _ => by dsimp only [g_dp]; rw [hdir_eq t]
    rw [hcongr, intervalIntegral.integral_comp_mul_left g_dp hc_ne, smul_eq_mul]
    have hle_U : -U ≤ U := by linarith only [hU_pos]
    have hioc_icc : (∫ u in (-U)..U, g_dp u) = ∫ u in Set.Icc (-U) U, g_dp u := by
      rw [intervalIntegral.integral_of_le hle_U, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
    · have habs : |c| = -c := abs_of_neg hc_neg
      have hl : c * -T = U := by dsimp only [U]; rw [habs]; ring
      have hr : c * T = -U := by dsimp only [U]; rw [habs]; ring
      rw [hl, hr, intervalIntegral.integral_symm, hioc_icc, habs]
      field_simp [hc_ne]
    · exact absurd hc0 hc_ne
    · have habs : |c| = c := abs_of_pos hc_pos
      have hl : c * -T = -U := by dsimp only [U]; rw [habs]; ring
      have hr : c * T = U := by dsimp only [U]; rw [habs]
      rw [hl, hr, hioc_icc, habs, one_div]
  rw [hint_scale]
  have haff := _root_.RHTower.Sieve.integral_Icc_normSq_dirPoly_le_affine a_coeff hU_ge1
  change (∫ u in Set.Icc (-U) U, g_dp u) ≤ _ at haff
  rw [hweight_sum, hplain_sum] at haff
  have hpi_le : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hexp_le : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hc1_le : 5 * Real.pi * Real.exp 1 ≤ 60 := by
    nlinarith only [hpi_le, hexp_le, Real.pi_pos, Real.exp_pos 1]
  have hc2_le : 5 * Real.pi / 2 ≤ 10 := by linarith only [hpi_le]
  set W₁ : ℝ := ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ)
  set W₀ : ℝ := ∑ p ∈ S, (p : ℝ) ^ (-(4 * σ))
  have hW₁_nn : 0 ≤ W₁ := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hW₀_nn : 0 ≤ W₀ := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have haff_num : (∫ u in Set.Icc (-U) U, g_dp u) ≤ 60 * W₁ + 10 * W₀ * U := by
    have hm1 := mul_le_mul_of_nonneg_right hc1_le hW₁_nn
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2_le hW₀_nn) hU_pos.le
    linarith only [haff, hm1, hm2]
  have hscale_le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left haff_num (one_div_nonneg.mpr hc_abs_pos.le))
    (by positivity : 0 ≤ 1 / (2 * T))
  have hrhs_eq : (1 / (2 * T)) * ((1 / |c|) * (60 * W₁ + 10 * W₀ * U)) =
      30 * (1 / (|c| * T)) * W₁ + 5 * W₀ := by
    dsimp only [U]
    field_simp [hT_pos.ne', hc_abs_pos.ne']
    ring
  rw [hrhs_eq] at hscale_le
  have hinv_cT : 1 / (|c| * T) ≤ 1 / T :=
    one_div_le_one_div_of_le hT_pos (by nlinarith only [hc_abs_ge1, hT_pos])
  have hw1_step : 30 * (1 / (|c| * T)) * W₁ ≤ 30 * (1 / T) * W₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_cT (by norm_num)) hW₁_nn
  linarith only [hscale_le, hw1_step]

private theorem zetaFree_weighted_sum_bound
    {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (P N : ℕ) :
    ∑ p ∈ (primes N).filter (fun p => P < p), (p : ℝ) ^ (1 - 4 * σ) ≤
      (1 + 1 / (2 - 4 * σ)) * ((N + 2 : ℕ) : ℝ) ^ (2 - 4 * σ) := by
  set S := (primes N).filter (fun p => P < p)
  set x : ℝ := ((N + 2 : ℕ) : ℝ)
  have hx_ge2 : (2 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
  have hx_pos : 0 < x := by linarith only [hx_ge2]
  have h24_pos : 0 < 2 - 4 * σ := by linarith only [hσ1]
  by_cases hσ_q : σ ≤ 1 / 4
  · have hexp_nn : 0 ≤ 1 - 4 * σ := by linarith only [hσ_q]
    have hS_sub : S ⊆ Finset.Ico 1 (N + 3) := fun p hp => by
      obtain ⟨hlt, hpp⟩ := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ico.mpr ⟨hpp.one_le, hlt⟩
    have hcard_le : (S.card : ℝ) ≤ x := by
      have hc : S.card ≤ (Finset.Ico 1 (N + 3)).card := Finset.card_le_card hS_sub
      rw [Nat.card_Ico, show N + 3 - 1 = N + 2 by omega] at hc
      dsimp only [x]; exact_mod_cast hc
    have hterm : ∀ p ∈ S, (p : ℝ) ^ (1 - 4 * σ) ≤ x ^ (1 - 4 * σ) := fun p hp => by
      have hp_le : (p : ℝ) ≤ x := by
        dsimp only [x]
        exact_mod_cast Nat.le_of_lt_succ (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
      exact Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le hexp_nn
    have hsum1 : ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ) ≤ x ^ (2 - 4 * σ) := by
      calc ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ)
          ≤ ∑ _p ∈ S, x ^ (1 - 4 * σ) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * x ^ (1 - 4 * σ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x * x ^ (1 - 4 * σ) := mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (1 : ℝ) * x ^ (1 - 4 * σ) := by rw [Real.rpow_one]
        _ = x ^ (2 - 4 * σ) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact hsum1.trans ((one_mul (x ^ (2 - 4 * σ))).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [div_pos zero_lt_one h24_pos])
        (Real.rpow_nonneg hx_pos.le _)))
  · have hexp_neg : 1 - 4 * σ < 0 := by linarith only [not_le.mp hσ_q]
    have hS_sub : S ⊆ Finset.Ioc 1 (N + 2) := fun p hp => by
      obtain ⟨hlt, hpp⟩ := Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨hpp.one_lt, by omega⟩
    have hstep_int : ∀ m ∈ Finset.Ioc 1 (N + 2),
        (m : ℝ) ^ (1 - 4 * σ) ≤ ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (1 - 4 * σ) := by
      intro m hm
      obtain ⟨hm1, _⟩ := Finset.mem_Ioc.mp hm
      set a0 : ℝ := ((m - 1 : ℕ) : ℝ)
      set a1 : ℝ := (m : ℝ)
      have ha0_ge1 : 1 ≤ a0 := by dsimp only [a0]; exact_mod_cast (by omega : 1 ≤ m - 1)
      have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; exact_mod_cast (by omega : m - 1 ≤ m)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (1 - 4 * σ)) volume a0 a1 :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [ha0_ge1, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc ha01
      have hm_int := intervalIntegral.integral_mono_on ha01
        (intervalIntegrable_const (c := a1 ^ (1 - 4 * σ))) hint fun u hu =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (ha0_ge1.trans hu.1)) hu.2 hexp_neg.le
      have hlen : a1 - a0 = 1 := by
        dsimp only [a0, a1]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
      simpa only [intervalIntegral.integral_const, hlen, one_smul] using hm_int
    have hadj : ∀ M : ℕ, 1 ≤ M →
        (∑ m ∈ Finset.Ioc 1 M, ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (1 - 4 * σ)) =
          ∫ u in (1 : ℝ)..(M : ℝ), u ^ (1 - 4 * σ) := by
      intro M hM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
      induction d with
      | zero => simp
      | succ d ih =>
        have h1d : 1 ≤ 1 + d := by omega
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ioc_succ_top h1d, ih h1d,
          show (1 + d + 1 - 1 : ℕ) = 1 + d by omega]
        have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (1 - 4 * σ)) volume 1 ((1 + d : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast h1d)
        have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (1 - 4 * σ)) volume
            ((1 + d : ℕ) : ℝ) (((1 + d) + 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by have : (1 : ℝ) ≤ ((1 + d : ℕ) : ℝ) := by exact_mod_cast h1d
                       linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : 1 + d ≤ 1 + d + 1))
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hint_tot : (∫ u in (1 : ℝ)..x, u ^ (1 - 4 * σ)) ≤ x ^ (2 - 4 * σ) / (2 - 4 * σ) := by
      have h1x : 1 ≤ x := by linarith only [hx_ge2]
      have hint : IntervalIntegrable (fun u : ℝ => u ^ ((2 - 4 * σ) - 1)) volume 1 x :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc h1x
      have hd : ∀ u ∈ Set.uIcc 1 x,
          HasDerivAt (fun y : ℝ => y ^ (2 - 4 * σ) / (2 - 4 * σ)) (u ^ ((2 - 4 * σ) - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le h1x] at hu
        have hu0 : 0 < u := by linarith only [hu.1]
        exact ((Real.hasDerivAt_rpow_const (p := 2 - 4 * σ) (Or.inl hu0.ne')).div_const
          (2 - 4 * σ)).congr_deriv (mul_div_cancel_left₀ _ h24_pos.ne')
      rw [show (1 - 4 * σ : ℝ) = (2 - 4 * σ) - 1 by ring,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have h1_nn : 0 ≤ (1 : ℝ) ^ (2 - 4 * σ) / (2 - 4 * σ) := by positivity
      linarith only [h1_nn]
    have hsum2 : ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ) ≤ (1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ) := by
      calc ∑ p ∈ S, (p : ℝ) ^ (1 - 4 * σ)
          ≤ ∑ m ∈ Finset.Ioc 1 (N + 2), (m : ℝ) ^ (1 - 4 * σ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun m _ _ =>
              Real.rpow_nonneg (Nat.cast_nonneg m) _
        _ ≤ ∑ m ∈ Finset.Ioc 1 (N + 2), ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (1 - 4 * σ) :=
            Finset.sum_le_sum hstep_int
        _ = ∫ u in (1 : ℝ)..x, u ^ (1 - 4 * σ) := hadj (N + 2) (by omega)
        _ ≤ x ^ (2 - 4 * σ) / (2 - 4 * σ) := hint_tot
        _ = (1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ) := by ring
    exact hsum2.trans (mul_le_mul_of_nonneg_right (by linarith only) (Real.rpow_nonneg hx_pos.le _))

private theorem zetaFree_smooth_integral_rms_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    ∃ (N_sm : ℕ) (C_sm : ℝ), 400000000 ≤ N_sm ∧ 0 < C_sm ∧
      ∀ N : ℕ, N_sm ≤ N → ∀ T : ℝ, 1 ≤ T →
        (1 / (2 * T)) *
            (∫ t in (-T)..T,
              ‖(∫ u in (2 : ℝ)..((N + 2 : ℕ) : ℝ),
                  (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
                    (Real.log u : ℂ)) /
                (bornMass σ N : ℂ)‖ ^ 2) ≤
          C_sm / T := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  -- `((2 : ℝ)^a / log 2 + ∫_2^x u^{-2σ}/(log u)^2) * (a log x / x^a) → 0`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrem_lim : Tendsto (fun N : ℕ =>
      ((2 : ℝ) ^ a / Real.log 2) * (a * Real.log (xseq N) / (xseq N) ^ a) +
        (1 / (Real.log 2) ^ 2) * (Real.log (xseq N) / (xseq N) ^ (a / 2)) +
        4 * (1 / Real.log (xseq N))) atTop (𝓝 0) := by
    have h1 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top).const_mul
      (((2 : ℝ) ^ a / Real.log 2) * a)
    have h2 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha0)).comp hx_top).const_mul
      (1 / (Real.log 2) ^ 2)
    have h3 : Tendsto (fun N : ℕ => 4 * (1 / Real.log (xseq N))) atTop (𝓝 0) := by
      have h0' := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hx_top)).const_mul 4
      rw [mul_zero] at h0'
      exact h0'.congr fun N => by dsimp only [Function.comp_apply]; rw [one_div]
    have hsum := (h1.add h2).add h3
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun N => by dsimp only [Function.comp_apply]; ring
  have hev_sm := (eventually_ge_atTop 400000000).and
    (hrem_lim.eventually (Iic_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hev_sm
  obtain ⟨N_sm, hN_sm⟩ := hev_sm
  obtain ⟨_, _, hbm_bounds⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
  set K_pt : ℝ := 16 / a
  set C_sm : ℝ := K_pt ^ 2 / a ^ 2 + K_pt ^ 2 + 1
  refine ⟨N_sm, C_sm, (hN_sm N_sm le_rfl).1, by dsimp only [C_sm, K_pt]; positivity,
    fun N hN T hT1 => ?_⟩
  obtain ⟨hN_big, hrem_le1⟩ := hN_sm N hN
  have hbm_lo := (hbm_bounds N hN_big).1
  set x : ℝ := xseq N
  have hx16 : (16 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 16 ≤ N + 2)
  have hx2 : (2 : ℝ) ≤ x := by linarith only [hx16]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  have hbm_pos : 0 < bornMass σ N :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hxa_pos) hlogx_pos) hbm_lo
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
  let I_sm : ℝ → ℂ := fun t =>
    (∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-s_fn t) / (Real.log u : ℂ)) / (bornMass σ N : ℂ)
  -- Continuity of `I_sm` on `ℝ`.
  have hI_cont : Continuous I_sm := by
    have hsp := continuous_smoothPrimeSum_line hσ1 k₀ hx2
    have hfun : I_sm = fun t : ℝ =>
        (smoothPrimeSum (s_fn t) x -
          Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) /
          (bornMass σ N : ℂ) := by
      ext t
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h
        simp [s_fn] at hr
        linarith only [hr, hσ1]
      dsimp only [I_sm]
      rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2,
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), add_sub_cancel_left]
    rw [hfun]
    exact (hsp.sub (by fun_prop)).div_const _
  -- Pointwise integration-by-parts bound `‖I_sm t‖ ≤ K_pt / ‖1 - s_fn t‖` for all `t : ℝ`.
  have hI_pt_bound : ∀ t : ℝ, ‖I_sm t‖ ≤ K_pt / ‖1 - s_fn t‖ := by
    intro t
    set s : ℂ := s_fn t
    have hs_re : s.re = 2 * σ := by
      simp only [s, s_fn, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]; ring
    have h1s_re : (1 - s).re = a := by simp only [Complex.sub_re, Complex.one_re, hs_re, ha_def]
    have h1s_ge_a : a ≤ ‖1 - s‖ := by
      have h := Complex.abs_re_le_norm (1 - s); rw [h1s_re, abs_of_pos ha0] at h; exact h
    have h1s_pos : 0 < ‖1 - s‖ := lt_of_lt_of_le ha0 h1s_ge_a
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at h1s_pos; exact lt_irrefl 0 h1s_pos
    have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
    have hth2 : Chebyshev.theta 2 = Real.log 2 := by
      rw [Chebyshev.theta, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      have hf : (Finset.Ioc 0 2).filter Nat.Prime = {2} := by decide
      rw [hf, Finset.sum_singleton]; norm_num
    have hlg2_ne : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    have hint_ibp : (∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-s) / (Real.log u : ℂ)) =
        (1 / (1 - s)) *
          ((x : ℂ) ^ (1 - s) / (Real.log x : ℂ) -
            (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
            _root_.RHTower.primeCpowLogSqIntegral s x) := by
      have h1 := (smoothPrimeSum_eq_two_add_integral hs_ne1 hx2).symm
      have heq_sp : smoothPrimeSum s x - (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) =
          (1 / (1 - s)) *
            ((x : ℂ) ^ (1 - s) / (Real.log x : ℂ) -
              (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
              _root_.RHTower.primeCpowLogSqIntegral s x) := by
        unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
          _root_.RHTower.primeCpowAbelPrimitive
        rw [hth2, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]
        field_simp [h1s_ne, hlg2_ne]
        ring
      have hsp_int := smoothPrimeSum_eq_two_add_integral hs_ne1 hx2
      linear_combination -hsp_int + heq_sp
    -- Bound the numerator inside `1 / (1 - s)` by `(2 / a) * x^a / log x`.
    have hJ_int : ‖_root_.RHTower.primeCpowLogSqIntegral s x‖ ≤
        (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) + (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
      have hb := _root_.RHTower.norm_primeCpowLogSqIntegral_le (s := s) hx2
      rw [HTGeometry.logSqRpowIntegral] at hb
      have hb' : ‖_root_.RHTower.primeCpowLogSqIntegral s x‖ ≤
          ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 :=
        hb.trans_eq (intervalIntegral.integral_congr fun u _ => by
          rw [show 1 - s.re - 1 = -(2 * σ) by linarith only [hs_re]])
      exact hb'.trans (logSq_rpow_integral_bound_s2 hσ0 hσ1 hx16)
    have hrem_x : (2 : ℝ) ^ a / Real.log 2 + ‖_root_.RHTower.primeCpowLogSqIntegral s x‖ ≤
        (1 / a) * (x ^ a / Real.log x) := by
      have hsc_pos : 0 < a * Real.log x / x ^ a := div_pos (mul_pos ha0 hlogx_pos) hxa_pos
      have hxa_half : x ^ (a / 2) / x ^ a = 1 / x ^ (a / 2) := by
        rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
          eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
      have hmul_sc : ((2 : ℝ) ^ a / Real.log 2 + ‖_root_.RHTower.primeCpowLogSqIntegral s x‖) *
          (a * Real.log x / x ^ a) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right
          (add_le_add (le_rfl : (2 : ℝ) ^ a / Real.log 2 ≤ (2 : ℝ) ^ a / Real.log 2) hJ_int) hsc_pos.le
        have hrhs : ((2 : ℝ) ^ a / Real.log 2 +
            ((1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) + (4 / (Real.log x) ^ 2) * (x ^ a / a))) *
            (a * Real.log x / x ^ a) =
            ((2 : ℝ) ^ a / Real.log 2) * (a * Real.log x / x ^ a) +
              (1 / (Real.log 2) ^ 2) * (Real.log x * (x ^ (a / 2) / x ^ a)) +
              4 * (1 / Real.log x) := by
          field_simp [ha0.ne', hlogx_pos.ne', hxa_pos.ne', hlog2_pos.ne']; ring
        rw [hrhs, hxa_half, mul_one_div] at hm
        exact hm.trans hrem_le1
      refine ((le_div_iff₀ hsc_pos).mpr hmul_sc).trans (le_of_eq ?_)
      field_simp [ha0.ne', hlogx_pos.ne', hxa_pos.ne']
    have hnum_b : ‖(x : ℂ) ^ (1 - s) / (Real.log x : ℂ) - (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
        _root_.RHTower.primeCpowLogSqIntegral s x‖ ≤ (2 / a) * (x ^ a / Real.log x) := by
      have ht1 := norm_add_le
        ((x : ℂ) ^ (1 - s) / (Real.log x : ℂ) - (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ))
        (_root_.RHTower.primeCpowLogSqIntegral s x)
      have ht2 := norm_sub_le
        ((x : ℂ) ^ (1 - s) / (Real.log x : ℂ)) ((2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ))
      have hnx : ‖(x : ℂ) ^ (1 - s) / (Real.log x : ℂ)‖ = x ^ a / Real.log x := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, h1s_re,
          Complex.norm_real, Real.norm_of_nonneg hlogx_pos.le]
      have hn2 : ‖(2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ)‖ = (2 : ℝ) ^ a / Real.log 2 := by
        rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re,
          Complex.norm_real, Real.norm_of_nonneg hlog2_pos.le]
      rw [hnx, hn2] at ht2
      have h1_le_inv : 1 ≤ 1 / a := (one_le_div ha0).mpr ha1.le
      have hxa_div_nn : 0 ≤ x ^ a / Real.log x := div_nonneg hxa_pos.le hlogx_pos.le
      have hm1 : x ^ a / Real.log x ≤ (1 / a) * (x ^ a / Real.log x) :=
        (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h1_le_inv hxa_div_nn)
      linarith only [ht1, ht2, hrem_x, hm1,
        show (1 / a) * (x ^ a / Real.log x) + (1 / a) * (x ^ a / Real.log x) =
          (2 / a) * (x ^ a / Real.log x) by ring]
    dsimp only [I_sm]
    rw [hint_ibp, norm_div, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg hbm_pos.le]
    calc (1 / ‖1 - s‖ * ‖(x : ℂ) ^ (1 - s) / (Real.log x : ℂ) -
            (2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ) +
            _root_.RHTower.primeCpowLogSqIntegral s x‖) / bornMass σ N
        ≤ (1 / ‖1 - s‖ * ((2 / a) * (x ^ a / Real.log x))) / ((1 / 8) * x ^ a / Real.log x) :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_b (by positivity)) hbm_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity)
              (div_pos (mul_pos (by norm_num) hxa_pos) hlogx_pos) hbm_lo)
      _ = K_pt / ‖1 - s‖ := by
          dsimp only [K_pt]
          field_simp [h1s_pos.ne', ha0.ne', hxa_pos.ne', hlogx_pos.ne']
          ring
  -- Split `∫_{-T}^T ‖I_sm t‖² dt` at `-1` and `1` (`1 ≤ T`).
  have hint_sq : ∀ p q : ℝ, IntervalIntegrable (fun t : ℝ => ‖I_sm t‖ ^ 2) volume p q :=
    fun p q => (hI_cont.norm.pow 2).intervalIntegrable p q
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_sq (-T) (-1)) (hint_sq (-1) T)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint_sq (-1) 1) (hint_sq 1 T)).symm
  have hmid_int : (∫ t in (-1 : ℝ)..1, ‖I_sm t‖ ^ 2) ≤ 2 * (K_pt / a) ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (hint_sq (-1) 1) (intervalIntegrable_const (c := (K_pt / a) ^ 2)) fun t _ => by
        have h1s_re : (1 - s_fn t).re = a := by simp [s_fn, ha_def]
        have hge : a ≤ ‖1 - s_fn t‖ := by
          have h := Complex.abs_re_le_norm (1 - s_fn t); rw [h1s_re, abs_of_pos ha0] at h; exact h
        have hb := (hI_pt_bound t).trans
          (div_le_div_of_nonneg_left (by dsimp only [K_pt]; positivity) ha0 hge)
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      show (1 : ℝ) - (-1) = 2 by norm_num] using hm
  have hc_abs_ge1 : 1 ≤ |(k₀ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k₀| := Int.one_le_abs hk₀
    have h2 : (1 : ℝ) ≤ ((|k₀| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  have htail_pt : ∀ t : ℝ, 1 ≤ |t| → ‖I_sm t‖ ^ 2 ≤ K_pt ^ 2 * t ^ (-2 : ℝ) := by
    intro t ht1
    have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht1
    have h1s_im : (1 - s_fn t).im = (k₀ : ℝ) * t := by simp [s_fn]
    have hge_t : |t| ≤ ‖1 - s_fn t‖ := by
      have h := Complex.abs_im_le_norm (1 - s_fn t)
      rw [h1s_im, abs_mul] at h
      have hm : 1 * |t| ≤ |(k₀ : ℝ)| * |t| := mul_le_mul_of_nonneg_right hc_abs_ge1 ht_pos.le
      linarith only [h, hm]
    have hb := (hI_pt_bound t).trans
      (div_le_div_of_nonneg_left (by dsimp only [K_pt]; positivity) ht_pos hge_t)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    refine hsq.trans (le_of_eq ?_)
    rw [div_pow, sq_abs, Real.rpow_neg_eq_inv_rpow, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  have hright_int : (∫ t in (1 : ℝ)..T, ‖I_sm t‖ ^ 2) ≤ K_pt ^ 2 := by
    have hI_rp : IntervalIntegrable (fun t : ℝ => K_pt ^ 2 * t ^ (-2 : ℝ)) volume 1 T :=
      ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
        Or.inl (by linarith only [ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hT1).const_mul _
    have hm := intervalIntegral.integral_mono_on hT1 (hint_sq 1 T) hI_rp fun t ht =>
      htail_pt t (le_trans ht.1 (le_abs_self t))
    rw [intervalIntegral.integral_const_mul] at hm
    have hrp_val : (∫ t in (1 : ℝ)..T, t ^ (-2 : ℝ)) ≤ 1 := by
      have hI1 : IntervalIntegrable (fun t : ℝ => t ^ ((-1 : ℝ) - 1)) volume 1 T :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
          Or.inl (by linarith only [ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hT1
      have hd : ∀ t ∈ Set.uIcc 1 T, HasDerivAt (fun y : ℝ => -y ^ (-1 : ℝ)) (t ^ ((-1 : ℝ) - 1)) t := by
        intro t ht; rw [Set.uIcc_of_le hT1] at ht
        have ht0 : 0 < t := by linarith only [ht.1]
        exact (Real.hasDerivAt_rpow_const (p := -1) (Or.inl ht0.ne')).neg.congr_deriv (by ring)
      rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI1,
        Real.one_rpow]
      have hT_nn : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith only [hT1]) _
      linarith only [hT_nn]
    exact hm.trans ((mul_le_mul_of_nonneg_left hrp_val (sq_nonneg K_pt)).trans_eq (mul_one _))
  have hleft_int : (∫ t in (-T)..(-1 : ℝ), ‖I_sm t‖ ^ 2) ≤ K_pt ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ => ‖I_sm (-t)‖ ^ 2) (a := -T) (b := -1)
    simp only [neg_neg] at hcomp
    have hsym : (∫ t in (-T)..(-1 : ℝ), ‖I_sm t‖ ^ 2) = ∫ u in (1 : ℝ)..T, ‖I_sm (-u)‖ ^ 2 := by
      rw [← hcomp]
    rw [hsym]
    have hI_neg : IntervalIntegrable (fun u : ℝ => ‖I_sm (-u)‖ ^ 2) volume 1 T :=
      ((hI_cont.comp continuous_neg).norm.pow 2).intervalIntegrable 1 T
    have hI_rp : IntervalIntegrable (fun u : ℝ => K_pt ^ 2 * u ^ (-2 : ℝ)) volume 1 T :=
      ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hT1).const_mul _
    have hm := intervalIntegral.integral_mono_on hT1 hI_neg hI_rp fun u hu => by
      have hb := htail_pt (-u) (by rw [abs_neg]; exact le_trans hu.1 (le_abs_self u))
      have hrp_neg : (-u) ^ (-2 : ℝ) = u ^ (-2 : ℝ) := by
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        ring
      rwa [hrp_neg] at hb
    rw [intervalIntegral.integral_const_mul] at hm
    have hrp_val : (∫ u in (1 : ℝ)..T, u ^ (-2 : ℝ)) ≤ 1 := by
      have hI1 : IntervalIntegrable (fun u : ℝ => u ^ ((-1 : ℝ) - 1)) volume 1 T :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hT1
      have hd : ∀ u ∈ Set.uIcc 1 T, HasDerivAt (fun y : ℝ => -y ^ (-1 : ℝ)) (u ^ ((-1 : ℝ) - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hT1] at hu
        have hu0 : 0 < u := by linarith only [hu.1]
        exact (Real.hasDerivAt_rpow_const (p := -1) (Or.inl hu0.ne')).neg.congr_deriv (by ring)
      rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI1,
        Real.one_rpow]
      have hT_nn : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg (by linarith only [hT1]) _
      linarith only [hT_nn]
    exact hm.trans ((mul_le_mul_of_nonneg_left hrp_val (sq_nonneg K_pt)).trans_eq (mul_one _))
  have htot_int : (∫ t in (-T)..T, ‖I_sm t‖ ^ 2) ≤ 2 * C_sm := by
    rw [hsplit1, hsplit2]
    dsimp only [C_sm]
    rw [div_pow] at hmid_int
    linarith only [hleft_int, hmid_int, hright_int]
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hmul := mul_le_mul_of_nonneg_left htot_int (by positivity : 0 ≤ 1 / (2 * T))
  refine hmul.trans (le_of_eq ?_)
  field_simp [hT_pos.ne']

/-- **100% `ζ`-free root-mean-square power decay across ALL `0 < α < 1 / 2` with head truncation
`η > criticalHeadExponent σ α`:**
for every `0 < σ < 1 / 2`, nonzero mode `k₀ ≠ 0`, target decay exponent `0 < α < 1 / 2`, bandwidth
exponent `θ > 2α` (`T_N = (N + 2)^θ`), and prime-head exponent `η > criticalHeadExponent σ α`
(`P_N = ⌊(N + 2)^η⌋₊`), `(N + 2)^α · clockWindowRMS ((N + 2)^θ) (headTruncatedBornResidual σ · k₀ P_N N) → 0`
as `N → ∞`, proved without `riemannZeta`, `zeroReSup`, or PNT. -/
theorem zetaFree_headTruncated_rms_power_tendsto_zero
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α θ η : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ : 2 * α < θ) (hη : criticalHeadExponent σ α < η) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
          (fun t => headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N))
      atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := by linarith only [hα0, hθ]
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  obtain ⟨_, _, hbm_bounds⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
  obtain ⟨N_sm, C_sm, hN_sm_ge, hC_sm_pos, hsm_rms⟩ := zetaFree_smooth_integral_rms_bound hσ0 hσ1 hk₀
  -- Suffices to show the square `((N + 2)^{2α}) * mean_square → 0`, then take `Real.sqrt`.
  suffices hsq_zero : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α) *
        ((1 / (2 * (xseq N) ^ θ)) *
          ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
            ‖headTruncatedBornResidual σ t k₀ ⌊(xseq N) ^ η⌋₊ N‖ ^ 2)) atTop (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => ?_
    dsimp only [Function.comp_apply, clockWindowRMS, xseq]
    have hx_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    rw [Real.sqrt_mul (Real.rpow_nonneg hx_pos.le (2 * α)),
      show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul hx_pos.le,
      Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hx_pos.le α)]
  -- Helper: `(log x)^3 * x^{-δ} → 0` for any `δ > 0`.
  have hlog3_rpow_zero : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N : ℕ => (Real.log (xseq N)) ^ 3 * (xseq N) ^ (-δ)) atTop (𝓝 0) := by
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by linarith only [hδ]
    have h1 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := hδ3)).comp hx_top).pow 3
    rw [zero_pow (by decide : 3 ≠ 0)] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    dsimp only [Function.comp_apply]
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    rw [div_pow, ← Real.rpow_natCast ((xseq N) ^ (δ / 3)) 3, ← Real.rpow_mul hx_pos.le,
      show δ / 3 * (3 : ℕ) = δ by push_cast; ring, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
  -- Bound the plain diagonal sum `(xseq N)^{2α} * (log x)^2 / x^{2 - 4σ} * ∑_{p ∈ S_N} p^{-4σ} → 0` in all 3 regimes.
  have hdiag_tendsto : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α - (2 - 4 * σ)) * (Real.log (xseq N)) ^ 2 *
        (∑ p ∈ (primes N).filter (fun p => ⌊(xseq N) ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)))) atTop (𝓝 0) := by
    rcases lt_trichotomy σ (1 / 4) with hσ_lt | rfl | hσ_gt
    · -- `0 < σ < 1 / 4`: `∑ p^{-4σ} ≤ C₂ * x^{1 - 4σ}`, leaving `(log x)^2 * x^{2α - 1} → 0`.
      set a₂ : ℝ := 1 - 4 * σ with ha₂_def
      have ha₂_pos : 0 < a₂ := by linarith only [ha₂_def, hσ_lt]
      set q₂ : ℝ := (2 : ℝ) ^ a₂
      have hq₂_gt1 : 1 < q₂ := Real.one_lt_rpow one_lt_two ha₂_pos
      set C_d : ℝ := 4 * q₂ / (q₂ - 1)
      have hmaj := (hlog3_rpow_zero (1 - 2 * α) (by linarith only [hα_half])).const_mul C_d
      rw [mul_zero] at hmaj
      refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hmaj
      filter_upwards [eventually_ge_atTop 4] with N hN4
      set x : ℝ := xseq N
      have hx6 : 6 ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 6 ≤ N + 2)
      have hx_pos : 0 < x := by linarith only [hx6]
      have hlogx_ge1 : 1 ≤ Real.log x := by
        have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx6]
        have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
      set L : ℕ := Nat.log 2 (N + 2) + 1
      have h2_L1_le_x : (2 : ℝ) ^ (L - 1) ≤ x := by
        dsimp only [L, x, xseq]; rw [Nat.add_sub_cancel]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 2 ≠ 0)
      set j₀ : ℕ := Nat.log 2 (max 2 ⌊x ^ η⌋₊)
      have hj₀_ge1 : 1 ≤ j₀ := Nat.le_log_of_pow_le one_lt_two (by have := le_max_left 2 ⌊x ^ η⌋₊; omega)
      have hsum_shells : ∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)) ≤
          C_d * x ^ a₂ := by
        have h1 : ∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)) ≤
            4 * ∑ j ∈ Finset.range L, q₂ ^ j := by
          rw [Finset.mul_sum]
          calc ∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ))
              ≤ ∑ j ∈ Finset.Ico j₀ L,
                  ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-(4 * σ)) :=
                sum_primes_filter_le_dyadic_shells
                  (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) ⌊x ^ η⌋₊ N
            _ ≤ ∑ j ∈ Finset.Ico j₀ L, 4 * q₂ ^ j / (j : ℝ) :=
                Finset.sum_le_sum fun j hj =>
                  zetaFree_dyadic_shell_rpow_sum (4 * σ) j (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1)
                    (by positivity)
            _ ≤ ∑ j ∈ Finset.Ico j₀ L, 4 * q₂ ^ j := Finset.sum_le_sum fun j hj => by
                have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1)
                exact div_le_self (by positivity) hj1
            _ ≤ ∑ j ∈ Finset.range L, 4 * q₂ ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                  fun j _ _ => by positivity
        have hgeom : ∑ j ∈ Finset.range L, q₂ ^ j ≤ q₂ ^ L / (q₂ - 1) := by
          have hid : (q₂ - 1) * ∑ j ∈ Finset.range L, q₂ ^ j = q₂ ^ L - 1 := by
            induction L with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
          exact (le_div_iff₀' (sub_pos.mpr hq₂_gt1)).mpr (by rw [hid]; linarith only)
        have hqL : q₂ ^ L ≤ q₂ * x ^ a₂ := by
          have h1' : q₂ ^ (L - 1) ≤ x ^ a₂ := by
            have h2' : q₂ ^ (L - 1) = ((2 : ℝ) ^ (L - 1)) ^ a₂ := by
              dsimp only [q₂]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ a₂) (L - 1), ← Real.rpow_mul zero_le_two,
                mul_comm a₂ ((L - 1 : ℕ) : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
            rw [h2']; exact Real.rpow_le_rpow (pow_nonneg zero_le_two _) h2_L1_le_x ha₂_pos.le
          have hL_pos : 1 ≤ L := by dsimp only [L]; omega
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
          exact mul_le_mul_of_nonneg_left h1' (by positivity)
        calc _ ≤ 4 * (q₂ ^ L / (q₂ - 1)) :=
              h1.trans (mul_le_mul_of_nonneg_left hgeom (by norm_num))
          _ ≤ 4 * ((q₂ * x ^ a₂) / (q₂ - 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqL (sub_pos.mpr hq₂_gt1).le) (by norm_num)
          _ = C_d * x ^ a₂ := by dsimp only [C_d]; ring
      have hlog2_le3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_ge1]
      calc x ^ (2 * α - (2 - 4 * σ)) * (Real.log x) ^ 2 *
            (∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)))
          ≤ x ^ (2 * α - (2 - 4 * σ)) * (Real.log x) ^ 3 * (C_d * x ^ a₂) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hlog2_le3 (Real.rpow_nonneg hx_pos.le _))
              hsum_shells
              (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
              (by positivity)
        _ = C_d * ((Real.log x) ^ 3 * (x ^ (2 * α - (2 - 4 * σ)) * x ^ a₂)) := by ring
        _ = C_d * ((Real.log x) ^ 3 * x ^ (-(1 - 2 * α))) := by
            rw [← Real.rpow_add hx_pos]; congr 3; linarith only [ha₂_def]
    · -- `σ = 1 / 4`: `∑ p^{-1} ≤ 4 * (log x / log 2 + 1) ≤ (8 / log 2) * log x`, leaving `(log x)^3 * x^{2α - 1} → 0`.
      set C_d : ℝ := 8 / Real.log 2
      have hmaj := (hlog3_rpow_zero (1 - 2 * α) (by linarith only [hα_half])).const_mul C_d
      rw [mul_zero] at hmaj
      refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hmaj
      filter_upwards [eventually_ge_atTop 4] with N _
      set x : ℝ := xseq N
      have hx6 : 6 ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 6 ≤ N + 2)
      have hx_pos : 0 < x := by linarith only [hx6]
      have hlogx_ge1 : 1 ≤ Real.log x := by
        have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx6]
        have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
      set L : ℕ := Nat.log 2 (N + 2) + 1
      have hL_le : (L : ℝ) ≤ 2 * Real.log x / Real.log 2 := by
        have h2_le : (2 : ℝ) ^ (L - 1) ≤ x := by
          dsimp only [L, x, xseq]; rw [Nat.add_sub_cancel]
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 2 ≠ 0)
        have hlg_le : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
          have h := Real.log_le_log (pow_pos zero_lt_two _) h2_le
          rwa [Real.log_pow] at h
        have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by dsimp only [L]; omega : 1 ≤ L), Nat.cast_one]
        rw [hL1] at hlg_le
        have hlg2_le1 : Real.log 2 ≤ Real.log x :=
          (le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))).trans hlogx_ge1
        exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith only [hlg_le, hlg2_le1])
      set j₀ : ℕ := Nat.log 2 (max 2 ⌊x ^ η⌋₊)
      have hj₀_ge1 : 1 ≤ j₀ := Nat.le_log_of_pow_le one_lt_two (by have := le_max_left 2 ⌊x ^ η⌋₊; omega)
      have hsum_shells : ∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p),
          (p : ℝ) ^ (-(4 * (1 / 4 : ℝ))) ≤ C_d * Real.log x := by
        have h1 : ∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p),
            (p : ℝ) ^ (-(4 * (1 / 4 : ℝ))) ≤ 4 * (L : ℝ) := by
          calc _ ≤ ∑ j ∈ Finset.Ico j₀ L,
                  ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
                    (p : ℝ) ^ (-(4 * (1 / 4 : ℝ))) :=
                sum_primes_filter_le_dyadic_shells
                  (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) ⌊x ^ η⌋₊ N
            _ ≤ ∑ j ∈ Finset.Ico j₀ L, 4 * ((2 : ℝ) ^ (1 - 4 * (1 / 4 : ℝ))) ^ j / (j : ℝ) :=
                Finset.sum_le_sum fun j hj =>
                  zetaFree_dyadic_shell_rpow_sum (4 * (1 / 4 : ℝ)) j
                    (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1) (by norm_num)
            _ ≤ ∑ _j ∈ Finset.range L, (4 : ℝ) := by
                refine (Finset.sum_le_sum fun j hj => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                    fun _ _ _ => by norm_num)
                have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1)
                rw [show (1 : ℝ) - 4 * (1 / 4 : ℝ) = 0 by norm_num, Real.rpow_zero, one_pow, mul_one]
                exact div_le_self (by norm_num) hj1
            _ = 4 * (L : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        calc _ ≤ 4 * (2 * Real.log x / Real.log 2) :=
              h1.trans (mul_le_mul_of_nonneg_left hL_le (by norm_num))
          _ = C_d * Real.log x := by dsimp only [C_d]; ring
      calc x ^ (2 * α - (2 - 4 * (1 / 4 : ℝ))) * (Real.log x) ^ 2 *
            (∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * (1 / 4 : ℝ))))
          ≤ x ^ (2 * α - 1) * (Real.log x) ^ 2 * (C_d * Real.log x) := by
            rw [show (2 : ℝ) - 4 * (1 / 4 : ℝ) = 1 by norm_num]
            exact mul_le_mul_of_nonneg_left hsum_shells (by positivity)
        _ = C_d * ((Real.log x) ^ 3 * x ^ (-(1 - 2 * α))) := by
            rw [show (2 * α - 1 : ℝ) = -(1 - 2 * α) by ring]; ring
    · -- `1 / 4 < σ < 1 / 2`: `4σ - 1 > 0`, `q₂ = 2^{1 - 4σ} < 1`, geometric tail `O((max 2 P_N)^{1 - 4σ})`.
      have h4σ_pos : 0 < 4 * σ - 1 := by linarith only [hσ_gt]
      set q₂ : ℝ := (2 : ℝ) ^ (1 - 4 * σ)
      have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
      have hq₂_lt1 : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [h4σ_pos])
      set C_tail : ℝ := 4 * (2 : ℝ) ^ (4 * σ - 1) / (1 - q₂)
      have hC_tail_pos : 0 < C_tail := by
        dsimp only [C_tail]; have : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt1; positivity
      -- Bound `∑_{p ∈ S_N} p^{-4σ} ≤ C_tail * (max 2 ⌊x^η⌋₊)^{1 - 4σ}` for every `N`.
      have htail_bound : ∀ N : ℕ,
          ∑ p ∈ (primes N).filter (fun p => ⌊(xseq N) ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)) ≤
            C_tail * ((max 2 ⌊(xseq N) ^ η⌋₊ : ℕ) : ℝ) ^ (1 - 4 * σ) := by
        intro N
        set P : ℕ := ⌊(xseq N) ^ η⌋₊
        set M_p : ℕ := max 2 P
        set j₀ : ℕ := Nat.log 2 M_p
        set L : ℕ := Nat.log 2 (N + 2) + 1
        have hMp_ge2 : 2 ≤ M_p := le_max_left 2 P
        have hj₀_ge1 : 1 ≤ j₀ := Nat.le_log_of_pow_le one_lt_two hMp_ge2
        have hsub_u := primes_filter_subset_dyadic_biUnion P N
        have hgeom_tail : ∑ j ∈ Finset.Ico j₀ L, q₂ ^ j ≤ q₂ ^ j₀ / (1 - q₂) := by
          by_cases hjL : j₀ ≤ L
          · obtain ⟨d, hdL⟩ := Nat.exists_eq_add_of_le hjL
            rw [hdL]
            have hsh : ∑ j ∈ Finset.Ico j₀ (j₀ + d), q₂ ^ j =
                q₂ ^ j₀ * ∑ i ∈ Finset.range d, q₂ ^ i := by
              rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => pow_add q₂ j₀ i
            have hid : ∀ k : ℕ, (1 - q₂) * ∑ i ∈ Finset.range k, q₂ ^ i = 1 - q₂ ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
            have hd_le : ∑ i ∈ Finset.range d, q₂ ^ i ≤ 1 / (1 - q₂) :=
              (le_div_iff₀' (sub_pos.mpr hq₂_lt1)).mpr
                (by rw [hid d]; linarith only [pow_nonneg hq₂_pos.le d])
            rw [hsh]
            exact (mul_le_mul_of_nonneg_left hd_le (pow_nonneg hq₂_pos.le j₀)).trans_eq
              (mul_one_div _ _)
          · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
            exact div_nonneg (pow_nonneg hq₂_pos.le j₀) (sub_pos.mpr hq₂_lt1).le
        have hMp_lt : (M_p : ℝ) ≤ 2 * (2 : ℝ) ^ j₀ := by
          have hlt := Nat.lt_pow_succ_log_self one_lt_two M_p
          have hle : (M_p : ℝ) ≤ ((2 ^ (j₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
          rwa [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] at hle
        have hq₂_j0 : q₂ ^ j₀ ≤ (2 : ℝ) ^ (4 * σ - 1) * (M_p : ℝ) ^ (1 - 4 * σ) := by
          have hdiv_le : (M_p : ℝ) / 2 ≤ (2 : ℝ) ^ j₀ := by linarith only [hMp_lt]
          have hMp_div_pos : 0 < (M_p : ℝ) / 2 := by
            have : (2 : ℝ) ≤ (M_p : ℝ) := by exact_mod_cast hMp_ge2
            linarith only [this]
          calc q₂ ^ j₀ = ((2 : ℝ) ^ j₀) ^ (1 - 4 * σ) := by
                dsimp only [q₂]
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - 4 * σ)) j₀, ← Real.rpow_mul zero_le_two,
                  mul_comm (1 - 4 * σ) (j₀ : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
            _ ≤ ((M_p : ℝ) / 2) ^ (1 - 4 * σ) :=
                Real.rpow_le_rpow_of_nonpos hMp_div_pos hdiv_le (by linarith only [h4σ_pos])
            _ = (2 : ℝ) ^ (4 * σ - 1) * (M_p : ℝ) ^ (1 - 4 * σ) := by
                rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg M_p) (by norm_num),
                  ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two,
                  show (-1 : ℝ) * (1 - 4 * σ) = 4 * σ - 1 by ring, mul_comm]
        calc ∑ p ∈ (primes N).filter (fun p => P < p), (p : ℝ) ^ (-(4 * σ))
            ≤ ∑ j ∈ Finset.Ico j₀ L,
                ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-(4 * σ)) :=
              sum_primes_filter_le_dyadic_shells
                (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) P N
          _ ≤ ∑ j ∈ Finset.Ico j₀ L, 4 * q₂ ^ j / (j : ℝ) :=
              Finset.sum_le_sum fun j hj =>
                zetaFree_dyadic_shell_rpow_sum (4 * σ) j (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1)
                  (by positivity)
          _ ≤ 4 * ∑ j ∈ Finset.Ico j₀ L, q₂ ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (hj₀_ge1.trans (Finset.mem_Ico.mp hj).1)
              exact div_le_self (by positivity) hj1
          _ ≤ 4 * (q₂ ^ j₀ / (1 - q₂)) := mul_le_mul_of_nonneg_left hgeom_tail (by norm_num)
          _ ≤ 4 * (((2 : ℝ) ^ (4 * σ - 1) * (M_p : ℝ) ^ (1 - 4 * σ)) / (1 - q₂)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq₂_j0 (sub_pos.mpr hq₂_lt1).le)
                (by norm_num)
          _ = C_tail * (M_p : ℝ) ^ (1 - 4 * σ) := by dsimp only [C_tail]; ring
      -- Split on whether `α < 1 - 2σ` (constant tail suffices) or `1 - 2σ ≤ α` (`η > η_c ≥ 0`).
      by_cases hα_sub : α < 1 - 2 * σ
      · set δ_e : ℝ := (2 - 4 * σ) - 2 * α
        have hδ_pos : 0 < δ_e := by dsimp only [δ_e]; linarith only [hα_sub]
        have hmaj := (hlog3_rpow_zero δ_e hδ_pos).const_mul (C_tail * (2 : ℝ) ^ (1 - 4 * σ))
        rw [mul_zero] at hmaj
        refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hmaj
        filter_upwards [eventually_ge_atTop 4] with N _
        set x : ℝ := xseq N
        have hx6 : 6 ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 6 ≤ N + 2)
        have hx_pos : 0 < x := by linarith only [hx6]
        have hlogx_ge1 : 1 ≤ Real.log x := by
          have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx6]
          have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
        have hMp_ge2 : (2 : ℝ) ≤ ((max 2 ⌊x ^ η⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 _
        have htb := (htail_bound N).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos zero_lt_two hMp_ge2 (by linarith only [h4σ_pos]))
            hC_tail_pos.le)
        have hlog2_le3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_ge1]
        calc x ^ (2 * α - (2 - 4 * σ)) * (Real.log x) ^ 2 *
              (∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)))
            ≤ x ^ (-δ_e) * (Real.log x) ^ 3 * (C_tail * (2 : ℝ) ^ (1 - 4 * σ)) := by
              rw [show (2 * α - (2 - 4 * σ) : ℝ) = -δ_e by dsimp only [δ_e]; ring]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hlog2_le3 (Real.rpow_nonneg hx_pos.le _))
                htb (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) (by positivity)
          _ = C_tail * (2 : ℝ) ^ (1 - 4 * σ) * ((Real.log x) ^ 3 * x ^ (-δ_e)) := by ring
      · have hα_ge : 1 - 2 * σ ≤ α := not_lt.mp hα_sub
        have hcrit_eq : criticalHeadExponent σ α = 1 - (1 - 2 * α) / (4 * σ - 1) := by
          unfold criticalHeadExponent
          rw [if_neg (not_le.mpr hσ_gt)]
          have hle1 : (1 - 2 * α) / (4 * σ - 1) ≤ 1 :=
            (div_le_one h4σ_pos).mpr (by linarith only [hα_ge])
          exact max_eq_right (by linarith only [hle1])
        have hη_pos : 0 < η := by
          have hcrit_nn := (criticalHeadExponent_lt_one hσ0 hσ1 hα0 hα_half).1
          linarith only [hcrit_nn, hη]
        set δ_e : ℝ := (4 * σ - 1) * (η - (1 - (1 - 2 * α) / (4 * σ - 1))) with hδ_def
        have hδ_pos : 0 < δ_e := mul_pos h4σ_pos (by rw [← hcrit_eq]; linarith only [hη])
        set C_d : ℝ := C_tail * (2 : ℝ) ^ (4 * σ - 1)
        have hmaj := (hlog3_rpow_zero δ_e hδ_pos).const_mul C_d
        rw [mul_zero] at hmaj
        have hxη_top : Tendsto (fun N : ℕ => (xseq N) ^ η) atTop atTop :=
          (tendsto_rpow_atTop hη_pos).comp hx_top
        refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hmaj
        filter_upwards [eventually_ge_atTop 4, hxη_top.eventually_ge_atTop 4] with N _ hxη_ge4
        set x : ℝ := xseq N
        have hx6 : 6 ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 6 ≤ N + 2)
        have hx_pos : 0 < x := by linarith only [hx6]
        have hlogx_ge1 : 1 ≤ Real.log x := by
          have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx6]
          have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
        have hfl_ge : x ^ η / 2 ≤ ((max 2 ⌊x ^ η⌋₊ : ℕ) : ℝ) := by
          have h1 : x ^ η - 1 ≤ (⌊x ^ η⌋₊ : ℝ) := (Nat.sub_one_lt_floor (x ^ η)).le
          have h2 : (⌊x ^ η⌋₊ : ℝ) ≤ ((max 2 ⌊x ^ η⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 2 _
          dsimp only [x] at *; linarith only [h1, h2, hxη_ge4]
        have htb := (htail_bound N).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos (Real.rpow_pos_of_pos hx_pos η)) hfl_ge
              (by linarith only [h4σ_pos])) hC_tail_pos.le)
        have hrp_half : (x ^ η / 2) ^ (1 - 4 * σ) = (2 : ℝ) ^ (4 * σ - 1) * x ^ (η * (1 - 4 * σ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hx_pos.le η) (by norm_num),
            ← Real.rpow_mul hx_pos.le, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two,
            show (-1 : ℝ) * (1 - 4 * σ) = 4 * σ - 1 by ring, mul_comm]
        rw [hrp_half] at htb
        have hlog2_le3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_ge1]
        have hexp_id : 2 * α - (2 - 4 * σ) + η * (1 - 4 * σ) = -δ_e := by
          dsimp only [δ_e]
          field_simp [h4σ_pos.ne']
          ring
        calc x ^ (2 * α - (2 - 4 * σ)) * (Real.log x) ^ 2 *
              (∑ p ∈ (primes N).filter (fun p => ⌊x ^ η⌋₊ < p), (p : ℝ) ^ (-(4 * σ)))
            ≤ x ^ (2 * α - (2 - 4 * σ)) * (Real.log x) ^ 3 *
                (C_tail * ((2 : ℝ) ^ (4 * σ - 1) * x ^ (η * (1 - 4 * σ)))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog2_le3 (Real.rpow_nonneg hx_pos.le _))
                htb (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) (by positivity)
          _ = C_d * ((Real.log x) ^ 3 * (x ^ (2 * α - (2 - 4 * σ)) * x ^ (η * (1 - 4 * σ)))) := by
              dsimp only [C_d]; ring
          _ = C_d * ((Real.log x) ^ 3 * x ^ (-δ_e)) := by rw [← Real.rpow_add hx_pos, hexp_id]
  -- Combine the off-diagonal `(1 / T_N)` term, the plain diagonal term, and `C_sm / T_N`.
  set C_off : ℝ := 2 * 64 * 30 * (1 + 1 / (2 - 4 * σ))
  set C_pl : ℝ := 2 * 64 * 5
  have hoff_tendsto : Tendsto (fun N : ℕ =>
      (C_off * (Real.log (xseq N)) ^ 2 + 2 * C_sm) * (xseq N) ^ (-(θ - 2 * α))) atTop (𝓝 0) := by
    have h1 := (hlog3_rpow_zero (θ - 2 * α) (sub_pos.mpr hθ)).const_mul C_off
    have h2 := ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp hx_top).const_mul (2 * C_sm)
    rw [mul_zero] at h1 h2
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun N => by
      have : 0 < 2 - 4 * σ := by linarith only [hσ1]
      dsimp only [C_off]; positivity) ?_ hsum
    filter_upwards [eventually_ge_atTop 4] with N _
    set x : ℝ := xseq N
    have hx6 : 6 ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 6 ≤ N + 2)
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx6]
      have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
    have hlog2_le3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_ge1]
    have h24_pos : 0 < 2 - 4 * σ := by linarith only [hσ1]
    have hC_off_nn : 0 ≤ C_off := by dsimp only [C_off]; positivity
    have hrp_nn : 0 ≤ x ^ (-(θ - 2 * α)) := Real.rpow_nonneg (by linarith only [hx6]) _
    calc (C_off * (Real.log x) ^ 2 + 2 * C_sm) * x ^ (-(θ - 2 * α))
        ≤ (C_off * (Real.log x) ^ 3 + 2 * C_sm) * x ^ (-(θ - 2 * α)) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (mul_le_mul_of_nonneg_left hlog2_le3 hC_off_nn) le_rfl) hrp_nn
      _ = C_off * ((Real.log x) ^ 3 * x ^ (-(θ - 2 * α))) + 2 * C_sm * x ^ (-(θ - 2 * α)) := by ring
  have htot_maj := hoff_tendsto.add (hdiag_tendsto.const_mul C_pl)
  rw [mul_zero, add_zero] at htot_maj
  refine squeeze_zero' (Eventually.of_forall fun N => by
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    have hTN_pos : 0 < (xseq N) ^ θ := Real.rpow_pos_of_pos hx_pos θ
    exact mul_nonneg (Real.rpow_nonneg hx_pos.le _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _)))
    ?_ htot_maj
  filter_upwards [eventually_ge_atTop N_sm] with N hN_ge
  have hN_big : 400000000 ≤ N := le_trans hN_sm_ge hN_ge
  set x : ℝ := xseq N
  have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
  have hx_pos : 0 < x := by linarith only [hx_ge]
  have hx2 : 2 ≤ x := by linarith only [hx_ge]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge])
  set T_N : ℝ := x ^ θ
  have hTN_ge1 : 1 ≤ T_N := Real.one_le_rpow (by linarith only [hx_ge]) hθ_pos.le
  have hTN_pos : 0 < T_N := lt_of_lt_of_le zero_lt_one hTN_ge1
  have hbm_lo := (hbm_bounds N hN_big).1
  have hbm_pos : 0 < bornMass σ N :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) hbm_lo
  set P_N : ℕ := ⌊x ^ η⌋₊
  set S_N := (primes N).filter (fun p => P_N < p)
  let D_tail : ℝ → ℂ := fun t =>
    (∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)
  let I_sm : ℝ → ℂ := fun t =>
    (∫ u in (2 : ℝ)..x,
      (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
        (Real.log u : ℂ)) / (bornMass σ N : ℂ)
  have hD_cont : Continuous D_tail := by
    have hfun : D_tail = fun t : ℝ =>
        (∑ p ∈ S_N, (bornWeight σ p : ℂ) *
          Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
          (bornMass σ N : ℂ) := by
      ext t; dsimp only [D_tail]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hfun]
    exact (continuous_finsetSum S_N fun p _ => by fun_prop).div_const _
  have hI_cont : Continuous I_sm := by
    have hsp := continuous_smoothPrimeSum_line hσ1 k₀ hx2
    let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    have hfun : I_sm = fun t : ℝ =>
        (smoothPrimeSum (s_fn t) x -
          Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) /
          (bornMass σ N : ℂ) := by
      ext t
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h
        simp [s_fn] at hr
        linarith only [hr, hσ1]
      dsimp only [I_sm]
      rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2,
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), add_sub_cancel_left]
    rw [hfun]
    exact (hsp.sub (by fun_prop)).div_const _
  -- Pointwise `‖D_tail t - I_sm t‖² ≤ 2 ‖D_tail t‖² + 2 ‖I_sm t‖²`.
  have hres_eq : ∀ t : ℝ, headTruncatedBornResidual σ t k₀ P_N N = D_tail t - I_sm t :=
    fun t => by rw [headTruncatedBornResidual, sub_div]
  have hsq_split : (1 / (2 * T_N)) *
      (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ P_N N‖ ^ 2) ≤
      2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
        2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) := by
    have hcongr : (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ P_N N‖ ^ 2) =
        ∫ t in (-T_N)..T_N, ‖D_tail t - I_sm t‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [hres_eq t]
    rw [hcongr]
    have hI_diff : IntervalIntegrable (fun t : ℝ => ‖D_tail t - I_sm t‖ ^ 2) volume (-T_N) T_N :=
      ((hD_cont.sub hI_cont).norm.pow 2).intervalIntegrable (-T_N) T_N
    have hI_D : IntervalIntegrable (fun t : ℝ => ‖D_tail t‖ ^ 2) volume (-T_N) T_N :=
      (hD_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
    have hI_I : IntervalIntegrable (fun t : ℝ => ‖I_sm t‖ ^ 2) volume (-T_N) T_N :=
      (hI_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
    have hm := intervalIntegral.integral_mono_on (by linarith only [hTN_pos])
      hI_diff ((hI_D.const_mul 2).add (hI_I.const_mul 2)) fun t _ => by
        have ht1 := norm_sub_le (D_tail t) (I_sm t)
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
        have hsq2 : 0 ≤ (‖D_tail t‖ - ‖I_sm t‖) ^ 2 := sq_nonneg _
        linarith only [hsq1, hsq2,
          show (‖D_tail t‖ + ‖I_sm t‖) ^ 2 + (‖D_tail t‖ - ‖I_sm t‖) ^ 2 =
            2 * ‖D_tail t‖ ^ 2 + 2 * ‖I_sm t‖ ^ 2 by ring]
    rw [intervalIntegral.integral_add (hI_D.const_mul 2) (hI_I.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * T_N))
    linarith only [hmul,
      show (1 / (2 * T_N)) * (2 * (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
          2 * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) =
        2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
          2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) by ring]
  -- Bound `(1 / (2 * T_N)) * ∫ ‖D_tail t‖²` via `zetaFree_prime_tail_mean_square_bound` and `bornMass` lower bound.
  have hD_ms : (1 / (2 * T_N)) * (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) ≤
      64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) *
        (30 * (1 / T_N) * ((1 + 1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ)) +
          5 * ∑ p ∈ S_N, (p : ℝ) ^ (-(4 * σ))) := by
    have hpull : (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) =
        (1 / (bornMass σ N) ^ 2) *
          ∫ t in (-T_N)..T_N, ‖∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2 := by
      have hc : (fun t : ℝ => ‖D_tail t‖ ^ 2) =
          fun t : ℝ => (1 / (bornMass σ N) ^ 2) *
            ‖∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2 := by
        ext t; dsimp only [D_tail]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbm_pos.le, div_pow, div_eq_inv_mul, one_div]
      rw [hc, intervalIntegral.integral_const_mul]
    have hinv_bm2 : 1 / (bornMass σ N) ^ 2 ≤ 64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) := by
      have hsq_lo := pow_le_pow_left₀
        (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)) hlogx_pos.le) hbm_lo 2
      have hpos_sq : 0 < ((1 / 8) * x ^ (1 - 2 * σ) / Real.log x) ^ 2 :=
        pow_pos (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) 2
      have hb := one_div_le_one_div_of_le hpos_sq hsq_lo
      refine hb.trans (le_of_eq ?_)
      have hx2a : (x ^ (1 - 2 * σ)) ^ 2 = x ^ (2 - 4 * σ) := by
        rw [← Real.rpow_natCast (x ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hx_pos.le]
        congr 1; push_cast; ring
      rw [div_pow, mul_pow, hx2a, one_div_div]
      field_simp [(Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne']
      ring
    have hms_raw := (zetaFree_prime_tail_mean_square_bound σ hk₀ P_N N hTN_ge1).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left (zetaFree_weighted_sum_bound hσ0 hσ1 P_N N)
          (by positivity : 0 ≤ 30 * (1 / T_N)))
        le_rfl)
    rw [hpull, ← mul_assoc, mul_comm (1 / (2 * T_N)), mul_assoc]
    exact mul_le_mul hinv_bm2 hms_raw
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _))
      (by positivity)
  have hI_ms := hsm_rms N hN_ge T_N hTN_ge1
  have hmul_x2α := mul_le_mul_of_nonneg_left
    (hsq_split.trans (add_le_add (mul_le_mul_of_nonneg_left hD_ms zero_le_two)
      (mul_le_mul_of_nonneg_left hI_ms zero_le_two)))
    (Real.rpow_nonneg hx_pos.le (2 * α))
  refine hmul_x2α.trans (le_of_eq ?_)
  have hx24_ne : x ^ (2 - 4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne'
  have hx_exp1 : x ^ (2 * α) * (1 / T_N) = x ^ (-(θ - 2 * α)) := by
    dsimp only [T_N]
    rw [one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    congr 1; ring
  have hx_exp2 : x ^ (2 * α) / x ^ (2 - 4 * σ) = x ^ (2 * α - (2 - 4 * σ)) := by
    rw [← Real.rpow_sub hx_pos]
  have hsimp_alg : x ^ (2 * α) *
      (2 * (64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) *
          (30 * (1 / T_N) * ((1 + 1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ)) +
            5 * ∑ p ∈ S_N, (p : ℝ) ^ (-(4 * σ)))) +
        2 * (C_sm / T_N)) =
      (C_off * (Real.log x) ^ 2 + 2 * C_sm) * (x ^ (2 * α) * (1 / T_N)) +
        C_pl * ((x ^ (2 * α) / x ^ (2 - 4 * σ)) * (Real.log x) ^ 2 *
          ∑ p ∈ S_N, (p : ℝ) ^ (-(4 * σ))) := by
    dsimp only [C_off, C_pl]
    field_simp [hx24_ne, hTN_pos.ne']
    ring
  rw [hsimp_alg, hx_exp1, hx_exp2]

/-- **100% `ζ`-free unshifted root-mean-square power decay across ALL `0 < α < 1 / 2` on `0 < σ ≤ 1 / 4`:**
on the lower quarter-strip `0 < σ ≤ 1 / 4`, small primes satisfy `∑_{p ≤ N+2} p^{-4σ} = O((N + 2)^{1 - 4σ} log(N + 2))`,
so **zero head subtraction** (`P = 1`) is needed: for every `k₀ ≠ 0`, `0 < α < 1 / 2`, and `θ > 2α`
(in particular linear bandwidth `θ = 1`), `(N + 2)^α · clockWindowRMS ((N + 2)^θ) → 0` holds both
for `headTruncatedBornResidual σ · k₀ 1 N` and for `bornCoefficient σ · k₀ N - smoothBornCoefficient σ · k₀ N`. -/
theorem zetaFree_unshifted_rms_power_tendsto_zero_le_quarter
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α θ : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2) (hθ : 2 * α < θ) :
    Tendsto (fun N : ℕ =>
        ((N + 2 : ℕ) : ℝ) ^ α *
          clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
            (fun t => headTruncatedBornResidual σ t k₀ 1 N))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ =>
        ((N + 2 : ℕ) : ℝ) ^ α *
          clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
            (fun t => bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N))
        atTop (𝓝 0) := by
  have hσ1 : σ < 1 / 2 := lt_of_le_of_lt hσ_q (by norm_num)
  have h1_part : Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
          (fun t => headTruncatedBornResidual σ t k₀ 1 N)) atTop (𝓝 0) := by
    have hθ_pos : 0 < θ := by linarith only [hα0, hθ]
    let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
    have hx_top : Tendsto xseq atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    obtain ⟨_, _, hbm_bounds⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
    obtain ⟨N_sm, C_sm, hN_sm_ge, _, hsm_rms⟩ := zetaFree_smooth_integral_rms_bound hσ0 hσ1 hk₀
    suffices hsq_zero : Tendsto (fun N : ℕ =>
        (xseq N) ^ (2 * α) *
          ((1 / (2 * (xseq N) ^ θ)) *
            ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
              ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2)) atTop (𝓝 0) by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun N => ?_
      dsimp only [Function.comp_apply, clockWindowRMS, xseq]
      have hx_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      rw [Real.sqrt_mul (Real.rpow_nonneg hx_pos.le (2 * α)),
        show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul hx_pos.le,
        Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hx_pos.le α)]
    have hlog3_rpow_zero : ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ => (Real.log (xseq N)) ^ 3 * (xseq N) ^ (-δ)) atTop (𝓝 0) := by
      intro δ hδ
      have hδ3 : 0 < δ / 3 := by linarith only [hδ]
      have h1 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := hδ3)).comp hx_top).pow 3
      rw [zero_pow (by decide : 3 ≠ 0)] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N _
      dsimp only [Function.comp_apply]
      have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
      rw [div_pow, ← Real.rpow_natCast ((xseq N) ^ (δ / 3)) 3, ← Real.rpow_mul hx_pos.le,
        show δ / 3 * (3 : ℕ) = δ by push_cast; ring, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
    set C_off : ℝ := 2 * 64 * 30 * (1 + 1 / (2 - 4 * σ))
    set C_pl : ℝ := 2 * 64 * 5 * (16 / Real.log 2)
    have hmaj : Tendsto (fun N : ℕ =>
        C_off * ((Real.log (xseq N)) ^ 3 * (xseq N) ^ (-(θ - 2 * α))) +
          2 * C_sm * (xseq N) ^ (-(θ - 2 * α)) +
          C_pl * ((Real.log (xseq N)) ^ 3 * (xseq N) ^ (-(1 - 2 * α)))) atTop (𝓝 0) := by
      have h1 := (hlog3_rpow_zero (θ - 2 * α) (sub_pos.mpr hθ)).const_mul C_off
      have h2 := ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp hx_top).const_mul (2 * C_sm)
      have h3 := (hlog3_rpow_zero (1 - 2 * α) (by linarith only [hα_half])).const_mul C_pl
      have hsum := (h1.add h2).add h3
      simp only [mul_zero, add_zero] at hsum
      exact hsum.congr fun N => rfl
    refine squeeze_zero' (Eventually.of_forall fun N => by
      have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
      have hTN_pos : 0 < (xseq N) ^ θ := Real.rpow_pos_of_pos hx_pos θ
      exact mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _)))
      ?_ hmaj
    filter_upwards [eventually_ge_atTop N_sm] with N hN_ge
    have hN_big : 400000000 ≤ N := le_trans hN_sm_ge hN_ge
    set x : ℝ := xseq N
    have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
    have hx_pos : 0 < x := by linarith only [hx_ge]
    have hx2 : 2 ≤ x := by linarith only [hx_ge]
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have hexp6 : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith only [this, hx_ge]
      have h := Real.log_le_log (Real.exp_pos 1) hexp6; rwa [Real.log_exp] at h
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge1
    set T_N : ℝ := x ^ θ
    have hTN_ge1 : 1 ≤ T_N := Real.one_le_rpow (by linarith only [hx_ge]) hθ_pos.le
    have hTN_pos : 0 < T_N := lt_of_lt_of_le zero_lt_one hTN_ge1
    have hbm_lo := (hbm_bounds N hN_big).1
    have hbm_pos : 0 < bornMass σ N :=
      lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) hbm_lo
    set S_1 := (primes N).filter (fun p => 1 < p)
    -- Unified `0 < σ ≤ 1 / 4` bound on `∑_{p ∈ S_1} p^{-4σ} ≤ (16 / log 2) * log x * x^{1 - 4σ}`.
    have hdiag_S1 : ∑ p ∈ S_1, (p : ℝ) ^ (-(4 * σ)) ≤ (16 / Real.log 2) * Real.log x * x ^ (1 - 4 * σ) := by
      set L : ℕ := Nat.log 2 (N + 2) + 1
      have hsub_u := primes_filter_subset_dyadic_biUnion 1 N
      rw [show max 2 1 = 2 by omega, show Nat.log 2 2 = 1 by decide] at hsub_u
      have h2_L1_le_x : (2 : ℝ) ^ (L - 1) ≤ x := by
        dsimp only [L, x, xseq]; rw [Nat.add_sub_cancel]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N + 2 ≠ 0)
      have hL_le : (L : ℝ) ≤ 2 * Real.log x / Real.log 2 := by
        have hlg_le : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
          have h := Real.log_le_log (pow_pos zero_lt_two _) h2_L1_le_x
          rwa [Real.log_pow] at h
        rw [Nat.cast_sub (by dsimp only [L]; omega : 1 ≤ L), Nat.cast_one] at hlg_le
        have hlg2_le1 : Real.log 2 ≤ Real.log x :=
          (le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))).trans hlogx_ge1
        exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith only [hlg_le, hlg2_le1])
      have hexp_nn : 0 ≤ 1 - 4 * σ := by linarith only [hσ_q]
      have hshell_j : ∀ j ∈ Finset.Ico 1 L,
          4 * ((2 : ℝ) ^ (1 - 4 * σ)) ^ j / (j : ℝ) ≤ 8 * x ^ (1 - 4 * σ) := by
        intro j hj
        obtain ⟨hj1, hjL⟩ := Finset.mem_Ico.mp hj
        have hj_le_L1 : j ≤ L - 1 := by omega
        have h2j_le_x : (2 : ℝ) ^ j ≤ x :=
          (pow_le_pow_right₀ one_le_two hj_le_L1).trans h2_L1_le_x
        have hqj_le : ((2 : ℝ) ^ (1 - 4 * σ)) ^ j ≤ x ^ (1 - 4 * σ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - 4 * σ)) j, ← Real.rpow_mul zero_le_two,
            mul_comm (1 - 4 * σ) (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          exact Real.rpow_le_rpow (pow_nonneg zero_le_two j) h2j_le_x hexp_nn
        have hj1_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        calc 4 * ((2 : ℝ) ^ (1 - 4 * σ)) ^ j / (j : ℝ)
            ≤ 4 * ((2 : ℝ) ^ (1 - 4 * σ)) ^ j := div_le_self (by positivity) hj1_r
          _ ≤ 4 * x ^ (1 - 4 * σ) := mul_le_mul_of_nonneg_left hqj_le (by norm_num)
          _ ≤ 8 * x ^ (1 - 4 * σ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hx_pos.le _)
      have hsh1 := sum_primes_filter_le_dyadic_shells
        (f := fun p : ℕ => (p : ℝ) ^ (-(4 * σ)))
        (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) 1 N
      dsimp only at hsh1
      rw [show max 2 1 = 2 by omega, show Nat.log 2 2 = 1 by decide] at hsh1
      calc ∑ p ∈ S_1, (p : ℝ) ^ (-(4 * σ))
          ≤ ∑ j ∈ Finset.Ico 1 L,
              ∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (p : ℝ) ^ (-(4 * σ)) := hsh1
        _ ≤ ∑ j ∈ Finset.Ico 1 L, 4 * ((2 : ℝ) ^ (1 - 4 * σ)) ^ j / (j : ℝ) :=
            Finset.sum_le_sum fun j hj =>
              zetaFree_dyadic_shell_rpow_sum (4 * σ) j (Finset.mem_Ico.mp hj).1 (by positivity)
        _ ≤ ∑ _j ∈ Finset.range L, (8 * x ^ (1 - 4 * σ)) :=
            (Finset.sum_le_sum hshell_j).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                fun _ _ _ => by positivity)
        _ = (L : ℝ) * (8 * x ^ (1 - 4 * σ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * Real.log x / Real.log 2) * (8 * x ^ (1 - 4 * σ)) :=
            mul_le_mul_of_nonneg_right hL_le (by positivity)
        _ = (16 / Real.log 2) * Real.log x * x ^ (1 - 4 * σ) := by ring
    let D_tail : ℝ → ℂ := fun t =>
      (∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)
    let I_sm : ℝ → ℂ := fun t =>
      (∫ u in (2 : ℝ)..x,
        (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
          (Real.log u : ℂ)) / (bornMass σ N : ℂ)
    have hD_cont : Continuous D_tail := by
      have hfun : D_tail = fun t : ℝ =>
          (∑ p ∈ S_1, (bornWeight σ p : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
            (bornMass σ N : ℂ) := by
        ext t; dsimp only [D_tail]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hfun]
      exact (continuous_finsetSum S_1 fun p _ => by fun_prop).div_const _
    have hI_cont : Continuous I_sm := by
      have hsp := continuous_smoothPrimeSum_line hσ1 k₀ hx2
      let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
      have hfun : I_sm = fun t : ℝ =>
          (smoothPrimeSum (s_fn t) x -
            Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) /
            (bornMass σ N : ℂ) := by
        ext t
        have hs_ne1 : s_fn t ≠ 1 := fun h => by
          have hr := congrArg Complex.re h
          simp [s_fn] at hr
          linarith only [hr, hσ1]
        dsimp only [I_sm]
        rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2,
          Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), add_sub_cancel_left]
      rw [hfun]
      exact (hsp.sub (by fun_prop)).div_const _
    have hsq_split : (1 / (2 * T_N)) *
        (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2) ≤
        2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
          2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) := by
      have hcongr : (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2) =
          ∫ t in (-T_N)..T_N, ‖D_tail t - I_sm t‖ ^ 2 :=
        intervalIntegral.integral_congr fun t _ => by rw [headTruncatedBornResidual, sub_div]
      rw [hcongr]
      have hI_diff : IntervalIntegrable (fun t : ℝ => ‖D_tail t - I_sm t‖ ^ 2) volume (-T_N) T_N :=
        ((hD_cont.sub hI_cont).norm.pow 2).intervalIntegrable (-T_N) T_N
      have hI_D : IntervalIntegrable (fun t : ℝ => ‖D_tail t‖ ^ 2) volume (-T_N) T_N :=
        (hD_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
      have hI_I : IntervalIntegrable (fun t : ℝ => ‖I_sm t‖ ^ 2) volume (-T_N) T_N :=
        (hI_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
      have hm := intervalIntegral.integral_mono_on (by linarith only [hTN_pos])
        hI_diff ((hI_D.const_mul 2).add (hI_I.const_mul 2)) fun t _ => by
          have ht1 := norm_sub_le (D_tail t) (I_sm t)
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
          have hsq2 : 0 ≤ (‖D_tail t‖ - ‖I_sm t‖) ^ 2 := sq_nonneg _
          linarith only [hsq1, hsq2,
            show (‖D_tail t‖ + ‖I_sm t‖) ^ 2 + (‖D_tail t‖ - ‖I_sm t‖) ^ 2 =
              2 * ‖D_tail t‖ ^ 2 + 2 * ‖I_sm t‖ ^ 2 by ring]
      rw [intervalIntegral.integral_add (hI_D.const_mul 2) (hI_I.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      have hmul := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * T_N))
      linarith only [hmul,
        show (1 / (2 * T_N)) * (2 * (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
            2 * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) =
          2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) +
            2 * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) by ring]
    have hD_ms : (1 / (2 * T_N)) * (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) ≤
        64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) *
          (30 * (1 / T_N) * ((1 + 1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ)) +
            5 * ((16 / Real.log 2) * Real.log x * x ^ (1 - 4 * σ))) := by
      have hpull : (∫ t in (-T_N)..T_N, ‖D_tail t‖ ^ 2) =
          (1 / (bornMass σ N) ^ 2) *
            ∫ t in (-T_N)..T_N, ‖∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2 := by
        have hc : (fun t : ℝ => ‖D_tail t‖ ^ 2) =
            fun t : ℝ => (1 / (bornMass σ N) ^ 2) *
              ‖∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)‖ ^ 2 := by
          ext t; dsimp only [D_tail]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbm_pos.le, div_pow, div_eq_inv_mul, one_div]
        rw [hc, intervalIntegral.integral_const_mul]
      have hinv_bm2 : 1 / (bornMass σ N) ^ 2 ≤ 64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) := by
        have hsq_lo := pow_le_pow_left₀
          (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)) hlogx_pos.le) hbm_lo 2
        have hpos_sq : 0 < ((1 / 8) * x ^ (1 - 2 * σ) / Real.log x) ^ 2 :=
          pow_pos (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) 2
        have hb := one_div_le_one_div_of_le hpos_sq hsq_lo
        refine hb.trans (le_of_eq ?_)
        have hx2a : (x ^ (1 - 2 * σ)) ^ 2 = x ^ (2 - 4 * σ) := by
          rw [← Real.rpow_natCast (x ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring
        rw [div_pow, mul_pow, hx2a, one_div_div]
        field_simp [(Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne']
        ring
      have hms_raw := (zetaFree_prime_tail_mean_square_bound σ hk₀ 1 N hTN_ge1).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left (zetaFree_weighted_sum_bound hσ0 hσ1 1 N) (by positivity))
          (mul_le_mul_of_nonneg_left hdiag_S1 (by norm_num)))
      rw [hpull, ← mul_assoc, mul_comm (1 / (2 * T_N)), mul_assoc]
      exact mul_le_mul hinv_bm2 hms_raw
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _))
        (by positivity)
    have hI_ms := hsm_rms N hN_ge T_N hTN_ge1
    have hmul_x2α := mul_le_mul_of_nonneg_left
      (hsq_split.trans (add_le_add (mul_le_mul_of_nonneg_left hD_ms zero_le_two)
        (mul_le_mul_of_nonneg_left hI_ms zero_le_two)))
      (Real.rpow_nonneg hx_pos.le (2 * α))
    have hlog2_le3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 := by nlinarith only [hlogx_ge1]
    have hx24_ne : x ^ (2 - 4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne'
    have hx_exp1 : x ^ (2 * α) * (1 / T_N) = x ^ (-(θ - 2 * α)) := by
      dsimp only [T_N]
      rw [one_div, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; ring
    have hx_exp2 : x ^ (2 * α) * x ^ (1 - 4 * σ) / x ^ (2 - 4 * σ) = x ^ (-(1 - 2 * α)) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
      congr 1; ring
    have hsimp_alg : x ^ (2 * α) *
        (2 * (64 * (Real.log x) ^ 2 / x ^ (2 - 4 * σ) *
            (30 * (1 / T_N) * ((1 + 1 / (2 - 4 * σ)) * x ^ (2 - 4 * σ)) +
              5 * ((16 / Real.log 2) * Real.log x * x ^ (1 - 4 * σ)))) +
          2 * (C_sm / T_N)) =
        C_off * ((Real.log x) ^ 2 * (x ^ (2 * α) * (1 / T_N))) +
          2 * C_sm * (x ^ (2 * α) * (1 / T_N)) +
          C_pl * ((Real.log x) ^ 3 * (x ^ (2 * α) * x ^ (1 - 4 * σ) / x ^ (2 - 4 * σ))) := by
      dsimp only [C_off, C_pl]
      field_simp [hx24_ne, hTN_pos.ne', (Real.log_pos one_lt_two).ne']
      ring
    rw [hsimp_alg, hx_exp1, hx_exp2] at hmul_x2α
    have h24_pos : 0 < 2 - 4 * σ := by linarith only [hσ1]
    have hC_off_nn : 0 ≤ C_off := by dsimp only [C_off]; positivity
    have hstep_l := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlog2_le3 (Real.rpow_nonneg hx_pos.le (-(θ - 2 * α)))) hC_off_nn
    linarith only [hmul_x2α, hstep_l]
  -- Deduce `bornCoefficient - smoothBornCoefficient` decay by bounding both smooth terms in `L²([-T_N, T_N])`.
  refine ⟨h1_part, ?_⟩
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha_ge_half : 1 / 2 ≤ a := by linarith only [ha_def, hσ_q]
  have hθ_pos : 0 < θ := by linarith only [hα0, hθ]
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  obtain ⟨N_sm, C_sm, hN_sm_ge, _, hsm_rms⟩ := zetaFree_smooth_integral_rms_bound hσ0 hσ1 hk₀
  -- Show `(xseq N)^{2α} * (1 / (2 * T_N)) * ∫ ‖bornCoefficient - smoothBornCoefficient‖² → 0`.
  suffices hsq_bc : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α) *
        ((1 / (2 * (xseq N) ^ θ)) *
          ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
            ‖bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N‖ ^ 2)) atTop (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_bc
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => ?_
    dsimp only [Function.comp_apply, clockWindowRMS, xseq]
    have hx_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    rw [Real.sqrt_mul (Real.rpow_nonneg hx_pos.le (2 * α)),
      show (2 : ℝ) * α = α * 2 by ring, Real.rpow_mul hx_pos.le,
      Real.rpow_two, Real.sqrt_sq (Real.rpow_nonneg hx_pos.le α)]
  -- Note `bornCoefficient - smoothBornCoefficient = headTruncatedBornResidual 1 + I_sm - smoothBornCoefficient`.
  have hres_sq_zero : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α) *
        ((1 / (2 * (xseq N) ^ θ)) *
          ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
            ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2)) atTop (𝓝 0) := by
    have hsq := h1_part.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hsq
    refine hsq.congr fun N => ?_
    dsimp only [Function.comp_apply, clockWindowRMS, xseq]
    have hx_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have hTN_pos : 0 < ((N + 2 : ℕ) : ℝ) ^ θ := Real.rpow_pos_of_pos hx_pos θ
    have hnn_int : 0 ≤ (1 / (2 * ((N + 2 : ℕ) : ℝ) ^ θ)) *
        ∫ t in -(((N + 2 : ℕ) : ℝ) ^ θ)..(((N + 2 : ℕ) : ℝ) ^ θ),
          ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2 :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hnn_int, ← Real.rpow_natCast (((N + 2 : ℕ) : ℝ) ^ α) 2,
      ← Real.rpow_mul hx_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  -- Bound `(xseq N)^{2α} * (1 / (2 * T_N)) * ∫ ‖smoothBornCoefficient‖² → 0` via `I_sm` + `2^{1-s}/log 2`.
  have hH_asymp := (smoothBornMass_add_const_asymptotic_s2 0 hσ0 hσ1).comp hx_top
  obtain ⟨C_up_bm, hCup_pos, hbm_bounds⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
  have hev_H : ∀ᶠ N : ℕ in atTop,
      N_sm ≤ N ∧ 1 / 2 ≤ smoothBornMass σ (xseq N) * (a * Real.log (xseq N) / (xseq N) ^ a) := by
    filter_upwards [eventually_ge_atTop N_sm,
      hH_asymp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N h1 h2
    dsimp only [Function.comp_apply, a] at h2
    rw [add_zero] at h2
    exact ⟨h1, h2⟩
  set C_two : ℝ := (2 * a * (2 : ℝ) ^ a / Real.log 2) ^ 2
  have htwo_zero : Tendsto (fun N : ℕ =>
      C_two * ((Real.log (xseq N)) ^ 2 * (xseq N) ^ (-(2 * a - 2 * α)))) atTop (𝓝 0) := by
    have hgap : 0 < 2 * a - 2 * α := by linarith only [ha_ge_half, hα_half]
    have h1 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos hgap)).comp hx_top |>.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h1
    have hm := h1.const_mul C_two; rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    dsimp only [Function.comp_apply]
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    rw [div_pow, ← Real.rpow_natCast ((xseq N) ^ ((2 * a - 2 * α) / 2)) 2,
      ← Real.rpow_mul hx_pos.le, show (2 * a - 2 * α) / 2 * (2 : ℕ) = 2 * a - 2 * α by push_cast; ring,
      div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
  set C_I_rat : ℝ := 1 + 2 * (2 * a * C_up_bm) ^ 2
  have hsm_decay : Tendsto (fun N : ℕ =>
      4 * C_sm * (1 + C_I_rat) * (xseq N) ^ (-(θ - 2 * α))) atTop (𝓝 0) := by
    have hm := ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp hx_top).const_mul
      (4 * C_sm * (1 + C_I_rat))
    rwa [mul_zero] at hm
  have hmaj_tot := ((hres_sq_zero.const_mul 4).add hsm_decay).add (htwo_zero.const_mul 8)
  simp only [mul_zero, add_zero] at hmaj_tot
  refine squeeze_zero' (Eventually.of_forall fun N => by
    have hx_pos : 0 < xseq N := by dsimp only [xseq]; positivity
    have hTN_pos : 0 < (xseq N) ^ θ := Real.rpow_pos_of_pos hx_pos θ
    exact mul_nonneg (Real.rpow_nonneg hx_pos.le _)
      (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _)))
    ?_ hmaj_tot
  filter_upwards [hev_H] with N ⟨hN_ge, hH_lo⟩
  have hN_big : 400000000 ≤ N := le_trans hN_sm_ge hN_ge
  set x : ℝ := xseq N
  have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
  have hx_pos : 0 < x := by linarith only [hx_ge]
  have hx2 : 2 ≤ x := by linarith only [hx_ge]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  set T_N : ℝ := x ^ θ
  have hTN_ge1 : 1 ≤ T_N := Real.one_le_rpow (by linarith only [hx_ge]) hθ_pos.le
  have hTN_pos : 0 < T_N := lt_of_lt_of_le zero_lt_one hTN_ge1
  have hsc_pos : 0 < a * Real.log x / x ^ a := div_pos (mul_pos ha0 hlogx_pos) hxa_pos
  have hH_bound : x ^ a / (2 * a * Real.log x) ≤ smoothBornMass σ x := by
    refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    field_simp [ha0.ne', hlogx_pos.ne', hxa_pos.ne']
  have hH_pos : 0 < smoothBornMass σ x :=
    lt_of_lt_of_le (div_pos hxa_pos (by positivity)) hH_bound
  have hbm_lo := (hbm_bounds N hN_big).1
  have hbm_hi := (hbm_bounds N hN_big).2
  have hbm_pos : 0 < bornMass σ N :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hxa_pos) hlogx_pos) hbm_lo
  have hbm_div_H : bornMass σ N / smoothBornMass σ x ≤ 2 * a * C_up_bm := by
    calc bornMass σ N / smoothBornMass σ x
        ≤ (C_up_bm * x ^ a / Real.log x) / (x ^ a / (2 * a * Real.log x)) :=
          (div_le_div_of_nonneg_right hbm_hi hH_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (div_pos hxa_pos (by positivity)) hH_bound)
      _ = 2 * a * C_up_bm := by field_simp [hxa_pos.ne', hlogx_pos.ne', ha0.ne']
  -- Exact decomposition `bornCoefficient - smoothBornCoefficient = headTruncatedBornResidual 1 + I_sm - smoothBornCoefficient`.
  let I_sm : ℝ → ℂ := fun t =>
    (∫ u in (2 : ℝ)..x,
      (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
        (Real.log u : ℂ)) / (bornMass σ N : ℂ)
  have hbc_decomp : ∀ t : ℝ,
      bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N =
        headTruncatedBornResidual σ t k₀ 1 N + (I_sm t - smoothBornCoefficient σ t k₀ N) := by
    intro t
    have hpr_eq : (primes N).filter (fun p => 1 < p) = primes N :=
      Finset.filter_eq_self.mpr fun _ hp => (Nat.mem_primesBelow.mp hp).2.one_lt
    rw [headTruncatedBornResidual, hpr_eq, sub_div, ← bornCoefficient_eq_sum]
    dsimp only [I_sm, x, xseq]; ring
  -- Pointwise norm-square bound on `bornCoefficient - smoothBornCoefficient`.
  have hpt_4 : ∀ t ∈ Set.Icc (-T_N) T_N,
      ‖bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N‖ ^ 2 ≤
        4 * ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2 +
          4 * (1 + C_I_rat) * ‖I_sm t‖ ^ 2 +
          8 * C_two * ((Real.log x) ^ 2 / x ^ (2 * a)) := by
    intro t _
    set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    have hs_ne1 : s ≠ 1 := fun h => by
      have hr := congrArg Complex.re h
      simp [s] at hr
      linarith only [hr, hσ1]
    have h1s_re : (1 - s).re = a := by simp [s, ha_def]
    have hsbc_eq : smoothBornCoefficient σ t k₀ N =
        ((2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ)) / (smoothBornMass σ x : ℂ) +
          ((bornMass σ N / smoothBornMass σ x : ℝ) : ℂ) * I_sm t := by
      rw [smoothBornCoefficient, ← (ofReal_smoothBornMass_s2 hσ1 hx2).1]
      dsimp only [I_sm, s, x, xseq]
      rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2, add_div]
      congr 1
      have hbm_ne : (bornMass σ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbm_pos.ne'
      rw [Complex.ofReal_div, div_mul_div_comm, mul_comm (bornMass σ N : ℂ),
        mul_div_mul_right _ _ hbm_ne]
    have h2_part : ‖((2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ)) / (smoothBornMass σ x : ℂ)‖ ^ 2 ≤
        C_two * ((Real.log x) ^ 2 / x ^ (2 * a)) := by
      rw [norm_div, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, h1s_re,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_pos one_lt_two).le,
        Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
      have hb : ((2 : ℝ) ^ a / Real.log 2) / smoothBornMass σ x ≤
          ((2 : ℝ) ^ a / Real.log 2) / (x ^ a / (2 * a * Real.log x)) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hxa_pos (by positivity)) hH_bound
      have hsq := pow_le_pow_left₀ (by positivity) hb 2
      refine hsq.trans (le_of_eq ?_)
      have hx2a : (x ^ a) ^ 2 = x ^ (2 * a) := by
        rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx_pos.le]
        congr 1; push_cast; ring
      dsimp only [C_two]
      field_simp [(Real.log_pos one_lt_two).ne', hxa_pos.ne', hlogx_pos.ne', ha0.ne']
      rw [hx2a]
    have hsbc_sq : ‖smoothBornCoefficient σ t k₀ N‖ ^ 2 ≤
        2 * C_two * ((Real.log x) ^ 2 / x ^ (2 * a)) +
          2 * (2 * a * C_up_bm) ^ 2 * ‖I_sm t‖ ^ 2 := by
      rw [hsbc_eq]
      set u1 := ((2 : ℂ) ^ (1 - s) / (Real.log 2 : ℂ)) / (smoothBornMass σ x : ℂ)
      set u2 := ((bornMass σ N / smoothBornMass σ x : ℝ) : ℂ) * I_sm t
      have ht1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u1 u2) 2
      have ht2 : 0 ≤ (‖u1‖ - ‖u2‖) ^ 2 := sq_nonneg _
      have hu2_sq : ‖u2‖ ^ 2 ≤ (2 * a * C_up_bm) ^ 2 * ‖I_sm t‖ ^ 2 := by
        dsimp only [u2]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hbm_pos.le hH_pos.le), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hbm_pos.le hH_pos.le) hbm_div_H 2) (sq_nonneg _)
      linarith only [ht1, ht2, h2_part, hu2_sq,
        show (‖u1‖ + ‖u2‖) ^ 2 + (‖u1‖ - ‖u2‖) ^ 2 = 2 * ‖u1‖ ^ 2 + 2 * ‖u2‖ ^ 2 by ring]
    rw [hbc_decomp t]
    set v1 := headTruncatedBornResidual σ t k₀ 1 N
    set v2 := I_sm t
    set v3 := smoothBornCoefficient σ t k₀ N
    have hq1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v1 (v2 - v3)) 2
    have hq1' : 0 ≤ (‖v1‖ - ‖v2 - v3‖) ^ 2 := sq_nonneg _
    have hq2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v2 v3) 2
    have hq2' : 0 ≤ (‖v2‖ - ‖v3‖) ^ 2 := sq_nonneg _
    dsimp only [C_I_rat]
    linarith only [hq1, hq1', hq2, hq2', hsbc_sq, sq_nonneg ‖v1‖, sq_nonneg ‖v2‖,
      show (‖v1‖ + ‖v2 - v3‖) ^ 2 + (‖v1‖ - ‖v2 - v3‖) ^ 2 =
        2 * ‖v1‖ ^ 2 + 2 * ‖v2 - v3‖ ^ 2 by ring,
      show (‖v2‖ + ‖v3‖) ^ 2 + (‖v2‖ - ‖v3‖) ^ 2 =
        2 * ‖v2‖ ^ 2 + 2 * ‖v3‖ ^ 2 by ring,
      show 4 * (1 + (1 + 2 * (2 * a * C_up_bm) ^ 2)) * ‖v2‖ ^ 2 =
        8 * ‖v2‖ ^ 2 + 8 * ((2 * a * C_up_bm) ^ 2 * ‖v2‖ ^ 2) by ring]
  -- Continuity and integration of `hpt_4` on `(-T_N)..T_N`.
  have hbc_cont : Continuous (fun t : ℝ => bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N) := by
    have h1 := continuous_bornCoefficient_line σ k₀ N
    have h2 : Continuous (fun t : ℝ => smoothBornCoefficient σ t k₀ N) :=
      (continuous_smoothPrimeSum_line hσ1 k₀ hx2).div_const _
    exact h1.sub h2
  have hI_cont : Continuous I_sm := by
    have hsp := continuous_smoothPrimeSum_line hσ1 k₀ hx2
    let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
    have hfun : I_sm = fun t : ℝ =>
        (smoothPrimeSum (s_fn t) x -
          Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) /
          (bornMass σ N : ℂ) := by
      ext t
      have hs_ne1 : s_fn t ≠ 1 := fun h => by
        have hr := congrArg Complex.re h
        simp [s_fn] at hr
        linarith only [hr, hσ1]
      dsimp only [I_sm]
      rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2,
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), add_sub_cancel_left]
    rw [hfun]
    exact (hsp.sub (by fun_prop)).div_const _
  have hres_cont : Continuous (fun t : ℝ => headTruncatedBornResidual σ t k₀ 1 N) := by
    have h1 := continuous_bornCoefficient_line σ k₀ N
    have hfun : (fun t : ℝ => headTruncatedBornResidual σ t k₀ 1 N) =
        fun t : ℝ => bornCoefficient σ t k₀ N - I_sm t := by
      ext t
      have hpr_eq : (primes N).filter (fun p => 1 < p) = primes N :=
        Finset.filter_eq_self.mpr fun _ hp => (Nat.mem_primesBelow.mp hp).2.one_lt
      rw [headTruncatedBornResidual, hpr_eq, sub_div, ← bornCoefficient_eq_sum]
    rw [hfun]; exact h1.sub hI_cont
  have hI_bc : IntervalIntegrable
      (fun t : ℝ => ‖bornCoefficient σ t k₀ N - smoothBornCoefficient σ t k₀ N‖ ^ 2) volume (-T_N) T_N :=
    (hbc_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
  have hIr : IntervalIntegrable (fun t : ℝ => ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2) volume (-T_N) T_N :=
    (hres_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
  have hIi : IntervalIntegrable (fun t : ℝ => ‖I_sm t‖ ^ 2) volume (-T_N) T_N :=
    (hI_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
  have hint_le := intervalIntegral.integral_mono_on (by linarith only [hTN_pos])
    hI_bc
    (((hIr.const_mul 4).add (hIi.const_mul (4 * (1 + C_I_rat)))).add intervalIntegrable_const)
    hpt_4
  rw [intervalIntegral.integral_add ((hIr.const_mul 4).add (hIi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_add (hIr.const_mul 4) (hIi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,
    show T_N - -T_N = 2 * T_N by ring] at hint_le
  have hI_ms := hsm_rms N hN_ge T_N hTN_ge1
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * T_N)))
    (Real.rpow_nonneg hx_pos.le (2 * α))
  have hrhs_dist : x ^ (2 * α) * ((1 / (2 * T_N)) *
      (4 * (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2) +
        4 * (1 + C_I_rat) * (∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) +
        2 * T_N * (8 * C_two * ((Real.log x) ^ 2 / x ^ (2 * a))))) =
      4 * (x ^ (2 * α) * ((1 / (2 * T_N)) *
          ∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ 1 N‖ ^ 2)) +
        4 * (1 + C_I_rat) * x ^ (2 * α) * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) +
        8 * C_two * ((Real.log x) ^ 2 * (x ^ (2 * α) / x ^ (2 * a))) := by
    field_simp [hTN_pos.ne', (Real.rpow_pos_of_pos hx_pos (2 * a)).ne']
  rw [hrhs_dist] at hmul
  have hI_step : 4 * (1 + C_I_rat) * x ^ (2 * α) *
      ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) ≤
      4 * C_sm * (1 + C_I_rat) * x ^ (-(θ - 2 * α)) := by
    have hm := mul_le_mul_of_nonneg_left hI_ms
      (by dsimp only [C_I_rat]; positivity : 0 ≤ 4 * (1 + C_I_rat) * x ^ (2 * α))
    refine hm.trans (le_of_eq ?_)
    dsimp only [T_N]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
      show 4 * (1 + C_I_rat) * x ^ (2 * α) * (C_sm * x ^ (-θ)) =
        4 * C_sm * (1 + C_I_rat) * (x ^ (2 * α) * x ^ (-θ)) by ring,
      ← Real.rpow_add hx_pos]
    congr 2; ring
  have hx_2a : x ^ (2 * α) / x ^ (2 * a) = x ^ (-(2 * a - 2 * α)) := by
    rw [← Real.rpow_sub hx_pos]; congr 1; ring
  rw [hx_2a] at hmul
  linarith only [hmul, hI_step,
    show 8 * C_two * ((Real.log x) ^ 2 * x ^ (-(2 * a - 2 * α))) =
      8 * (C_two * ((Real.log x) ^ 2 * x ^ (-(2 * a - 2 * α)))) by ring]

/-- **100% `ζ`-free Fejér-positivity divergence at and below `criticalHeadExponent σ α`:**
on `1 / 4 < σ < 1 / 2` with `1 - 2σ ≤ α < 1 / 2`, `θ > 2α`, and `0 ≤ η ≤ criticalHeadExponent σ α`
(including at the critical boundary `η = criticalHeadExponent σ α`),
`(N + 2)^α · clockWindowRMS ((N + 2)^θ) (headTruncatedBornResidual σ · k₀ ⌊(N + 2)^η⌋₊ N) → +∞`
as `N → ∞`. -/
theorem zetaFree_headTruncated_rms_power_tendsto_atTop_of_le_crit
    {σ : ℝ} (hσ_gt : 1 / 4 < σ) (hσ1 : σ < 1 / 2) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α θ η : ℝ} (hα_lo : 1 - 2 * σ ≤ α) (hα_half : α < 1 / 2)
    (hθ : 2 * α < θ) (hη0 : 0 ≤ η) (hη_le : η ≤ criticalHeadExponent σ α) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
          (fun t => headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N))
      atTop atTop := by
  have hσ0 : 0 < σ := by linarith only [hσ_gt]
  have hα0 : 0 < α := lt_of_lt_of_le (by linarith only [hσ1]) hα_lo
  have hθ_pos : 0 < θ := by linarith only [hα0, hθ]
  have h4σ_pos : 0 < 4 * σ - 1 := by linarith only [hσ_gt]
  have hcrit_eq : criticalHeadExponent σ α = 1 - (1 - 2 * α) / (4 * σ - 1) := by
    unfold criticalHeadExponent
    rw [if_neg (not_le.mpr hσ_gt)]
    have hle1 : (1 - 2 * α) / (4 * σ - 1) ≤ 1 :=
      (div_le_one h4σ_pos).mpr (by linarith only [hα_lo])
    exact max_eq_right (by linarith only [hle1])
  have hη_lt1 : η < 1 := lt_of_le_of_lt hη_le (criticalHeadExponent_lt_one hσ0 hσ1 hα0 hα_half).2
  let xseq : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  obtain ⟨C_up, hCup_pos, hbm_bounds⟩ := zetaFree_bornMass_chebyshev_bounds hσ0 hσ1
  obtain ⟨N_sm, C_sm, hN_sm_ge, _, hsm_rms⟩ := zetaFree_smooth_integral_rms_bound hσ0 hσ1 hk₀
  -- First show `(xseq N)^{2α} * (1 / (2 * T_N)) * ∫ ‖D_tail t‖² → +∞` via Fejér positivity.
  have htail_sq_atTop : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α) *
        ((1 / (2 * (xseq N) ^ θ)) *
          ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
            ‖(∑ p ∈ (primes N).filter (fun p => ⌊(xseq N) ^ η⌋₊ < p),
                (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) /
              (bornMass σ N : ℂ)‖ ^ 2)) atTop atTop := by
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · -- `η = 0`: `⌊x^0⌋₊ = 1`, so `p = 2` alone gives `≥ c * (log x)² → +∞`.
      set c_lo : ℝ := (1 / 2) * (2 : ℝ) ^ (-(4 * σ)) / C_up ^ 2
      have hc_lo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
      have hlog_top : Tendsto (fun N : ℕ => c_lo * (Real.log (xseq N)) ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc_lo_pos
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp hx_top))
      refine tendsto_atTop_mono' atTop ?_ hlog_top
      filter_upwards [eventually_ge_atTop 400000000] with N hN_big
      set x : ℝ := xseq N
      have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
      have hx_pos : 0 < x := by linarith only [hx_ge]
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge])
      set T_N : ℝ := x ^ θ
      have hTN_pos : 0 < T_N := Real.rpow_pos_of_pos hx_pos θ
      have hbm_lo := (hbm_bounds N hN_big).1
      have hbm_hi := (hbm_bounds N hN_big).2
      have hbm_pos : 0 < bornMass σ N :=
        lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) hbm_lo
      have hfl0 : ⌊x ^ (0 : ℝ)⌋₊ = 1 := by rw [Real.rpow_zero]; norm_num
      rw [hfl0]
      set S_1 := (primes N).filter (fun p => 1 < p)
      have h2_mem : 2 ∈ S_1 := Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, by omega⟩
      have hfejer := fejer_positivity_window_mean_square_ge_half_diag hTN_pos S_1
        (w := bornWeight σ) (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (fun p => (k₀ : ℝ) * Real.log (p : ℝ))
      have hcongr_int : (∫ t in (-T_N)..T_N,
          ‖(∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)‖ ^ 2) =
          (1 / (bornMass σ N) ^ 2) *
            ∫ t in (-T_N)..T_N,
              ‖∑ p ∈ S_1, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        have hc : (fun t : ℝ =>
            ‖(∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)‖ ^ 2) =
            fun t : ℝ => (1 / (bornMass σ N) ^ 2) *
              ‖∑ p ∈ S_1, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
          ext t
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbm_pos.le, div_pow, div_eq_inv_mul, one_div]
          have hsum_eq : (∑ p ∈ S_1, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) =
              ∑ p ∈ S_1, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I) :=
            Finset.sum_congr rfl fun p _ => by
              congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
          rw [hsum_eq]
        rw [hc, intervalIntegral.integral_const_mul]
      rw [hcongr_int]
      have hsum_ge2 : (2 : ℝ) ^ (-(4 * σ)) ≤ ∑ p ∈ S_1, (bornWeight σ p) ^ 2 := by
        have hsingle := Finset.single_le_sum (f := fun p => (bornWeight σ p) ^ 2)
          (fun p _ => sq_nonneg _) h2_mem
        have hbw2 : (bornWeight σ 2) ^ 2 = (2 : ℝ) ^ (-(4 * σ)) := by
          rw [bornWeight, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * σ))) 2,
            ← Real.rpow_mul zero_le_two]
          congr 1; push_cast; ring
        rwa [hbw2] at hsingle
      have hinv_bm2 : (Real.log x) ^ 2 / (C_up ^ 2 * x ^ (2 - 4 * σ)) ≤ 1 / (bornMass σ N) ^ 2 := by
        have hsq_hi := pow_le_pow_left₀ hbm_pos.le hbm_hi 2
        have hb := one_div_le_one_div_of_le (pow_pos hbm_pos 2) hsq_hi
        refine le_trans (le_of_eq ?_) hb
        have hx2a : (x ^ (1 - 2 * σ)) ^ 2 = x ^ (2 - 4 * σ) := by
          rw [← Real.rpow_natCast (x ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring
        rw [div_pow, mul_pow, hx2a, one_div_div]
      have hx_ge_pow : 1 ≤ x ^ (2 * α - (2 - 4 * σ)) :=
        Real.one_le_rpow (by linarith only [hx_ge]) (by linarith only [hα_lo])
      calc c_lo * (Real.log x) ^ 2
          ≤ c_lo * (Real.log x) ^ 2 * x ^ (2 * α - (2 - 4 * σ)) :=
            (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hx_ge_pow (by positivity))
        _ = x ^ (2 * α) * ((Real.log x) ^ 2 / (C_up ^ 2 * x ^ (2 - 4 * σ))) *
              ((1 / 2) * (2 : ℝ) ^ (-(4 * σ))) := by
            dsimp only [c_lo]
            rw [Real.rpow_sub hx_pos]
            field_simp [(Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne', hCup_pos.ne']
        _ ≤ x ^ (2 * α) * (1 / (bornMass σ N) ^ 2) *
              ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N,
                ‖∑ p ∈ S_1, (bornWeight σ p : ℂ) *
                  Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hinv_bm2 (Real.rpow_nonneg hx_pos.le _))
              ((mul_le_mul_of_nonneg_left hsum_ge2 (by norm_num)).trans hfejer)
              (by positivity) (by positivity)
        _ = _ := by ring
    · -- `0 < η ≤ criticalHeadExponent σ α < 1`: dyadic shell `(P_N, 4 P_N]` gives `≥ c * log x → +∞`.
      set c_lo : ℝ := (1 / 4) * (4 : ℝ) ^ (-(4 * σ)) / C_up ^ 2
      have hc_lo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
      have hlog_top : Tendsto (fun N : ℕ => c_lo * Real.log (xseq N)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc_lo_pos (Real.tendsto_log_atTop.comp hx_top)
      have hxη_top : Tendsto (fun N : ℕ => (xseq N) ^ η) atTop atTop :=
        (tendsto_rpow_atTop hη_pos).comp hx_top
      have hx_sub_top : Tendsto (fun N : ℕ => (xseq N) ^ (1 - η)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hη_lt1)).comp hx_top
      refine tendsto_atTop_mono' atTop ?_ hlog_top
      filter_upwards [
        eventually_ge_atTop 400000000,
        hxη_top.eventually_ge_atTop ((100 : ℝ) ^ 4 + 1),
        hx_sub_top.eventually_ge_atTop 4] with N hN_big hxη_ge hx_sub_ge4
      set x : ℝ := xseq N
      have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
      have hx_pos : 0 < x := by linarith only [hx_ge]
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge])
      set T_N : ℝ := x ^ θ
      have hTN_pos : 0 < T_N := Real.rpow_pos_of_pos hx_pos θ
      have hbm_lo := (hbm_bounds N hN_big).1
      have hbm_hi := (hbm_bounds N hN_big).2
      have hbm_pos : 0 < bornMass σ N :=
        lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx_pos _)) hlogx_pos) hbm_lo
      set P_N : ℕ := ⌊x ^ η⌋₊
      have hPN_ge : (100 : ℝ) ^ 4 ≤ (P_N : ℝ) := by
        have h1 := (Nat.sub_one_lt_floor (x ^ η)).le
        dsimp only [x] at *; linarith only [h1, hxη_ge]
      have hPN_pos : 0 < (P_N : ℝ) := lt_of_lt_of_le (by norm_num) hPN_ge
      have hPN_le_xη : (P_N : ℝ) ≤ x ^ η := Nat.floor_le (Real.rpow_nonneg hx_pos.le η)
      have h4xη_le_x : 4 * x ^ η ≤ x := by
        have hm := mul_le_mul_of_nonneg_right hx_sub_ge4 (Real.rpow_nonneg hx_pos.le η)
        dsimp only [x] at hm ⊢
        rwa [← Real.rpow_add hx_pos, show 1 - η + η = 1 by ring, Real.rpow_one] at hm
      have h4PN_le_N2 : 4 * P_N ≤ N + 2 := by
        have hr : (4 : ℝ) * (P_N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
          dsimp only [x, xseq] at hPN_le_xη h4xη_le_x
          linarith only [hPN_le_xη, h4xη_le_x]
        exact_mod_cast hr
      set S_N := (primes N).filter (fun p => P_N < p)
      set S'_N := (Finset.Ioc P_N (4 * P_N)).filter Nat.Prime
      have hS'_sub : S'_N ⊆ S_N := fun p hp => by
        obtain ⟨hp_ioc, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp hp_ioc
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hpp⟩, hp_gt⟩
      -- Lower bound `∑_{p ∈ S'_N} p^{-4σ}` via `zetaFree_theta_four_mul_sub_ge`.
      have hth_diff : ∑ p ∈ S'_N, Real.log (p : ℝ) =
          Chebyshev.theta (4 * (P_N : ℝ)) - Chebyshev.theta (P_N : ℝ) := by
        have h4cast : (4 : ℝ) * (P_N : ℝ) = ((4 * P_N : ℕ) : ℝ) := by push_cast; rfl
        rw [h4cast, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast]
        have hunion : (Finset.Ioc 0 P_N).filter Nat.Prime ∪ S'_N =
            (Finset.Ioc 0 (4 * P_N)).filter Nat.Prime := by
          ext p; simp only [S'_N, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨fun h => h.elim (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨h0, by omega⟩, hp⟩)
              (fun ⟨⟨h0, h1⟩, hp⟩ => ⟨⟨by omega, h1⟩, hp⟩),
            fun ⟨⟨h0, h1⟩, hp⟩ => by
              by_cases hle : p ≤ P_N
              · exact Or.inl ⟨⟨h0, hle⟩, hp⟩
              · exact Or.inr ⟨⟨Nat.lt_of_not_ge hle, h1⟩, hp⟩⟩
        have hdisj : Disjoint ((Finset.Ioc 0 P_N).filter Nat.Prime) S'_N :=
          Finset.disjoint_left.mpr fun p hp1 hp2 => by
            have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
            omega
        rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      have hth_ge := (zetaFree_theta_four_mul_sub_ge hPN_ge).2
      rw [← hth_diff] at hth_ge
      have hpt_shell : ∀ p ∈ S'_N,
          ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * Real.log (p : ℝ) ≤ (bornWeight σ p) ^ 2 := by
        intro p hp
        obtain ⟨hp_ioc, hpp⟩ := Finset.mem_filter.mp hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
        have hp_le_4P : (p : ℝ) ≤ 4 * (P_N : ℝ) := by
          exact_mod_cast (Finset.mem_Ioc.mp hp_ioc).2
        have hp_le_x : (p : ℝ) ≤ x := hp_le_4P.trans (by linarith only [hPN_le_xη, h4xη_le_x])
        have hlg_ratio : Real.log (p : ℝ) / Real.log x ≤ 1 :=
          (div_le_one hlogx_pos).mpr (Real.log_le_log hp_pos hp_le_x)
        have hbw_sq : (bornWeight σ p) ^ 2 = (p : ℝ) ^ (-(4 * σ)) := by
          rw [bornWeight, ← Real.rpow_natCast ((p : ℝ) ^ (-(2 * σ))) 2, ← Real.rpow_mul hp_pos.le]
          congr 1; push_cast; ring
        rw [hbw_sq]
        calc ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * Real.log (p : ℝ)
            = (4 * (P_N : ℝ)) ^ (-(4 * σ)) * (Real.log (p : ℝ) / Real.log x) := by ring
          _ ≤ (4 * (P_N : ℝ)) ^ (-(4 * σ)) * 1 :=
              mul_le_mul_of_nonneg_left hlg_ratio (Real.rpow_nonneg (by positivity) _)
          _ = (4 * (P_N : ℝ)) ^ (-(4 * σ)) := mul_one _
          _ ≤ (p : ℝ) ^ (-(4 * σ)) :=
              Real.rpow_le_rpow_of_nonpos hp_pos hp_le_4P (by linarith only [hσ0])
      set η_c : ℝ := criticalHeadExponent σ α
      have hPN_le_xc : (P_N : ℝ) ≤ x ^ η_c :=
        hPN_le_xη.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge]) hη_le)
      have hPN_pow_ge : x ^ (2 - 4 * σ - 2 * α) ≤ (P_N : ℝ) ^ (1 - 4 * σ) := by
        have h1 : (x ^ η_c) ^ (1 - 4 * σ) ≤ (P_N : ℝ) ^ (1 - 4 * σ) :=
          Real.rpow_le_rpow_of_nonpos hPN_pos hPN_le_xc (by linarith only [h4σ_pos])
        have h2 : (x ^ η_c) ^ (1 - 4 * σ) = x ^ (2 - 4 * σ - 2 * α) := by
          rw [← Real.rpow_mul hx_pos.le]
          congr 1
          rw [hcrit_eq]
          field_simp [h4σ_pos.ne']; ring
        rwa [h2] at h1
      have hsum_SN_ge : ((1 / 2) * (4 : ℝ) ^ (-(4 * σ))) * x ^ (2 - 4 * σ - 2 * α) / Real.log x ≤
          ∑ p ∈ S_N, (bornWeight σ p) ^ 2 := by
        have h1 : ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * ((P_N : ℝ) / 2) ≤
            ∑ p ∈ S_N, (bornWeight σ p) ^ 2 := by
          calc ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * ((P_N : ℝ) / 2)
              ≤ ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * ∑ p ∈ S'_N, Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_left hth_ge (by positivity)
            _ = ∑ p ∈ S'_N, ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * Real.log (p : ℝ) :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ p ∈ S'_N, (bornWeight σ p) ^ 2 := Finset.sum_le_sum hpt_shell
            _ ≤ ∑ p ∈ S_N, (bornWeight σ p) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ => sq_nonneg _
        have hrew : ((4 * (P_N : ℝ)) ^ (-(4 * σ)) / Real.log x) * ((P_N : ℝ) / 2) =
            ((1 / 2) * (4 : ℝ) ^ (-(4 * σ))) * (P_N : ℝ) ^ (1 - 4 * σ) / Real.log x := by
          rw [Real.mul_rpow (by norm_num) hPN_pos.le]
          have hp_id : (P_N : ℝ) ^ (-(4 * σ)) * (P_N : ℝ) = (P_N : ℝ) ^ (1 - 4 * σ) := by
            calc (P_N : ℝ) ^ (-(4 * σ)) * (P_N : ℝ)
                = (P_N : ℝ) ^ (-(4 * σ)) * (P_N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (P_N : ℝ) ^ (1 - 4 * σ) := by rw [← Real.rpow_add hPN_pos]; congr 1; ring
          calc ((4 : ℝ) ^ (-(4 * σ)) * (P_N : ℝ) ^ (-(4 * σ)) / Real.log x) * ((P_N : ℝ) / 2)
              = ((1 / 2) * (4 : ℝ) ^ (-(4 * σ))) * ((P_N : ℝ) ^ (-(4 * σ)) * (P_N : ℝ)) / Real.log x := by ring
            _ = _ := by rw [hp_id]
        rw [hrew] at h1
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPN_pow_ge (by positivity)) hlogx_pos.le).trans h1
      have hfejer := fejer_positivity_window_mean_square_ge_half_diag hTN_pos S_N
        (w := bornWeight σ) (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (fun p => (k₀ : ℝ) * Real.log (p : ℝ))
      have hcongr_int : (∫ t in (-T_N)..T_N,
          ‖(∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)‖ ^ 2) =
          (1 / (bornMass σ N) ^ 2) *
            ∫ t in (-T_N)..T_N,
              ‖∑ p ∈ S_N, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
        have hc : (fun t : ℝ =>
            ‖(∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)‖ ^ 2) =
            fun t : ℝ => (1 / (bornMass σ N) ^ 2) *
              ‖∑ p ∈ S_N, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
          ext t
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbm_pos.le, div_pow, div_eq_inv_mul, one_div]
          have hsum_eq : (∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) =
              ∑ p ∈ S_N, (bornWeight σ p : ℂ) *
                Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I) :=
            Finset.sum_congr rfl fun p _ => by
              congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
          rw [hsum_eq]
        rw [hc, intervalIntegral.integral_const_mul]
      rw [hcongr_int]
      have hinv_bm2 : (Real.log x) ^ 2 / (C_up ^ 2 * x ^ (2 - 4 * σ)) ≤ 1 / (bornMass σ N) ^ 2 := by
        have hsq_hi := pow_le_pow_left₀ hbm_pos.le hbm_hi 2
        have hb := one_div_le_one_div_of_le (pow_pos hbm_pos 2) hsq_hi
        refine le_trans (le_of_eq ?_) hb
        have hx2a : (x ^ (1 - 2 * σ)) ^ 2 = x ^ (2 - 4 * σ) := by
          rw [← Real.rpow_natCast (x ^ (1 - 2 * σ)) 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; ring
        rw [div_pow, mul_pow, hx2a, one_div_div]
      have halg : c_lo * Real.log x =
          x ^ (2 * α) * ((Real.log x) ^ 2 / (C_up ^ 2 * x ^ (2 - 4 * σ))) *
            ((1 / 2) * (((1 / 2) * (4 : ℝ) ^ (-(4 * σ))) * x ^ (2 - 4 * σ - 2 * α) / Real.log x)) := by
        dsimp only [c_lo]
        have hx_prod : x ^ (2 * α) * x ^ (2 - 4 * σ - 2 * α) = x ^ (2 - 4 * σ) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        have h24_ne : x ^ (2 - 4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos (2 - 4 * σ)).ne'
        field_simp [h24_ne, hlogx_pos.ne', hCup_pos.ne']
        rw [mul_assoc, hx_prod]
        ring
      rw [halg]
      calc _ ≤ x ^ (2 * α) * (1 / (bornMass σ N) ^ 2) *
              ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N,
                ‖∑ p ∈ S_N, (bornWeight σ p : ℂ) *
                  Complex.exp (((t * ((k₀ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ^ 2) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hinv_bm2 (Real.rpow_nonneg hx_pos.le _))
              ((mul_le_mul_of_nonneg_left hsum_SN_ge (by norm_num)).trans hfejer)
              (by positivity) (by positivity)
        _ = _ := by ring
  -- Subtract the smooth integral mean square (`≤ C_sm * x^{-(θ - 2α)} → 0`) using `2 ‖D - I‖² ≥ ‖D‖² - 2 ‖I‖²`.
  have hres_sq_atTop : Tendsto (fun N : ℕ =>
      (xseq N) ^ (2 * α) *
        ((1 / (2 * (xseq N) ^ θ)) *
          ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
            ‖headTruncatedBornResidual σ t k₀ ⌊(xseq N) ^ η⌋₊ N‖ ^ 2)) atTop atTop := by
    have hsm_zero : Tendsto (fun N : ℕ => C_sm * (xseq N) ^ (-(θ - 2 * α))) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).comp hx_top).const_mul C_sm
      rwa [mul_zero] at hm
    have hlow_seq : Tendsto (fun N : ℕ =>
        (1 / 2) * ((xseq N) ^ (2 * α) *
          ((1 / (2 * (xseq N) ^ θ)) *
            ∫ t in -((xseq N) ^ θ)..((xseq N) ^ θ),
              ‖(∑ p ∈ (primes N).filter (fun p => ⌊(xseq N) ^ η⌋₊ < p),
                  (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) /
                (bornMass σ N : ℂ)‖ ^ 2)) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) htail_sq_atTop)
    refine tendsto_atTop_mono' atTop ?_ hlow_seq
    filter_upwards [eventually_ge_atTop N_sm,
      hsm_zero.eventually (Iic_mem_nhds zero_lt_one)] with N hN_ge hsm_le1
    have hN_big : 400000000 ≤ N := le_trans hN_sm_ge hN_ge
    set x : ℝ := xseq N
    have hx_ge : (400000002 : ℝ) ≤ x := by dsimp only [x, xseq]; exact_mod_cast (by omega : 400000002 ≤ N + 2)
    have hx_pos : 0 < x := by linarith only [hx_ge]
    have hx2 : 2 ≤ x := by linarith only [hx_ge]
    set T_N : ℝ := x ^ θ
    have hTN_ge1 : 1 ≤ T_N := Real.one_le_rpow (by linarith only [hx_ge]) hθ_pos.le
    have hTN_pos : 0 < T_N := lt_of_lt_of_le zero_lt_one hTN_ge1
    set S_N := (primes N).filter (fun p => ⌊x ^ η⌋₊ < p)
    let D_tail : ℝ → ℂ := fun t =>
      (∑ p ∈ S_N, (bornWeight σ p : ℂ) * (phase t p : ℂ) ^ (-k₀)) / (bornMass σ N : ℂ)
    let I_sm : ℝ → ℂ := fun t =>
      (∫ u in (2 : ℝ)..x,
        (u : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I)) /
          (Real.log u : ℂ)) / (bornMass σ N : ℂ)
    have hD_cont : Continuous D_tail := by
      have hfun : D_tail = fun t : ℝ =>
          (∑ p ∈ S_N, (bornWeight σ p : ℂ) *
            Complex.exp (((((k₀ : ℝ) * t) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) /
            (bornMass σ N : ℂ) := by
        ext t; dsimp only [D_tail]; congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [phase, Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hfun]; exact (continuous_finsetSum S_N fun p _ => by fun_prop).div_const _
    have hI_cont : Continuous I_sm := by
      have hsp := continuous_smoothPrimeSum_line hσ1 k₀ hx2
      let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I
      have hfun : I_sm = fun t : ℝ =>
          (smoothPrimeSum (s_fn t) x -
            Complex.exp (Complex.log (2 : ℂ) * (1 - s_fn t)) / (Real.log 2 : ℂ)) /
            (bornMass σ N : ℂ) := by
        ext t
        have hs_ne1 : s_fn t ≠ 1 := fun h => by
          have hr := congrArg Complex.re h
          simp [s_fn] at hr
          linarith only [hr, hσ1]
        dsimp only [I_sm]
        rw [smoothPrimeSum_eq_two_add_integral hs_ne1 hx2,
          Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), add_sub_cancel_left]
      rw [hfun]; exact (hsp.sub (by fun_prop)).div_const _
    have hID : IntervalIntegrable (fun t : ℝ => ‖D_tail t‖ ^ 2) volume (-T_N) T_N :=
      (hD_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
    have hII : IntervalIntegrable (fun t : ℝ => ‖I_sm t‖ ^ 2) volume (-T_N) T_N :=
      (hI_cont.norm.pow 2).intervalIntegrable (-T_N) T_N
    have hIdiff : IntervalIntegrable (fun t : ℝ => ‖D_tail t - I_sm t‖ ^ 2) volume (-T_N) T_N :=
      ((hD_cont.sub hI_cont).norm.pow 2).intervalIntegrable (-T_N) T_N
    have hm := intervalIntegral.integral_mono_on (by linarith only [hTN_pos])
      hID ((hIdiff.const_mul 2).add (hII.const_mul 2)) fun t _ => by
        have ht1 : ‖D_tail t‖ ≤ ‖D_tail t - I_sm t‖ + ‖I_sm t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (D_tail t - I_sm t) (I_sm t)
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) ht1 2
        have hsq2 : 0 ≤ (‖D_tail t - I_sm t‖ - ‖I_sm t‖) ^ 2 := sq_nonneg _
        linarith only [hsq1, hsq2,
          show (‖D_tail t - I_sm t‖ + ‖I_sm t‖) ^ 2 + (‖D_tail t - I_sm t‖ - ‖I_sm t‖) ^ 2 =
            2 * ‖D_tail t - I_sm t‖ ^ 2 + 2 * ‖I_sm t‖ ^ 2 by ring]
    rw [intervalIntegral.integral_add (hIdiff.const_mul 2) (hII.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have hcongr_res : (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ ⌊x ^ η⌋₊ N‖ ^ 2) =
        ∫ t in (-T_N)..T_N, ‖D_tail t - I_sm t‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [headTruncatedBornResidual, sub_div]
    rw [← hcongr_res] at hm
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * T_N)))
      (Real.rpow_nonneg hx_pos.le (2 * α))
    have hI_ms := hsm_rms N hN_ge T_N hTN_ge1
    have hI_scaled : x ^ (2 * α) * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2) ≤ 1 := by
      have hm' := mul_le_mul_of_nonneg_left hI_ms (Real.rpow_nonneg hx_pos.le (2 * α))
      have heq : x ^ (2 * α) * (C_sm / T_N) = C_sm * x ^ (-(θ - 2 * α)) := by
        dsimp only [T_N]
        rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, mul_left_comm, ← Real.rpow_add hx_pos]
        congr 2; ring
      exact (hm'.trans_eq heq).trans hsm_le1
    linarith only [hmul, hI_scaled,
      show x ^ (2 * α) * ((1 / (2 * T_N)) *
          (2 * (∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ ⌊x ^ η⌋₊ N‖ ^ 2) +
            2 * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2)) =
        2 * (x ^ (2 * α) * ((1 / (2 * T_N)) *
            ∫ t in (-T_N)..T_N, ‖headTruncatedBornResidual σ t k₀ ⌊x ^ η⌋₊ N‖ ^ 2)) +
          2 * (x ^ (2 * α) * ((1 / (2 * T_N)) * ∫ t in (-T_N)..T_N, ‖I_sm t‖ ^ 2)) by ring]
  -- Take `Real.sqrt` of `hres_sq_atTop`.
  rw [Filter.tendsto_atTop] at hres_sq_atTop ⊢
  intro M
  set M_pos : ℝ := max M 0
  filter_upwards [hres_sq_atTop (M_pos ^ 2)] with N hN_sq
  have hx_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have hsq_eq : ((N + 2 : ℕ) : ℝ) ^ (2 * α) *
      ((1 / (2 * ((N + 2 : ℕ) : ℝ) ^ θ)) *
        ∫ t in -(((N + 2 : ℕ) : ℝ) ^ θ)..(((N + 2 : ℕ) : ℝ) ^ θ),
          ‖headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N‖ ^ 2) =
      (((N + 2 : ℕ) : ℝ) ^ α *
        clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
          (fun t => headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N)) ^ 2 := by
    dsimp only [clockWindowRMS]
    have hTN_pos : 0 < ((N + 2 : ℕ) : ℝ) ^ θ := Real.rpow_pos_of_pos hx_pos θ
    have hnn_int : 0 ≤ (1 / (2 * ((N + 2 : ℕ) : ℝ) ^ θ)) *
        ∫ t in -(((N + 2 : ℕ) : ℝ) ^ θ)..(((N + 2 : ℕ) : ℝ) ^ θ),
          ‖headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N‖ ^ 2 :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith only [hTN_pos]) fun _ _ => sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hnn_int, ← Real.rpow_natCast (((N + 2 : ℕ) : ℝ) ^ α) 2,
      ← Real.rpow_mul hx_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  dsimp only [xseq] at hN_sq
  rw [hsq_eq] at hN_sq
  have hsqrt := Real.sqrt_le_sqrt hN_sq
  have hnn_rhs : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α *
      clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
        (fun t => headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N) :=
    mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq (le_max_right M 0), Real.sqrt_sq hnn_rhs] at hsqrt
  exact (le_max_left M 0).trans hsqrt

/-- **Exact `ζ`-free critical head-truncation threshold (`↔` equivalence) on `1 / 4 < σ < 1 / 2`,
`1 - 2σ ≤ α < 1 / 2`:**
for every `k₀ ≠ 0`, `θ > 2α`, and `η ≥ 0`, `(N + 2)^α · clockWindowRMS ((N + 2)^θ) → 0` holds if
and only if `criticalHeadExponent σ α < η`. -/
theorem zetaFree_headTruncated_rms_power_tendsto_zero_iff
    {σ : ℝ} (hσ_gt : 1 / 4 < σ) (hσ1 : σ < 1 / 2) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α θ η : ℝ} (hα_lo : 1 - 2 * σ ≤ α) (hα_half : α < 1 / 2)
    (hθ : 2 * α < θ) (hη0 : 0 ≤ η) :
    Tendsto (fun N : ℕ =>
        ((N + 2 : ℕ) : ℝ) ^ α *
          clockWindowRMS (((N + 2 : ℕ) : ℝ) ^ θ)
            (fun t => headTruncatedBornResidual σ t k₀ ⌊((N + 2 : ℕ) : ℝ) ^ η⌋₊ N))
        atTop (𝓝 0) ↔
      criticalHeadExponent σ α < η := by
  have hσ0 : 0 < σ := by linarith only [hσ_gt]
  have hα0 : 0 < α := lt_of_lt_of_le (by linarith only [hσ1]) hα_lo
  refine ⟨fun hzero => ?_,
    zetaFree_headTruncated_rms_power_tendsto_zero hσ0 hσ1 hk₀ hα0 hα_half hθ⟩
  by_contra hnot_lt
  have htop := zetaFree_headTruncated_rms_power_tendsto_atTop_of_le_crit
    hσ_gt hσ1 hk₀ hα_lo hα_half hθ hη0 (not_lt.mp hnot_lt)
  have hev_lt1 := hzero.eventually (Iio_mem_nhds zero_lt_one)
  have hev_ge1 := (Filter.tendsto_atTop.mp htop) 1
  obtain ⟨N, hlt, hge⟩ := (hev_lt1.and hev_ge1).exists
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt hge hlt)

#print axioms dyadicVonMangoldtMode_eq_typeI_add_typeII
#print axioms vaughanDyadicTypeI_double_step_moebius_extraction
#print axioms sum_moebius_eq_abel_harmonic
#print axioms zeroReSup_le_of_moebiusHarmonicSum_rpow_bound
#print axioms moebiusHarmonicSum_not_rpow_above_half
#print axioms vaughan_decoupled_decay_forces_magnified_zeroFree_strip
#print axioms vaughan_decoupled_decay_impossible_above_one_third
#print axioms rh_vaughan_dyadic_typeII_unbounded_above_one_third
#print axioms boundedClockL2WidthReading_imp_l1
#print axioms zeroReSup_le_one_sub_of_boundedClockL1
#print axioms boundedClockL2WidthReading_of_zeroReSup_le
#print axioms isRuler_boundedClockL1WidthReading
#print axioms isRuler_boundedClockL2WidthReading
#print axioms boundedClockL1WidthReading_zero_iff_riemannHypothesis
#print axioms boundedClockL2WidthReading_zero_iff_riemannHypothesis
#print axioms boundedClockL2WidthReading_stage2_seed
#print axioms criticalHeadExponent_lt_one
#print axioms fejer_positivity_window_mean_square_ge_half_diag
#print axioms zetaFree_bornMass_chebyshev_bounds
#print axioms zetaFree_headTruncated_rms_power_tendsto_zero
#print axioms zetaFree_unshifted_rms_power_tendsto_zero_le_quarter
#print axioms zetaFree_headTruncated_rms_power_tendsto_atTop_of_le_crit
#print axioms zetaFree_headTruncated_rms_power_tendsto_zero_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn






