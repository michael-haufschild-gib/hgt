import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.JetClearedBarbanVehovVaughanDecoupling

/-!
# Complex-Mode Jet-Cleared Barban–Vehov Vaughan Decoupling, Shift-Free Sub-Critical Clock-Window Rulers, and the `σ = 1 / 4` Dyadic Blind-Lattice Dichotomy

This module extends the two-octave jet-cleared Barban–Vehov Möbius weight `jetClearedMoebius V`
from unweighted Chebyshev counts (`s = 0`) to arbitrary complex Dirichlet modes
`s = 2σ + iω` (`0 < σ < 1 / 2`, `ω ∈ ℝ`), resolving `#vaughan-dyadic-decoupling` in its native
complex-mode setting (`VaughanEntanglementAndZetaFreeBandwidthPhaseDiagram`), eliminating Route
`CBH`'s unknown endpoint shift functions `(c₁(t), c₀)` (`#cbh-unshifted-power`) on `0 < σ ≤ 1 / 4`,
and proving that `σ = 1 / 4` (`Re s = 1 / 2`) is the exact sharp boundary for linear single-mode
dyadic reconstruction:

1. **Complex-mode jet-cleared dyadic Vaughan identity and `ω`-linear single-step Type-I collapse
   (`dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII`,
   `norm_jetClearedDyadicTypeIMode_sub_smoothMode_le`)**:
   - On `[X, 2 X)` (`U < X`), `dyadicVonMangoldtMode s X` splits identically into
     `jetClearedDyadicTypeIMode U V s X + jetClearedDyadicTypeIIMode U V s X`.
   - Across `0 < σ < 1 / 2` and all `ω ∈ ℝ` (`s = 2σ + iω`), `d^{-s} (X / d)^{1 - s} = X^{1 - s} / d`
     cancels the phase `d^{-iω}` at `s = 1`, so the real frequency-independent moments
     `∑_{1 ≤ d ≤ 32 V} μ̂_V(d) / d = 0` and `-∑_{1 ≤ d ≤ 32 V} μ̂_V(d) (log d) / d = 1` collapse
     `‖jetClearedDyadicTypeIMode U V s X - dyadicSmoothMode s X‖` unconditionally for `32 U V ≤ X`
     (`U, V ≥ 1`) to `C_I (1 + |ω|) U V log(4 X) X^{-2σ}`.

2. **Resolution of complex-mode `#vaughan-dyadic-decoupling` across all `0 < σ < 1 / 2`, `ω ∈ ℝ`,
   and `0 < α < 1 / 2` (`rh_jetClearedDyadicTypeIIMode_decoupled_all_alpha`)**:
   - Along `U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊` (`u > 0, v > 0, u + v < 1 - α`), Type-I error
     `O(X^{1 - 2σ - α})` holds unconditionally across all `0 < α < 1 / 2`, and `RiemannHypothesis`
     makes both `dyadicVonMangoldtMode - dyadicSmoothMode` and `jetClearedDyadicTypeIIMode`
     simultaneously `O(X^{1 - 2σ - α})` even throughout `1 / 3 < α < 1 / 2`.

3. **Shift-free single-mode and compact-clock-window `L¹`/`L²` pure Type-II `IsRuler`s on
   `0 < σ ≤ 1 / 4` (`isRuler_balancedJetClearedModeTypeIIReading`,
   `isRuler_balancedJetClearedClockL1TypeIIReading`,
   `isRuler_balancedJetClearedClockL2TypeIIReading`,
   `balancedJetClearedModeTypeIIReading_sub_69993_seed`,
   `balancedJetClearedModeTypeIIReading_zero_iff_riemannHypothesis`,
   `balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis`)**:
   - Across `0 < σ ≤ 1 / 4` (including the critical line `σ = 1 / 4 ⇔ Re s = 1 / 2`), pointwise
     single-mode decay, compact-window `L¹([t₁, t₂])` decay, and compact-window `L²([t₁, t₂])`
     mean-square decay of `jetClearedDyadicTypeIIMode` along `u = v = (1 - α) / 3` are exact
     `IsRuler`s for `zetaZeroWidth` on `[0, 1 / 2)` with **zero** shift profile `(c₁ ≡ 0, c₀ = 0)`
     and without requiring `0 ∉ [t₁, t₂]` or `k₀ ≠ 0`.

4. **Sharp `σ = 1 / 4` dyadic blind-lattice obstruction on `1 / 4 < σ < 1 / 2`
   (`integral_dyadicBlindLattice_eq_zero`, `dyadicBlindLattice_obstruction_above_quarter`)**:
   - At every `1 / 4 < σ < 1 / 2`, `ω ∈ ℝ`, and `k ∈ ℤ \ {0}`, `ρ_k = 2σ + i(ω + 2π k / log 2)`
     satisfies `∫_X^{2X} u^{ρ_k - 1 - s} du = 0`, so the bounded sequence `a_k(n) = 1 + n^{ρ_k - 1}`
     (`‖a_k(n)‖ ≤ 2`) has dyadic mode error `O(X^{-2σ}) ≤ O(X^{1 - 2σ - α})` for **every**
     `0 < α < 1 / 2`, while `‖∑_{1 ≤ n ≤ N} (a_k(n) - 1)‖ ≳ N^{2σ}` defeats every `O(N^{1 - α})`
     reconstruction for `1 - 2σ < α < 1 / 2`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Complex-Mode Jet-Cleared Dyadic Vaughan Decomposition and Single-Step Type-I Collapse -/

/-- Complex-mode jet-cleared dyadic Vaughan Type-I sum on `[X, 2 X)`:
`-∑_{X ≤ n < 2 X} (ζ * Λ_{≤ U} * μ̂_V)(n) n^{-s} + ∑_{X ≤ n < 2 X} (log * μ̂_V)(n) n^{-s}`. -/
def jetClearedDyadicTypeIMode (U V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  -(∑ n ∈ Finset.Ico X (2 * X),
      ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
          jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
    ∑ n ∈ Finset.Ico X (2 * X),
      (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- Complex-mode jet-cleared dyadic Vaughan Type-II bilinear sum on `[X, 2 X)`:
`∑_{X ≤ n < 2 X} ((Λ - Λ_{≤ U}) * (δ_1 - ζ * μ̂_V))(n) n^{-s}`. -/
def jetClearedDyadicTypeIIMode (U V : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico X (2 * X),
    ((((ArithmeticFunction.vonMangoldt -
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
        jetClearedDualFactor V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- **Exact complex-mode dyadic Vaughan block decomposition (`U < X`):**
on `[X, 2 X)`, `dyadicVonMangoldtMode s X` splits identically into
`jetClearedDyadicTypeIMode U V s X + jetClearedDyadicTypeIIMode U V s X`. -/
theorem dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII
    {U X : ℕ} (hUX : U < X) (V : ℕ) (s : ℂ) :
    CriticalBorn.dyadicVonMangoldtMode s X =
      jetClearedDyadicTypeIMode U V s X + jetClearedDyadicTypeIIMode U V s X := by
  unfold CriticalBorn.dyadicVonMangoldtMode jetClearedDyadicTypeIMode jetClearedDyadicTypeIIMode
    jetClearedDualFactor
  have hpt : ∀ n ∈ Finset.Ico X (2 * X),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
        -(((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          ((((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          (((((ArithmeticFunction.vonMangoldt -
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
              (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V)) n : ℝ) : ℂ) *
            (n : ℂ) ^ (-s)) := by
    intro n hn
    have hn_gt : U < n := lt_of_lt_of_le hUX (Finset.mem_Ico.mp hn).1
    have htrunc0 : _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U n = 0 := by
      rw [_root_.RHTower.Sieve.truncAF_apply, if_neg (by omega)]
    have halg :
        (ArithmeticFunction.vonMangoldt -
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
          (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) =
        (ArithmeticFunction.vonMangoldt -
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) -
          ArithmeticFunction.log * jetClearedMoebius V +
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V := by
      have hlog : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
        ArithmeticFunction.vonMangoldt_mul_zeta
      have hcomm : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) =
          ArithmeticFunction.log * jetClearedMoebius V := by
        rw [← mul_assoc, hlog]
      have hcomm2 : _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V) =
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V := by
        rw [← mul_assoc, mul_comm (_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U)
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
      rw [mul_sub, mul_one, sub_mul, hcomm, hcomm2]
      abel
    have hval : (ArithmeticFunction.vonMangoldt n : ℝ) =
        -(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n) +
          ((ArithmeticFunction.log * jetClearedMoebius V) n) +
          (((ArithmeticFunction.vonMangoldt -
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
            (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V)) n) := by
      rw [halg, ArithmeticFunction.add_apply, af_sub_apply,
        af_sub_apply, htrunc0]
      ring
    rw [hval]
    push_cast
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

private lemma ofReal_mul_cpow_local {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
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

private lemma ofReal_div_cpow_local {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_local hq hy z, div_mul_cancel₀ x hy.ne']

private lemma nat_mul_cpow_local {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul] using
    ofReal_mul_cpow_local ha0 hb0 z

private lemma two_cpow_one_sub_sub_one_ne_zero_local {s : ℂ} (hs : s.re < 1) :
    (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := by
  intro h
  have heq : (2 : ℂ) ^ (1 - s) = 1 := sub_eq_zero.mp h
  have hn := congrArg norm heq
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re] at hn
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow one_lt_two (by linarith only [hs])
  linarith only [hn, hgt]

private lemma fibreStart_bounds_local {Y k : ℕ} (hk : 1 ≤ k) (hkY : k ≤ Y) :
    let M := (Y - 1) / k + 1
    1 ≤ M ∧ (Y : ℝ) / (k : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) ≤ (Y : ℝ) / (k : ℝ) + 1 := by
  intro M
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hY1 : 1 ≤ Y := le_trans hk hkY
  have hdiv_mod := Nat.div_add_mod (Y - 1) k
  have hmod_lt : (Y - 1) % k < k := Nat.mod_lt (Y - 1) hk
  have hmul : k * M = k * ((Y - 1) / k) + k := by dsimp only [M]; ring
  have hlo_nat : Y ≤ k * M := by omega
  have hhi_nat : k * M ≤ Y + k := by omega
  have hlo_r : (Y : ℝ) ≤ (k : ℝ) * (M : ℝ) := by exact_mod_cast hlo_nat
  have hhi_r : (k : ℝ) * (M : ℝ) ≤ (Y : ℝ) + (k : ℝ) := by exact_mod_cast hhi_nat
  refine ⟨Nat.le_add_left 1 _, (div_le_iff₀' hk_pos).mpr hlo_r, ?_⟩
  rw [div_add_one hk_pos.ne', le_div_iff₀' hk_pos]
  linarith only [hhi_r]

private lemma sum_Ico_rpow_neg_one_sub_le_local {p : ℝ} (hp : 0 < p) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) :
    ∑ m ∈ Finset.Ico M₁ M₂, (m : ℝ) ^ (-p - 1) ≤ (1 + 1 / p) * (M₁ : ℝ) ^ (-p) := by
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := Nat.one_le_cast.mpr hM₁
  rcases lt_or_ge M₂ (M₁ + 1) with hlt | hge
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hsplit_ico : Finset.Ico M₁ M₂ = insert M₁ (Finset.Ico (M₁ + 1) M₂) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit_ico, Finset.sum_insert (by simp)]
    have hfirst : (M₁ : ℝ) ^ (-p - 1) ≤ (M₁ : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hM1_ge1 (by linarith)
    have hstep : ∀ m ∈ Finset.Ico (M₁ + 1) M₂,
        (m : ℝ) ^ (-p - 1) ≤ ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (-p - 1) := by
      intro m hm
      have hm_ge : M₁ + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (-p - 1)) volume ((m - 1 : ℕ) : ℝ) (m : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hm1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_m
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hle_m
        (intervalIntegrable_const (c := (m : ℝ) ^ (-p - 1))) hint fun u hu =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm1_pos hu.1) hu.2 (by linarith only [hp])
      simpa only [intervalIntegral.integral_const,
        show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring,
        one_smul] using hmono
    have hadj : ∀ K : ℕ, M₁ + 1 ≤ K →
        (∑ m ∈ Finset.Ico (M₁ + 1) K, ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), u ^ (-p - 1)) =
          ∫ u in (M₁ : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (-p - 1) := by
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
        have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-p - 1)) volume
            (M₁ : ℝ) ((M₁ + 1 + d - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hM1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : M₁ ≤ M₁ + 1 + d - 1))
        have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-p - 1)) volume
            ((M₁ + 1 + d - 1 : ℕ) : ℝ) ((M₁ + 1 + d : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by have : (0 : ℝ) < ((M₁ + 1 + d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                       linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
            (by exact_mod_cast (by omega : M₁ + 1 + d - 1 ≤ M₁ + 1 + d))
        rw [show (M₁ + 1 + d + 1 - 1 : ℕ) = M₁ + 1 + d by omega]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume) hint1 hint2
    have hint_tot : (∫ u in (M₁ : ℝ)..((M₂ - 1 : ℕ) : ℝ), u ^ (-p - 1)) ≤
        (1 / p) * (M₁ : ℝ) ^ (-p) := by
      have hle_M : (M₁ : ℝ) ≤ ((M₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₁ ≤ M₂ - 1)
      have hint : IntervalIntegrable (fun u : ℝ => u ^ (-p - 1)) volume (M₁ : ℝ) ((M₂ - 1 : ℕ) : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hM1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_M
      have hd : ∀ u ∈ Set.uIcc (M₁ : ℝ) ((M₂ - 1 : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ => y ^ (-p) / (-p)) (u ^ (-p - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hle_M] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hM1_pos hu.1
        exact ((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hu0.ne')).div_const (-p)).congr_deriv
          (mul_div_cancel_left₀ _ (by linarith only [hp]))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have htop_nonpos : (((M₂ - 1 : ℕ) : ℝ)) ^ (-p) / (-p) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith only [hp])
      have hbot_eq : -((M₁ : ℝ) ^ (-p) / (-p)) = (1 / p) * (M₁ : ℝ) ^ (-p) := by
        field_simp [hp.ne']
      linarith only [htop_nonpos, hbot_eq]
    have htail_le : ∑ m ∈ Finset.Ico (M₁ + 1) M₂, (m : ℝ) ^ (-p - 1) ≤ (1 / p) * (M₁ : ℝ) ^ (-p) :=
      (Finset.sum_le_sum hstep).trans ((hadj M₂ hge).le.trans hint_tot)
    linarith only [hfirst, htail_le,
      show (M₁ : ℝ) ^ (-p) + (1 / p) * (M₁ : ℝ) ^ (-p) = (1 + 1 / p) * (M₁ : ℝ) ^ (-p) by ring]

private lemma continuousOn_ofReal_cpow_Icc_ge_one_local (w : ℂ) {A B : ℝ} (hA : 1 ≤ A) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ w) (Set.Icc A B) := fun u hu =>
  (Complex.continuousAt_ofReal_cpow_const u w (Or.inr (by linarith only [hA, hu.1]))).continuousWithinAt

private lemma continuousOn_ofReal_log_Icc_ge_one_local {A B : ℝ} (hA : 1 ≤ A) :
    ContinuousOn (fun u : ℝ => (Real.log u : ℂ)) (Set.Icc A B) := fun u hu =>
  (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_log (by linarith only [hA, hu.1]))).continuousWithinAt

private lemma hasDerivAt_ofReal_cpow_const_pos_local {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hmem : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const hmem
  have hcomp := hout.comp x hb
  have hfun : (fun y : ℝ => (y : ℂ) ^ c) = (fun z : ℂ => z ^ c) ∘ Complex.ofReal := rfl
  rw [hfun]
  exact hcomp.congr_deriv (by ring)

private lemma fiber_cpow_sum_approx_local {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / b + 1
    let M₂ := (2 * X - 1) / b + 1
    ‖(b : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)‖ ≤
      (2 + ‖s‖ * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb2X : b ≤ 2 * X := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨hM1_ge1, hM1_lo, hM1_hi⟩ := fibreStart_bounds_local hb1 hbX
  obtain ⟨hM2_ge1, hM2_lo, hM2_hi⟩ := fibreStart_bounds_local hb1 hb2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hYb1 : (1 : ℝ) ≤ (X : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hbX)
  have hcont_s : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume A B := fun A B hA hAB =>
    (continuousOn_ofReal_cpow_Icc_ge_one_local (-s) hA).intervalIntegrable_of_Icc hAB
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
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_s (M₁ : ℝ) ((M₁ + d : ℕ) : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hmd))
          (hcont_s ((M₁ + d : ℕ) : ℝ) (((M₁ + d) + 1 : ℕ) : ℝ)
            (by exact_mod_cast (le_trans hM1_ge1 hmd)) (by exact_mod_cast (Nat.le_succ _)))
    have hunit : ∀ m ∈ Finset.Ico M₁ M₂,
        ‖(m : ℂ) ^ (-s) - ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ ≤
          ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := by
      intro m hm
      have hm_ge1 : 1 ≤ m := le_trans hM1_ge1 (Finset.mem_Ico.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ m)
      have hconst_int : (m : ℂ) ^ (-s) = ∫ _u in (m : ℝ)..((m + 1 : ℕ) : ℝ), (m : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const,
          show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, one_smul]
      rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_s (m : ℝ) ((m + 1 : ℕ) : ℝ) (by exact_mod_cast hm_ge1) hm_le)]
      have hdiff_u : ∀ u ∈ Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖(m : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) := by
        intro u hu
        have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) volume (m : ℝ) u :=
          (continuousOn_const.mul
            (continuousOn_ofReal_cpow_Icc_ge_one_local (-s - 1) (by exact_mod_cast hm_ge1))).intervalIntegrable_of_Icc hu.1
        have hd_v : ∀ v ∈ Set.uIcc (m : ℝ) u,
            HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
          intro v hv; rw [Set.uIcc_of_le hu.1] at hv
          exact hasDerivAt_ofReal_cpow_const_pos_local (lt_of_lt_of_le hm_pos hv.1)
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
        have hlen : u - (m : ℝ) ≤ 1 := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          linarith only [hu.2, this]
        calc ‖∫ v in (m : ℝ)..u, -s * (v : ℂ) ^ (-s - 1)‖
            ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) * (u - (m : ℝ)) := hm_v
          _ ≤ ‖s‖ * (m : ℝ) ^ (-(2 * σ) - 1) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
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
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_one_sub_le_local (by linarith only [hσ0]) hM1_ge1)
            (norm_nonneg s)
      _ ≤ ‖s‖ * ((1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1_rpow (by positivity)) (norm_nonneg s)
      _ = ‖s‖ * (1 + 1 / (2 * σ)) * ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by ring
  have hend_bound : ∀ (Y : ℕ), X ≤ Y →
      let M := (Y - 1) / b + 1
      ‖∫ u in ((Y : ℝ) / (b : ℝ))..(M : ℝ), (u : ℂ) ^ (-s)‖ ≤ ((X : ℝ) / (b : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_local hb1 (le_trans hbX hXY)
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
      CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) := by
    have hd : ∀ u ∈ Set.uIcc ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have hd0 := (hasDerivAt_ofReal_cpow_const_pos_local (c := 1 - s) hu0).div_const (1 - s)
      exact hd0.congr_deriv (by
        rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_s ((X : ℝ) / (b : ℝ)) ((2 * X : ℝ) / (b : ℝ)) hYb1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    rw [ofReal_div_cpow_local hX_pos hb_pos (1 - s),
      ofReal_div_cpow_local h2X_pos hb_pos (1 - s),
      ofReal_mul_cpow_local zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    have hbc_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hb_cancel : (b : ℂ) ^ (1 - s) = (b : ℂ) ^ (-s) * (b : ℂ) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hbc_ne, Complex.cpow_one]
    have hb_ns_ne : (b : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos] at hn
      exact (Real.rpow_pos_of_pos hb_pos _).ne' hn
    rw [hb_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hbc_ne, hb_ns_ne, h1s_ne]
  have h2Xb_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (b : ℝ) := hYb1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_s ((X : ℝ) / (b : ℝ)) (M₁ : ℝ) hYb1 hM1_lo)
    (hcont_s (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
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
      CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ) =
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

private lemma fiber_log_cpow_sum_approx_local {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let M₁ := (X - 1) / d + 1
    let M₂ := (2 * X - 1) / d + 1
    let c_mode : ℂ := -1 / (1 - s) +
      (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
    ‖(d : ℂ) ^ (-s) * (∑ m ∈ Finset.Ico M₁ M₂, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
            ((1 / (d : ℝ) : ℝ) : ℂ)))‖ ≤
      (3 + (1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
  intro s M₁ M₂ c_mode
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_lt1 : s.re < 1 := by linarith only [hs_re, hσ1]
  have hs_ne1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
  have h2s_ne : (2 : ℂ) ^ (1 - s) - 1 ≠ 0 := two_cpow_one_sub_sub_one_ne_zero_local hs_lt1
  have hX1 : 1 ≤ X := le_trans hd1 hdX
  have hd2X : d ≤ 2 * X := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  obtain ⟨hM1_ge1, hM1_lo, _⟩ := fibreStart_bounds_local hd1 hdX
  obtain ⟨_, hM2_lo, hM2_hi⟩ := fibreStart_bounds_local hd1 hd2X
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hM2_le_4X : (M₂ : ℝ) ≤ 4 * (X : ℝ) := by
    have h2Xd : ((2 * X : ℕ) : ℝ) / (d : ℝ) ≤ 2 * (X : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact div_le_self (by positivity) (Nat.one_le_cast.mpr hd1)
    linarith only [hM2_hi, h2Xd, hX_ge1]
  have hXd1 : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdX)
  let fn : ℝ → ℂ := fun u => (Real.log u : ℂ) * (u : ℂ) ^ (-s)
  have hcont_fn : ∀ A B : ℝ, 1 ≤ A → A ≤ B → IntervalIntegrable fn volume A B := fun A B hA hAB =>
    ((continuousOn_ofReal_log_Icc_ge_one_local hA).mul
      (continuousOn_ofReal_cpow_Icc_ge_one_local (-s) hA)).intervalIntegrable_of_Icc hAB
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
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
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
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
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
        have hm_ge1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
        have hint_v : IntervalIntegrable dfn volume (m : ℝ) u :=
          ((continuousOn_ofReal_cpow_Icc_ge_one_local (-s - 1) hm_ge1_r).mul
            (continuousOn_const.sub (continuousOn_const.mul
              (continuousOn_ofReal_log_Icc_ge_one_local hm_ge1_r)))).intervalIntegrable_of_Icc hu.1
        have hd_v : ∀ v ∈ Set.uIcc (m : ℝ) u, HasDerivAt fn (dfn v) v := by
          intro v hv; rw [Set.uIcc_of_le hu.1] at hv
          have hv0 : 0 < v := lt_of_lt_of_le hm_pos hv.1
          have hvc_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
          have hd1 : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((v⁻¹ : ℝ) : ℂ) v :=
            (Real.hasDerivAt_log hv0.ne').ofReal_comp
          have hd2 := hasDerivAt_ofReal_cpow_const_pos_local (c := -s) hv0
          refine (hd1.mul hd2).congr_deriv ?_
          have hcp : (v : ℂ) ^ (-s) = (v : ℂ) ^ (-s - 1) * (v : ℂ) := by
            conv_lhs => rw [show (-s : ℂ) = (-s - 1) + 1 by ring]
            rw [Complex.cpow_add _ _ hvc_ne, Complex.cpow_one]
          dsimp only [dfn]
          rw [hcp, Complex.ofReal_inv]
          field_simp [hvc_ne]; try ring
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
          _ ≤ K_lip * (m : ℝ) ^ (-(2 * σ) - 1) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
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
          mul_le_mul_of_nonneg_left (sum_Ico_rpow_neg_one_sub_le_local (by linarith only [hσ0]) hM1_ge1)
            hK_lip_nn
      _ ≤ K_lip * ((1 + 1 / (2 * σ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1_rpow (by positivity)) hK_lip_nn
      _ = ((1 + ‖s‖) * (1 + 1 / (2 * σ))) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by dsimp only [K_lip]; ring
  have hend_bound : ∀ (Y : ℕ), X ≤ Y → Y ≤ 2 * X →
      let M := (Y - 1) / d + 1
      ‖∫ u in ((Y : ℝ) / (d : ℝ))..(M : ℝ), fn u‖ ≤
        Real.log (4 * (X : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (-(2 * σ)) := by
    intro Y hXY _ M
    obtain ⟨_, hM_lo, hM_hi⟩ := fibreStart_bounds_local hd1 (le_trans hdX hXY)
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
      dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu_ge1),
        Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
      exact mul_le_mul (Real.log_le_log hu0 (hu.2.trans hM_le_4X))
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
      CriticalBorn.dyadicSmoothMode s X *
        ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
          ((1 / (d : ℝ) : ℝ) : ℂ))) := by
    let H_prim : ℝ → ℂ := fun y =>
      (y : ℂ) ^ (1 - s) * (Real.log y : ℂ) / (1 - s) - (y : ℂ) ^ (1 - s) / (1 - s) ^ 2
    have hd_prim : ∀ u ∈ Set.uIcc ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)),
        HasDerivAt H_prim (fn u) u := by
      intro u hu; rw [Set.uIcc_of_le hle_2] at hu
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      have hd_pow := hasDerivAt_ofReal_cpow_const_pos_local (c := 1 - s) hu0
      have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
        (Real.hasDerivAt_log hu0.ne').ofReal_comp
      refine (((hd_pow.mul hd_log).div_const (1 - s)).sub (hd_pow.div_const ((1 - s) ^ 2))).congr_deriv ?_
      have hcp : (u : ℂ) ^ (1 - s) = (u : ℂ) ^ (-s) * (u : ℂ) := by
        rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ huc_ne, Complex.cpow_one]
      dsimp only [fn]
      rw [show (1 : ℂ) - s - 1 = -s by ring, hcp, Complex.ofReal_inv]
      field_simp [h1s_ne, huc_ne]; try ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim
      (hcont_fn ((X : ℝ) / (d : ℝ)) ((2 * X : ℝ) / (d : ℝ)) hXd1 hle_2)]
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have hlog_q1 : Real.log ((X : ℝ) / (d : ℝ)) = Real.log (X : ℝ) - Real.log (d : ℝ) :=
      Real.log_div hX_pos.ne' hd_pos.ne'
    have hlog_q2 : Real.log ((2 * X : ℝ) / (d : ℝ)) =
        Real.log 2 + Real.log (X : ℝ) - Real.log (d : ℝ) := by
      rw [Real.log_div h2X_pos.ne' hd_pos.ne', Real.log_mul two_ne_zero hX_pos.ne']
    have hdc_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    have hd_cancel : (d : ℂ) ^ (1 - s) = (d : ℂ) ^ (-s) * (d : ℂ) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hdc_ne, Complex.cpow_one]
    have hd_ns_ne : (d : ℂ) ^ (-s) ≠ 0 := by
      intro h0; have hn := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos] at hn
      exact (Real.rpow_pos_of_pos hd_pos _).ne' hn
    dsimp only [H_prim, c_mode]
    rw [hlog_q1, hlog_q2,
      ofReal_div_cpow_local hX_pos hd_pos (1 - s),
      ofReal_div_cpow_local h2X_pos hd_pos (1 - s),
      ofReal_mul_cpow_local zero_lt_two hX_pos (1 - s)]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast]
    rw [hd_cancel, CriticalBorn.dyadicSmoothMode, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    push_cast
    field_simp [hdc_ne, hd_ns_ne, h1s_ne, h2s_ne]; try ring
  have h2Xd_ge1 : (1 : ℝ) ≤ (2 * X : ℝ) / (d : ℝ) := hXd1.trans hle_2
  have hsplit_a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_fn ((X : ℝ) / (d : ℝ)) (M₁ : ℝ) hXd1 hM1_lo)
    (hcont_fn (M₁ : ℝ) (M₂ : ℝ) (by exact_mod_cast hM1_ge1) (by exact_mod_cast hM12))
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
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
      CriticalBorn.dyadicSmoothMode s X *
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

/-- **`ω`-linear single-step complex-mode Type-I accuracy (`0 < σ < 1 / 2`, `32 U V ≤ X`):**
because `jetClearedMoebius V` annihilates both `s = 1` pole-jet moments identically and is
frequency-independent, `jetClearedDyadicTypeIMode U V (2σ + iω) X` approximates
`dyadicSmoothMode (2σ + iω) X` within `C_I (1 + |ω|) U V log(4 X) X^{-2σ}` at every single
dyadic block `[X, 2 X)` (`U, V ≥ 1`). -/
theorem norm_jetClearedDyadicTypeIMode_sub_smoothMode_le
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_I : ℝ, 0 < C_I ∧
      ∀ (ω : ℝ) {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode U V s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_I * (1 + |ω|) * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
  obtain ⟨C_BV, hC_BV1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  set C_I : ℝ := 64 * C_BV * (5 + 2 * (1 + 1 / (2 * σ)))
  refine ⟨C_I, by dsimp only [C_I]; positivity, ?_⟩
  intro ω U V X hU1 hV1 h32UVX s
  have hX1 : 1 ≤ X := by nlinarith
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hX_ge1]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  have hs_norm_le : ‖s‖ ≤ 1 + |ω| := by
    have ht := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
    dsimp only [s]; linarith only [ht, hσ1]
  have h32VX : 32 * V ≤ X := by nlinarith
  have hsupp_jc : ∀ d : ℕ, 32 * V < d → jetClearedMoebius V d = 0 := by
    intro d hd_gt
    change (if d = 0 then _ else _) = 0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨hjet0, hjet1⟩ := jetClearedMoebius_doubleJet_annihilation hV1
  -- Term 1: `-(∑_{X ≤ n < 2 X} (ζ * (Λ_{≤ U} * μ̂_V))(n) n^{-s})` has zero main term.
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
  have hG_prod : ∀ φ : ℕ → ℝ,
      (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * φ b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d * φ (r * d) := by
    intro φ
    have hbij : (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * φ b) =
        ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt p.1 : ℝ) * jetClearedMoebius V p.2 * φ (p.1 * p.2) := by
      dsimp only [G]
      simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      rw [Finset.sum_sigma']
      let S_sig := ((Finset.Icc 1 (32 * U * V)).sigma fun b => b.divisorsAntidiagonal).filter
        fun x => x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V
      let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1 *
          jetClearedMoebius V x.2.2 * φ x.1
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
          rw [if_pos h1, hsupp_jc x.2.2 h2, mul_zero, zero_mul]
        · simp [h1]
      change (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
      rw [hfilt]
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
          rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hr.2])
    rw [hbij, Finset.sum_product]
  have hG_div_zero : (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * (1 / (b : ℝ))) = 0 := by
    rw [hG_prod (fun b => 1 / (b : ℝ))]
    have hinner : ∀ r ∈ Finset.Icc 1 U,
        (∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d * (1 / ((r * d : ℕ) : ℝ))) =
        ((ArithmeticFunction.vonMangoldt r : ℝ) / (r : ℝ)) *
          (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d / (d : ℝ)) := by
      intro r _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl hinner]
    simp [hjet0]
  have hG_abs_sum :
      (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) ≤
        32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    let G_abs : ArithmeticFunction ℝ :=
      ⟨fun r => |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U r|, by simp⟩ *
        ⟨fun d => |jetClearedMoebius V d|, by simp⟩
    have habs_le : ∀ b ∈ Finset.Icc 1 (32 * U * V), |G b| ≤ G_abs b := by
      intro b _
      dsimp only [G, G_abs]
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun p _ => abs_mul _ _)
    have hbij_abs : (∑ b ∈ Finset.Icc 1 (32 * U * V), G_abs b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          |ArithmeticFunction.vonMangoldt r| * |jetClearedMoebius V d| := by
      have hprod_abs : (∑ b ∈ Finset.Icc 1 (32 * U * V), G_abs b) =
          ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 (32 * V),
            |ArithmeticFunction.vonMangoldt p.1| * |jetClearedMoebius V p.2| := by
        dsimp only [G_abs]
        simp_rw [ArithmeticFunction.mul_apply]
        rw [Finset.sum_sigma']
        let S_sig := ((Finset.Icc 1 (32 * U * V)).sigma fun b => b.divisorsAntidiagonal).filter
          fun x => x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V
        let f_sig : (Σ _b : ℕ, ℕ × ℕ) → ℝ := fun x =>
          |_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1| *
            |jetClearedMoebius V x.2.2|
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
            rw [if_pos h1, hsupp_jc x.2.2 h2, abs_zero, mul_zero]
          · simp [h1]
        change (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
        rw [hfilt]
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
            rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hr.2])
      rw [hprod_abs, Finset.sum_product]
    have hvm_le : ∀ r ∈ Finset.Icc 1 U,
        |ArithmeticFunction.vonMangoldt r| ≤ Real.log (4 * (X : ℝ)) := by
      intro r hr
      obtain ⟨hr1, hrU⟩ := Finset.mem_Icc.mp hr
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr hr1) (by
          have : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show r ≤ X by nlinarith)
          linarith only [this, hX_ge1]))
    calc (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|)
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V), G_abs b := Finset.sum_le_sum habs_le
      _ = ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
            |ArithmeticFunction.vonMangoldt r| * |jetClearedMoebius V d| := hbij_abs
      _ ≤ ∑ _r ∈ Finset.Icc 1 U, ∑ _d ∈ Finset.Icc 1 (32 * V),
            (Real.log (4 * (X : ℝ)) * C_BV) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun d _ =>
            mul_le_mul (hvm_le r hr) (hC_BV V hV1 d) (abs_nonneg _) (by positivity)
      _ = 32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hterm1_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
        ((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) := by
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
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
        simp [ArithmeticFunction.zeta_apply]; omega
      rw [hzeta, Complex.ofReal_one, one_mul, nat_mul_cpow_local hm1 hb1 (-s),
        mul_comm ((m : ℂ) ^ (-s))]
    · intro b hb hnot
      rw [Finset.mem_Icc] at hb hnot
      rw [hG_supp b (by omega), Complex.ofReal_zero, zero_mul]
  have hterm1_bd :
      ‖-(∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))‖ ≤
        (32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ)))) *
          ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [norm_neg, hterm1_conv]
    have hzero_main :
        ∑ b ∈ Finset.Icc 1 (32 * U * V), (G b : ℂ) *
          (CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)) = 0 := by
      have hc : ∀ b ∈ Finset.Icc 1 (32 * U * V),
          (G b : ℂ) * (CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)) =
            CriticalBorn.dyadicSmoothMode s X * (((G b * (1 / (b : ℝ)) : ℝ) : ℂ)) := by
        intro b _; push_cast; ring
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ← Complex.ofReal_sum, hG_div_zero,
        Complex.ofReal_zero, mul_zero]
    rw [← sub_zero (∑ b ∈ Finset.Icc 1 (32 * U * V), _), ← hzero_main, ← Finset.sum_sub_distrib]
    calc ‖∑ b ∈ Finset.Icc 1 (32 * U * V), ((G b : ℂ) *
            ((b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1), (m : ℂ) ^ (-s)) -
          (G b : ℂ) * (CriticalBorn.dyadicSmoothMode s X * ((1 / (b : ℝ) : ℝ) : ℂ)))‖
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V),
            |G b| * ((2 + (1 + |ω|) * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
          have hf := fiber_cpow_sum_approx_local hσ0 hσ1 ω hb1 (le_trans hb_hi h32UVX)
          have hcoef : 2 + ‖s‖ * (1 + 1 / (2 * σ)) ≤ 2 + (1 + |ω|) * (1 + 1 / (2 * σ)) := by
            have : 0 ≤ 1 + 1 / (2 * σ) := by positivity
            nlinarith only [hs_norm_le, this]
          exact mul_le_mul_of_nonneg_left
            (hf.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hX_pos.le _)))
            (abs_nonneg _)
      _ = (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) *
            ((2 + (1 + |ω|) * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ))) *
            ((2 + (1 + |ω|) * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_right hG_abs_sum (by positivity)
      _ = (32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ)))) *
            ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Term 2: `∑_{X ≤ n < 2 X} (log * μ̂_V)(n) n^{-s}` has main term `dyadicSmoothMode s X`.
  have hterm2_conv :
      (∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
        ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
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
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 32 * V ≤ 2 * X))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      rw [ArithmeticFunction.log_apply, nat_mul_cpow_local hm1 hd1 (-s)]
      ring
    · intro d hd hnot
      rw [Finset.mem_Icc] at hd hnot
      rw [hsupp_jc d (by omega), Complex.ofReal_zero, zero_mul]
  set c_mode : ℂ := -1 / (1 - s) +
    (2 : ℂ) ^ (1 - s) * (Real.log 2 : ℂ) / ((2 : ℂ) ^ (1 - s) - 1)
  have hmain2_eq :
      CriticalBorn.dyadicSmoothMode s X =
        ∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
          (CriticalBorn.dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
              ((1 / (d : ℝ) : ℝ) : ℂ)))) := by
    have hrw :
        (∑ d ∈ Finset.Icc 1 (32 * V), ((jetClearedMoebius V d : ℝ) : ℂ) *
          (CriticalBorn.dyadicSmoothMode s X *
            ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
              ((1 / (d : ℝ) : ℝ) : ℂ))))) =
        CriticalBorn.dyadicSmoothMode s X *
          ((((Real.log (X : ℝ) : ℂ) + c_mode) *
              ((∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d / (d : ℝ) : ℝ) : ℂ)) +
            ((-(∑ d ∈ Finset.Icc 1 (32 * V),
              jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Complex.ofReal_neg, Complex.ofReal_sum,
        mul_add, mul_comm ((Real.log (X : ℝ) : ℂ) + c_mode), Finset.sum_mul, Finset.mul_sum,
        mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [hrw, hjet0, hjet1, Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_one, mul_one]
  have hterm2_bd :
      ‖(∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
        CriticalBorn.dyadicSmoothMode s X‖ ≤
      (32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) *
        ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    rw [hterm2_conv]
    conv_lhs => rw [hmain2_eq]
    rw [← Finset.sum_sub_distrib]
    have hV_le_UV : (V : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left V hU1
    calc ‖∑ d ∈ Finset.Icc 1 (32 * V), (((jetClearedMoebius V d : ℝ) : ℂ) *
              ((d : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1),
                (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) -
            ((jetClearedMoebius V d : ℝ) : ℂ) *
              (CriticalBorn.dyadicSmoothMode s X *
                ((((Real.log (X : ℝ) : ℂ) + c_mode - (Real.log (d : ℝ) : ℂ)) *
                  ((1 / (d : ℝ) : ℝ) : ℂ)))))‖
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * V),
            (C_BV * ((3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ))) *
              Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          have hf := fiber_log_cpow_sum_approx_local hσ0 hσ1 ω hd1 (le_trans hd_hi h32VX)
          have hcoef : 3 + (1 + ‖s‖) * (1 + 1 / (2 * σ)) ≤
              3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)) := by
            have : 0 ≤ 1 + 1 / (2 * σ) := by positivity
            have : 1 + ‖s‖ ≤ 2 * (1 + |ω|) := by linarith only [hs_norm_le, abs_nonneg ω]
            nlinarith
          exact mul_le_mul (hC_BV V hV1 d)
            (hf.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (by positivity))
              (Real.rpow_nonneg hX_pos.le _)))
            (norm_nonneg _) (by positivity)
      _ = (32 * (V : ℝ)) *
            (C_BV * ((3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ))) *
              Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)))) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ (32 * ((U * V : ℕ) : ℝ)) *
            (C_BV * ((3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ))) *
              Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hV_le_UV]) (by positivity)
      _ = (32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) *
            ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Combine Term 1 and Term 2.
  unfold jetClearedDyadicTypeIMode
  rw [add_sub_assoc]
  have htri := norm_add_le
    (-(∑ n ∈ Finset.Ico X (2 * X),
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)))
    ((∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
      CriticalBorn.dyadicSmoothMode s X)
  have hcoef_le :
      32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ))) +
        32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ))) ≤ C_I * (1 + |ω|) := by
    dsimp only [C_I]
    have hω_nn : 0 ≤ |ω| := abs_nonneg ω
    have hσ_term : 0 ≤ 1 + 1 / (2 * σ) := by positivity
    have hinner :
        (2 + (1 + |ω|) * (1 + 1 / (2 * σ))) + (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ))) ≤
          2 * (5 + 2 * (1 + 1 / (2 * σ))) * (1 + |ω|) := by
      nlinarith [hω_nn, hσ_term]
    calc 32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ))) +
            32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))
        = 32 * C_BV *
            ((2 + (1 + |ω|) * (1 + 1 / (2 * σ))) + (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) := by
          ring
      _ ≤ 32 * C_BV * (2 * (5 + 2 * (1 + 1 / (2 * σ))) * (1 + |ω|)) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
      _ = 64 * C_BV * (5 + 2 * (1 + 1 / (2 * σ))) * (1 + |ω|) := by ring
  have hfac_nn : 0 ≤ ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
    positivity
  calc ‖-(∑ n ∈ Finset.Ico X (2 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
                jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          ((∑ n ∈ Finset.Ico X (2 * X),
              (((ArithmeticFunction.log * jetClearedMoebius V) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
            CriticalBorn.dyadicSmoothMode s X)‖
      ≤ (32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ))) +
          32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) *
          (((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
        linarith [htri, hterm1_bd, hterm2_bd,
          show (32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ)))) *
                ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) +
              (32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) *
                ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) =
            (32 * C_BV * (2 + (1 + |ω|) * (1 + 1 / (2 * σ))) +
              32 * C_BV * (3 + 2 * (1 + |ω|) * (1 + 1 / (2 * σ)))) *
              (((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) by ring]
    _ ≤ (C_I * (1 + |ω|)) *
          (((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) :=
        mul_le_mul_of_nonneg_right hcoef_le hfac_nn
    _ = C_I * (1 + |ω|) * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) := by
        ring

/-! ### Part 2: `ω`-Uniform Complex-Mode Power Bounds and Resolution of `#vaughan-dyadic-decoupling` -/

/-- Unconditional `ω`-uniform Type-I power bound along `U_X = max 1 ⌊X^u⌋₊`, `V_X = max 1 ⌊X^v⌋₊`
(`u + v < 1 - α`). -/
lemma unconditional_jetClearedModeTypeI_power_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {u v α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v)
    (hα0 : 0 < α) (_hα_half : α < 1 / 2) (huv : u + v < 1 - α) :
    ∃ K_I : ℝ, 0 < K_I ∧
      ∀ (ω : ℝ) (X : ℕ), 2 ≤ X →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖jetClearedDyadicTypeIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) s X -
            CriticalBorn.dyadicSmoothMode s X‖ ≤
          K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := norm_jetClearedDyadicTypeIMode_sub_smoothMode_le hσ0 hσ1
  set δ : ℝ := (1 - α - (u + v)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu0).comp tendsto_natCast_atTop_atTop
  have hlim_v : Tendsto (fun X : ℕ => (X : ℝ) ^ v) atTop atTop :=
    (tendsto_rpow_atTop hv0).comp tendsto_natCast_atTop_atTop
  have hlim_δ : Tendsto (fun X : ℕ => (X : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have hlim_log : Tendsto (fun X : ℕ => (Real.log 4 + Real.log (X : ℝ)) / (X : ℝ) ^ δ) atTop (𝓝 0) := by
    have ha := ((tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop).const_mul (Real.log 4)
    have hb := ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hsum := ha.add hb
    rw [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg X)]
    ring
  have hev := ((((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 1)).and
    (hlim_v.eventually_ge_atTop 1)).and (hlim_δ.eventually_ge_atTop 128)).and
    (hlim_log.eventually (Iic_mem_nhds zero_lt_one))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  -- `ω`-uniform finite-prefix cap for `X < X₀`.
  let pad_I (X : ℕ) : ℝ :=
    let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    (∑ n ∈ Finset.Ico X (2 * X),
      |(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X *
          jetClearedMoebius V_X) n : ℝ)|) +
    (∑ n ∈ Finset.Ico X (2 * X),
      |((ArithmeticFunction.log * jetClearedMoebius V_X) n : ℝ)|) +
    2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)
  let pad_I_scaled (k : ℕ) : ℝ := pad_I k * (k : ℝ) ^ (2 * σ + α - 1)
  set K_I : ℝ := 4 * C_I + (∑ k ∈ Finset.range X₀, pad_I_scaled k) + 1
  have hpad_k_nn : ∀ k : ℕ, 0 ≤ pad_I_scaled k := by
    intro k
    dsimp only [pad_I_scaled, pad_I]
    have h1 : 0 ≤ ∑ n ∈ Finset.Ico k (2 * k),
        |(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt (max 1 ⌊(k : ℝ) ^ u⌋₊) *
            jetClearedMoebius (max 1 ⌊(k : ℝ) ^ v⌋₊)) n : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ n ∈ Finset.Ico k (2 * k),
        |((ArithmeticFunction.log * jetClearedMoebius (max 1 ⌊(k : ℝ) ^ v⌋₊)) n : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ 2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (by linarith)
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hpad_sum_nn : 0 ≤ ∑ k ∈ Finset.range X₀, pad_I_scaled k :=
    Finset.sum_nonneg fun k _ => hpad_k_nn k
  refine ⟨K_I, by dsimp only [K_I]; positivity, ?_⟩
  intro ω X hX2 s
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hs_re : s.re = 2 * σ := by simp [s]
  by_cases hge : X₀ ≤ X
  · obtain ⟨⟨⟨⟨_, hXu1⟩, hXv1⟩, hXδ128⟩, hlog_le1⟩ := hX₀ X hge
    change 1 ≤ (X : ℝ) ^ u at hXu1
    change 1 ≤ (X : ℝ) ^ v at hXv1
    change 128 ≤ (X : ℝ) ^ δ at hXδ128
    change (Real.log 4 + Real.log (X : ℝ)) / (X : ℝ) ^ δ ≤ 1 at hlog_le1
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hU_le : (U_X : ℝ) ≤ 2 * (X : ℝ) ^ u := by
      dsimp only [U_X]
      rcases le_total 1 ⌊(X : ℝ) ^ u⌋₊ with h1 | h1
      · rw [max_eq_right h1]
        have := Nat.floor_le (Real.rpow_nonneg hX_pos.le u)
        linarith
      · rw [max_eq_left h1, Nat.cast_one]; linarith
    have hV_le : (V_X : ℝ) ≤ 2 * (X : ℝ) ^ v := by
      dsimp only [V_X]
      rcases le_total 1 ⌊(X : ℝ) ^ v⌋₊ with h1 | h1
      · rw [max_eq_right h1]
        have := Nat.floor_le (Real.rpow_nonneg hX_pos.le v)
        linarith
      · rw [max_eq_left h1, Nat.cast_one]; linarith
    have hUV_prod : ((U_X * V_X : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul]
      calc (U_X : ℝ) * (V_X : ℝ)
          ≤ (2 * (X : ℝ) ^ u) * (2 * (X : ℝ) ^ v) :=
            mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ((X : ℝ) ^ u * (X : ℝ) ^ v) := by ring
        _ = 4 * (X : ℝ) ^ (u + v) := by rw [← Real.rpow_add hX_pos]
    have h32UV_le : 32 * U_X * V_X ≤ X := by
      have hr : (32 * (U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) := by
        calc (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ)
            ≤ 128 * (X : ℝ) ^ (u + v) := by linarith only [hUV_prod]
          _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ (u + v) :=
              mul_le_mul_of_nonneg_right hXδ128 (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ (δ + (u + v)) := (Real.rpow_add hX_pos _ _).symm
          _ ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; linarith)
          _ = (X : ℝ) := Real.rpow_one _
      have hn : 32 * (U_X * V_X) ≤ X := by exact_mod_cast hr
      linarith [show 32 * U_X * V_X = 32 * (U_X * V_X) by ring]
    have hb := hCI ω (le_max_left 1 _) (le_max_left 1 _) h32UV_le
    have hlog4X : Real.log (4 * (X : ℝ)) ≤ (X : ℝ) ^ δ := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      exact (div_le_one (Real.rpow_pos_of_pos hX_pos δ)).mp hlog_le1
    have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith)
    have hmain_pow :
        ((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) ≤
          4 * (X : ℝ) ^ (1 - 2 * σ - α) := by
      calc ((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))
          ≤ (4 * (X : ℝ) ^ (u + v)) * (X : ℝ) ^ δ * (X : ℝ) ^ (-(2 * σ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
            exact mul_le_mul hUV_prod hlog4X hlog4X_nn (by positivity)
        _ = 4 * ((X : ℝ) ^ (u + v) * (X : ℝ) ^ δ * (X : ℝ) ^ (-(2 * σ))) := by ring
        _ = 4 * (X : ℝ) ^ ((u + v) + δ + -(2 * σ)) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        _ ≤ 4 * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; linarith))
              (by norm_num)
    have hpad_extra : 0 ≤ ((∑ k ∈ Finset.range X₀, pad_I_scaled k) + 1) *
        (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.rpow_nonneg hX_pos.le _)
    calc ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ C_I * (1 + |ω|) * (((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
          linarith [hb,
            show C_I * (1 + |ω|) * ((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ)) =
              C_I * (1 + |ω|) * (((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) * (X : ℝ) ^ (-(2 * σ))) by ring]
      _ ≤ C_I * (1 + |ω|) * (4 * (X : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left hmain_pow (by positivity)
      _ ≤ K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          dsimp only [K_I]; linarith [hpad_extra,
            show (4 * C_I + (∑ k ∈ Finset.range X₀, pad_I_scaled k) + 1) *
                (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) =
              C_I * (1 + |ω|) * (4 * (X : ℝ) ^ (1 - 2 * σ - α)) +
                ((∑ k ∈ Finset.range X₀, pad_I_scaled k) + 1) *
                  (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
  · -- Finite prefix `2 ≤ X < X₀`: direct triangle inequality uniform in `ω`.
    have hX_lt : X < X₀ := Nat.lt_of_not_ge hge
    have hmem : X ∈ Finset.range X₀ := Finset.mem_range.mpr hX_lt
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    have hcpow_le1 : ∀ n ∈ Finset.Ico X (2 * X), ‖(n : ℂ) ^ (-s)‖ ≤ 1 := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.neg_re, hs_re]
      exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
        (by linarith only [hσ0])).trans_eq (Real.rpow_zero _)
    have hsm_le : ‖CriticalBorn.dyadicSmoothMode s X‖ ≤
        2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by
      have hs_ne1 : s ≠ 1 := fun h => by
        have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
      have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
      have hcont : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-s)) volume (X : ℝ) (2 * (X : ℝ)) :=
        (continuousOn_ofReal_cpow_Icc_ge_one_local (-s) hX_ge1).intervalIntegrable_of_Icc
          (by linarith)
      have hd : ∀ v ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((v : ℂ) ^ (-s)) v := by
        intro v hv; rw [Set.uIcc_of_le (by linarith)] at hv
        have hv0 : 0 < v := lt_of_lt_of_le hX_pos hv.1
        exact ((hasDerivAt_ofReal_cpow_const_pos_local (c := 1 - s) hv0).div_const (1 - s)).congr_deriv
          (by rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne])
      have hint_eq : (∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-s)) =
          CriticalBorn.dyadicSmoothMode s X := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
          ofReal_mul_cpow_local zero_lt_two hX_pos (1 - s)]
        simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
        field_simp [h1s_ne]; try ring
      rw [← hint_eq]
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-s))
        (C := (X : ℝ) ^ (-(2 * σ))) fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1.le
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hs_re]
          exact Real.rpow_le_rpow_of_nonpos hX_pos hy.1.le (by linarith)
      rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
      have hpow_id : (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) = (X : ℝ) ^ (1 - 2 * σ) := by
        rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
      rw [hpow_id] at hm
      have hden_le : 1 - 2 * σ ≤ 2 := by linarith
      have hden_pos : 0 < 1 - 2 * σ := by linarith
      calc ‖∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-s)‖
          ≤ (X : ℝ) ^ (1 - 2 * σ) * 1 := by linarith
        _ ≤ (X : ℝ) ^ (1 - 2 * σ) * (2 / (1 - 2 * σ)) :=
            mul_le_mul_of_nonneg_left ((one_le_div hden_pos).mpr hden_le)
              (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by ring
    have hpt_le : ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖ ≤ pad_I X := by
      unfold jetClearedDyadicTypeIMode
      have ht1 := norm_sub_le
        (-(∑ n ∈ Finset.Ico X (2 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X *
                jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
          ∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.log * jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))
        (CriticalBorn.dyadicSmoothMode s X)
      have ht2 := norm_add_le
        (-(∑ n ∈ Finset.Ico X (2 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X *
                jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)))
        (∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s))
      rw [norm_neg] at ht2
      have hs1 : ‖∑ n ∈ Finset.Ico X (2 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X *
              jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          ∑ n ∈ Finset.Ico X (2 * X),
            |(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X *
                jetClearedMoebius V_X) n : ℝ)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hcpow_le1 n hn)
      have hs2 : ‖∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.log * jetClearedMoebius V_X) n : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          ∑ n ∈ Finset.Ico X (2 * X), |((ArithmeticFunction.log * jetClearedMoebius V_X) n : ℝ)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hcpow_le1 n hn)
      dsimp only [pad_I]
      linarith
    have hle_sum : pad_I_scaled X ≤ ∑ k ∈ Finset.range X₀, pad_I_scaled k :=
      Finset.single_le_sum (f := pad_I_scaled) (fun k _ => hpad_k_nn k) hmem
    have hscale_id : pad_I X = pad_I_scaled X * (X : ℝ) ^ (1 - 2 * σ - α) := by
      dsimp only [pad_I_scaled]
      rw [mul_assoc, ← Real.rpow_add hX_pos,
        show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
    have hK_ge : pad_I_scaled X ≤ K_I * (1 + |ω|) := by
      have h1 : pad_I_scaled X ≤ K_I := by dsimp only [K_I]; linarith
      have h2 : (1 : ℝ) ≤ 1 + |ω| := by linarith [abs_nonneg ω]
      nlinarith [hpad_k_nn X]
    calc ‖jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X‖
        ≤ pad_I X := hpt_le
      _ = pad_I_scaled X * (X : ℝ) ^ (1 - 2 * σ - α) := hscale_id
      _ ≤ (K_I * (1 + |ω|)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
      _ = K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring


lemma dyadicVonMangoldtMode_bound_of_zeroReSup_lt
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {α : ℝ} (_hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hsup : _root_.RHTower.zeroReSup < 1 - α) :
    ∃ K_vm : ℝ, 0 < K_vm ∧
      ∀ (ω : ℝ) (Y : ℕ), 2 ≤ Y →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖CriticalBorn.dyadicVonMangoldtMode s Y - CriticalBorn.dyadicSmoothMode s Y‖ ≤
          K_vm * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
  set θ : ℝ := (_root_.RHTower.zeroReSup + (1 - α)) / 2
  have hθ_gt : _root_.RHTower.zeroReSup < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 - α := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by have := _root_.RHTower.half_le_zeroReSup; linarith
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ_gt
  set K_vm : ℝ := 8 * C_psi * (2 : ℝ) ^ θ + (2 + 1 / (2 * σ)) + 1
  refine ⟨K_vm, by dsimp only [K_vm]; positivity, ?_⟩
  intro ω Y hY2 s
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := Nat.one_le_cast.mpr hY1
  have hs_re : s.re = 2 * σ := by simp [s]
  have hs_norm_le : ‖s‖ ≤ 1 + |ω| := by
    have ht := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
    dsimp only [s]; linarith only [ht, hσ1]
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
      rw [h_ioc, Finset.sum_insert (by simp)]
      ring
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; push_cast; ring
    linarith only [hpsi_step, hcast]
  have hE_psi_bd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * Y → |E_psi k| ≤ C_psi * (2 * (Y : ℝ)) ^ θ := by
    intro k hk1 hk2Y
    exact (hC_psi (k : ℝ) (Nat.one_le_cast.mpr hk1)).trans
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
        push_cast; ring
    rw [show 2 * Y = (2 * Y - 1) + 1 by omega]
    exact hgen (2 * Y - 1) (by omega)
  have hstep_cpow : ∀ n : ℕ, Y ≤ n →
      ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1) := by
    intro n hnY
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hY_ge1.trans (by exact_mod_cast hnY)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hY_pos (by exact_mod_cast hnY)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (continuousOn_const.mul
        (continuousOn_ofReal_cpow_Icc_ge_one_local (-s - 1) hn_ge1)).intervalIntegrable_of_Icc hn_le
    have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
      intro v hv; rw [Set.uIcc_of_le hn_le] at hv
      exact hasDerivAt_ofReal_cpow_const_pos_local (lt_of_lt_of_le hn_pos hv.1)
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
        8 * C_psi * (2 : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    rw [hsbp_E]
    have hpow_θ_le : (Y : ℝ) ^ (θ - 2 * σ) ≤ (Y : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith only [hθ_lt])
    have hb1 : ‖(E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s)‖ ≤
        C_psi * (2 : ℝ) ^ θ * (Y : ℝ) ^ (θ - 2 * σ) := by
      have hpos1 : (0 : ℝ) < ((2 * Y - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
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
            rw [← Real.rpow_add hY_pos, ← sub_eq_add_neg]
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
            rw [← Real.rpow_add hY_pos, ← sub_eq_add_neg]
    have hsum_mid : ‖∑ n ∈ Finset.Ico Y (2 * Y - 1),
          (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
        C_psi * (2 : ℝ) ^ θ * ‖s‖ * (Y : ℝ) ^ (θ - 2 * σ) := by
      calc ‖∑ n ∈ Finset.Ico Y (2 * Y - 1),
              (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖
          ≤ ∑ _n ∈ Finset.Ico Y (2 * Y - 1),
              ((C_psi * (2 * (Y : ℝ)) ^ θ) * (‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            obtain ⟨hnY, hn_hi⟩ := Finset.mem_Ico.mp hn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hE_psi_bd n (by omega) (by omega)) (hstep_cpow n hnY)
              (norm_nonneg _) (by positivity)
        _ ≤ (Y : ℝ) * ((C_psi * (2 * (Y : ℝ)) ^ θ) * (‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * Y - 1 - Y ≤ Y by omega))
              (by positivity)
        _ = C_psi * (2 : ℝ) ^ θ * ‖s‖ * ((Y : ℝ) ^ θ * ((Y : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
            rw [Real.mul_rpow zero_le_two hY_pos.le, Real.rpow_one]; ring
        _ = C_psi * (2 : ℝ) ^ θ * ‖s‖ * (Y : ℝ) ^ (θ - 2 * σ) := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 2; ring
    have ht1 := norm_add_le
      ((E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s) - (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
      (∑ n ∈ Finset.Ico Y (2 * Y - 1), (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))
    have ht2 := norm_sub_le
      ((E_psi (2 * Y - 1) : ℂ) * ((2 * Y - 1 : ℕ) : ℂ) ^ (-s))
      ((E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
    have hcoef_le : (2 + ‖s‖) * (C_psi * (2 : ℝ) ^ θ) ≤ 8 * C_psi * (2 : ℝ) ^ θ * (1 + |ω|) := by
      have h1 : 2 + ‖s‖ ≤ 4 * (1 + |ω|) := by linarith [hs_norm_le, abs_nonneg ω]
      have h2 : 0 ≤ C_psi * (2 : ℝ) ^ θ := by positivity
      have h3 : 0 ≤ 1 + |ω| := by positivity
      nlinarith
    calc _ ≤ (2 + ‖s‖) * (C_psi * (2 : ℝ) ^ θ) * (Y : ℝ) ^ (θ - 2 * σ) := by linarith
      _ ≤ (8 * C_psi * (2 : ℝ) ^ θ * (1 + |ω|)) * (Y : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul hcoef_le hpow_θ_le (Real.rpow_nonneg hY_pos.le _) (by positivity)
      _ = 8 * C_psi * (2 : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by ring
  -- Combine with `b = 1` of `fiber_cpow_sum_approx_local`: `∑_{Y ≤ n < 2 Y} n^{-s} - dyadicSmoothMode s Y`.
  have hf1 := fiber_cpow_sum_approx_local hσ0 hσ1 ω le_rfl hY1
  dsimp only at hf1
  have hico_eq : Finset.Ico ((Y - 1) / 1 + 1) ((2 * Y - 1) / 1 + 1) = Finset.Ico Y (2 * Y) := by
    ext m; simp only [Finset.mem_Ico]; omega
  simp only [hico_eq, Nat.cast_one, Complex.one_cpow, one_mul, div_one,
    Complex.ofReal_one, mul_one] at hf1
  have hpow_neg2σ : (Y : ℝ) ^ (-(2 * σ)) ≤ (Y : ℝ) ^ (1 - 2 * σ - α) :=
    Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
  have hf1_bd : ‖(∑ m ∈ Finset.Ico Y (2 * Y), (m : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s Y‖ ≤
      ((2 + 1 / (2 * σ)) + 1) * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    have hcoef1 : 2 + ‖s‖ * (1 + 1 / (2 * σ)) ≤ ((2 + 1 / (2 * σ)) + 1) * (1 + |ω|) := by
      have : 0 ≤ 1 + 1 / (2 * σ) := by positivity
      have : 0 ≤ |ω| := abs_nonneg ω
      nlinarith [hs_norm_le]
    exact hf1.trans (mul_le_mul hcoef1 hpow_neg2σ (Real.rpow_nonneg hY_pos.le _) (by positivity))
  have hsplit_vm :
      CriticalBorn.dyadicVonMangoldtMode s Y - CriticalBorn.dyadicSmoothMode s Y =
        ((∑ m ∈ Finset.Ico Y (2 * Y), (m : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s Y) +
          ∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold CriticalBorn.dyadicVonMangoldtMode
    have hc : ∀ n ∈ Finset.Ico Y (2 * Y),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
          (n : ℂ) ^ (-s) + ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      intro n hn
      rw [hvm_step n (by have := (Finset.mem_Ico.mp hn).1; omega)]
      push_cast; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    ring
  rw [hsplit_vm]
  have htri := norm_add_le
    ((∑ m ∈ Finset.Ico Y (2 * Y), (m : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s Y)
    (∑ n ∈ Finset.Ico Y (2 * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s))
  dsimp only [K_vm]
  linarith [htri, hf1_bd, hE_part_bd,
    show (((2 + 1 / (2 * σ)) + 1) * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α)) +
        (8 * C_psi * (2 : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α)) =
      (8 * C_psi * (2 : ℝ) ^ θ + (2 + 1 / (2 * σ)) + 1) * (1 + |ω|) *
        (Y : ℝ) ^ (1 - 2 * σ - α) by ring]

/-- **Complex-mode elimination of the `α = 1 / 3` Vaughan decoupling barrier
(`0 < σ < 1 / 2`, `ω ∈ ℝ`, `0 < α < 1 / 2`, `u > 0`, `v > 0`, `u + v < 1 - α`):**
directly contrasting `vaughan_decoupled_decay_impossible_above_one_third` and
`rh_vaughan_dyadic_typeII_unbounded_above_one_third`, replacing sharp `μ_{≤ V}` by
`jetClearedMoebius V` gives unconditional `O(X^{1 - 2σ - α})` Type-I accuracy across all
`0 < α < 1 / 2`, and under `RiemannHypothesis` makes both `dyadicVonMangoldtMode - dyadicSmoothMode`
and `jetClearedDyadicTypeIIMode` simultaneously `O(X^{1 - 2σ - α})`. -/
theorem rh_jetClearedDyadicTypeIIMode_decoupled_all_alpha
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    {u v α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (huv : u + v < 1 - α) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    (∃ K_I : ℝ, 0 < K_I ∧ ∀ X : ℕ, 2 ≤ X →
      ‖jetClearedDyadicTypeIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) s X -
          CriticalBorn.dyadicSmoothMode s X‖ ≤
        K_I * (X : ℝ) ^ (1 - 2 * σ - α)) ∧
    (RiemannHypothesis →
      ∃ K_II : ℝ, 0 < K_II ∧ ∀ X : ℕ, 2 ≤ X →
        ‖CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
          K_II * (X : ℝ) ^ (1 - 2 * σ - α) ∧
        ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) s X‖ ≤
          K_II * (X : ℝ) ^ (1 - 2 * σ - α)) := by
  intro s
  obtain ⟨K_I0, hKI0_pos, hKI0⟩ :=
    unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hv0 hα0 hα_half huv
  refine ⟨⟨K_I0 * (1 + |ω|), by positivity, fun X hX2 => ?_⟩, fun hRH => ?_⟩
  · simpa only [mul_assoc] using hKI0 ω X hX2
  · have hsup_le : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
      have hw0 : zetaZeroWidth = 0 := riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH
      rw [GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num),
        show (1 / 2 : ℝ) = 1 / 2 + 0 by ring,
        ← GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le le_rfl]
      linarith
    obtain ⟨K_vm0, hKvm0_pos, hKvm0⟩ :=
      dyadicVonMangoldtMode_bound_of_zeroReSup_lt hσ0 hσ1 hα0 hα_half (by linarith)
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_II (k : ℕ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode (max 1 ⌊(k : ℝ) ^ u⌋₊) (max 1 ⌊(k : ℝ) ^ v⌋₊) s k‖ *
        (k : ℝ) ^ (2 * σ + α - 1)
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set K_II : ℝ := (K_vm0 + K_I0) * (1 + |ω|) + (∑ k ∈ Finset.range X₁, pad_II k) + 1
    refine ⟨K_II, by
        dsimp only [K_II]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
    have hvm_X : ‖CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X‖ ≤
        K_II * (X : ℝ) ^ (1 - 2 * σ - α) := by
      have hb := hKvm0 ω X hX2
      have hK_le : K_vm0 * (1 + |ω|) ≤ K_II := by
        dsimp only [K_II]
        have : 0 ≤ K_I0 * (1 + |ω|) := by positivity
        linarith
      exact hb.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hX_pos.le _))
    refine ⟨hvm_X, ?_⟩
    by_cases hge : X₁ ≤ X
    · obtain ⟨_, hXu2⟩ := hX₁ X hge
      set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      have hUX_lt : U_X < X := by
        have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
          have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
          have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
            calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                  mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
              _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
              _ = (X : ℝ) := Real.rpow_one _
          have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
          linarith
        exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
      have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X s
      have heq_II :
          jetClearedDyadicTypeIIMode U_X V_X s X =
            (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X) := by
        rw [hdecomp]; ring
      rw [heq_II]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X)
        (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X)
      have hb1 := hKvm0 ω X hX2
      have hb2 := hKI0 ω X hX2
      have hK_le : (K_vm0 + K_I0) * (1 + |ω|) ≤ K_II := by dsimp only [K_II]; linarith
      calc ‖(CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X V_X s X - CriticalBorn.dyadicSmoothMode s X)‖
          ≤ ((K_vm0 + K_I0) * (1 + |ω|)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            linarith [htri, hb1, hb2,
              show K_vm0 * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) +
                  K_I0 * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) =
                ((K_vm0 + K_I0) * (1 + |ω|)) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
        _ ≤ K_II * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
      have hscale :
          ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) s X‖ =
            pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
        dsimp only [pad_II]
        rw [mul_assoc, ← Real.rpow_add hX_pos,
          show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K_II := by
        dsimp only [K_II]
        have : 0 ≤ (K_vm0 + K_I0) * (1 + |ω|) := by positivity
        linarith
      rw [hscale]
      exact mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)


/-! ### Part 3: Shift-Free Sub-Critical Single-Mode and Compact-Clock-Window `L¹`/`L²` Pure Type-II `IsRuler`s (`0 < σ ≤ 1 / 4`) -/

/-- Pointwise single-frequency pure Type-II width reading at `s = 2σ + iω` along the balanced
schedule `u = v = (1 - α) / 3` (`c₁ = 0`, `c₀ = 0`). -/
def BalancedJetClearedModeTypeIIReading (σ ω β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      ‖jetClearedDyadicTypeIIMode U_X U_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α)

/-- Shift-free compact-clock-window `L¹([t₁, t₂])` pure Type-II width reading along
`u = v = (1 - α) / 3` (`c₁ ≡ 0`, `c₀ = 0`). -/
def BalancedJetClearedClockL1TypeIIReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      (∫ t in t₁..t₂,
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α)

/-- Shift-free compact-clock-window `L²([t₁, t₂])` mean-square pure Type-II width reading along
`u = v = (1 - α) / 3` (`c₁ ≡ 0`, `c₀ = 0`). -/
def BalancedJetClearedClockL2TypeIIReading (σ t₁ t₂ : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      (∫ t in t₁..t₂,
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

private lemma continuous_nat_cpow_of_pos {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun t : ℝ => (n : ℂ) ^ (f t)) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : (fun t : ℝ => (n : ℂ) ^ (f t)) =
      fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * f t) := by
    ext t; exact Complex.cpow_def_of_ne_zero hne (f t)
  rw [hfn]
  exact Complex.continuous_exp.comp (continuous_const.mul hf)

lemma continuous_dyadicSmoothMode_line {σ : ℝ} (hσ1 : σ < 1 / 2)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) {X : ℕ} (hX1 : 1 ≤ X) :
    Continuous (fun t : ℝ =>
      CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X) := by
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)
  have h1s_cont : Continuous (fun t : ℝ => 1 - s_fn t) := continuous_const.sub hs_cont
  have h1s_ne : ∀ t : ℝ, 1 - s_fn t ≠ 0 := by
    intro t h0
    have hre := congrArg Complex.re h0
    simp [s_fn] at hre
    linarith
  have h2_cont : Continuous (fun t : ℝ => (2 : ℂ) ^ (1 - s_fn t)) := by
    simpa only [Nat.cast_ofNat] using continuous_nat_cpow_of_pos (by omega : 1 ≤ 2) h1s_cont
  have hX_cont : Continuous (fun t : ℝ => (X : ℂ) ^ (1 - s_fn t)) :=
    continuous_nat_cpow_of_pos hX1 h1s_cont
  unfold CriticalBorn.dyadicSmoothMode
  exact ((h2_cont.sub continuous_const).mul hX_cont).div h1s_cont h1s_ne

lemma continuous_jetClearedMode_pieces {U V X : ℕ} (hX1 : 1 ≤ X) (σ : ℝ)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) :
    let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
    Continuous (fun t : ℝ => CriticalBorn.dyadicVonMangoldtMode (s_fn t) X) ∧
    Continuous (fun t : ℝ => jetClearedDyadicTypeIMode U V (s_fn t) X) ∧
    Continuous (fun t : ℝ => jetClearedDyadicTypeIIMode U V (s_fn t) X) := by
  intro s_fn
  have hns_cont : Continuous (fun t : ℝ => -(s_fn t)) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)).neg
  have hterm : ∀ g : ℕ → ℂ,
      Continuous (fun t : ℝ => ∑ n ∈ Finset.Ico X (2 * X), g n * (n : ℂ) ^ (-(s_fn t))) := by
    intro g
    refine continuous_finsetSum _ fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans hX1 (Finset.mem_Ico.mp hn).1
    exact continuous_const.mul (continuous_nat_cpow_of_pos hn1 hns_cont)
  refine ⟨hterm _, ?_, hterm _⟩
  unfold jetClearedDyadicTypeIMode
  exact (hterm _).neg.add (hterm _)

/-- Prefix centered von Mangoldt Dirichlet polynomial
`A(s, N) = ∑_{1 ≤ n < N} (Λ(n) - 1) n^{-s}`. -/
private def prefixCenteredVonMangoldtMode (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N,
    (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-s)

private lemma continuous_prefixCenteredVonMangoldtMode (σ : ℝ)
    {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn) (N : ℕ) :
    Continuous (fun t : ℝ =>
      prefixCenteredVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) N) := by
  have hns_cont : Continuous (fun t : ℝ => -(((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I)) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp hω_cont).mul continuous_const)).neg
  refine continuous_finsetSum _ fun n hn => ?_
  exact continuous_const.mul (continuous_nat_cpow_of_pos (Finset.mem_Ico.mp hn).1 hns_cont)

private lemma dyadicCenteredMode_clockL1_of_dyadicMode_bound
    {σ t₁ t₂ Ω α K_d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (_hΩ_nn : 0 ≤ Ω)
    {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn)
    (hω_bd : ∀ t ∈ Set.Icc t₁ t₂, |ω_fn t| ≤ Ω)
    (_hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hdyad : ∀ X : ℕ, 2 ≤ X →
      (∫ t in t₁..t₂,
        ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α)) :
    ∀ M : ℕ, 2 ≤ M →
      (∫ t in t₁..t₂,
        ‖∑ n ∈ Finset.Ico M (2 * M),
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I))‖) ≤
      (K_d + (t₂ - t₁) * (2 + (1 + Ω) * (1 + 1 / (2 * σ)))) * (M : ℝ) ^ (1 - 2 * σ - α) := by
  intro M hM2
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
  have hs_norm_bd : ∀ t ∈ Set.Icc t₁ t₂, ‖s_fn t‖ ≤ 1 + Ω := by
    intro t ht_m
    have h1 := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω_fn t : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h1
    have h2 := hω_bd t ht_m
    dsimp only [s_fn]; linarith
  have hns_cont : Continuous (fun t : ℝ => -(s_fn t)) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp hω_cont).mul continuous_const)).neg
  have hcont_lhs : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Ico M (2 * M),
        (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))‖) :=
    (continuous_finsetSum _ fun n hn =>
      continuous_const.mul
        (continuous_nat_cpow_of_pos (le_trans hM1 (Finset.mem_Ico.mp hn).1) hns_cont)).norm
  have hcont_vm : Continuous (fun t : ℝ =>
      ‖CriticalBorn.dyadicVonMangoldtMode (s_fn t) M - CriticalBorn.dyadicSmoothMode (s_fn t) M‖) :=
    ((continuous_jetClearedMode_pieces (U := 1) (V := 1) hM1 σ hω_cont).1.sub
      (continuous_dyadicSmoothMode_line hσ1 hω_cont hM1)).norm
  have hpt : ∀ t ∈ Set.Icc t₁ t₂,
      ‖∑ n ∈ Finset.Ico M (2 * M),
        (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))‖ ≤
      ‖CriticalBorn.dyadicVonMangoldtMode (s_fn t) M - CriticalBorn.dyadicSmoothMode (s_fn t) M‖ +
        (2 + (1 + Ω) * (1 + 1 / (2 * σ))) * (M : ℝ) ^ (1 - 2 * σ - α) := by
    intro t ht_m
    have hf1 := fiber_cpow_sum_approx_local hσ0 hσ1 (ω_fn t) le_rfl hM1
    dsimp only at hf1
    have hico_eq : Finset.Ico ((M - 1) / 1 + 1) ((2 * M - 1) / 1 + 1) = Finset.Ico M (2 * M) := by
      ext m; simp only [Finset.mem_Ico]; omega
    simp only [hico_eq, Nat.cast_one, Complex.one_cpow, one_mul, div_one,
      Complex.ofReal_one, mul_one] at hf1
    have hid :
        (∑ n ∈ Finset.Ico M (2 * M),
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))) =
        (CriticalBorn.dyadicVonMangoldtMode (s_fn t) M - CriticalBorn.dyadicSmoothMode (s_fn t) M) -
          ((∑ m ∈ Finset.Ico M (2 * M), (m : ℂ) ^ (-(s_fn t))) -
            CriticalBorn.dyadicSmoothMode (s_fn t) M) := by
      unfold CriticalBorn.dyadicVonMangoldtMode
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [hid]
    have htri := norm_sub_le
      (CriticalBorn.dyadicVonMangoldtMode (s_fn t) M - CriticalBorn.dyadicSmoothMode (s_fn t) M)
      ((∑ m ∈ Finset.Ico M (2 * M), (m : ℂ) ^ (-(s_fn t))) -
        CriticalBorn.dyadicSmoothMode (s_fn t) M)
    have hpow_le : (M : ℝ) ^ (-(2 * σ)) ≤ (M : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
    have hcoef : 2 + ‖s_fn t‖ * (1 + 1 / (2 * σ)) ≤ 2 + (1 + Ω) * (1 + 1 / (2 * σ)) := by
      have : 0 ≤ 1 + 1 / (2 * σ) := by positivity
      nlinarith [hs_norm_bd t ht_m]
    have hf1' : ‖(∑ m ∈ Finset.Ico M (2 * M), (m : ℂ) ^ (-(s_fn t))) -
          CriticalBorn.dyadicSmoothMode (s_fn t) M‖ ≤
        (2 + (1 + Ω) * (1 + 1 / (2 * σ))) * (M : ℝ) ^ (1 - 2 * σ - α) :=
      hf1.trans (mul_le_mul hcoef hpow_le (Real.rpow_nonneg hM_pos.le _) (by positivity))
    linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (hcont_lhs.intervalIntegrable t₁ t₂)
    ((hcont_vm.intervalIntegrable t₁ t₂).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hcont_vm.intervalIntegrable t₁ t₂) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hd_M := hdyad M hM2
  linarith [hmono, hd_M,
    show K_d * (M : ℝ) ^ (1 - 2 * σ - α) +
        (t₂ - t₁) * ((2 + (1 + Ω) * (1 + 1 / (2 * σ))) * (M : ℝ) ^ (1 - 2 * σ - α)) =
      (K_d + (t₂ - t₁) * (2 + (1 + Ω) * (1 + 1 / (2 * σ)))) * (M : ℝ) ^ (1 - 2 * σ - α) by ring]

private lemma prefixCenteredMode_clockL1_of_dyadic_clockL1
    {σ t₁ t₂ α K_step : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4)
    (ht : t₁ < t₂) {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn)
    (_hα0 : 0 < α) (hα_half : α < 1 / 2) (hKstep : 0 < K_step)
    (hdyad_disc : ∀ M : ℕ, 2 ≤ M →
      (∫ t in t₁..t₂,
        ‖∑ n ∈ Finset.Ico M (2 * M),
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) *
            (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I))‖) ≤
      K_step * (M : ℝ) ^ (1 - 2 * σ - α)) :
    ∃ B_A : ℝ, 0 < B_A ∧ ∀ N : ℕ, 1 ≤ N →
      (∫ t in t₁..t₂,
        ‖prefixCenteredVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) N‖) ≤
      B_A * (N : ℝ) ^ (1 - 2 * σ - α) := by
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have h1α_pos : 0 < 1 - α := by linarith
  have hγ_pos : 0 < 1 - 2 * σ - α := by linarith
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
  have hA_cont : ∀ N : ℕ, Continuous (fun t : ℝ => prefixCenteredVonMangoldtMode (s_fn t) N) :=
    continuous_prefixCenteredVonMangoldtMode σ hω_cont
  set q_γ : ℝ := (2 : ℝ) ^ (-(1 - 2 * σ - α))
  have hq_lt1 : q_γ < 1 := by
    dsimp only [q_γ]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hγ_pos)
  have h1q_pos : 0 < 1 - q_γ := by linarith
  have hlog_le_pow : ∀ N : ℕ, 1 ≤ N →
      Real.log (N : ℝ) * (N : ℝ) ^ (-(2 * σ)) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - 2 * σ - α) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hexp := Real.add_one_le_exp ((1 - α) * Real.log (N : ℝ))
    rw [mul_comm (1 - α), ← Real.rpow_def_of_pos hN_pos] at hexp
    have hlg : Real.log (N : ℝ) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
      rw [one_div_mul_eq_div, le_div_iff₀ h1α_pos]; linarith
    calc Real.log (N : ℝ) * (N : ℝ) ^ (-(2 * σ))
        ≤ ((1 / (1 - α)) * (N : ℝ) ^ (1 - α)) * (N : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right hlg (Real.rpow_nonneg hN_pos.le _)
      _ = (1 / (1 - α)) * ((N : ℝ) ^ (1 - α) * (N : ℝ) ^ (-(2 * σ))) := by ring
      _ = (1 / (1 - α)) * (N : ℝ) ^ (1 - 2 * σ - α) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  let C_odd : ℝ := (t₂ - t₁) * (2 * (1 / (1 - α) + 1))
  have hC_odd_pos : 0 < C_odd := by dsimp only [C_odd]; positivity
  let A_step : ℝ := K_step + C_odd + 1
  have hA_step_pos : 0 < A_step := by dsimp only [A_step]; positivity
  let B_A : ℝ := A_step / (1 - q_γ) + 3 * (t₂ - t₁) + 1
  have hB_A_pos : 0 < B_A := by dsimp only [B_A]; positivity
  refine ⟨B_A, hB_A_pos, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    by_cases hN4 : N < 4
    · have hpt_small : ∀ t ∈ Set.Icc t₁ t₂,
          ‖prefixCenteredVonMangoldtMode (s_fn t) N‖ ≤ 3 := by
        intro t _
        unfold prefixCenteredVonMangoldtMode
        calc ‖∑ n ∈ Finset.Ico 1 N,
                (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))‖
            ≤ ∑ n ∈ Finset.Ico 1 N,
                ‖(((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico 1 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
              have hn3 : n ≤ 3 := by have := (Finset.mem_Ico.mp hn).2; omega
              have hcp : ‖(n : ℂ) ^ (-(s_fn t))‖ ≤ 1 := by
                rw [← Complex.ofReal_natCast,
                  Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1)]
                simp only [s_fn, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
                  Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
                  mul_one, sub_self, add_zero]
                exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
                  (by linarith)).trans_eq (Real.rpow_zero _)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hvm_le2 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 2 := by
                have hexp := Real.add_one_le_exp (Real.log (n : ℝ))
                rw [Real.exp_log (Nat.cast_pos.mpr hn1)] at hexp
                have hn_r : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
                have hle_log := ArithmeticFunction.vonMangoldt_le_log (n := n)
                linarith
              have hvm1 : |(ArithmeticFunction.vonMangoldt n : ℝ) - 1| ≤ 1 := by
                rw [abs_le]
                exact ⟨by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)], by linarith⟩
              nlinarith [norm_nonneg ((n : ℂ) ^ (-(s_fn t)))]
          _ ≤ 3 := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
              exact_mod_cast (show N - 1 ≤ 3 by omega)
      have hint_le := intervalIntegral.integral_mono_on (μ := volume) ht.le
        ((hA_cont N).norm.intervalIntegrable t₁ t₂) (intervalIntegrable_const (c := (3 : ℝ))) hpt_small
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 2 * σ - α) := Real.one_le_rpow hN_ge1 hγ_pos.le
      have hB_ge : 3 * (t₂ - t₁) ≤ B_A := by
        dsimp only [B_A]
        have : 0 ≤ A_step / (1 - q_γ) := div_nonneg hA_step_pos.le h1q_pos.le
        linarith
      calc (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) N‖)
          ≤ (t₂ - t₁) * 3 := hint_le
        _ ≤ B_A * 1 := by linarith
        _ ≤ B_A * (N : ℝ) ^ (1 - 2 * σ - α) := mul_le_mul_of_nonneg_left hpow_ge1 hB_A_pos.le
    · have hN_ge4 : 4 ≤ N := not_lt.mp hN4
      set M : ℕ := N / 2
      have hM2 : 2 ≤ M := by dsimp only [M]; omega
      have hM_lt : M < N := Nat.div_lt_self (by omega) one_lt_two
      have hih := ih M hM_lt (by omega)
      have hdy_M := hdyad_disc M hM2
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_le_half : (M : ℝ) ≤ (N : ℝ) / 2 :=
        (le_div_iff₀ two_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N 2)
      have hM_pow : (M : ℝ) ^ (1 - 2 * σ - α) ≤ q_γ * (N : ℝ) ^ (1 - 2 * σ - α) := by
        calc (M : ℝ) ^ (1 - 2 * σ - α)
            ≤ ((N : ℝ) / 2) ^ (1 - 2 * σ - α) := Real.rpow_le_rpow hM_pos.le hM_le_half hγ_pos.le
          _ = (N : ℝ) ^ (1 - 2 * σ - α) * ((2 : ℝ) ^ (1 - 2 * σ - α))⁻¹ := by
              rw [Real.div_rpow hN_pos.le zero_le_two, div_eq_mul_inv]
          _ = q_γ * (N : ℝ) ^ (1 - 2 * σ - α) := by
              dsimp only [q_γ]; rw [Real.rpow_neg zero_le_two, mul_comm]
      let D_mid (t : ℝ) : ℂ :=
        ∑ n ∈ Finset.Ico M (2 * M),
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))
      let D_rem (t : ℝ) : ℂ :=
        ∑ n ∈ Finset.Ico (2 * M) N,
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn t))
      have hns_cont : Continuous (fun t : ℝ => -(s_fn t)) :=
        (continuous_const.add ((Complex.continuous_ofReal.comp hω_cont).mul continuous_const)).neg
      have hDmid_cont : Continuous D_mid :=
        continuous_finsetSum _ fun n hn =>
          continuous_const.mul
            (continuous_nat_cpow_of_pos (by have := (Finset.mem_Ico.mp hn).1; omega) hns_cont)
      have hsplit_A : ∀ t : ℝ,
          prefixCenteredVonMangoldtMode (s_fn t) N =
            prefixCenteredVonMangoldtMode (s_fn t) M + D_mid t + D_rem t := by
        intro t
        unfold prefixCenteredVonMangoldtMode
        dsimp only [D_mid, D_rem]
        have hu1 : Finset.Ico 1 M ∪ Finset.Ico M (2 * M) = Finset.Ico 1 (2 * M) := by
          ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.Ico 1 M) (Finset.Ico M (2 * M)) := by
          rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ico] at a b; omega
        have hu2 : Finset.Ico 1 (2 * M) ∪ Finset.Ico (2 * M) N = Finset.Ico 1 N := by
          ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd2 : Disjoint (Finset.Ico 1 (2 * M)) (Finset.Ico (2 * M) N) := by
          rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ico] at a b; omega
        rw [← hu2, Finset.sum_union hd2, ← hu1, Finset.sum_union hd1]
      let rem_const : ℝ := (2 * (1 / (1 - α) + 1)) * (N : ℝ) ^ (1 - 2 * σ - α)
      have hrem_pt : ∀ t ∈ Set.Icc t₁ t₂, ‖D_rem t‖ ≤ rem_const := by
        intro t _
        dsimp only [D_rem, rem_const]
        have h2M_cases : 2 * M = N ∨ 2 * M + 1 = N := by dsimp only [M]; omega
        rcases h2M_cases with h_ev | h_od
        · rw [h_ev, Finset.Ico_self, Finset.sum_empty, norm_zero]
          positivity
        · have hico_s : Finset.Ico (2 * M) N = {2 * M} := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          rw [hico_s, Finset.sum_singleton, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega))]
          simp only [s_fn, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero]
          have h2M_ge_half : (N : ℝ) / 2 ≤ ((2 * M : ℕ) : ℝ) := by
            have hr : ((2 * M : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h_od
            have hN4_r : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge4
            linarith
          have hcp_2M : ((2 * M : ℕ) : ℝ) ^ (-(2 * σ)) ≤ 2 * (N : ℝ) ^ (-(2 * σ)) := by
            calc ((2 * M : ℕ) : ℝ) ^ (-(2 * σ))
                ≤ ((N : ℝ) / 2) ^ (-(2 * σ)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) h2M_ge_half (by linarith)
              _ = (2 : ℝ) ^ (2 * σ) * (N : ℝ) ^ (-(2 * σ)) := by
                  rw [Real.div_rpow hN_pos.le zero_le_two, div_eq_inv_mul,
                    ← Real.rpow_neg zero_le_two, neg_neg]
              _ ≤ 2 * (N : ℝ) ^ (-(2 * σ)) :=
                  mul_le_mul_of_nonneg_right
                    ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
                      (Real.rpow_one 2))
                    (Real.rpow_nonneg hN_pos.le _)
          have hvm_abs : |(ArithmeticFunction.vonMangoldt (2 * M) : ℝ) - 1| ≤
              Real.log (N : ℝ) + 1 := by
            have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := 2 * M)
            have hle : (ArithmeticFunction.vonMangoldt (2 * M) : ℝ) ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
            have hlg_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
            rw [abs_le]; exact ⟨by linarith, by linarith⟩
          have h1_pow : (N : ℝ) ^ (-(2 * σ)) ≤ (N : ℝ) ^ (1 - 2 * σ - α) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
          have hlg_pow := hlog_le_pow N hN1
          calc |(ArithmeticFunction.vonMangoldt (2 * M) : ℝ) - 1| * ((2 * M : ℕ) : ℝ) ^ (-(2 * σ))
              ≤ (Real.log (N : ℝ) + 1) * (2 * (N : ℝ) ^ (-(2 * σ))) :=
                mul_le_mul hvm_abs hcp_2M (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            _ = 2 * (Real.log (N : ℝ) * (N : ℝ) ^ (-(2 * σ)) + (N : ℝ) ^ (-(2 * σ))) := by ring
            _ ≤ 2 * ((1 / (1 - α)) * (N : ℝ) ^ (1 - 2 * σ - α) + (N : ℝ) ^ (1 - 2 * σ - α)) := by
                linarith
            _ = (2 * (1 / (1 - α) + 1)) * (N : ℝ) ^ (1 - 2 * σ - α) := by ring
      have htri_int := intervalIntegral.integral_mono_on (μ := volume) ht.le
        ((hA_cont N).norm.intervalIntegrable t₁ t₂)
        ((((hA_cont M).norm.intervalIntegrable t₁ t₂).add
          (hDmid_cont.norm.intervalIntegrable t₁ t₂)).add (intervalIntegrable_const (c := rem_const)))
        (fun t ht_m => by
          rw [hsplit_A t]
          have ht1 := norm_add_le (prefixCenteredVonMangoldtMode (s_fn t) M + D_mid t) (D_rem t)
          have ht2 := norm_add_le (prefixCenteredVonMangoldtMode (s_fn t) M) (D_mid t)
          have hr := hrem_pt t ht_m
          linarith)
      rw [intervalIntegral.integral_add
          (((hA_cont M).norm.intervalIntegrable t₁ t₂).add
            (hDmid_cont.norm.intervalIntegrable t₁ t₂))
          (intervalIntegrable_const (c := rem_const)),
        intervalIntegral.integral_add
          ((hA_cont M).norm.intervalIntegrable t₁ t₂)
          (hDmid_cont.norm.intervalIntegrable t₁ t₂),
        intervalIntegral.integral_const, smul_eq_mul] at htri_int
      have hM_le_N_pow : (M : ℝ) ^ (1 - 2 * σ - α) ≤ (N : ℝ) ^ (1 - 2 * σ - α) :=
        Real.rpow_le_rpow hM_pos.le (Nat.cast_le.mpr hM_lt.le) hγ_pos.le
      have hclose : B_A * q_γ + K_step + C_odd ≤ B_A := by
        have hid : (A_step / (1 - q_γ)) * q_γ + A_step = A_step / (1 - q_γ) := by
          field_simp [h1q_pos.ne']; try ring
        dsimp only [B_A, A_step] at hid ⊢
        nlinarith [hid, hq_lt1, hdt_pos]
      have h1 : B_A * (M : ℝ) ^ (1 - 2 * σ - α) ≤ B_A * (q_γ * (N : ℝ) ^ (1 - 2 * σ - α)) :=
        mul_le_mul_of_nonneg_left hM_pow hB_A_pos.le
      have h2 : K_step * (M : ℝ) ^ (1 - 2 * σ - α) ≤ K_step * (N : ℝ) ^ (1 - 2 * σ - α) :=
        mul_le_mul_of_nonneg_left hM_le_N_pow hKstep.le
      have h3 : (t₂ - t₁) * rem_const = C_odd * (N : ℝ) ^ (1 - 2 * σ - α) := by
        dsimp only [C_odd, rem_const]; ring
      calc (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) N‖)
          ≤ B_A * (M : ℝ) ^ (1 - 2 * σ - α) + K_step * (M : ℝ) ^ (1 - 2 * σ - α) +
              C_odd * (N : ℝ) ^ (1 - 2 * σ - α) := by
            dsimp only [D_mid] at htri_int
            linarith [htri_int, hih, hdy_M, h3]
        _ ≤ (B_A * q_γ + K_step + C_odd) * (N : ℝ) ^ (1 - 2 * σ - α) := by
            have : B_A * (q_γ * (N : ℝ) ^ (1 - 2 * σ - α)) + K_step * (N : ℝ) ^ (1 - 2 * σ - α) +
                C_odd * (N : ℝ) ^ (1 - 2 * σ - α) =
              (B_A * q_γ + K_step + C_odd) * (N : ℝ) ^ (1 - 2 * σ - α) := by ring
            linarith
        _ ≤ B_A * (N : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hclose (Real.rpow_nonneg hN_pos.le _)

private lemma abs_sum_vonMangoldt_sub_le_of_prefixCenteredMode_clockL1
    {σ t₁ t₂ Ω α B_A : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4)
    (ht : t₁ < t₂) (hΩ_nn : 0 ≤ Ω)
    {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn)
    (hω_bd : ∀ t ∈ Set.Icc t₁ t₂, |ω_fn t| ≤ Ω)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hB_A_pos : 0 < B_A)
    (hprefix_L1 : ∀ N : ℕ, 1 ≤ N →
      (∫ t in t₁..t₂,
        ‖prefixCenteredVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) N‖) ≤
      B_A * (N : ℝ) ^ (1 - 2 * σ - α)) :
    ∀ M : ℕ, 1 ≤ M →
      |(∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ)| ≤
        ((2 * B_A * (1 + (1 + Ω) * (1 + 1 / (1 - α)))) / (t₂ - t₁)) * (M : ℝ) ^ (1 - α) := by
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have h1α_pos : 0 < 1 - α := by linarith
  have hγ_pos : 0 < 1 - 2 * σ - α := by linarith
  have hγ_lt1 : 1 - 2 * σ - α < 1 := by linarith
  let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
  have hs_norm_bd : ∀ t ∈ Set.Icc t₁ t₂, ‖s_fn t‖ ≤ 1 + Ω := by
    intro t ht_m
    have h1 := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω_fn t : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h1
    have h2 := hω_bd t ht_m
    dsimp only [s_fn]; linarith
  have hA_cont : ∀ N : ℕ, Continuous (fun t : ℝ => prefixCenteredVonMangoldtMode (s_fn t) N) :=
    continuous_prefixCenteredVonMangoldtMode σ hω_cont
  have hsum_inv_α : ∀ M : ℕ, 1 ≤ M →
      (∑ n ∈ Finset.Ico 1 M, (n : ℝ) ^ (-α)) ≤ (1 + 1 / (1 - α)) * (M : ℝ) ^ (1 - α) := by
    intro M hM1
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    rcases eq_or_lt_of_le hM1 with rfl | hM_gt1
    · rw [Finset.Ico_self, Finset.sum_empty]
      positivity
    · have hsplit : Finset.Ico 1 M = insert 1 (Finset.Ico 2 M) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      have hstep : ∀ n ∈ Finset.Ico 2 M,
          (n : ℝ) ^ (-α) ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-α) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hn1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_n
        have hm := intervalIntegral.integral_mono_on (μ := volume) hle_n
          (intervalIntegrable_const (c := (n : ℝ) ^ (-α))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hu.1) hu.2 (by linarith)
        simpa only [intervalIntegral.integral_const,
          show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
          one_smul] using hm
      have hadj : ∀ K : ℕ, 2 ≤ K →
          (∑ n ∈ Finset.Ico 2 K, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-α)) =
            ∫ u in (1 : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (-α) := by
        intro K hK
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
        induction d with
        | zero => simp
        | succ d ih =>
          have h2d : 2 ≤ 2 + d := by omega
          rw [show 2 + (d + 1) = (2 + d) + 1 by omega, Finset.sum_Ico_succ_top h2d, ih h2d]
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume (1 : ℝ) ((2 + d - 1 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : 1 ≤ 2 + d - 1))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume
              ((2 + d - 1 : ℕ) : ℝ) ((2 + d : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by have : (0 : ℝ) < ((2 + d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                         linarith only [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : 2 + d - 1 ≤ 2 + d))
          rw [show (2 + d + 1 - 1 : ℕ) = 2 + d by omega]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume) hint1 hint2
      have hle_M1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
      have hint_tot : (∫ u in (1 : ℝ)..((M - 1 : ℕ) : ℝ), u ^ (-α)) ≤
          (1 / (1 - α)) * (M : ℝ) ^ (1 - α) := by
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - α) - 1)) volume (1 : ℝ) ((M - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_M1
        have hd : ∀ u ∈ Set.uIcc (1 : ℝ) ((M - 1 : ℕ) : ℝ),
            HasDerivAt (fun y : ℝ => y ^ (1 - α) / (1 - α)) (u ^ ((1 - α) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hle_M1] at hu
          have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
          exact ((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hu0.ne')).div_const (1 - α)).congr_deriv
            (mul_div_cancel_left₀ _ h1α_pos.ne')
        rw [show (-α : ℝ) = (1 - α) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have htop : (((M - 1 : ℕ) : ℝ)) ^ (1 - α) ≤ (M : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Nat.sub_le M 1)) h1α_pos.le
        have hbot_nn : 0 ≤ (1 : ℝ) ^ (1 - α) / (1 - α) := by positivity
        have hdiv : (((M - 1 : ℕ) : ℝ)) ^ (1 - α) / (1 - α) ≤ (M : ℝ) ^ (1 - α) / (1 - α) :=
          div_le_div_of_nonneg_right htop h1α_pos.le
        rw [one_div_mul_eq_div]; linarith
      have htail_le := (Finset.sum_le_sum hstep).trans ((hadj M hM_gt1).le.trans hint_tot)
      have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ (1 - α) := Real.one_le_rpow hM_ge1 h1α_pos.le
      linarith [htail_le, h1_le,
        show (M : ℝ) ^ (1 - α) + (1 / (1 - α)) * (M : ℝ) ^ (1 - α) =
          (1 + 1 / (1 - α)) * (M : ℝ) ^ (1 - α) by ring]
  have hsucc_pow : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * σ - α) ≤ 2 * (k : ℝ) ^ (1 - 2 * σ - α) := by
    intro k hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hle_2k : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; linarith
    calc ((k + 1 : ℕ) : ℝ) ^ (1 - 2 * σ - α)
        ≤ (2 * (k : ℝ)) ^ (1 - 2 * σ - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle_2k hγ_pos.le
      _ = (2 : ℝ) ^ (1 - 2 * σ - α) * (k : ℝ) ^ (1 - 2 * σ - α) :=
          Real.mul_rpow zero_le_two hk_pos.le
      _ ≤ 2 * (k : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le one_le_two hγ_lt1.le).trans_eq (Real.rpow_one 2))
            (Real.rpow_nonneg hk_pos.le _)
  have hstep_pos_s : ∀ (n : ℕ), 1 ≤ n → ∀ t ∈ Set.Icc t₁ t₂,
      ‖((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)‖ ≤
        (1 + Ω) * (n : ℝ) ^ (2 * σ - 1) := by
    intro n hn1 t ht_m
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
    have hint_v : IntervalIntegrable (fun v : ℝ => (s_fn t) * (v : ℂ) ^ (s_fn t - 1))
        volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (continuousOn_const.mul
        (continuousOn_ofReal_cpow_Icc_ge_one_local (s_fn t - 1) hn_ge1)).intervalIntegrable_of_Icc hn_le
    have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s_fn t)) ((s_fn t) * (v : ℂ) ^ (s_fn t - 1)) v := by
      intro v hv; rw [Set.uIcc_of_le hn_le] at hv
      exact hasDerivAt_ofReal_cpow_const_pos_local (lt_of_lt_of_le hn_pos hv.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) from (Complex.ofReal_natCast (n + 1)).symm,
      show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
    have hf_v : ∀ v ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖(s_fn t) * (v : ℂ) ^ (s_fn t - 1)‖ ≤ (1 + Ω) * (n : ℝ) ^ (2 * σ - 1) := fun v hv => by
      rw [Set.uIoc_of_le hn_le] at hv
      have hv0 : 0 < v := lt_of_lt_of_le hn_pos hv.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
      have hre_sub : (s_fn t - 1).re = 2 * σ - 1 := by simp [s_fn]
      rw [hre_sub]
      exact mul_le_mul (hs_norm_bd t ht_m)
        (Real.rpow_le_rpow_of_nonpos hn_pos hv.1.le (by linarith))
        (Real.rpow_nonneg hv0.le _) (by positivity)
    have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
    rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_v
  intro M hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have habel_pt : ∀ t : ℝ,
      (((∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ) : ℝ) : ℂ) =
        (M : ℂ) ^ (s_fn t) * prefixCenteredVonMangoldtMode (s_fn t) (M + 1) -
          ∑ n ∈ Finset.Ico 1 M,
            ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
              prefixCenteredVonMangoldtMode (s_fn t) (n + 1)) := by
    intro t
    have hgen : ∀ K : ℕ, 1 ≤ K →
        (∑ n ∈ Finset.Ico 1 (K + 1),
          (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ)) =
        (K : ℂ) ^ (s_fn t) * prefixCenteredVonMangoldtMode (s_fn t) (K + 1) -
          ∑ n ∈ Finset.Ico 1 K,
            ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
              prefixCenteredVonMangoldtMode (s_fn t) (n + 1)) := by
      intro K hK1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK1
      induction d with
      | zero =>
        have hico2 : Finset.Ico 1 2 = {1} := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        unfold prefixCenteredVonMangoldtMode
        rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero, hico2,
          Finset.sum_singleton, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
          Complex.one_cpow, one_mul, mul_one]
      | succ d ih =>
        have h1d : 1 ≤ 1 + d := by omega
        have hstep_A :
            prefixCenteredVonMangoldtMode (s_fn t) (1 + d + 2) =
              prefixCenteredVonMangoldtMode (s_fn t) (1 + d + 1) +
                (((ArithmeticFunction.vonMangoldt (1 + d + 1) : ℝ) - 1 : ℝ) : ℂ) *
                  ((1 + d + 1 : ℕ) : ℂ) ^ (-(s_fn t)) := by
          unfold prefixCenteredVonMangoldtMode
          rw [show 1 + d + 2 = (1 + d + 1) + 1 by omega,
            Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + d + 1)]
        have hcp_cancel :
            ((1 + d + 1 : ℕ) : ℂ) ^ (s_fn t) * ((1 + d + 1 : ℕ) : ℂ) ^ (-(s_fn t)) = 1 := by
          have hne : ((1 + d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← Complex.cpow_add _ _ hne, add_neg_cancel, Complex.cpow_zero]
        calc (∑ n ∈ Finset.Ico 1 (1 + (d + 1) + 1),
                (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ))
            = (∑ x ∈ Finset.Ico 1 (1 + d + 1),
                (((ArithmeticFunction.vonMangoldt x : ℝ) - 1 : ℝ) : ℂ)) +
              (((ArithmeticFunction.vonMangoldt (1 + d + 1) : ℝ) - 1 : ℝ) : ℂ) := by
              rw [show 1 + (d + 1) + 1 = (1 + d + 1) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + d + 1)]
          _ = (((1 + d : ℕ) : ℂ) ^ (s_fn t) * prefixCenteredVonMangoldtMode (s_fn t) (1 + d + 1) -
                ∑ n ∈ Finset.Ico 1 (1 + d),
                  ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
                    prefixCenteredVonMangoldtMode (s_fn t) (n + 1))) +
              (((ArithmeticFunction.vonMangoldt (1 + d + 1) : ℝ) - 1 : ℝ) : ℂ) *
                (((1 + d + 1 : ℕ) : ℂ) ^ (s_fn t) * ((1 + d + 1 : ℕ) : ℂ) ^ (-(s_fn t))) := by
              rw [ih h1d, hcp_cancel, mul_one]
          _ = ((1 + d + 1 : ℕ) : ℂ) ^ (s_fn t) *
                (prefixCenteredVonMangoldtMode (s_fn t) (1 + d + 1) +
                  (((ArithmeticFunction.vonMangoldt (1 + d + 1) : ℝ) - 1 : ℝ) : ℂ) *
                    ((1 + d + 1 : ℕ) : ℂ) ^ (-(s_fn t))) -
              ((∑ x ∈ Finset.Ico 1 (1 + d),
                  ((((x + 1 : ℕ) : ℂ) ^ (s_fn t) - (x : ℂ) ^ (s_fn t)) *
                    prefixCenteredVonMangoldtMode (s_fn t) (x + 1))) +
                ((((1 + d + 1 : ℕ) : ℂ) ^ (s_fn t) - ((1 + d : ℕ) : ℂ) ^ (s_fn t)) *
                  prefixCenteredVonMangoldtMode (s_fn t) (1 + d + 1))) := by
              ring
          _ = ((1 + (d + 1) : ℕ) : ℂ) ^ (s_fn t) *
                prefixCenteredVonMangoldtMode (s_fn t) (1 + (d + 1) + 1) -
              ∑ n ∈ Finset.Ico 1 (1 + (d + 1)),
                ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
                  prefixCenteredVonMangoldtMode (s_fn t) (n + 1)) := by
              rw [← hstep_A, show 1 + (d + 1) + 1 = 1 + d + 2 by omega,
                show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top h1d,
                show (1 + d) + 1 = 1 + d + 1 by omega]
    have hcast_lhs :
        (((∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ico 1 (M + 1), (((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one]
    rw [hcast_lhs, hgen M hM1]
  let S_val : ℝ := |(∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ)|
  let maj_fn (t : ℝ) : ℝ :=
    (M : ℝ) ^ (2 * σ) * ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖ +
      ∑ n ∈ Finset.Ico 1 M,
        ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) * ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖
  have hmaj_cont : Continuous maj_fn :=
    (((hA_cont (M + 1)).norm).const_mul ((M : ℝ) ^ (2 * σ))).add
      (continuous_finsetSum _ fun n _ =>
        ((hA_cont (n + 1)).norm).const_mul ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)))
  have hpt_S : ∀ t ∈ Set.Icc t₁ t₂, S_val ≤ maj_fn t := by
    intro t ht_m
    have hn_eq : S_val =
        ‖(((∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn_eq, habel_pt t]
    have ht1 := norm_sub_le
      ((M : ℂ) ^ (s_fn t) * prefixCenteredVonMangoldtMode (s_fn t) (M + 1))
      (∑ n ∈ Finset.Ico 1 M,
        ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
          prefixCenteredVonMangoldtMode (s_fn t) (n + 1)))
    have hM_cpow : ‖(M : ℂ) ^ (s_fn t) * prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖ =
        (M : ℝ) ^ (2 * σ) * ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖ := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      simp [s_fn]
    have hsum_le :
        ‖∑ n ∈ Finset.Ico 1 M,
            ((((n + 1 : ℕ) : ℂ) ^ (s_fn t) - (n : ℂ) ^ (s_fn t)) *
              prefixCenteredVonMangoldtMode (s_fn t) (n + 1))‖ ≤
          ∑ n ∈ Finset.Ico 1 M,
            ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
              ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hstep_pos_s n (Finset.mem_Ico.mp hn).1 t ht_m)
        (norm_nonneg _)
    dsimp only [maj_fn]
    linarith
  have hint_S := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (intervalIntegrable_const (c := S_val)) (hmaj_cont.intervalIntegrable t₁ t₂) hpt_S
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_S
  have hi1 : IntervalIntegrable
      (fun t : ℝ => (M : ℝ) ^ (2 * σ) * ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖)
      volume t₁ t₂ :=
    (((hA_cont (M + 1)).norm).const_mul ((M : ℝ) ^ (2 * σ))).intervalIntegrable t₁ t₂
  have hi_n : ∀ n : ℕ, IntervalIntegrable
      (fun t : ℝ => ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
        ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖)
      volume t₁ t₂ := fun n =>
    (((hA_cont (n + 1)).norm).const_mul ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1))).intervalIntegrable t₁ t₂
  have hi2 : IntervalIntegrable
      (fun t : ℝ => ∑ n ∈ Finset.Ico 1 M,
        ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) * ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖)
      volume t₁ t₂ :=
    (continuous_finsetSum _ fun n _ =>
      ((hA_cont (n + 1)).norm).const_mul ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1))).intervalIntegrable t₁ t₂
  have hint_maj_eq :
      (∫ t in t₁..t₂, maj_fn t) =
        (M : ℝ) ^ (2 * σ) * (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖) +
          ∑ n ∈ Finset.Ico 1 M,
            ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
              (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖) := by
    dsimp only [maj_fn]
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun n _ => hi_n n]
    congr 1
    exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  have hterm_bdry :
      (M : ℝ) ^ (2 * σ) * (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖) ≤
        2 * B_A * (M : ℝ) ^ (1 - α) := by
    calc (M : ℝ) ^ (2 * σ) * (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (M + 1)‖)
        ≤ (M : ℝ) ^ (2 * σ) * (B_A * ((M + 1 : ℕ) : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left (hprefix_L1 (M + 1) (by omega))
            (Real.rpow_nonneg hM_pos.le _)
      _ ≤ (M : ℝ) ^ (2 * σ) * (B_A * (2 * (M : ℝ) ^ (1 - 2 * σ - α))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsucc_pow M hM1) hB_A_pos.le)
            (Real.rpow_nonneg hM_pos.le _)
      _ = 2 * B_A * ((M : ℝ) ^ (2 * σ) * (M : ℝ) ^ (1 - 2 * σ - α)) := by ring
      _ = 2 * B_A * (M : ℝ) ^ (1 - α) := by
          rw [← Real.rpow_add hM_pos]; congr 2; ring
  have hterm_sum :
      (∑ n ∈ Finset.Ico 1 M,
        ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
          (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖)) ≤
      (2 * B_A * (1 + Ω) * (1 + 1 / (1 - α))) * (M : ℝ) ^ (1 - α) := by
    calc (∑ n ∈ Finset.Ico 1 M,
            ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
              (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖))
        ≤ ∑ n ∈ Finset.Ico 1 M, (2 * B_A * (1 + Ω)) * (n : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          calc ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
                (∫ t in t₁..t₂, ‖prefixCenteredVonMangoldtMode (s_fn t) (n + 1)‖)
              ≤ ((1 + Ω) * (n : ℝ) ^ (2 * σ - 1)) *
                  (2 * B_A * (n : ℝ) ^ (1 - 2 * σ - α)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact (hprefix_L1 (n + 1) (by omega)).trans
                  ((mul_le_mul_of_nonneg_left (hsucc_pow n hn1) hB_A_pos.le).trans_eq (by ring))
            _ = (2 * B_A * (1 + Ω)) * ((n : ℝ) ^ (2 * σ - 1) * (n : ℝ) ^ (1 - 2 * σ - α)) := by
                ring
            _ = (2 * B_A * (1 + Ω)) * (n : ℝ) ^ (-α) := by
                rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ = (2 * B_A * (1 + Ω)) * ∑ n ∈ Finset.Ico 1 M, (n : ℝ) ^ (-α) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * B_A * (1 + Ω)) * ((1 + 1 / (1 - α)) * (M : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (hsum_inv_α M hM1) (by positivity)
      _ = (2 * B_A * (1 + Ω) * (1 + 1 / (1 - α))) * (M : ℝ) ^ (1 - α) := by ring
  rw [hint_maj_eq] at hint_S
  dsimp only [S_val] at hint_S
  rw [div_mul_eq_mul_div, le_div_iff₀' hdt_pos]
  linarith [hint_S, hterm_bdry, hterm_sum,
    show 2 * B_A * (M : ℝ) ^ (1 - α) +
        (2 * B_A * (1 + Ω) * (1 + 1 / (1 - α))) * (M : ℝ) ^ (1 - α) =
      (2 * B_A * (1 + (1 + Ω) * (1 + 1 / (1 - α)))) * (M : ℝ) ^ (1 - α) by ring]

/-- **Sub-critical halving + discrete `n^{+s}` Abel reconstruction (`0 < σ ≤ 1 / 4`, `t₁ < t₂`):**
if the `L¹([t₁, t₂])` clock-window average of `‖dyadicVonMangoldtMode (s(t)) X - dyadicSmoothMode (s(t)) X‖`
along any bounded continuous frequency curve `s(t) = 2σ + i ω(t)` (`|ω(t)| ≤ Ω` on `[t₁, t₂]`)
is `O(X^{1 - 2σ - α})` (`0 < α < 1 / 2`), then `_root_.RHTower.zeroReSup ≤ 1 - α`. -/
private lemma zeroReSup_le_of_clockL1_dyadicMode_bound
    {σ t₁ t₂ Ω α K_d : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4)
    (ht : t₁ < t₂) (hΩ_nn : 0 ≤ Ω)
    {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn)
    (hω_bd : ∀ t ∈ Set.Icc t₁ t₂, |ω_fn t| ≤ Ω)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hKd : 0 < K_d)
    (hdyad : ∀ X : ℕ, 2 ≤ X →
      (∫ t in t₁..t₂,
        ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α)) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  have hσ1 : σ < 1 / 2 := by linarith
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have h1α_pos : 0 < 1 - α := by linarith
  have hdyad_disc := dyadicCenteredMode_clockL1_of_dyadicMode_bound
    hσ0 hσ1 ht hΩ_nn hω_cont hω_bd hα0 hα_half hdyad
  have hKstep_pos : 0 < K_d + (t₂ - t₁) * (2 + (1 + Ω) * (1 + 1 / (2 * σ))) := by positivity
  obtain ⟨B_A, hB_A_pos, hprefix_L1⟩ := prefixCenteredMode_clockL1_of_dyadic_clockL1
    hσ0 hσ_q ht hω_cont hα0 hα_half hKstep_pos hdyad_disc
  have hprefix_unweighted := abs_sum_vonMangoldt_sub_le_of_prefixCenteredMode_clockL1
    hσ0 hσ_q ht hΩ_nn hω_cont hω_bd hα0 hα_half hB_A_pos hprefix_L1
  let B_psi0 : ℝ := (2 * B_A * (1 + (1 + Ω) * (1 + 1 / (1 - α)))) / (t₂ - t₁)
  have hB_psi0_nn : 0 ≤ B_psi0 := by dsimp only [B_psi0]; positivity
  let C_psi : ℝ := B_psi0 + 1
  have hC_psi_pos : 0 < C_psi := by dsimp only [C_psi]; positivity
  have hpsi_rpow : ∀ u : ℝ, 2 ≤ u → -(C_psi * u ^ (1 / 2 + (1 / 2 - α))) ≤
      _root_.RHTower.chebyshevError u := by
    intro u hu2
    let M : ℕ := ⌊u⌋₊
    have hM1 : 1 ≤ M := by
      have : 2 ≤ ⌊u⌋₊ := Nat.le_floor hu2
      dsimp only [M]; omega
    have hM_le_u : (M : ℝ) ≤ u := Nat.floor_le (by linarith)
    have hu_lt_M1 : u < (M : ℝ) + 1 := Nat.lt_floor_add_one u
    have hpsi_eq : Chebyshev.psi u =
        ∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
      rw [Chebyshev.psi]
      have hset : Finset.Ioc 0 ⌊u⌋₊ = Finset.Ico 1 (M + 1) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; dsimp only [M]; omega
      rw [hset]
    have hpref : |(∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ)| ≤
        B_psi0 * (M : ℝ) ^ (1 - α) := hprefix_unweighted M hM1
    have hM_pow : (M : ℝ) ^ (1 - α) ≤ u ^ (1 - α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_u h1α_pos.le
    have hu_pow_ge1 : (1 : ℝ) ≤ u ^ (1 - α) := Real.one_le_rpow (by linarith) h1α_pos.le
    have habs_u : |Chebyshev.psi u - u| ≤ C_psi * u ^ (1 - α) := by
      rw [hpsi_eq]
      have htri := abs_add_le
        ((∑ n ∈ Finset.Ico 1 (M + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ))
        ((M : ℝ) - u)
      rw [sub_add_sub_cancel] at htri
      have hdiff_u : |(M : ℝ) - u| ≤ 1 := by rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have h1 : B_psi0 * (M : ℝ) ^ (1 - α) ≤ B_psi0 * u ^ (1 - α) :=
        mul_le_mul_of_nonneg_left hM_pow hB_psi0_nn
      dsimp only [C_psi]
      linarith
    unfold _root_.RHTower.chebyshevError
    rw [show 1 / 2 + (1 / 2 - α) = 1 - α by ring]
    exact (abs_le.mp habs_u).1
  haveI := _root_.RHTower.nonempty_xiZeroCopy
  have hsup_half : _root_.RHTower.zeroReSup ≤ 1 / 2 + (1 / 2 - α) :=
    _root_.RHTower.zeroReSup_le fun q =>
      _root_.RHTower.re_le_half_add_of_chebyshevError_ge_rpow
        hC_psi_pos.le (by linarith : 0 < 1 / 2 - α) (by linarith : 1 / 2 - α < 1 / 2)
        (by norm_num : (1 : ℝ) < 2) hpsi_rpow q
  linarith

/-- Forward `L¹([t₁, t₂])`, `L²([t₁, t₂])`, and pointwise pure Type-II power bounds from
`zeroReSup ≤ 1 / 2 + β` across all `0 < σ < 1 / 2`. -/
lemma clockL1_of_zeroReSup_le
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂) (k₀ : ℤ)
    {β : ℝ} (_hβ_half : β < 1 / 2) (hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + β) :
    BalancedJetClearedClockL1TypeIIReading σ t₁ t₂ k₀ β ∧
    BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ β ∧
    ∀ ω : ℝ, BalancedJetClearedModeTypeIIReading σ ω β := by
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hβ0 : 0 ≤ β := by linarith [_root_.RHTower.half_le_zeroReSup, hsup]
  set T_abs : ℝ := max |t₁| |t₂|
  set Ω : ℝ := |(k₀ : ℝ)| * T_abs
  have hΩ_bd : ∀ t ∈ Set.Icc t₁ t₂, |-((k₀ : ℝ) * t)| ≤ Ω := by
    intro t ht_m
    rw [abs_neg, abs_mul]
    have ht_abs : |t| ≤ T_abs := abs_le.mpr
      ⟨by have := neg_le_abs t₁; linarith [ht_m.1, this, le_max_left |t₁| |t₂|],
       by have := le_abs_self t₂; linarith [ht_m.2, this, le_max_right |t₁| |t₂|]⟩
    exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  have hpt_all : ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (ω : ℝ) (X : ℕ), 2 ≤ X →
        let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
        ‖jetClearedDyadicTypeIIMode U_X U_X (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) X‖ ≤
          K₀ * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro α hα0 hα_lt
    set u : ℝ := (1 - α) / 3
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have huv : u + u < 1 - α := by dsimp only [u]; linarith
    have hα_half : α < 1 / 2 := by linarith
    obtain ⟨K_I, hKI_pos, hKI⟩ :=
      unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hu0 hα0 hα_half huv
    obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
      dyadicVonMangoldtMode_bound_of_zeroReSup_lt hσ0 hσ1 hα0 hα_half (by linarith)
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      (∑ n ∈ Finset.Ico k (2 * k),
        |(((ArithmeticFunction.vonMangoldt -
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_k) *
          jetClearedDualFactor U_k) n : ℝ)|) *
        (k : ℝ) ^ (2 * σ + α - 1)
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set K₀ : ℝ := K_vm + K_I + (∑ k ∈ Finset.range X₁, pad_II k) + 1
    refine ⟨K₀, by
        dsimp only [K₀]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun ω X hX2 => ?_⟩
    dsimp only
    set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
    by_cases hge : X₁ ≤ X
    · obtain ⟨_, hXu2⟩ := hX₁ X hge
      have hUX_lt : U_X < X := by
        have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
          have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
          have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
            calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                  mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
              _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
              _ = (X : ℝ) := Real.rpow_one _
          have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
          linarith
        exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
      have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s
      have heq_II :
          jetClearedDyadicTypeIIMode U_X U_X s X =
            (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X) := by
        rw [hdecomp]; ring
      rw [heq_II]
      have htri := norm_sub_le
        (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X)
        (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)
      have hb1 := hKvm ω X hX2
      have hb2 := hKI ω X hX2
      have hK_le : (K_vm + K_I) * (1 + |ω|) ≤ K₀ * (1 + |ω|) :=
        mul_le_mul_of_nonneg_right (by dsimp only [K₀]; linarith) (by positivity)
      calc ‖(CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)‖
          ≤ ((K_vm + K_I) * (1 + |ω|)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            linarith [htri, hb1, hb2,
              show K_vm * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) +
                  K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) =
                ((K_vm + K_I) * (1 + |ω|)) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
        _ ≤ K₀ * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
        Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
      have hpt_raw :
          ‖jetClearedDyadicTypeIIMode U_X U_X s X‖ ≤
            ∑ n ∈ Finset.Ico X (2 * X),
              |(((ArithmeticFunction.vonMangoldt -
                  _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X) *
                jetClearedDualFactor U_X) n : ℝ)| := by
        unfold jetClearedDyadicTypeIIMode
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1)]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
            (by linarith)).trans_eq (Real.rpow_zero _))
      have hpad_id :
          (∑ n ∈ Finset.Ico X (2 * X),
            |(((ArithmeticFunction.vonMangoldt -
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U_X) *
              jetClearedDualFactor U_X) n : ℝ)|) =
            pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
        dsimp only [pad_II, U_X]
        rw [mul_assoc, ← Real.rpow_add hX_pos,
          show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
      have hK_ge : pad_II X ≤ K₀ * (1 + |ω|) := by
        have h1 : pad_II X ≤ K₀ := by dsimp only [K₀]; linarith
        have h2 : (1 : ℝ) ≤ 1 + |ω| := by linarith [abs_nonneg ω]
        nlinarith [hpad_nn X]
      exact (hpt_raw.trans_eq hpad_id).trans
        (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  refine ⟨fun α hα0 hα_lt => ?_, fun α hα0 hα_lt => ?_, fun ω α hα0 hα_lt => ?_⟩
  · obtain ⟨K₀, hK₀_pos, hK₀⟩ := hpt_all α hα0 hα_lt
    refine ⟨(t₂ - t₁) * K₀ * (1 + Ω), by
        have : 0 ≤ Ω := by dsimp only [Ω, T_abs]; positivity
        positivity,
      fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
    have hcont : Continuous (fun t : ℝ =>
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) := by
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact (continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
        (continuous_const.mul continuous_id).neg).2.2.norm
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
      (hcont.intervalIntegrable t₁ t₂) intervalIntegrable_const
      (fun t ht_m => by
        have hsub : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsub]
        have hb := hK₀ (-((k₀ : ℝ) * t)) X hX2
        have h1 : 1 + |-((k₀ : ℝ) * t)| ≤ 1 + Ω := by linarith [hΩ_bd t ht_m]
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hK₀_pos.le)
          (Real.rpow_nonneg (Nat.cast_nonneg X) _)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans_eq (by ring)
  · obtain ⟨K₀, hK₀_pos, hK₀⟩ := hpt_all α hα0 hα_lt
    refine ⟨(t₂ - t₁) * (K₀ * (1 + Ω)) ^ 2, by
        have : 0 < 1 + Ω := by
          have : 0 ≤ Ω := by dsimp only [Ω, T_abs]; positivity
          linarith
        positivity,
      fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcont : Continuous (fun t : ℝ =>
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) := by
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact ((continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
        (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
      (hcont.intervalIntegrable t₁ t₂) intervalIntegrable_const
      (fun t ht_m => by
        have hsub : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hsub]
        have hb := hK₀ (-((k₀ : ℝ) * t)) X hX2
        have h1 : 1 + |-((k₀ : ℝ) * t)| ≤ 1 + Ω := by linarith [hΩ_bd t ht_m]
        have hpt : ‖jetClearedDyadicTypeIIMode U_X U_X
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) X‖ ≤
            (K₀ * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          hb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 hK₀_pos.le) (Real.rpow_nonneg hX_pos.le _))
        exact pow_le_pow_left₀ (norm_nonneg _) hpt 2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow] at hm
    have hpow2 : ((X : ℝ) ^ (1 - 2 * σ - α)) ^ 2 = (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ - α)), ← Real.rpow_mul hX_pos.le,
        Nat.cast_ofNat, mul_comm]
    rw [hpow2] at hm
    dsimp only
    exact hm.trans_eq (by ring)
  · obtain ⟨K₀, hK₀_pos, hK₀⟩ := hpt_all α hα0 hα_lt
    refine ⟨K₀ * (1 + |ω|), by positivity, fun X hX2 => ?_⟩
    simpa only [mul_assoc] using hK₀ ω X hX2

private lemma zeroReSup_le_of_clockL1_typeII
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ht : t₁ < t₂)
    {ω_fn : ℝ → ℝ} (hω_cont : Continuous ω_fn) {Ω : ℝ} (hΩ_nn : 0 ≤ Ω)
    (hω_bd : ∀ t ∈ Set.Icc t₁ t₂, |ω_fn t| ≤ Ω)
    {β : ℝ} (_hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2)
    (hL1 : ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
      ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
        let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
        (∫ t in t₁..t₂,
          ‖jetClearedDyadicTypeIIMode U_X U_X
            (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X‖) ≤
          K * (X : ℝ) ^ (1 - 2 * σ - α)) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
  have hσ1 : σ < 1 / 2 := by linarith
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  by_contra h_gt
  replace h_gt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp h_gt
  have hsup_le1 := _root_.RHTower.zeroReSup_le_one
  set α : ℝ := ((1 / 2 - β) + (1 - _root_.RHTower.zeroReSup)) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 / 2 - β := by dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := by linarith
  set u : ℝ := (1 - α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - α := by dsimp only [u]; linarith
  obtain ⟨K_II, hKII_pos, hKII⟩ := hL1 α hα0 hα_lt
  obtain ⟨K_I0, hKI0_pos, hKI0⟩ :=
    unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hu0 hα0 hα_half huv
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
  let pad_vm (k : ℕ) : ℝ :=
    ((∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ)) +
      2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) *
      (k : ℝ) ^ (2 * σ + α - 1)
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := by
    intro k
    dsimp only [pad_vm]
    have h1 : 0 ≤ ∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ 2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (by linarith)
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_d : ℝ := K_II + (t₂ - t₁) * K_I0 * (1 + Ω) +
    (t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1
  have hKd_pos : 0 < K_d := by
    dsimp only [K_d]
    have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    positivity
  have hdyad : ∀ X : ℕ, 2 ≤ X →
      (∫ t in t₁..t₂,
        ‖CriticalBorn.dyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X -
          CriticalBorn.dyadicSmoothMode (((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro X hX2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    let s_fn : ℝ → ℂ := fun t => ((2 * σ : ℝ) : ℂ) + (ω_fn t : ℂ) * Complex.I
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    have hcont_vm : Continuous (fun t : ℝ =>
        ‖CriticalBorn.dyadicVonMangoldtMode (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X‖) :=
      ((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_cont).1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_cont hX1)).norm
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    by_cases hge : X₁ ≤ X
    · obtain ⟨_, hXu2⟩ := hX₁ X hge
      have hUX_lt : U_X < X := by
        have hfl_lt : (⌊(X : ℝ) ^ u⌋₊ : ℝ) < (X : ℝ) := by
          have h1 : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
          have h2 : 2 * (X : ℝ) ^ u ≤ (X : ℝ) := by
            calc 2 * (X : ℝ) ^ u ≤ (X : ℝ) ^ (1 - u) * (X : ℝ) ^ u :=
                  mul_le_mul_of_nonneg_right hXu2 (Real.rpow_nonneg hX_pos.le _)
              _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
              _ = (X : ℝ) := Real.rpow_one _
          have hu_pos : 0 < (X : ℝ) ^ u := Real.rpow_pos_of_pos hX_pos u
          linarith
        exact max_lt (by omega) (Nat.cast_lt.mp hfl_lt)
      have hcont_II : Continuous (fun t : ℝ => ‖jetClearedDyadicTypeIIMode U_X U_X (s_fn t) X‖) :=
        (continuous_jetClearedMode_pieces hX1 σ hω_cont).2.2.norm
      let c_I0 : ℝ := (K_I0 * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α)
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
        (hcont_vm.intervalIntegrable t₁ t₂)
        ((intervalIntegrable_const (c := c_I0)).add (hcont_II.intervalIntegrable t₁ t₂))
        (fun t ht_m => by
          have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X (s_fn t)
          have heq :
              CriticalBorn.dyadicVonMangoldtMode (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X =
                (jetClearedDyadicTypeIMode U_X U_X (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X) +
                  jetClearedDyadicTypeIIMode U_X U_X (s_fn t) X := by
            rw [hdecomp]; ring
          rw [heq]
          have htri := norm_add_le
            (jetClearedDyadicTypeIMode U_X U_X (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X)
            (jetClearedDyadicTypeIIMode U_X U_X (s_fn t) X)
          have hbI := hKI0 (ω_fn t) X hX2
          have h1 : 1 + |ω_fn t| ≤ 1 + Ω := by linarith [hω_bd t ht_m]
          have hbI' : ‖jetClearedDyadicTypeIMode U_X U_X (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X‖ ≤
              c_I0 :=
            hbI.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 hKI0_pos.le) (Real.rpow_nonneg hX_pos.le _))
          linarith)
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := c_I0))
          (hcont_II.intervalIntegrable t₁ t₂),
        intervalIntegral.integral_const, smul_eq_mul] at hm
      have hbII :
          (∫ t in t₁..t₂, ‖jetClearedDyadicTypeIIMode U_X U_X (s_fn t) X‖) ≤
            K_II * (X : ℝ) ^ (1 - 2 * σ - α) := hKII X hX2
      have hextra : 0 ≤ ((t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hX_pos.le _)
      dsimp only [c_I0] at hm
      dsimp only [K_d]
      linarith [hm, hbII, hextra,
        show (t₂ - t₁) * ((K_I0 * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α)) +
            K_II * (X : ℝ) ^ (1 - 2 * σ - α) +
            ((t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) =
          (K_II + (t₂ - t₁) * K_I0 * (1 + Ω) +
            (t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
      have hpt_le : ∀ t ∈ Set.Icc t₁ t₂,
          ‖CriticalBorn.dyadicVonMangoldtMode (s_fn t) X - CriticalBorn.dyadicSmoothMode (s_fn t) X‖ ≤
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α) := by
        intro t _
        have hs_re : (s_fn t).re = 2 * σ := by simp [s_fn]
        have hs_ne1 : s_fn t ≠ 1 := fun h => by
          have := congrArg Complex.re h; rw [hs_re, Complex.one_re] at this; linarith
        have h1s_ne : (1 : ℂ) - s_fn t ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
        have hvm_raw : ‖CriticalBorn.dyadicVonMangoldtMode (s_fn t) X‖ ≤
            ∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ) := by
          unfold CriticalBorn.dyadicVonMangoldtMode
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1),
            Complex.neg_re, hs_re]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
            ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
              (by linarith)).trans_eq (Real.rpow_zero _))
        have hsm_raw : ‖CriticalBorn.dyadicSmoothMode (s_fn t) X‖ ≤
            2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by
          have hcont : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-(s_fn t)))
              volume (X : ℝ) (2 * (X : ℝ)) :=
            (continuousOn_ofReal_cpow_Icc_ge_one_local (-(s_fn t)) hX_ge1).intervalIntegrable_of_Icc
              (by linarith)
          have hd : ∀ v ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
              HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s_fn t) / (1 - s_fn t))
                ((v : ℂ) ^ (-(s_fn t))) v := by
            intro v hv; rw [Set.uIcc_of_le (by linarith)] at hv
            have hv0 : 0 < v := lt_of_lt_of_le hX_pos hv.1
            exact ((hasDerivAt_ofReal_cpow_const_pos_local (c := 1 - s_fn t) hv0).div_const
              (1 - s_fn t)).congr_deriv
              (by rw [show (1 : ℂ) - s_fn t - 1 = -(s_fn t) by ring, mul_div_cancel_left₀ _ h1s_ne])
          have hint_eq : (∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-(s_fn t))) =
              CriticalBorn.dyadicSmoothMode (s_fn t) X := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
              ofReal_mul_cpow_local zero_lt_two hX_pos (1 - s_fn t)]
            simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
            field_simp [h1s_ne]; try ring
          rw [← hint_eq]
          have hm := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun y : ℝ => (y : ℂ) ^ (-(s_fn t)))
            (C := (X : ℝ) ^ (-(2 * σ))) fun y hy => by
              rw [Set.uIoc_of_le (by linarith)] at hy
              have hy0 : 0 < y := lt_of_lt_of_le hX_pos hy.1.le
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re, hs_re]
              exact Real.rpow_le_rpow_of_nonpos hX_pos hy.1.le (by linarith)
          rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
          have hpow_id : (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) = (X : ℝ) ^ (1 - 2 * σ) := by
            rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
          rw [hpow_id] at hm
          have hden_pos : 0 < 1 - 2 * σ := by linarith
          calc ‖∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-(s_fn t))‖
              ≤ (X : ℝ) ^ (1 - 2 * σ) * 1 := by linarith
            _ ≤ (X : ℝ) ^ (1 - 2 * σ) * (2 / (1 - 2 * σ)) :=
                mul_le_mul_of_nonneg_left ((one_le_div hden_pos).mpr (by linarith))
                  (Real.rpow_nonneg hX_pos.le _)
            _ = 2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by ring
        have htri := norm_sub_le
          (CriticalBorn.dyadicVonMangoldtMode (s_fn t) X)
          (CriticalBorn.dyadicSmoothMode (s_fn t) X)
        have hscale :
            ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
              2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) =
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α) := by
          dsimp only [pad_vm]
          rw [mul_assoc, ← Real.rpow_add hX_pos,
            show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
        linarith
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
        (hcont_vm.intervalIntegrable t₁ t₂) intervalIntegrable_const hpt_le
      rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc] at hm
      have hK_ge : (t₂ - t₁) * pad_vm X ≤ K_d := by
        dsimp only [K_d]
        have : 0 ≤ K_II + (t₂ - t₁) * K_I0 * (1 + Ω) := by positivity
        nlinarith
      exact hm.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  have hsup_le := zeroReSup_le_of_clockL1_dyadicMode_bound hσ0 hσ_q ht hΩ_nn hω_cont hω_bd
    hα0 hα_half hKd_pos hdyad
  dsimp only [α] at hsup_le
  linarith

/-- **`BalancedJetClearedModeTypeIIReading σ ω` is an exact `IsRuler` for `zetaZeroWidth` on
`[0, 1 / 2)` across all `0 < σ ≤ 1 / 4` and all `ω ∈ ℝ`:**
at any single complex frequency `s = 2σ + iω` up to and including the critical line
`σ = 1 / 4` (`Re s = 1 / 2`), shift-free pure Type-II power decay measures `zetaZeroWidth`. -/
theorem isRuler_balancedJetClearedModeTypeIIReading
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ω : ℝ) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedModeTypeIIReading σ ω) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup => (clockL1_of_zeroReSup_le hσ0 (by linarith) zero_lt_one 0 hβ_half hsup).2.2 ω,
    fun hpt => ?_⟩
  refine zeroReSup_le_of_clockL1_typeII hσ0 hσ_q (t₁ := 0) (t₂ := 1) zero_lt_one
    (ω_fn := fun _ => ω) continuous_const (abs_nonneg ω) (fun _ _ => le_rfl) hβ0 hβ_half ?_
  intro α hα0 hα_lt
  obtain ⟨K, hK_pos, hK⟩ := hpt α hα0 hα_lt
  refine ⟨K, hK_pos, fun X hX2 => ?_⟩
  dsimp only
  rw [intervalIntegral.integral_const, show (1 : ℝ) - 0 = 1 by norm_num, one_smul]
  exact hK X hX2

/-- **`BalancedJetClearedClockL1TypeIIReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth`
on `[0, 1 / 2)` across all `0 < σ ≤ 1 / 4`, `t₁ < t₂`, and `k₀ ∈ ℤ`:**
requires **zero** endpoint shift functions `(c₁ ≡ 0, c₀ = 0)` and holds even if `0 ∈ [t₁, t₂]`
or `k₀ = 0`. -/
theorem isRuler_balancedJetClearedClockL1TypeIIReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ht : t₁ < t₂) (k₀ : ℤ) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedClockL1TypeIIReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup => (clockL1_of_zeroReSup_le hσ0 (by linarith) ht k₀ hβ_half hsup).1,
    fun hL1 => ?_⟩
  set Ω : ℝ := |(k₀ : ℝ)| * max |t₁| |t₂|
  have hΩ_nn : 0 ≤ Ω := by dsimp only [Ω]; positivity
  have hΩ_bd : ∀ t ∈ Set.Icc t₁ t₂, |-((k₀ : ℝ) * t)| ≤ Ω := by
    intro t ht_m
    rw [abs_neg, abs_mul]
    have ht_abs : |t| ≤ max |t₁| |t₂| := abs_le.mpr
      ⟨by have := neg_le_abs t₁; linarith [ht_m.1, this, le_max_left |t₁| |t₂|],
       by have := le_abs_self t₂; linarith [ht_m.2, this, le_max_right |t₁| |t₂|]⟩
    exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  refine zeroReSup_le_of_clockL1_typeII hσ0 hσ_q ht
    (ω_fn := fun t : ℝ => -((k₀ : ℝ) * t)) (continuous_const.mul continuous_id).neg
    hΩ_nn hΩ_bd hβ0 hβ_half ?_
  intro α hα0 hα_lt
  obtain ⟨K, hK_pos, hK⟩ := hL1 α hα0 hα_lt
  refine ⟨K, hK_pos, fun X hX2 => ?_⟩
  have hfun : ∀ t : ℝ,
      (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) =
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    intro t; push_cast; ring
  dsimp only
  simp_rw [hfun]
  exact hK X hX2

/-- **`BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth`
on `[0, 1 / 2)` across all `0 < σ ≤ 1 / 4`, `t₁ < t₂`, and `k₀ ∈ ℤ`:**
contrasting `zetaFree_unshifted_rms_power_tendsto_zero_le_quarter` (where growing windows
`T_N = (N + 2)^θ` decay without `ζ`-input on `0 < σ ≤ 1 / 4`), fixed-window `L²([t₁, t₂])`
decay of `jetClearedDyadicTypeIIMode` on `0 < σ ≤ 1 / 4` measures the exact global zero width. -/
theorem isRuler_balancedJetClearedClockL2TypeIIReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ht : t₁ < t₂) (k₀ : ℤ) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  rw [isRuler_balancedJetClearedClockL1TypeIIReading hσ0 hσ_q ht k₀ β hβ]
  constructor
  · intro hL1
    have hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
      have hw := (isRuler_balancedJetClearedClockL1TypeIIReading hσ0 hσ_q ht k₀ β hβ).mpr hL1
      rwa [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)] at hw
    exact (clockL1_of_zeroReSup_le hσ0 (by linarith) ht k₀ hβ_half hsup).2.1
  · -- AM-GM `a ≤ a^2 / (2 ε) + ε / 2` at `ε = X^{1 - 2σ - α}` converts `L²([t₁, t₂])` into `L¹([t₁, t₂])`.
    intro hL2 α hα0 hα_lt
    obtain ⟨K₂, hK₂_pos, hK₂⟩ := hL2 α hα0 hα_lt
    refine ⟨(K₂ + (t₂ - t₁)) / 2, by positivity, fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
    set ε : ℝ := (X : ℝ) ^ (1 - 2 * σ - α)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hX_pos _
    let f_norm (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X U_X
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖
    have hf_cont : Continuous f_norm := by
      dsimp only [f_norm]
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact (continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
        (continuous_const.mul continuous_id).neg).2.2.norm
    have ham_gm : ∀ t ∈ Set.Icc t₁ t₂, f_norm t ≤ (1 / (2 * ε)) * (f_norm t ^ 2) + ε / 2 := by
      intro t _
      have hsq : 0 ≤ (f_norm t - ε) ^ 2 := sq_nonneg _
      have : (1 / (2 * ε)) * (f_norm t ^ 2) + ε / 2 - f_norm t = (f_norm t - ε) ^ 2 / (2 * ε) := by
        field_simp [hε_pos.ne']; try ring
      have hnn : 0 ≤ (f_norm t - ε) ^ 2 / (2 * ε) := div_nonneg hsq (by positivity)
      linarith
    have hint_sq : IntervalIntegrable
        (fun t : ℝ => (1 / (2 * ε)) * (f_norm t ^ 2)) volume t₁ t₂ :=
      (((hf_cont.pow 2).const_mul (1 / (2 * ε)))).intervalIntegrable t₁ t₂
    have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
      (hf_cont.intervalIntegrable t₁ t₂)
      (hint_sq.add (intervalIntegrable_const (c := ε / 2)))
      ham_gm
    rw [intervalIntegral.integral_add hint_sq (intervalIntegrable_const (c := ε / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
    have hb2 : (∫ t in t₁..t₂, f_norm t ^ 2) ≤ K₂ * ε ^ 2 := by
      have h := hK₂ X hX2
      have hpow2 : (X : ℝ) ^ (2 * (1 - 2 * σ - α)) = ε ^ 2 := by
        dsimp only [ε]
        rw [mul_comm 2 (1 - 2 * σ - α), Real.rpow_mul hX_pos.le, Real.rpow_two]
      rwa [hpow2] at h
    have h1 : (1 / (2 * ε)) * (∫ t in t₁..t₂, f_norm t ^ 2) ≤ (K₂ / 2) * ε := by
      calc (1 / (2 * ε)) * (∫ t in t₁..t₂, f_norm t ^ 2)
          ≤ (1 / (2 * ε)) * (K₂ * ε ^ 2) := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = (K₂ / 2) * ε := by field_simp [hε_pos.ne']; try ring
    calc (∫ t in t₁..t₂, f_norm t)
        ≤ (K₂ / 2) * ε + (t₂ - t₁) * (ε / 2) := by linarith
      _ = ((K₂ + (t₂ - t₁)) / 2) * ε := by ring

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for `BalancedJetClearedModeTypeIIReading`
across `0 < σ ≤ 1 / 4`, `ω ∈ ℝ`.** -/
theorem balancedJetClearedModeTypeIIReading_sub_69993_seed
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ω : ℝ) :
    BalancedJetClearedModeTypeIIReading σ ω (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := zeroReSup_le_69993_div_80000
    linarith
  exact (isRuler_balancedJetClearedModeTypeIIReading hσ0 hσ_q ω
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le

/-- **`BalancedJetClearedModeTypeIIReading σ ω 0` (`0 < σ ≤ 1 / 4`, `ω ∈ ℝ`) is unconditionally
equivalent to `RiemannHypothesis`.** -/
theorem balancedJetClearedModeTypeIIReading_zero_iff_riemannHypothesis
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ω : ℝ) :
    BalancedJetClearedModeTypeIIReading σ ω 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_balancedJetClearedModeTypeIIReading hσ0 hσ_q ω 0 ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

/-- **Shift-free compact-window `L²` pure Type-II equivalence (`0 < σ ≤ 1 / 4`, `t₁ < t₂`, `k₀ ∈ ℤ`):**
`BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis`. -/
theorem balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ_q : σ ≤ 1 / 4) (ht : t₁ < t₂) (k₀ : ℤ) :
    BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_balancedJetClearedClockL2TypeIIReading hσ0 hσ_q ht k₀ 0 ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩


/-! ### Part 4: Sharp `σ = 1 / 4` Dyadic Blind-Lattice Obstruction on `1 / 4 < σ < 1 / 2` -/

/-- Dyadic blind-lattice frequency `ρ_k = 2σ + i(ω + 2π k / log 2)`, whose ratio `ρ_k - s = i 2π k / log 2`
is periodic of period `log 2` in `log u`. -/
def dyadicBlindLatticeExponent (σ ω : ℝ) (k : ℤ) : ℂ :=
  ((2 * σ : ℝ) : ℂ) + ((ω + 2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I

/-- Bounded arithmetic sequence `a_k(n) = 1 + n^{ρ_k - 1}` (`a_k(0) = 0`) realizing a planted
off-line power wave invisible to the single dyadic mode `s = 2σ + iω` on `1 / 4 < σ < 1 / 2`. -/
def dyadicBlindLatticeSeq (σ ω : ℝ) (k : ℤ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else 1 + (n : ℂ) ^ (dyadicBlindLatticeExponent σ ω k - 1)

/-- **Exact dyadic integral annihilation on the blind lattice (`X > 0`, `k ≠ 0`):**
for `s = 2σ + iω` and `ρ_k = dyadicBlindLatticeExponent σ ω k`, `(2 X)^{ρ_k - s} = X^{ρ_k - s}`,
so `∫_X^{2X} u^{ρ_k - 1 - s} du = 0` identically. -/
theorem integral_dyadicBlindLattice_eq_zero
    (σ ω : ℝ) {k : ℤ} (hk : k ≠ 0) {X : ℝ} (hX : 0 < X) :
    (∫ u in X..(2 * X),
      (u : ℂ) ^ (dyadicBlindLatticeExponent σ ω k - 1 -
        (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))) = 0 := by
  set η : ℝ := 2 * Real.pi * (k : ℝ) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη_ne : η ≠ 0 := by
    dsimp only [η]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr hk)) hlog2_pos.ne'
  have hc_ne : (η : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hη_ne) Complex.I_ne_zero
  have hexp_eq :
      dyadicBlindLatticeExponent σ ω k - 1 - (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) =
        (η : ℂ) * Complex.I - 1 := by
    unfold dyadicBlindLatticeExponent
    dsimp only [η]
    push_cast; ring
  rw [hexp_eq]
  have hle : X ≤ 2 * X := by linarith
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ((η : ℂ) * Complex.I - 1)) (Set.Icc X (2 * X)) :=
    fun u hu =>
      (Complex.continuousAt_ofReal_cpow_const u ((η : ℂ) * Complex.I - 1)
        (Or.inr (by linarith [hu.1, hX]))).continuousWithinAt
  have hd : ∀ u ∈ Set.uIcc X (2 * X),
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ ((η : ℂ) * Complex.I) / ((η : ℂ) * Complex.I))
        ((u : ℂ) ^ ((η : ℂ) * Complex.I - 1)) u := by
    intro u hu; rw [Set.uIcc_of_le hle] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hX hu.1
    exact ((hasDerivAt_ofReal_cpow_const_pos_local (c := (η : ℂ) * Complex.I) hu0).div_const
      ((η : ℂ) * Complex.I)).congr_deriv (mul_div_cancel_left₀ _ hc_ne)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hle),
    ofReal_mul_cpow_local zero_lt_two hX ((η : ℂ) * Complex.I)]
  have h2_one : ((2 : ℝ) : ℂ) ^ ((η : ℂ) * Complex.I) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℝ) : ℂ) ≠ 0),
      ← Complex.ofReal_log zero_le_two]
    have hmul : (Real.log 2 : ℂ) * ((η : ℂ) * Complex.I) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [η]
      have hl2 : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
      push_cast; field_simp [hl2]; try ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2_one, one_mul, sub_self]

/-- **Sharp `σ = 1 / 4` dyadic blind-lattice obstruction (`1 / 4 < σ < 1 / 2`, `ω ∈ ℝ`, `k ≠ 0`):**
above `σ = 1 / 4` (`Re s = 2σ > 1 / 2`), the bounded sequence `dyadicBlindLatticeSeq σ ω k`
(`‖a_k(n)‖ ≤ 2`) has dyadic mode discrepancy `O(X^{-2σ}) ≤ O(X^{1 - 2σ - α})` across **every**
`0 < α < 1 / 2` at `s = 2σ + iω`, yet its unweighted cumulative discrepancy grows as `≍ N^{2σ}`,
violating `O(N^{1 - α})` for every `1 - 2σ < α < 1 / 2`. -/
theorem dyadicBlindLattice_obstruction_above_quarter
    {σ : ℝ} (hσ_lo : 1 / 4 < σ) (hσ_hi : σ < 1 / 2) (ω : ℝ) {k : ℤ} (hk : k ≠ 0) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    (∀ n : ℕ, ‖dyadicBlindLatticeSeq σ ω k n‖ ≤ 2) ∧
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ {α : ℝ}, 0 < α → α < 1 / 2 → ∀ X : ℕ, 2 ≤ X →
      ‖(∑ n ∈ Finset.Ico X (2 * X), dyadicBlindLatticeSeq σ ω k n * (n : ℂ) ^ (-s)) -
          CriticalBorn.dyadicSmoothMode s X‖ ≤
        C_dyad * (X : ℝ) ^ (1 - 2 * σ - α)) ∧
    (∃ c₀ C_pref : ℝ, 0 < c₀ ∧ 0 < C_pref ∧ ∀ N : ℕ, 1 ≤ N →
      c₀ * (N : ℝ) ^ (2 * σ) - C_pref ≤
        ‖∑ n ∈ Finset.Icc 1 N, (dyadicBlindLatticeSeq σ ω k n - 1)‖) ∧
    (∀ {α K : ℝ}, 1 - 2 * σ < α → α < 1 / 2 → 0 < K →
      ¬ (∀ N : ℕ, 1 ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N, (dyadicBlindLatticeSeq σ ω k n - 1)‖ ≤
          K * (N : ℝ) ^ (1 - α))) := by
  intro s
  have hσ0 : 0 < σ := by linarith
  set ρ : ℂ := dyadicBlindLatticeExponent σ ω k
  set η : ℝ := 2 * Real.pi * (k : ℝ) / Real.log 2
  have hρ_re : ρ.re = 2 * σ := by
    simp only [ρ, dyadicBlindLatticeExponent, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero]
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; rw [hρ_re, Complex.zero_re] at this; linarith
  have hρ_norm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne0
  have hexp_diff : ρ - 1 - s = (η : ℂ) * Complex.I - 1 := by
    dsimp only [ρ, s, η]; unfold dyadicBlindLatticeExponent; push_cast; ring
  -- (1) Uniform boundedness `‖a_k(n)‖ ≤ 2`.
  have hbdd : ∀ n : ℕ, ‖dyadicBlindLatticeSeq σ ω k n‖ ≤ 2 := by
    intro n
    unfold dyadicBlindLatticeSeq
    split_ifs with h0
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
      have htri := norm_add_le (1 : ℂ) ((n : ℂ) ^ (ρ - 1))
      rw [norm_one, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1),
        Complex.sub_re, hρ_re, Complex.one_re] at htri
      have hr : (n : ℝ) ^ (2 * σ - 1) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
          (by linarith)).trans_eq (Real.rpow_zero _)
      rw [Complex.ofReal_natCast] at htri
      dsimp only [ρ] at htri
      linarith
  -- (2) Dyadic mode discrepancy `O(X^{-2σ}) ≤ O(X^{1 - 2σ - α})` across ALL `0 < α < 1 / 2`.
  have hdyad_part :
      ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ {α : ℝ}, 0 < α → α < 1 / 2 → ∀ X : ℕ, 2 ≤ X →
        ‖(∑ n ∈ Finset.Ico X (2 * X), dyadicBlindLatticeSeq σ ω k n * (n : ℂ) ^ (-s)) -
            CriticalBorn.dyadicSmoothMode s X‖ ≤
          C_dyad * (X : ℝ) ^ (1 - 2 * σ - α) := by
    set C_dyad : ℝ := (2 + ‖s‖ * (1 + 1 / (2 * σ))) + 2 * (1 + |η|) + 1
    refine ⟨C_dyad, by dsimp only [C_dyad]; positivity, ?_⟩
    intro α hα0 hα_half X hX2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hsplit :
        (∑ n ∈ Finset.Ico X (2 * X), dyadicBlindLatticeSeq σ ω k n * (n : ℂ) ^ (-s)) -
          CriticalBorn.dyadicSmoothMode s X =
        ((∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s X) +
          ∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1) := by
      have hc : ∀ n ∈ Finset.Ico X (2 * X),
          dyadicBlindLatticeSeq σ ω k n * (n : ℂ) ^ (-s) =
            (n : ℂ) ^ (-s) + (n : ℂ) ^ ((η : ℂ) * Complex.I - 1) := by
        intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        unfold dyadicBlindLatticeSeq
        rw [if_neg (by omega), add_mul, one_mul, ← Complex.cpow_add _ _ hne,
          ← sub_eq_add_neg, hexp_diff]
      rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    have hf1 := fiber_cpow_sum_approx_local hσ0 hσ_hi ω le_rfl hX1
    dsimp only at hf1
    have hico_eq : Finset.Ico ((X - 1) / 1 + 1) ((2 * X - 1) / 1 + 1) = Finset.Ico X (2 * X) := by
      ext m; simp only [Finset.mem_Ico]; omega
    simp only [hico_eq, Nat.cast_one, Complex.one_cpow, one_mul, div_one,
      Complex.ofReal_one, mul_one] at hf1
    -- Blind-lattice sum minus its zero integral `∫_X^{2X} u^{iη - 1} du = 0`.
    have hint0 := integral_dyadicBlindLattice_eq_zero σ ω hk hX_pos
    rw [hexp_diff] at hint0
    have hcont_η : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
        IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ ((η : ℂ) * Complex.I - 1)) volume A B :=
      fun A B hA hAB =>
        (continuousOn_ofReal_cpow_Icc_ge_one_local ((η : ℂ) * Complex.I - 1) hA).intervalIntegrable_of_Icc hAB
    have hadj_η : ∀ K : ℕ, X ≤ K →
        (∑ n ∈ Finset.Ico X K, ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ ((η : ℂ) * Complex.I - 1)) =
          ∫ u in (X : ℝ)..(K : ℝ), (u : ℂ) ^ ((η : ℂ) * Complex.I - 1) := by
      intro K hXK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hXK
      induction d with
      | zero => simp
      | succ d ih =>
        have hXd : X ≤ X + d := by omega
        rw [show X + (d + 1) = (X + d) + 1 by omega, Finset.sum_Ico_succ_top hXd, ih hXd]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_η (X : ℝ) ((X + d : ℕ) : ℝ) hX_ge1 (by exact_mod_cast hXd))
          (hcont_η ((X + d : ℕ) : ℝ) (((X + d) + 1 : ℕ) : ℝ)
            (by exact_mod_cast (le_trans hX1 hXd)) (by exact_mod_cast (Nat.le_succ _)))
    have hblind_bd :
        ‖∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1)‖ ≤
          2 * (1 + |η|) * (X : ℝ) ^ (-1 : ℝ) := by
      rw [← sub_zero (∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1)),
        ← hint0, show (2 * (X : ℝ)) = ((2 * X : ℕ) : ℝ) by push_cast; ring,
        ← hadj_η (2 * X) (by omega), ← Finset.sum_sub_distrib]
      have hunit : ∀ n ∈ Finset.Ico X (2 * X),
          ‖(n : ℂ) ^ ((η : ℂ) * Complex.I - 1) -
              ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ ((η : ℂ) * Complex.I - 1)‖ ≤
            (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) := by
        intro n hn
        have hnX : X ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
        have hconst_int : (n : ℂ) ^ ((η : ℂ) * Complex.I - 1) =
            ∫ _u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1) := by
          rw [intervalIntegral.integral_const,
            show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_smul]
        rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_η (n : ℝ) ((n + 1 : ℕ) : ℝ) hn_ge1 hn_le)]
        have hdiff_u : ∀ u ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            ‖(n : ℂ) ^ ((η : ℂ) * Complex.I - 1) - (u : ℂ) ^ ((η : ℂ) * Complex.I - 1)‖ ≤
              (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) := by
          intro u hu
          have hint_v : IntervalIntegrable
              (fun v : ℝ => ((η : ℂ) * Complex.I - 1) * (v : ℂ) ^ (((η : ℂ) * Complex.I - 1) - 1))
              volume (n : ℝ) u :=
            (continuousOn_const.mul
              (continuousOn_ofReal_cpow_Icc_ge_one_local (((η : ℂ) * Complex.I - 1) - 1)
                hn_ge1)).intervalIntegrable_of_Icc hu.1
          have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) u,
              HasDerivAt (fun y : ℝ => (y : ℂ) ^ ((η : ℂ) * Complex.I - 1))
                (((η : ℂ) * Complex.I - 1) * (v : ℂ) ^ (((η : ℂ) * Complex.I - 1) - 1)) v := by
            intro v hv; rw [Set.uIcc_of_le hu.1] at hv
            exact hasDerivAt_ofReal_cpow_const_pos_local (lt_of_lt_of_le hn_pos hv.1)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
          rw [← neg_sub ((u : ℂ) ^ ((η : ℂ) * Complex.I - 1)) ((n : ℂ) ^ ((η : ℂ) * Complex.I - 1)),
            norm_neg, show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
          have hf_v : ∀ v ∈ Set.uIoc (n : ℝ) u,
              ‖((η : ℂ) * Complex.I - 1) * (v : ℂ) ^ (((η : ℂ) * Complex.I - 1) - 1)‖ ≤
                (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) := fun v hv => by
            rw [Set.uIoc_of_le hu.1] at hv
            have hv_ge_X : (X : ℝ) ≤ v := le_trans (by exact_mod_cast hnX) hv.1.le
            have hv0 : 0 < v := lt_of_lt_of_le hX_pos hv_ge_X
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
            have hre_2 : (((η : ℂ) * Complex.I - 1) - 1).re = -2 := by simp; norm_num
            rw [hre_2]
            have hc_le : ‖(η : ℂ) * Complex.I - 1‖ ≤ 1 + |η| := by
              have ht := norm_sub_le ((η : ℂ) * Complex.I) 1
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, norm_one] at ht
              linarith
            exact mul_le_mul hc_le
              (Real.rpow_le_rpow_of_nonpos hX_pos hv_ge_X (by norm_num))
              (Real.rpow_nonneg hv0.le _) (by positivity)
          have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hm_v
          have hlen : u - (n : ℝ) ≤ 1 := by
            have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            linarith [hu.2, this]
          calc ‖∫ v in (n : ℝ)..u, ((η : ℂ) * Complex.I - 1) * (v : ℂ) ^ (((η : ℂ) * Complex.I - 1) - 1)‖
              ≤ (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) * (u - (n : ℝ)) := hm_v
            _ ≤ (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = (1 + |η|) * (X : ℝ) ^ (-2 : ℝ) := mul_one _
        have hm_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (1 + |η|) * (X : ℝ) ^ (-2 : ℝ)) fun u hu => by
            rw [Set.uIoc_of_le hn_le] at hu
            exact hdiff_u u ⟨hu.1.le, hu.2⟩
        rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_int
      calc ‖∑ n ∈ Finset.Ico X (2 * X),
              ((n : ℂ) ^ ((η : ℂ) * Complex.I - 1) -
                ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ ((η : ℂ) * Complex.I - 1))‖
          ≤ ∑ _n ∈ Finset.Ico X (2 * X), ((1 + |η|) * (X : ℝ) ^ (-2 : ℝ)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hunit)
        _ = (X : ℝ) * ((1 + |η|) * (X : ℝ) ^ (-2 : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]
        _ ≤ 2 * (1 + |η|) * (X : ℝ) ^ (-1 : ℝ) := by
            have hrp : (X : ℝ) ^ (-1 : ℝ) = (X : ℝ) * (X : ℝ) ^ (-2 : ℝ) := by
              rw [show (-1 : ℝ) = 1 + (-2 : ℝ) by norm_num, Real.rpow_add hX_pos, Real.rpow_one]
            calc (X : ℝ) * ((1 + |η|) * (X : ℝ) ^ (-2 : ℝ))
                = (1 + |η|) * ((X : ℝ) * (X : ℝ) ^ (-2 : ℝ)) := by ring
              _ = (1 + |η|) * (X : ℝ) ^ (-1 : ℝ) := by rw [← hrp]
              _ ≤ 2 * (1 + |η|) * (X : ℝ) ^ (-1 : ℝ) := by
                  have : 0 ≤ (1 + |η|) * (X : ℝ) ^ (-1 : ℝ) := by positivity
                  linarith
    have hpow1 : (X : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hpow2 : (X : ℝ) ^ (-1 : ℝ) ≤ (X : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have htri := norm_add_le
      ((∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s X)
      (∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1))
    have hb1 : ‖(∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ (-s)) - CriticalBorn.dyadicSmoothMode s X‖ ≤
        (2 + ‖s‖ * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (1 - 2 * σ - α) :=
      hf1.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have hb2 : ‖∑ n ∈ Finset.Ico X (2 * X), (n : ℂ) ^ ((η : ℂ) * Complex.I - 1)‖ ≤
        (2 * (1 + |η|)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
      hblind_bd.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    have hpad : 0 ≤ (X : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_nonneg hX_pos.le _
    dsimp only [C_dyad]
    linarith [htri, hb1, hb2, hpad,
      show (2 + ‖s‖ * (1 + 1 / (2 * σ))) * (X : ℝ) ^ (1 - 2 * σ - α) +
          (2 * (1 + |η|)) * (X : ℝ) ^ (1 - 2 * σ - α) + (X : ℝ) ^ (1 - 2 * σ - α) =
        ((2 + ‖s‖ * (1 + 1 / (2 * σ))) + 2 * (1 + |η|) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
  -- (3) Cumulative unweighted discrepancy `‖∑_{1 ≤ n ≤ N} n^{ρ - 1}‖ ≥ (1 / ‖ρ‖) N^{2σ} - C_pref`.
  set C_pref : ℝ := 1 + 1 / ‖ρ‖ + ‖ρ - 1‖ * (1 + 1 / (1 - 2 * σ)) + 1
  have hC_pref_pos : 0 < C_pref := by
    dsimp only [C_pref]
    have : 0 < 1 - 2 * σ := by linarith
    positivity
  have hpref_part :
      ∀ N : ℕ, 1 ≤ N →
        (1 / ‖ρ‖) * (N : ℝ) ^ (2 * σ) - C_pref ≤
          ‖∑ n ∈ Finset.Icc 1 N, (dyadicBlindLatticeSeq σ ω k n - 1)‖ := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have hsplit_N : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega
    have hc_seq : ∀ n ∈ Finset.Icc 1 N,
        dyadicBlindLatticeSeq σ ω k n - 1 = (n : ℂ) ^ (ρ - 1) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      unfold dyadicBlindLatticeSeq
      rw [if_neg (by omega), add_sub_cancel_left]
    rw [Finset.sum_congr rfl hc_seq, hsplit_N, Finset.sum_insert (by simp)]
    have hcont_ρ : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
        IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (ρ - 1)) volume A B := fun A B hA hAB =>
      (continuousOn_ofReal_cpow_Icc_ge_one_local (ρ - 1) hA).intervalIntegrable_of_Icc hAB
    have hint_val :
        (∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1)) = ((N : ℂ) ^ ρ - 1) / ρ := by
      have hd : ∀ u ∈ Set.uIcc (1 : ℝ) (N : ℝ),
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ ρ / ρ) ((u : ℂ) ^ (ρ - 1)) u := by
        intro u hu; rw [Set.uIcc_of_le hN_ge1] at hu
        have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        exact ((hasDerivAt_ofReal_cpow_const_pos_local (c := ρ) hu0).div_const ρ).congr_deriv
          (mul_div_cancel_left₀ _ hρ_ne0)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_ρ 1 (N : ℝ) le_rfl hN_ge1),
        Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_natCast, sub_div]
    have hadj_ρ : ∀ K : ℕ, 1 ≤ K →
        (∑ n ∈ Finset.Ico 1 K, ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (ρ - 1)) =
          ∫ u in (1 : ℝ)..(K : ℝ), (u : ℂ) ^ (ρ - 1) := by
      intro K hK1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK1
      induction d with
      | zero => simp
      | succ d ih =>
        have h1d : 1 ≤ 1 + d := by omega
        rw [show 1 + (d + 1) = (1 + d) + 1 by omega, Finset.sum_Ico_succ_top h1d, ih h1d]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_ρ 1 ((1 + d : ℕ) : ℝ) le_rfl (by exact_mod_cast h1d))
          (hcont_ρ ((1 + d : ℕ) : ℝ) (((1 + d) + 1 : ℕ) : ℝ)
            (by exact_mod_cast h1d) (by exact_mod_cast (Nat.le_succ _)))
    have hdisc_err :
        ‖(∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) - ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1)‖ ≤
          ‖ρ - 1‖ * (1 + 1 / (1 - 2 * σ)) := by
      rw [← hadj_ρ N hN1, ← Finset.sum_sub_distrib]
      have hunit : ∀ n ∈ Finset.Ico 1 N,
          ‖(n : ℂ) ^ (ρ - 1) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (ρ - 1)‖ ≤
            ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
        have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ n)
        have hconst_int : (n : ℂ) ^ (ρ - 1) =
            ∫ _u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℂ) ^ (ρ - 1) := by
          rw [intervalIntegral.integral_const,
            show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_smul]
        rw [hconst_int, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_ρ (n : ℝ) ((n + 1 : ℕ) : ℝ) hn_ge1 hn_le)]
        have hdiff_u : ∀ u ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            ‖(n : ℂ) ^ (ρ - 1) - (u : ℂ) ^ (ρ - 1)‖ ≤
              ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) := by
          intro u hu
          have hint_v : IntervalIntegrable
              (fun v : ℝ => (ρ - 1) * (v : ℂ) ^ ((ρ - 1) - 1)) volume (n : ℝ) u :=
            (continuousOn_const.mul
              (continuousOn_ofReal_cpow_Icc_ge_one_local ((ρ - 1) - 1) hn_ge1)).intervalIntegrable_of_Icc hu.1
          have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) u,
              HasDerivAt (fun y : ℝ => (y : ℂ) ^ (ρ - 1)) ((ρ - 1) * (v : ℂ) ^ ((ρ - 1) - 1)) v := by
            intro v hv; rw [Set.uIcc_of_le hu.1] at hv
            exact hasDerivAt_ofReal_cpow_const_pos_local (lt_of_lt_of_le hn_pos hv.1)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
          rw [← neg_sub ((u : ℂ) ^ (ρ - 1)) ((n : ℂ) ^ (ρ - 1)), norm_neg,
            show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
          have hf_v : ∀ v ∈ Set.uIoc (n : ℝ) u,
              ‖(ρ - 1) * (v : ℂ) ^ ((ρ - 1) - 1)‖ ≤
                ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) := fun v hv => by
            rw [Set.uIoc_of_le hu.1] at hv
            have hv0 : 0 < v := lt_of_lt_of_le hn_pos hv.1.le
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
            have hre_v : ((ρ - 1) - 1).re = -(1 - 2 * σ) - 1 := by
              simp only [Complex.sub_re, hρ_re, Complex.one_re]; ring
            rw [hre_v]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hn_pos hv.1.le (by linarith)) (norm_nonneg _)
          have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const hf_v
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hm_v
          have hlen : u - (n : ℝ) ≤ 1 := by
            have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            linarith [hu.2, this]
          calc ‖∫ v in (n : ℝ)..u, (ρ - 1) * (v : ℂ) ^ ((ρ - 1) - 1)‖
              ≤ ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) * (u - (n : ℝ)) := hm_v
            _ ≤ ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) * 1 :=
                mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1) := mul_one _
        have hm_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := ‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1)) fun u hu => by
            rw [Set.uIoc_of_le hn_le] at hu
            exact hdiff_u u ⟨hu.1.le, hu.2⟩
        rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_int
      have hsum_bd := sum_Ico_rpow_neg_one_sub_le_local (M₁ := 1) (M₂ := N)
        (by linarith : 0 < 1 - 2 * σ) (le_rfl : 1 ≤ 1)
      rw [Nat.cast_one, Real.one_rpow, mul_one] at hsum_bd
      calc ‖∑ n ∈ Finset.Ico 1 N,
              ((n : ℂ) ^ (ρ - 1) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (ρ - 1))‖
          ≤ ∑ n ∈ Finset.Ico 1 N, (‖ρ - 1‖ * (n : ℝ) ^ (-(1 - 2 * σ) - 1)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hunit)
        _ = ‖ρ - 1‖ * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 - 2 * σ) - 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ‖ρ - 1‖ * (1 + 1 / (1 - 2 * σ)) :=
            mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
    have htop_le1 : ‖(N : ℂ) ^ (ρ - 1)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
        Complex.sub_re, hρ_re, Complex.one_re]
      exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
    have hmain_norm : ‖(N : ℂ) ^ ρ / ρ‖ = (1 / ‖ρ‖) * (N : ℝ) ^ (2 * σ) := by
      rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos,
        hρ_re, one_div_mul_eq_div]
    have hdecomp_N :
        (N : ℂ) ^ ρ / ρ =
          ((N : ℂ) ^ (ρ - 1) + ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) -
            ((N : ℂ) ^ (ρ - 1) +
              ((∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) - ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1)) -
              1 / ρ) := by
      rw [hint_val, sub_div]; ring
    have htri1 := norm_sub_le
      ((N : ℂ) ^ (ρ - 1) + ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1))
      ((N : ℂ) ^ (ρ - 1) +
        ((∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) - ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1)) -
        1 / ρ)
    rw [← hdecomp_N, hmain_norm] at htri1
    have htri2 := norm_sub_le
      ((N : ℂ) ^ (ρ - 1) +
        ((∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) - ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1)))
      (1 / ρ)
    have htri3 := norm_add_le
      ((N : ℂ) ^ (ρ - 1))
      ((∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (ρ - 1)) - ∫ u in (1 : ℝ)..(N : ℝ), (u : ℂ) ^ (ρ - 1))
    rw [norm_div, norm_one] at htri2
    dsimp only [C_pref]
    linarith
  refine ⟨hbdd, hdyad_part, ⟨1 / ‖ρ‖, C_pref, by positivity, hC_pref_pos, hpref_part⟩, ?_⟩
  -- (4) Defeats every `O(N^{1 - α})` reconstruction for `1 - 2σ < α < 1 / 2`.
  intro α K hα_lo _hα_hi hK_pos hall
  set δ_gap : ℝ := 2 * σ - (1 - α)
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hlim_top : Tendsto (fun N : ℕ => (N : ℝ) ^ δ_gap) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hlim_top.eventually_ge_atTop (‖ρ‖ * (K + C_pref + 1))))
  obtain ⟨hN0_ge1, hpow_ge⟩ := hN₀ N₀ le_rfl
  change ‖ρ‖ * (K + C_pref + 1) ≤ (N₀ : ℝ) ^ δ_gap at hpow_ge
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN0_ge1
  have hN0_ge1_r : (1 : ℝ) ≤ (N₀ : ℝ) := Nat.one_le_cast.mpr hN0_ge1
  have hlo := hpref_part N₀ hN0_ge1
  have hhi := hall N₀ hN0_ge1
  have hpow_split : (N₀ : ℝ) ^ (2 * σ) = (N₀ : ℝ) ^ δ_gap * (N₀ : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hN0_pos]; congr 1; dsimp only [δ_gap]; ring
  have h1α_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ (1 - α) := Real.one_le_rpow hN0_ge1_r (by linarith)
  have hdiv_ge : K + C_pref + 1 ≤ (1 / ‖ρ‖) * (N₀ : ℝ) ^ δ_gap := by
    rw [one_div_mul_eq_div, le_div_iff₀' hρ_norm_pos]
    exact hpow_ge
  have hstrict : K * (N₀ : ℝ) ^ (1 - α) < (1 / ‖ρ‖) * (N₀ : ℝ) ^ (2 * σ) - C_pref := by
    rw [hpow_split, ← mul_assoc]
    have hm := mul_le_mul_of_nonneg_right hdiv_ge (Real.rpow_nonneg hN0_pos.le (1 - α))
    have hC_le : C_pref ≤ C_pref * (N₀ : ℝ) ^ (1 - α) := by
      nlinarith [hC_pref_pos, h1α_ge1]
    nlinarith [hm, hC_le, h1α_ge1]
  linarith

#print axioms dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII
#print axioms norm_jetClearedDyadicTypeIMode_sub_smoothMode_le
#print axioms rh_jetClearedDyadicTypeIIMode_decoupled_all_alpha
#print axioms isRuler_balancedJetClearedModeTypeIIReading
#print axioms isRuler_balancedJetClearedClockL1TypeIIReading
#print axioms isRuler_balancedJetClearedClockL2TypeIIReading
#print axioms balancedJetClearedModeTypeIIReading_sub_69993_seed
#print axioms balancedJetClearedModeTypeIIReading_zero_iff_riemannHypothesis
#print axioms balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis
#print axioms integral_dyadicBlindLattice_eq_zero
#print axioms dyadicBlindLattice_obstruction_above_quarter

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end

