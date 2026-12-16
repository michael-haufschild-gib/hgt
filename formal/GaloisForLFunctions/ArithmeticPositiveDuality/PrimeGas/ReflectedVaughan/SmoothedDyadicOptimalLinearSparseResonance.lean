import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.JetClearedHeathBrownAndMinimaxRigidity
import GaloisForLFunctions.HTGeometry.SmoothWeightPerron
import GaloisForLFunctions.RHTower.Sieve.VaughanBlockDecomposition
import GaloisForLFunctions.RHTower.Sieve.VaughanTypeIICoefficients

/-!
# Smoothed Dyadic Mellin Localization, Three-Factor Single-Block Pigeonhole Dominance, and Optimal Linear `α < θ ≤ 1` `ζ`-Free Sparse Resonance Across All `0 < α < 1 / 2`

This module resolves the sharp-cutoff `2α - 1 / 3` Perron bottleneck identified by the minimax
rigidity theorem of `JetClearedHeathBrownAndMinimaxRigidity` on `1 / 3 < α < 1 / 2` without
invoking `riemannZeta`, `zeroReSup`, or the Prime Number Theorem:

1. **Unimodal total-variation `2` envelope, entire real-positive Mellin symbol, and all-order
   vertical decay (`smoothDyadicWindow_properties_and_totalVariation`,
   `norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix`,
   `smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode`,
   `exists_bound_smoothDyadicMellinSymbol_strip`,
   `smoothDyadicWindow_eq_mellin_integral`)**:
   - The scale-free `C^∞` dyadic window `w₀(y) = smoothWeight 2 1 y - smoothWeight 1 1 y` vanishes
     on `(-∞, 1] ∪ [3, ∞)`, satisfies `0 ≤ w₀ ≤ 1` and `w₀(2) = 1`, is `MonotoneOn` `[1, 2]` and
     `AntitoneOn` `[2, 3]`, and has exact discrete total variation `2` across `[X, 3 X)` for every
     `X ≥ 1`, transferring arbitrary prefix bounds on `[X, N)` (`X + 1 ≤ N ≤ 3 X`) by Abel
     summation with factor `2`.
   - Its Mellin symbol `Φ_sm(z) = ∫_1^3 w₀(y) y^{z - 1} dy` is entire on `ℂ`, strictly positive on
     `ℝ` (eliminating the `σ = 1 / 4` sharp-dyadic real-line blind-lattice zero), satisfies
     `S_sm(s, X) = X^{1 - s} Φ_sm(1 - s)`, decays faster than `(1 + |η|)^{-(j + 1)}` for every
     `j : ℕ` on compact vertical strips `0 < c₀ ≤ c ≤ c₁`, and inverts pointwise to `w₀(n / X)`
     across `n, X ≥ 1` and `c > 0`.

2. **Three-factor single-block Montgomery–Vaughan simplex dominance
   (`simplexDominanceGap_pos`,
   `twoFactor_highTypeII_simplex_dominance`,
   `threeFactor_largeBox_simplex_dominance`)**:
   - Across all `0 < α < 1 / 2` and `α < β ≤ 1`, setting
     `η₀(α, β) = (1 / 3) min(1 - 2α, 1 / 2 + β - 2α, 2(β - α)) > 0`, both every `2`-factor high
     Type-II simplex vector `(ν₁, ν₂)` (`ν₁ + ν₂ = 1`, `ν_i ≥ min(1 / 2, 1 - β)`) with
     `a₁ + a₂ ≤ α` and every `3`-factor large-box simplex vector `(ν₁, ν₂, ν₃)`
     (`ν₁ + ν₂ + ν₃ = 1`, `ν₁, ν₂ ≤ min(1 / 2, 1 - β)`, `ν₁ + ν₂ ≥ 1 - β`) with
     `a₁ + a₂ + a₃ ≤ α` admit a single factor `i` satisfying
     `max(β - ν_i + 2 a_i, 2 a_i) ≤ β - η₀(α, β) < β`.

3. **Optimal linear `α < θ ≤ 1` unconditional `ζ`-free sparse resonance across all `0 < σ < 1 / 2`
   and all `0 < α < 1 / 2`
   (`tendsto_zero_smoothedDyadic_largeValues_optimal_linear`)**:
   - Combining `(V_X, V_X)` Vaughan decomposition weighted by `w₀(n / X)`, total-variation-`2`
     Kuzmin–Landau cancellation on Type-I and small `3`-factor boxes, fixed-abscissa `c = 1`
     all-order Mellin localization `|η| ≤ X^δ` (`δ = η₀ / 32`), `(2 X^δ + 2)`-thinning of shifted
     `1`-separated ordinates, and Part 2's single-factor Montgomery–Vaughan pigeonhole proves
     `|S(X)| / X^θ → 0` unconditionally across **every** `0 < σ < 1 / 2`, **every**
     `0 < α < 1 / 2`, and **every** `α < θ ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Unimodal Total-Variation `2` Envelope and Scale-Free All-Order Mellin Symbol -/

/-- Scale-free `C^∞` dyadic cutoff `w₀(y) = smoothWeight 2 1 y - smoothWeight 1 1 y`, supported in
`(1, 3)` with peak `w₀(2) = 1`. -/
def smoothDyadicWindow (y : ℝ) : ℝ :=
  GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y -
    GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y

/-- Smoothed dyadic von Mangoldt Dirichlet mode
`D_{Λ, sm}(s, X) = ∑_{n = X}^{3 X} Λ(n) w₀(n / X) n^{-s}`. -/
def smoothedDyadicVonMangoldtMode (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc X (3 * X),
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- Smoothed dyadic reference integral `S_sm(s, X) = ∫_X^{3 X} w₀(u / X) u^{-s} du`. -/
def smoothedDyadicSmoothMode (s : ℂ) (X : ℕ) : ℂ :=
  ∫ u in (X : ℝ)..(3 * (X : ℝ)),
    ((smoothDyadicWindow (u / (X : ℝ)) : ℝ) : ℂ) * (u : ℂ) ^ (-s)

/-- Entire Mellin symbol `Φ_sm(z) = ∫_1^3 w₀(y) y^{z - 1} dy` of `smoothDyadicWindow`. -/
def smoothDyadicMellinSymbol (z : ℂ) : ℂ :=
  ∫ y in (1 : ℝ)..(3 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)

private lemma ofReal_mul_cpow_sm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1; ring

private lemma ofReal_div_cpow_sm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_sm hq hy z, div_mul_cancel₀ x hy.ne']

private lemma smoothDyadicWindow_eq_smoothTransition_sub (y : ℝ) :
    smoothDyadicWindow y = Real.smoothTransition (y - 1) - Real.smoothTransition (y - 2) := by
  unfold smoothDyadicWindow GaloisForLFunctions.HTGeometry.smoothWeight
  have h1 : (1 : ℝ)⁻¹ * (y + -1) = y - 1 := by ring
  have h2 : (1 : ℝ)⁻¹ * (y + -2) = y - 2 := by ring
  rw [h1, h2]
  ring

private lemma telescoping_sum_Ico_add {a : ℕ} (k : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico a (a + k), (g (n + 1) - g n)) = g (a + k) - g a := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]
      ring

private lemma telescoping_sum_Ico_sub {a : ℕ} (k : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico a (a + k), (g n - g (n + 1))) = g a - g (a + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]
      ring

/-- **Unimodal `C^∞` envelope and exact discrete total variation `2` of `smoothDyadicWindow`:**
`w₀ ∈ C^∞(ℝ)` vanishes on `(-∞, 1] ∪ [3, ∞)`, satisfies `0 ≤ w₀ ≤ 1` and `w₀(2) = 1`, is
non-decreasing on `[1, 2]` and non-increasing on `[2, 3]`, and has discrete total variation `2`
across `[X, 3 X)` for every `X ≥ 1`. -/
theorem smoothDyadicWindow_properties_and_totalVariation :
    ContDiff ℝ (⊤ : ℕ∞) smoothDyadicWindow ∧
    (∀ y : ℝ, y ≤ 1 → smoothDyadicWindow y = 0) ∧
    (∀ y : ℝ, 3 ≤ y → smoothDyadicWindow y = 0) ∧
    (∀ y : ℝ, 0 ≤ smoothDyadicWindow y ∧ smoothDyadicWindow y ≤ 1) ∧
    smoothDyadicWindow 2 = 1 ∧
    MonotoneOn smoothDyadicWindow (Set.Icc 1 2) ∧
    AntitoneOn smoothDyadicWindow (Set.Icc 2 3) ∧
    (∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Ico X (3 * X),
        |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))|) = 2) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) smoothDyadicWindow :=
    (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 2 1 (n := ⊤)).sub
      (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 1 1 (n := ⊤))
  have hle1 : ∀ y : ℝ, y ≤ 1 → smoothDyadicWindow y = 0 := fun y hy => by
    rw [smoothDyadicWindow_eq_smoothTransition_sub,
      Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  have hge3 : ∀ y : ℝ, 3 ≤ y → smoothDyadicWindow y = 0 := fun y hy => by
    rw [smoothDyadicWindow_eq_smoothTransition_sub,
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hbounds : ∀ y : ℝ, 0 ≤ smoothDyadicWindow y ∧ smoothDyadicWindow y ≤ 1 := fun y => by
    rw [smoothDyadicWindow_eq_smoothTransition_sub]
    have hm : Real.smoothTransition (y - 2) ≤ Real.smoothTransition (y - 1) :=
      Real.smoothTransition.monotone (by linarith)
    have h0 := Real.smoothTransition.nonneg (y - 2)
    have h1 := Real.smoothTransition.le_one (y - 1)
    exact ⟨by linarith, by linarith⟩
  have hval2 : smoothDyadicWindow 2 = 1 := by
    rw [smoothDyadicWindow_eq_smoothTransition_sub,
      show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
      Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]
  have hmono : MonotoneOn smoothDyadicWindow (Set.Icc 1 2) := by
    intro y₁ hy₁ y₂ hy₂ h12
    rw [smoothDyadicWindow_eq_smoothTransition_sub, smoothDyadicWindow_eq_smoothTransition_sub,
      Real.smoothTransition.zero_of_nonpos (by linarith [hy₁.2]),
      Real.smoothTransition.zero_of_nonpos (by linarith [hy₂.2]), sub_zero, sub_zero]
    exact Real.smoothTransition.monotone (by linarith)
  have hanti : AntitoneOn smoothDyadicWindow (Set.Icc 2 3) := by
    intro y₁ hy₁ y₂ hy₂ h12
    rw [smoothDyadicWindow_eq_smoothTransition_sub, smoothDyadicWindow_eq_smoothTransition_sub,
      Real.smoothTransition.one_of_one_le (by linarith [hy₁.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hy₂.1])]
    have hm := Real.smoothTransition.monotone (show y₁ - 2 ≤ y₂ - 2 by linarith)
    linarith
  refine ⟨hcd, hle1, hge3, hbounds, hval2, hmono, hanti, fun X hX1 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hsplit := (Finset.sum_Ico_consecutive
    (fun n : ℕ => |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
      smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))|)
    (by omega : X ≤ 2 * X) (by omega : 2 * X ≤ 3 * X)).symm
  rw [hsplit]
  have hleft :
      (∑ n ∈ Finset.Ico X (2 * X),
        |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))|) = 1 := by
    have hc : ∀ n ∈ Finset.Ico X (2 * X),
        |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))| =
        smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ)) -
          smoothDyadicWindow ((n : ℝ) / (X : ℝ)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hy1 : (n : ℝ) / (X : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
        refine ⟨(one_le_div hX_pos).mpr (Nat.cast_le.mpr hn_lo), (div_le_iff₀ hX_pos).mpr ?_⟩
        have : n ≤ 2 * X := by omega
        exact_mod_cast this
      have hy2 : ((n + 1 : ℕ) : ℝ) / (X : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
        refine ⟨(one_le_div hX_pos).mpr (Nat.cast_le.mpr (by omega)), (div_le_iff₀ hX_pos).mpr ?_⟩
        have : n + 1 ≤ 2 * X := by omega
        exact_mod_cast this
      have hle_y : (n : ℝ) / (X : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (X : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hX_pos.le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hy1 hy2 hle_y))]
    rw [Finset.sum_congr rfl hc, show 2 * X = X + X by omega,
      telescoping_sum_Ico_add X (fun n => smoothDyadicWindow ((n : ℝ) / (X : ℝ))),
      ← two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hX_pos.ne',
      div_self hX_pos.ne', hval2, hle1 1 le_rfl, sub_zero]
  have hright :
      (∑ n ∈ Finset.Ico (2 * X) (3 * X),
        |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))|) = 1 := by
    have hc : ∀ n ∈ Finset.Ico (2 * X) (3 * X),
        |smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ))| =
        smoothDyadicWindow ((n : ℝ) / (X : ℝ)) -
          smoothDyadicWindow (((n + 1 : ℕ) : ℝ) / (X : ℝ)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hy1 : (n : ℝ) / (X : ℝ) ∈ Set.Icc (2 : ℝ) 3 := by
        refine ⟨(le_div_iff₀ hX_pos).mpr (by exact_mod_cast hn_lo), (div_le_iff₀ hX_pos).mpr ?_⟩
        have : n ≤ 3 * X := by omega
        exact_mod_cast this
      have hy2 : ((n + 1 : ℕ) : ℝ) / (X : ℝ) ∈ Set.Icc (2 : ℝ) 3 := by
        refine ⟨(le_div_iff₀ hX_pos).mpr (by exact_mod_cast (by omega : 2 * X ≤ n + 1)),
          (div_le_iff₀ hX_pos).mpr ?_⟩
        have : n + 1 ≤ 3 * X := by omega
        exact_mod_cast this
      have hle_y : (n : ℝ) / (X : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (X : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hX_pos.le
      rw [abs_of_nonneg (sub_nonneg.mpr (hanti hy1 hy2 hle_y))]
    rw [Finset.sum_congr rfl hc, show 3 * X = 2 * X + X by omega,
      telescoping_sum_Ico_sub X (fun n => smoothDyadicWindow ((n : ℝ) / (X : ℝ))),
      show 2 * X + X = 3 * X by omega]
    have h2 : ((2 * X : ℕ) : ℝ) / (X : ℝ) = 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hX_pos.ne']
    have h3 : ((3 * X : ℕ) : ℝ) / (X : ℝ) = 3 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 3 hX_pos.ne']
    rw [h2, h3, hval2, hge3 3 le_rfl, sub_zero]
  linarith

/-- **Discrete Abel summation transfer via total variation `2` of `smoothDyadicWindow`:**
any uniform bound `B` on the unweighted prefix sums `∑_{X ≤ n < N} c(n)` across
`X + 1 ≤ N ≤ 3 X` bounds the `smoothDyadicWindow`-weighted sum on `[X, 3 X]` by `2 B`. -/
theorem norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix
    (c : ℕ → ℂ) {X : ℕ} (hX1 : 1 ≤ X) {B : ℝ} (hB0 : 0 ≤ B)
    (hpref : ∀ N : ℕ, X + 1 ≤ N → N ≤ 3 * X → ‖∑ n ∈ Finset.Ico X N, c n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc X (3 * X),
        c n * ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤ 2 * B := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨_, hle1, hge3, _, _, _, _, htv⟩ := smoothDyadicWindow_properties_and_totalVariation
  let w : ℕ → ℝ := fun n => smoothDyadicWindow ((n : ℝ) / (X : ℝ))
  have hwX : w X = 0 := by dsimp only [w]; rw [div_self hX_pos.ne']; exact hle1 1 le_rfl
  have hw3X : w (3 * X) = 0 := by
    dsimp only [w]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 3 hX_pos.ne']
    exact hge3 3 le_rfl
  let C_pref : ℕ → ℂ := fun N => ∑ n ∈ Finset.Ico X N, c n
  have hCX : C_pref X = 0 := by dsimp only [C_pref]; simp
  have habel_k : ∀ k : ℕ,
      (∑ n ∈ Finset.Ico X (X + k), c n * ((w n : ℝ) : ℂ)) =
        C_pref (X + k) * ((w (X + k) : ℝ) : ℂ) +
          ∑ n ∈ Finset.Ico X (X + k),
            C_pref (n + 1) * (((w n - w (n + 1) : ℝ)) : ℂ) := by
    intro k
    induction k with
    | zero => simp [hCX]
    | succ m ih =>
        have hstep : C_pref (X + m + 1) = C_pref (X + m) + c (X + m) := by
          dsimp only [C_pref]
          exact Finset.sum_Ico_succ_top (Nat.le_add_right X m) c
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right X m), ih,
          Finset.sum_Ico_succ_top (Nat.le_add_right X m), hstep]
        push_cast
        ring
  have hIcc_eq :
      (∑ n ∈ Finset.Icc X (3 * X), c n * ((w n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Ico X (3 * X), c n * ((w n : ℝ) : ℂ) := by
    rw [← Finset.Ico_insert_right (by omega : X ≤ 3 * X),
      Finset.sum_insert Finset.right_notMem_Ico, hw3X, Complex.ofReal_zero, mul_zero, zero_add]
  have hab := habel_k (2 * X)
  rw [show X + 2 * X = 3 * X by omega, hw3X, Complex.ofReal_zero, mul_zero, zero_add] at hab
  change ‖∑ n ∈ Finset.Icc X (3 * X), c n * ((w n : ℝ) : ℂ)‖ ≤ 2 * B
  rw [hIcc_eq, hab]
  calc ‖∑ n ∈ Finset.Ico X (3 * X), C_pref (n + 1) * (((w n - w (n + 1) : ℝ)) : ℂ)‖
      ≤ ∑ n ∈ Finset.Ico X (3 * X), ‖C_pref (n + 1) * (((w n - w (n + 1) : ℝ)) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico X (3 * X), B * |w n - w (n + 1)| := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hpref (n + 1) (by omega) (by omega)) (abs_nonneg _)
    _ = B * ∑ n ∈ Finset.Ico X (3 * X), |w n - w (n + 1)| := (Finset.mul_sum _ _ _).symm
    _ = 2 * B := by
        dsimp only [w]
        rw [htv X hX1]
        ring

private lemma smoothDyadicMellinSymbol_eq_mellin_sub {z : ℂ} (hz : 0 < z.re) :
    smoothDyadicMellinSymbol z =
      mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z -
        mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z := by
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  rw [GaloisForLFunctions.HTGeometry.mellin_smoothWeight_eq,
    GaloisForLFunctions.HTGeometry.mellin_smoothWeight_eq]
  have hint2 := GaloisForLFunctions.HTGeometry.integrableOn_mellin_smoothWeight
    (N := 2) (H := 1) (by norm_num) zero_lt_one hz
  have hint1 := GaloisForLFunctions.HTGeometry.integrableOn_mellin_smoothWeight
    (N := 1) (H := 1) (by norm_num) zero_lt_one hz
  rw [← MeasureTheory.integral_sub hint2 hint1]
  have hcongr :
      (∫ y in Set.Ioi (0 : ℝ),
        ((y : ℂ) ^ (z - 1) * ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ) -
          (y : ℂ) ^ (z - 1) * ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ))) =
        ∫ y in Set.Ioi (0 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    unfold smoothDyadicWindow; push_cast; ring
  rw [hcongr]
  have hint_diff : IntegrableOn
      (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)) (Set.Ioi 0) := by
    refine (hint2.sub hint1).congr_fun (fun y _ => ?_) measurableSet_Ioi
    unfold smoothDyadicWindow; push_cast; ring
  have hsplit1 : Set.Ioc (0 : ℝ) 3 ∪ Set.Ioi (3 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
  symm
  rw [← hsplit1, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_diff.mono_set (by rw [← hsplit1]; exact Set.subset_union_left))
    (hint_diff.mono_set (by rw [← hsplit1]; exact Set.subset_union_right))]
  have hzero_hi :
      (∫ y in Set.Ioi (3 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      rw [hge3 y (le_of_lt hy), Complex.ofReal_zero, zero_mul]
  rw [hzero_hi, add_zero]
  have hsplit2 : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioc (1 : ℝ) 3 = Set.Ioc (0 : ℝ) 3 :=
    Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [← hsplit2, MeasureTheory.setIntegral_union
    (Set.disjoint_left.mpr fun y hy1 hy2 => not_le.mpr hy2.1 hy1.2) measurableSet_Ioc
    (hint_diff.mono_set (fun y hy => hy.1))
    (hint_diff.mono_set (fun y hy => lt_trans zero_lt_one hy.1))]
  have hzero_lo :
      (∫ y in Set.Ioc (0 : ℝ) 1, ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      rw [hle1 y hy.2, Complex.ofReal_zero, zero_mul]
  rw [hzero_lo, zero_add, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  rfl

/-- **Entireness, strict real-axis positivity, and scale covariance of `smoothDyadicMellinSymbol`:**
`Φ_sm` is entire on `ℂ`, takes strictly positive real values at every `σ ∈ ℝ` (eliminating the
`σ = 1 / 4` sharp-dyadic real-line blind-lattice zero), and satisfies
`smoothedDyadicSmoothMode s X = X^{1 - s} Φ_sm(1 - s)` for every `X ≥ 1` and `s ∈ ℂ`. -/
theorem smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode :
    Differentiable ℂ smoothDyadicMellinSymbol ∧
    (∀ σ : ℝ, (smoothDyadicMellinSymbol (σ : ℂ)).im = 0 ∧
      0 < (smoothDyadicMellinSymbol (σ : ℂ)).re) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ s : ℂ,
      smoothedDyadicSmoothMode s X = (X : ℂ) ^ (1 - s) * smoothDyadicMellinSymbol (1 - s)) := by
  obtain ⟨hcd, _, _, hbounds, hval2, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_cont : Continuous smoothDyadicWindow := (hcd.of_le le_top).continuous
  -- 1. Entireness via `max y 1` exponential integrand on `[1, 3]`:
  have hdiff : Differentiable ℂ smoothDyadicMellinSymbol := by
    intro z₀
    let F : ℂ → ℝ → ℂ := fun z y =>
      ((smoothDyadicWindow y : ℝ) : ℂ) *
        Complex.exp ((z - 1) * (Real.log (max y 1) : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z y =>
      ((smoothDyadicWindow y : ℝ) : ℂ) * (Real.log (max y 1) : ℂ) *
        Complex.exp ((z - 1) * (Real.log (max y 1) : ℂ))
    have hlog_cont : Continuous (fun y : ℝ => Real.log (max y 1)) :=
      (Continuous.log (continuous_id.max continuous_const) fun y =>
        (lt_of_lt_of_le zero_lt_one (le_max_right y 1)).ne')
    have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z =>
      (Complex.continuous_ofReal.comp hw_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlog_cont)))
    have hF'_uncurry : Continuous (Function.uncurry F') :=
      (((Complex.continuous_ofReal.comp hw_cont).comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp hlog_cont).comp continuous_snd)).mul
        (Complex.continuous_exp.comp
          ((continuous_fst.sub continuous_const).mul
            ((Complex.continuous_ofReal.comp hlog_cont).comp continuous_snd)))
    obtain ⟨B, hB⟩ :=
      ((isCompact_closedBall z₀ 1).prod (isCompact_uIcc (a := (1 : ℝ)) (b := 3))).exists_bound_of_continuousOn
        hF'_uncurry.continuousOn
    have hfeq : ∀ z : ℂ, smoothDyadicMellinSymbol z = ∫ y in (1 : ℝ)..(3 : ℝ), F z y := by
      intro z
      unfold smoothDyadicMellinSymbol
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
      have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy.1
      rw [max_eq_left hy.1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
        Complex.ofReal_log hy_pos.le, mul_comm (Complex.ofReal (Real.log y)) (z - 1)]
    have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (1 : ℝ)) (b := 3) (F := F) (F' := F') (x₀ := z₀)
      (s := Metric.ball z₀ 1) (bound := fun _ => B)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
      ((hF_cont z₀).intervalIntegrable 1 3)
      ((hF'_uncurry.comp (Continuous.prodMk_right z₀)).aestronglyMeasurable)
      (Eventually.of_forall fun y hy z hz =>
        hB (z, y) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hy⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun y _ z _ => by
        dsimp only [F, F']
        have hd1 : HasDerivAt (fun w : ℂ => (w - 1) * (Real.log (max y 1) : ℂ))
            ((Real.log (max y 1) : ℂ)) z :=
          (((hasDerivAt_id z).sub_const 1).mul_const _).congr_deriv (one_mul _)
        exact ((hd1.cexp.const_mul ((smoothDyadicWindow y : ℝ) : ℂ))).congr_deriv (by ring))).2
    have hfeq_fun : smoothDyadicMellinSymbol = fun z => ∫ y in (1 : ℝ)..(3 : ℝ), F z y :=
      funext hfeq
    rw [hfeq_fun]
    exact hderiv.differentiableAt
  -- 2. Real-axis strict positivity:
  have hreal_pos : ∀ σ : ℝ,
      (smoothDyadicMellinSymbol (σ : ℂ)).im = 0 ∧ 0 < (smoothDyadicMellinSymbol (σ : ℂ)).re := by
    intro σ
    let g : ℝ → ℝ := fun y => smoothDyadicWindow y * (max y 1) ^ (σ - 1)
    have hg_cont : Continuous g :=
      hw_cont.mul ((continuous_id.max continuous_const).rpow_const fun y =>
        Or.inl (lt_of_lt_of_le zero_lt_one (le_max_right y 1)).ne')
    have hsym_eq : smoothDyadicMellinSymbol (σ : ℂ) = ((∫ y in (1 : ℝ)..(3 : ℝ), g y : ℝ) : ℂ) := by
      unfold smoothDyadicMellinSymbol
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
      have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy.1
      dsimp only [g]
      rw [max_eq_left hy.1, Complex.ofReal_mul]
      congr 1
      have hexp : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp, Complex.ofReal_cpow hy_pos.le]
    rw [hsym_eq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hg_nn : ∀ y ∈ Set.Icc (1 : ℝ) 3, 0 ≤ g y := fun y _ =>
      mul_nonneg (hbounds y).1 (Real.rpow_nonneg (le_trans zero_le_one (le_max_right y 1)) _)
    have hg2_pos : 0 < g 2 := by
      dsimp only [g]
      rw [hval2, one_mul, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
      exact Real.rpow_pos_of_pos zero_lt_two _
    by_contra hnot
    have hle0 : (∫ y in (1 : ℝ)..(3 : ℝ), g y) ≤ 0 := not_lt.mp hnot
    have hge0 : 0 ≤ ∫ y in (1 : ℝ)..(3 : ℝ), g y :=
      intervalIntegral.integral_nonneg (by norm_num) hg_nn
    have heq0 : (∫ y in (1 : ℝ)..(3 : ℝ), g y) = 0 := le_antisymm hle0 hge0
    have hall0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg (μ := volume)
      (by norm_num : (1 : ℝ) ≤ 3) hg_nn (hg_cont.continuousOn.intervalIntegrable (μ := volume))).mp heq0
    -- `hall0 : g =ᵐ[volume.restrict (Ioc 1 3)] 0`; continuity forces `g = 0` on `Ioc 1 3`.
    have hopen : IsOpen {y : ℝ | g 2 / 2 < g y} := isOpen_lt continuous_const hg_cont
    have hmem2 : (2 : ℝ) ∈ {y : ℝ | g 2 / 2 < g y} := by
      change g 2 / 2 < g 2; linarith
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 2 hmem2
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
    have hsub_ioc : Set.Ioo (2 : ℝ) (2 + ε) ⊆ Set.Ioc (1 : ℝ) 3 := fun y hy =>
      ⟨by linarith [hy.1], by have : ε ≤ 1 / 2 := min_le_right _ _; linarith [hy.2]⟩
    have hae_sub : ∀ᵐ y ∂(volume.restrict (Set.Ioo (2 : ℝ) (2 + ε))), g y = 0 :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_ioc hall0
    have hpos_sub : ∀ y ∈ Set.Ioo (2 : ℝ) (2 + ε), g y ≠ 0 := by
      intro y hy
      have hdist : dist y 2 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]
        have : ε ≤ δ / 2 := min_le_left _ _
        linarith [hy.2]
      have hgt : g 2 / 2 < g y := hball hdist
      linarith
    have hvol_pos : (0 : ENNReal) < volume (Set.Ioo (2 : ℝ) (2 + ε)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hae_ne : ∀ᵐ y ∂(volume.restrict (Set.Ioo (2 : ℝ) (2 + ε))), g y ≠ 0 :=
      (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun y hy => hpos_sub y hy)
    have hae_false : ∀ᵐ _y ∂(volume.restrict (Set.Ioo (2 : ℝ) (2 + ε))), False := by
      filter_upwards [hae_sub, hae_ne] with y h0 hne using hne h0
    rw [MeasureTheory.ae_iff] at hae_false
    simp only [not_false_eq_true, Set.setOf_true, MeasureTheory.Measure.restrict_apply_univ] at hae_false
    exact hvol_pos.ne' hae_false
  -- 3. Scale covariance `S_sm(s, X) = X^{1 - s} Φ_sm(1 - s)`:
  refine ⟨hdiff, hreal_pos, fun X hX1 s => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  unfold smoothedDyadicSmoothMode smoothDyadicMellinSymbol
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * ((y * (X : ℝ) : ℝ) : ℂ) ^ (-s))
    hX_pos.ne' (a := (1 : ℝ)) (b := 3)
  simp only [smul_eq_mul, one_mul] at hcomp
  rw [← Complex.ofReal_natCast, ← hcomp]
  have hpull :
      (((X : ℝ) : ℂ) * ∫ y in (1 : ℝ)..(3 : ℝ),
        ((smoothDyadicWindow y : ℝ) : ℂ) * ((y * (X : ℝ) : ℝ) : ℂ) ^ (-s)) =
      ((X : ℝ) : ℂ) ^ (1 - s) *
        ∫ y in (1 : ℝ)..(3 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ ((1 - s) - 1) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hy
    have hy_pos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [ofReal_mul_cpow_sm hy_pos hX_pos (-s)]
    have hX_split : ((X : ℝ) : ℂ) ^ (1 - s) = ((X : ℝ) : ℂ) * ((X : ℝ) : ℂ) ^ (-s) := by
      have hne : ((X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      calc ((X : ℝ) : ℂ) ^ (1 - s)
          = ((X : ℝ) : ℂ) ^ ((1 : ℂ) + -s) := by rw [sub_eq_add_neg]
        _ = ((X : ℝ) : ℂ) ^ (1 : ℂ) * ((X : ℝ) : ℂ) ^ (-s) := by
            rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
              Complex.cpow_def_of_ne_zero hne, ← Complex.exp_add]
            congr 1; ring
        _ = ((X : ℝ) : ℂ) * ((X : ℝ) : ℂ) ^ (-s) := by rw [Complex.cpow_one]
    rw [hX_split, show (1 - s) - 1 = -s by ring]
    ring
  exact hpull

/-- **All-order rapid vertical decay of `smoothDyadicMellinSymbol` on compact positive strips:**
for every `j : ℕ` and `0 < c₀ ≤ c₁`, `∃ C > 0` such that across all `c ∈ [c₀, c₁]` and `η ∈ ℝ`,
`‖smoothDyadicMellinSymbol (c + i η)‖ ≤ C / (1 + |η|) ^ (j + 1)`. -/
theorem exists_bound_smoothDyadicMellinSymbol_strip
    (j : ℕ) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Set.Icc c₀ c₁, ∀ η : ℝ,
      ‖smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        C / (1 + |η|) ^ (j + 1) := by
  obtain ⟨C₂, hC₂0, hbd₂⟩ := GaloisForLFunctions.HTGeometry.exists_bound_mellin_smoothWeight
    (N := 2) (H := 1) zero_lt_two zero_lt_one j c₁
  obtain ⟨C₁, hC₁0, hbd₁⟩ := GaloisForLFunctions.HTGeometry.exists_bound_mellin_smoothWeight
    (N := 1) (H := 1) zero_lt_one zero_lt_one j c₁
  set m₀ : ℝ := min c₀ 1 / 2
  have hm₀_pos : 0 < m₀ := half_pos (lt_min hc₀ zero_lt_one)
  have hden_pos : 0 < m₀ * (1 / 2 : ℝ) ^ j := by positivity
  refine ⟨(C₂ + C₁ + 1) / (m₀ * (1 / 2 : ℝ) ^ j), by positivity, fun c hc η => ?_⟩
  set z : ℂ := (c : ℂ) + (η : ℂ) * Complex.I
  have hz_re : z.re = c := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have hz_pos : 0 < z.re := by rw [hz_re]; exact lt_of_lt_of_le hc₀ hc.1
  have hz_max : z.re ≤ c₁ := by rw [hz_re]; exact hc.2
  rw [smoothDyadicMellinSymbol_eq_mellin_sub hz_pos]
  have htri := norm_sub_le
    (mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z)
    (mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z)
  have hb₂ := hbd₂ z hz_pos hz_max
  have hb₁ := hbd₁ z hz_pos hz_max
  rw [← GaloisForLFunctions.HTGeometry.mellin_smoothWeight_eq (N := 2) (H := 1) z] at hb₂
  rw [← GaloisForLFunctions.HTGeometry.mellin_smoothWeight_eq (N := 1) (H := 1) z] at hb₁
  have hfac_z : m₀ * (1 + |η|) ≤ ‖z‖ := by
    have hre_le : c₀ ≤ ‖z‖ := by
      have h := Complex.abs_re_le_norm z
      rw [hz_re, abs_of_pos (lt_of_lt_of_le hc₀ hc.1)] at h
      exact le_trans hc.1 h
    have him_le : |η| ≤ ‖z‖ := by
      have h := Complex.abs_im_le_norm z
      rwa [hz_im] at h
    have hm_c0 : m₀ ≤ c₀ / 2 := half_le_half (min_le_left c₀ 1)
    have hm_1 : m₀ ≤ 1 / 2 := half_le_half (min_le_right c₀ 1)
    nlinarith only [hre_le, him_le, hm_c0, hm_1, abs_nonneg η]
  have hprod_ge : ((1 / 2 : ℝ) ^ j) * (1 + |η|) ^ j ≤ ∏ i ∈ Finset.range j, ‖z + 1 + (i : ℂ)‖ := by
    have hconst : ((1 / 2 : ℝ) ^ j) * (1 + |η|) ^ j =
        ∏ _i ∈ Finset.range j, ((1 / 2 : ℝ) * (1 + |η|)) := by
      rw [Finset.prod_const, Finset.card_range, mul_pow]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    have hre_i : (1 : ℝ) ≤ ‖z + 1 + (i : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (z + 1 + (i : ℂ))
      have hre_val : (z + 1 + (i : ℂ)).re = c + 1 + (i : ℝ) := by simp [z]
      have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hc_pos : 0 < c := lt_of_lt_of_le hc₀ hc.1
      rw [hre_val, abs_of_pos (by linarith)] at h
      linarith
    have him_i : |η| ≤ ‖z + 1 + (i : ℂ)‖ := by
      have h := Complex.abs_im_le_norm (z + 1 + (i : ℂ))
      have him_val : (z + 1 + (i : ℂ)).im = η := by simp [z]
      rwa [him_val] at h
    linarith
  set P : ℝ := ‖z‖ * ∏ i ∈ Finset.range j, ‖z + 1 + (i : ℂ)‖
  have hP_ge : (m₀ * (1 / 2 : ℝ) ^ j) * (1 + |η|) ^ (j + 1) ≤ P := by
    calc (m₀ * (1 / 2 : ℝ) ^ j) * (1 + |η|) ^ (j + 1)
        = (m₀ * (1 + |η|)) * (((1 / 2 : ℝ) ^ j) * (1 + |η|) ^ j) := by
          rw [pow_succ]; ring
      _ ≤ ‖z‖ * (∏ i ∈ Finset.range j, ‖z + 1 + (i : ℂ)‖) :=
          mul_le_mul hfac_z hprod_ge (by positivity) (norm_nonneg z)
  have hsum_P :
      P * ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z -
          mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖ ≤
        C₂ + C₁ + 1 := by
    have hP_nn : 0 ≤ P := mul_nonneg (norm_nonneg z) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc P * ‖_ - _‖
        ≤ P * (‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z‖ +
            ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖) :=
          mul_le_mul_of_nonneg_left htri hP_nn
      _ = P * ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z‖ +
          P * ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖ :=
          mul_add _ _ _
      _ ≤ C₂ + C₁ := add_le_add hb₂ hb₁
      _ ≤ C₂ + C₁ + 1 := by linarith
  have hpow_pos : (0 : ℝ) < (1 + |η|) ^ (j + 1) := by positivity
  rw [le_div_iff₀ hpow_pos]
  have hmul_le :
      (m₀ * (1 / 2 : ℝ) ^ j) * ((1 + |η|) ^ (j + 1) *
        ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z -
          mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖) ≤
      C₂ + C₁ + 1 := by
    calc (m₀ * (1 / 2 : ℝ) ^ j) * ((1 + |η|) ^ (j + 1) * ‖_ - _‖)
        = ((m₀ * (1 / 2 : ℝ) ^ j) * (1 + |η|) ^ (j + 1)) * ‖_ - _‖ := by ring
      _ ≤ P * ‖_ - _‖ := mul_le_mul_of_nonneg_right hP_ge (norm_nonneg _)
      _ ≤ C₂ + C₁ + 1 := hsum_P
  rw [div_le_iff₀ hden_pos]
  linarith [show ((1 + |η|) ^ (j + 1) *
      ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z -
        mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖) *
      (m₀ * (1 / 2 : ℝ) ^ j) =
      (m₀ * (1 / 2 : ℝ) ^ j) * ((1 + |η|) ^ (j + 1) *
        ‖mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 2 1 y : ℝ) : ℂ)) z -
          mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y : ℝ) : ℂ)) z‖) by
    ring]

/-- Vertical integrability of `η ↦ Φ_sm(c + i η)` on every line `c > 0`. -/
lemma integrable_smoothDyadicMellinSymbol_line {c : ℝ} (hc : 0 < c) :
    Integrable (fun η : ℝ => smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)) := by
  have hi2 := GaloisForLFunctions.HTGeometry.verticalIntegrable_mellin_smoothWeight
    (N := 2) (H := 1) zero_lt_two zero_lt_one hc
  have hi1 := GaloisForLFunctions.HTGeometry.verticalIntegrable_mellin_smoothWeight
    (N := 1) (H := 1) zero_lt_one zero_lt_one hc
  refine (hi2.sub hi1).congr (Eventually.of_forall fun η => ?_)
  dsimp only
  have hre : 0 < ((c : ℂ) + (η : ℂ) * Complex.I).re := by simp [hc]
  rw [smoothDyadicMellinSymbol_eq_mellin_sub hre]
  congr 2 <;> ring

/-- **Exact pointwise Mellin inversion of `smoothDyadicWindow (n / X)` (`n, X ≥ 1`, `c > 0`):**
`w₀(n / X) = (1 / (2π)) ∫_{-∞}^∞ X^{c + i η} Φ_sm(c + i η) n^{-(c + i η)} dη`. -/
theorem smoothDyadicWindow_eq_mellin_integral
    {n X : ℕ} (hn1 : 1 ≤ n) (hX1 : 1 ≤ X) {c : ℝ} (hc : 0 < c) :
    ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ η : ℝ,
          (X : ℂ) ^ ((c : ℂ) + (η : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I) *
            (n : ℂ) ^ (-((c : ℂ) + (η : ℂ) * Complex.I)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hq_pos : (0 : ℝ) < (n : ℝ) / (X : ℝ) := div_pos hn_pos hX_pos
  have hinv2 := GaloisForLFunctions.HTGeometry.mellinInv_mellin_smoothWeight
    (N := 2) (H := 1) zero_lt_two zero_lt_one hc hq_pos
  have hinv1 := GaloisForLFunctions.HTGeometry.mellinInv_mellin_smoothWeight
    (N := 1) (H := 1) zero_lt_one zero_lt_one hc hq_pos
  unfold smoothDyadicWindow
  rw [Complex.ofReal_sub, ← hinv2, ← hinv1, mellinInv, mellinInv, smul_eq_mul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hi_q : ∀ (N : ℝ), 0 < N →
      Integrable (fun η : ℝ =>
        (((n : ℝ) / (X : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) + (η : ℂ) * Complex.I)) *
          mellin (fun y : ℝ => ((GaloisForLFunctions.HTGeometry.smoothWeight N 1 y : ℝ) : ℂ))
            ((c : ℂ) + (η : ℂ) * Complex.I)) := by
    intro N hN
    have hvi := GaloisForLFunctions.HTGeometry.verticalIntegrable_mellin_smoothWeight
      (N := N) (H := 1) hN zero_lt_one hc
    have hcont_pow : Continuous (fun η : ℝ =>
        (((n : ℝ) / (X : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) + (η : ℂ) * Complex.I))) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hq_pos.ne'))
    refine Integrable.mono' (hvi.norm.const_mul (((n : ℝ) / (X : ℝ)) ^ (-c)))
      (hcont_pow.mul
        (GaloisForLFunctions.HTGeometry.continuous_mellin_smoothWeight_line zero_lt_one hc)).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    have hre : (-((c : ℂ) + (η : ℂ) * Complex.I)).re = -c := by simp
    rw [hre]
    exact le_rfl
  have hsub_int := MeasureTheory.integral_sub (hi_q 2 zero_lt_two) (hi_q 1 zero_lt_one)
  have hcast_mul : ∀ z : ℂ, (1 / (2 * (Real.pi : ℂ))) * z = ((1 / (2 * Real.pi) : ℝ) : ℂ) * z := by
    intro z; push_cast; rfl
  rw [hcast_mul, hcast_mul, ← mul_sub]
  congr 1
  have hnorm_I : ∀ η : ℝ, (c : ℂ) + Complex.I * (η : ℂ) = (c : ℂ) + (η : ℂ) * Complex.I :=
    fun _ => by ring
  simp_rw [hnorm_I]
  rw [← hsub_int]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  set z : ℂ := (c : ℂ) + (η : ℂ) * Complex.I
  have hz_pos : 0 < z.re := by simp [z, hc]
  rw [← mul_sub, ← smoothDyadicMellinSymbol_eq_mellin_sub hz_pos]
  have hpow_eq : (((n : ℝ) / (X : ℝ) : ℝ) : ℂ) ^ (-z) = (X : ℂ) ^ z * (n : ℂ) ^ (-z) := by
    rw [ofReal_div_cpow_sm hn_pos hX_pos (-z), Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hXz_ne : (X : ℂ) ^ (-z) ≠ 0 := by
      intro h0
      have hn0 := congrArg norm h0
      rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos] at hn0
      exact (Real.rpow_pos_of_pos hX_pos _).ne' hn0
    rw [div_eq_iff hXz_ne]
    have h1 : (X : ℂ) ^ z * (X : ℂ) ^ (-z) = 1 := by
      have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Complex.cpow_def_of_ne_zero hXc_ne, Complex.cpow_def_of_ne_zero hXc_ne,
        ← Complex.exp_add, show Complex.log (X : ℂ) * z + Complex.log (X : ℂ) * (-z) = 0 by ring,
        Complex.exp_zero]
    calc (X : ℂ) ^ z * (n : ℂ) ^ (-z) * (X : ℂ) ^ (-z)
        = (n : ℂ) ^ (-z) * ((X : ℂ) ^ z * (X : ℂ) ^ (-z)) := by ring
      _ = (n : ℂ) ^ (-z) := by rw [h1, mul_one]
  rw [hpow_eq]
  ring

/-! ### Part 2: Three-Factor Single-Block Montgomery–Vaughan Simplex Dominance -/

/-- The strictly positive single-factor Montgomery–Vaughan simplex dominance margin
`η₀(α, β) = (1 / 3) min(1 - 2α, min(1 / 2 + β - 2α, 2(β - α)))` for `0 < α < 1 / 2` and
`α < β ≤ 1`. -/
def simplexDominanceGap (α β : ℝ) : ℝ :=
  (1 / 3 : ℝ) * min (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))

/-- `simplexDominanceGap α β > 0` whenever `α < 1 / 2` and `α < β`, and is monotone in `β`. -/
theorem simplexDominanceGap_pos {α β : ℝ} (hα_half : α < 1 / 2) (hαβ : α < β) :
    0 < simplexDominanceGap α β ∧
    (∀ β' : ℝ, β ≤ β' → simplexDominanceGap α β ≤ simplexDominanceGap α β') := by
  unfold simplexDominanceGap
  refine ⟨by
    have h1 : 0 < 1 - 2 * α := by linarith
    have h2 : 0 < 1 / 2 + β - 2 * α := by linarith
    have h3 : 0 < 2 * (β - α) := by linarith
    have hm : 0 < min (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α))) :=
      lt_min h1 (lt_min h2 h3)
    linarith, fun β' hle => ?_⟩
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (by norm_num)
  exact min_le_min (by linarith) (by linarith)

/-- General slack `2`-factor simplex dominance (`1 - τ_s ≤ ν₁ + ν₂ ≤ 1 + τ_s`,
`ν_i ≥ min(1 / 2, 1 - β) - τ`, `a₁ + a₂ ≤ α + τ_a`), yielding exact Part 2 at `τ = τ_s = τ_a = 0`
and absorbing `O(1 / log X)` dyadic rounding in Part 3. -/
lemma twoFactor_simplex_dominance_slack
    {α β ν₁ ν₂ a₁ a₂ τ τ_s τ_a : ℝ}
    (_hα_half : α < 1 / 2) (_hαβ : α < β) (_hβ1 : β ≤ 1)
    (_hν₁0 : 0 ≤ ν₁) (_hν₂0 : 0 ≤ ν₂)
    (hsum_lo : 1 - τ_s ≤ ν₁ + ν₂) (hsum_hi : ν₁ + ν₂ ≤ 1 + τ_s)
    (hν₁_ge : min (1 / 2) (1 - β) - τ ≤ ν₁)
    (hν₂_ge : min (1 / 2) (1 - β) - τ ≤ ν₂)
    (_ha₁0 : 0 ≤ a₁) (_ha₂0 : 0 ≤ a₂) (ha_sum : a₁ + a₂ ≤ α + τ_a)
    (hτ0 : 0 ≤ τ) (hτs0 : 0 ≤ τ_s) :
    let δ_loss : ℝ := (2 * τ + 3 * τ_s + 2 * τ_a) / 2
    max (β - ν₁ + 2 * a₁) (2 * a₁) ≤ β - simplexDominanceGap α β + δ_loss ∨
      max (β - ν₂ + 2 * a₂) (2 * a₂) ≤ β - simplexDominanceGap α β + δ_loss := by
  intro δ_loss
  have h3η_le1 : 3 * simplexDominanceGap α β ≤ 1 - 2 * α := by
    unfold simplexDominanceGap
    have := min_le_left (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))
    linarith
  have h3η_le3 : 3 * simplexDominanceGap α β ≤ 2 * (β - α) := by
    unfold simplexDominanceGap
    have h1 := min_le_right (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))
    have h2 := min_le_right (1 / 2 + β - 2 * α) (2 * (β - α))
    linarith
  have hη_nn : 0 ≤ simplexDominanceGap α β := (simplexDominanceGap_pos _hα_half _hαβ).1.le
  -- Lower bound `min ν₁ β + min ν₂ β`:
  have hmin_sum :
      2 * simplexDominanceGap α β + 2 * α - 2 * τ - 3 * τ_s ≤ min ν₁ β + min ν₂ β := by
    rcases le_or_gt (1 / 2 : ℝ) β with hβ_ge | hβ_lt
    · have hmin_eq : min (1 / 2 : ℝ) (1 - β) = 1 - β := min_eq_right (by linarith)
      rw [hmin_eq] at hν₁_ge hν₂_ge
      have hm1 : ν₁ - τ - τ_s ≤ min ν₁ β := le_min (by linarith) (by linarith)
      have hm2 : ν₂ - τ - τ_s ≤ min ν₂ β := le_min (by linarith) (by linarith)
      linarith
    · have hmin_eq : min (1 / 2 : ℝ) (1 - β) = 1 / 2 := min_eq_left (by linarith)
      rw [hmin_eq] at hν₁_ge hν₂_ge
      have hm1 : β - τ ≤ min ν₁ β := le_min (by linarith) (by linarith)
      have hm2 : β - τ ≤ min ν₂ β := le_min (by linarith) (by linarith)
      linarith
  have hmax_ident : ∀ ν a : ℝ, max (β - ν + 2 * a) (2 * a) = β + 2 * a - min ν β := by
    intro ν a
    rcases le_or_gt ν β with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h.le, max_eq_right (by linarith)]; ring
  rw [hmax_ident ν₁ a₁, hmax_ident ν₂ a₂]
  by_contra hboth
  push Not at hboth
  dsimp only [δ_loss] at hboth
  linarith [hboth.1, hboth.2, hmin_sum, ha_sum]

/-- **Two-factor high-Type-II simplex dominance (`0 < α < 1 / 2`, `α < β ≤ 1`):**
for every `(ν₁, ν₂) ∈ ℝ_{≥ 0}^2` with `ν₁ + ν₂ = 1` and `ν_i ≥ min(1 / 2, 1 - β)`, and every
`(a₁, a₂) ∈ ℝ_{≥ 0}^2` with `a₁ + a₂ ≤ α`, some `i ∈ Fin 2` satisfies
`max(β - ν_i + 2 a_i, 2 a_i) ≤ β - simplexDominanceGap α β < β`. -/
theorem twoFactor_highTypeII_simplex_dominance
    {α β ν₁ ν₂ a₁ a₂ : ℝ}
    (hα_half : α < 1 / 2) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hν₁0 : 0 ≤ ν₁) (hν₂0 : 0 ≤ ν₂) (hν_sum : ν₁ + ν₂ = 1)
    (hν₁_ge : min (1 / 2) (1 - β) ≤ ν₁) (hν₂_ge : min (1 / 2) (1 - β) ≤ ν₂)
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂) (ha_sum : a₁ + a₂ ≤ α) :
    ∃ i : Fin 2,
      max (β - ![ν₁, ν₂] i + 2 * ![a₁, a₂] i) (2 * ![a₁, a₂] i) ≤
        β - simplexDominanceGap α β ∧
      β - simplexDominanceGap α β < β := by
  have hη_pos : 0 < simplexDominanceGap α β := (simplexDominanceGap_pos hα_half hαβ).1
  have hor := twoFactor_simplex_dominance_slack hα_half hαβ hβ1 hν₁0 hν₂0
    (τ := 0) (τ_s := 0) (τ_a := 0) (by linarith) (by linarith)
    (by linarith) (by linarith) ha₁0 ha₂0 (by linarith) le_rfl le_rfl
  dsimp only at hor
  ring_nf at hor
  rcases hor with h1 | h2
  · exact ⟨0, ⟨by simpa using by linarith [h1], by linarith⟩⟩
  · exact ⟨1, ⟨by simpa using by linarith [h2], by linarith⟩⟩

/-- General slack `3`-factor simplex dominance (`1 - τ_s ≤ ν₁ + ν₂ + ν₃ ≤ 1 + τ_s`,
`ν₁, ν₂ ≤ 1 / 2`, `1 - β - τ ≤ ν₁ + ν₂`, `a₁ + a₂ + a₃ ≤ α + τ_a`). -/
lemma threeFactor_simplex_dominance_slack
    {α β ν₁ ν₂ ν₃ a₁ a₂ a₃ τ τ_s τ_a : ℝ}
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hαβ : α < β) (_hβ1 : β ≤ 1)
    (_hν₁0 : 0 ≤ ν₁) (_hν₂0 : 0 ≤ ν₂) (hν₃0 : 0 ≤ ν₃)
    (hsum_lo : 1 - τ_s ≤ ν₁ + ν₂ + ν₃) (hsum_hi : ν₁ + ν₂ + ν₃ ≤ 1 + τ_s)
    (hν₁_half : ν₁ ≤ 1 / 2) (hν₂_half : ν₂ ≤ 1 / 2)
    (h12_ge : 1 - β - τ ≤ ν₁ + ν₂)
    (_ha₁0 : 0 ≤ a₁) (_ha₂0 : 0 ≤ a₂) (_ha₃0 : 0 ≤ a₃)
    (ha_sum : a₁ + a₂ + a₃ ≤ α + τ_a)
    (hτ0 : 0 ≤ τ) (hτs0 : 0 ≤ τ_s) :
    let δ_loss : ℝ := (τ + 2 * τ_s + 2 * τ_a) / 3
    max (β - ν₁ + 2 * a₁) (2 * a₁) ≤ β - simplexDominanceGap α β + δ_loss ∨
      max (β - ν₂ + 2 * a₂) (2 * a₂) ≤ β - simplexDominanceGap α β + δ_loss ∨
      max (β - ν₃ + 2 * a₃) (2 * a₃) ≤ β - simplexDominanceGap α β + δ_loss := by
  intro δ_loss
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have h3η_le1 : 3 * simplexDominanceGap α β ≤ 1 - 2 * α := by
    unfold simplexDominanceGap
    have := min_le_left (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))
    linarith
  have h3η_le2 : 3 * simplexDominanceGap α β ≤ 1 / 2 + β - 2 * α := by
    unfold simplexDominanceGap
    have h1 := min_le_right (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))
    have h2 := min_le_left (1 / 2 + β - 2 * α) (2 * (β - α))
    linarith
  have h3η_le3 : 3 * simplexDominanceGap α β ≤ 2 * (β - α) := by
    unfold simplexDominanceGap
    have h1 := min_le_right (1 - 2 * α) (min (1 / 2 + β - 2 * α) (2 * (β - α)))
    have h2 := min_le_right (1 / 2 + β - 2 * α) (2 * (β - α))
    linarith
  have hm3 : ν₃ - τ - τ_s ≤ min ν₃ β := le_min (by linarith) (by linarith)
  have hm3_0 : 0 ≤ min ν₃ β := le_min hν₃0 hβ0.le
  have hmin_sum :
      3 * simplexDominanceGap α β + 2 * α - τ - 2 * τ_s ≤
        min ν₁ β + min ν₂ β + min ν₃ β := by
    rcases le_or_gt ν₁ β with h1 | h1 <;> rcases le_or_gt ν₂ β with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2.le]; linarith
    · rw [min_eq_right h1.le, min_eq_left h2]; linarith
    · rw [min_eq_right h1.le, min_eq_right h2.le]; linarith
  have hmax_ident : ∀ ν a : ℝ, max (β - ν + 2 * a) (2 * a) = β + 2 * a - min ν β := by
    intro ν a
    rcases le_or_gt ν β with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h.le, max_eq_right (by linarith)]; ring
  rw [hmax_ident ν₁ a₁, hmax_ident ν₂ a₂, hmax_ident ν₃ a₃]
  by_contra hall
  push Not at hall
  dsimp only [δ_loss] at hall
  linarith [hall.1, hall.2.1, hall.2.2, hmin_sum, ha_sum]

/-- **Three-factor large-box simplex dominance (`0 < α < 1 / 2`, `α < β ≤ 1`):**
for every `(ν₁, ν₂, ν₃) ∈ ℝ_{≥ 0}^3` with `ν₁ + ν₂ + ν₃ = 1`,
`ν₁, ν₂ ≤ min(1 / 2, 1 - β)`, and `1 - β ≤ ν₁ + ν₂`, and every `(a₁, a₂, a₃) ∈ ℝ_{≥ 0}^3`
with `a₁ + a₂ + a₃ ≤ α`, some `i ∈ Fin 3` satisfies
`max(β - ν_i + 2 a_i, 2 a_i) ≤ β - simplexDominanceGap α β < β`. -/
theorem threeFactor_largeBox_simplex_dominance
    {α β ν₁ ν₂ ν₃ a₁ a₂ a₃ : ℝ}
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hν₁0 : 0 ≤ ν₁) (hν₂0 : 0 ≤ ν₂) (hν₃0 : 0 ≤ ν₃) (hν_sum : ν₁ + ν₂ + ν₃ = 1)
    (hν₁_le : ν₁ ≤ min (1 / 2) (1 - β)) (hν₂_le : ν₂ ≤ min (1 / 2) (1 - β))
    (h12_ge : 1 - β ≤ ν₁ + ν₂)
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂) (ha₃0 : 0 ≤ a₃) (ha_sum : a₁ + a₂ + a₃ ≤ α) :
    ∃ i : Fin 3,
      max (β - ![ν₁, ν₂, ν₃] i + 2 * ![a₁, a₂, a₃] i) (2 * ![a₁, a₂, a₃] i) ≤
        β - simplexDominanceGap α β ∧
      β - simplexDominanceGap α β < β := by
  have hη_pos : 0 < simplexDominanceGap α β := (simplexDominanceGap_pos hα_half hαβ).1
  have hor := threeFactor_simplex_dominance_slack hα0 hα_half hαβ hβ1 hν₁0 hν₂0 hν₃0
    (τ := 0) (τ_s := 0) (τ_a := 0) (by linarith) (by linarith)
    (hν₁_le.trans (min_le_left _ _)) (hν₂_le.trans (min_le_left _ _))
    (by linarith) ha₁0 ha₂0 ha₃0 (by linarith) le_rfl le_rfl
  dsimp only at hor
  ring_nf at hor
  rcases hor with h1 | h2 | h3
  · exact ⟨0, ⟨by simpa using by linarith [h1], by linarith⟩⟩
  · exact ⟨1, ⟨by simpa using by linarith [h2], by linarith⟩⟩
  · exact ⟨2, ⟨by simpa using by linarith [h3], by linarith⟩⟩

/-! ### Part 3: Fixed-Abscissa Mellin Localization, Shifted `1`-Separated Thinning, and Optimal Linear `α < θ ≤ 1` Smoothed Sparse Resonance -/

/-- Normalized `ω`- and `η`-independent dyadic block coefficient vector on `[N, 2 N)`:
`α_idx = f(idx + 1) (N / (idx + 1))^{2σ + 1}` for `idx + 1 ∈ I`, and `0` otherwise. -/
private def normBlockVec (σ : ℝ) (N : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) : Fin (2 * N) → ℂ :=
  fun idx =>
    if (idx : ℕ) + 1 ∈ I then
      ((f ((idx : ℕ) + 1) * ((N : ℝ) / (((idx : ℕ) + 1 : ℕ) : ℝ)) ^ (2 * σ + 1) : ℝ) : ℂ)
    else 0

private lemma normBlockVec_dirPoly_eq
    (σ : ℝ) {N : ℕ} (hN1 : 1 ≤ N) {I : Finset ℕ} (hI : I ⊆ Finset.Ico N (2 * N))
    (f : ℕ → ℝ) (ω η : ℝ) :
    _root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) (ω - η) =
      ((N : ℝ) ^ (2 * σ + 1) : ℂ) *
        ∑ b ∈ I,
          ((f b : ℝ) : ℂ) *
            (b : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
              ((1 : ℂ) + (η : ℂ) * Complex.I)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hcpow_b : ∀ b : ℕ, 1 ≤ b →
      ((N : ℝ) ^ (2 * σ + 1) : ℂ) *
        (b : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) -
          ((1 : ℂ) + (η : ℂ) * Complex.I)) =
      ((((N : ℝ) / (b : ℝ)) ^ (2 * σ + 1) : ℝ) : ℂ) *
        Complex.exp ((((ω - η) * Real.log (b : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro b hb1
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    have hbc_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv_rpow : ((N : ℝ) / (b : ℝ)) ^ (2 * σ + 1) =
        (N : ℝ) ^ (2 * σ + 1) * (b : ℝ) ^ (-(2 * σ + 1)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (inv_nonneg.mpr hb_pos.le),
        Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le]
    rw [hdiv_rpow, Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [← Complex.ofReal_natCast b,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb_pos.ne'),
      ← Complex.ofReal_log hb_pos.le, Real.rpow_def_of_pos hb_pos,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold _root_.RHTower.Sieve.dirPoly normBlockVec
  rw [Finset.mul_sum]
  trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * N) => (idx : ℕ) + 1 ∈ I),
    ((f ((idx : ℕ) + 1) * ((N : ℝ) / (((idx : ℕ) + 1 : ℕ) : ℝ)) ^ (2 * σ + 1) : ℝ) : ℂ) *
      Complex.exp ((((ω - η) * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs with hmem
    · rfl
    · rw [zero_mul]
  · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
      (fun b => if h : b - 1 < 2 * N then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
    · intro b hb
      obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hI hb)
      have hb1 : 1 ≤ b := le_trans hN1 hb_lo
      have hlt : b - 1 < 2 * N := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [dif_pos hlt]; rw [Nat.sub_add_cancel hb1]; exact hb
    · intro idx _
      have hlt : (idx : ℕ) + 1 - 1 < 2 * N := by have := idx.isLt; omega
      simp only [dif_pos hlt]; ext; dsimp only; omega
    · intro b hb
      obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hI hb)
      have hb1 : 1 ≤ b := le_trans hN1 hb_lo
      have hlt : b - 1 < 2 * N := by omega
      simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
    · intro idx _
      have hb1 : 1 ≤ (idx : ℕ) + 1 := Nat.succ_pos _
      have hcast_idx : ((idx : ℕ) : ℝ) + 1 = (((idx : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast_idx, Complex.ofReal_mul, mul_assoc, ← hcpow_b ((idx : ℕ) + 1) hb1]
      ring

private lemma normBlockVec_l1_and_l2_le
    {σ : ℝ} (hσ0 : 0 ≤ σ) {N : ℕ} (hN1 : 1 ≤ N)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ico N (2 * N)) (f : ℕ → ℝ) :
    (∀ t : ℝ,
      ‖_root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) t‖ ≤ ∑ b ∈ I, |f b|) ∧
    (∑ idx : Fin (2 * N), ‖normBlockVec σ N I f idx‖ ^ 2 ≤ ∑ b ∈ I, (f b) ^ 2) ∧
    Continuous (fun t : ℝ => _root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) t) := by
  have hratio_le1 : ∀ b ∈ I, 0 ≤ ((N : ℝ) / (b : ℝ)) ^ (2 * σ + 1) ∧
      ((N : ℝ) / (b : ℝ)) ^ (2 * σ + 1) ≤ 1 := by
    intro b hb
    obtain ⟨hb_lo, _⟩ := Finset.mem_Ico.mp (hI hb)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (le_trans hN1 hb_lo)
    have hq_nn : 0 ≤ (N : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg N) hb_pos.le
    have hq_le1 : (N : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr (Nat.cast_le.mpr hb_lo)
    exact ⟨Real.rpow_nonneg hq_nn _, Real.rpow_le_one hq_nn hq_le1 (by linarith)⟩
  have hbij_sum : ∀ g : ℕ → ℝ,
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * N) => (idx : ℕ) + 1 ∈ I),
        g ((idx : ℕ) + 1)) = ∑ b ∈ I, g b := by
    intro g
    refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
      (fun b => if h : b - 1 < 2 * N then ⟨b - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
    · intro b hb
      obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hI hb)
      have hb1 : 1 ≤ b := le_trans hN1 hb_lo
      have hlt : b - 1 < 2 * N := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [dif_pos hlt]; rw [Nat.sub_add_cancel hb1]; exact hb
    · intro idx _
      have hlt : (idx : ℕ) + 1 - 1 < 2 * N := by have := idx.isLt; omega
      simp only [dif_pos hlt]; ext; dsimp only; omega
    · intro b hb
      obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Ico.mp (hI hb)
      have hb1 : 1 ≤ b := le_trans hN1 hb_lo
      have hlt : b - 1 < 2 * N := by omega
      simp only [dif_pos hlt]; exact Nat.sub_add_cancel hb1
    · intro _ _; rfl
  refine ⟨fun t => ?_, ?_, ?_⟩
  · unfold _root_.RHTower.Sieve.dirPoly
    refine (norm_sum_le _ _).trans ?_
    calc (∑ idx : Fin (2 * N),
            ‖normBlockVec σ N I f idx *
              Complex.exp (((t * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I)‖)
        ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * N) => (idx : ℕ) + 1 ∈ I),
            |f ((idx : ℕ) + 1)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun idx _ => ?_
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          unfold normBlockVec
          by_cases hmem : (idx : ℕ) + 1 ∈ I
          · obtain ⟨hr0, hr1⟩ := hratio_le1 ((idx : ℕ) + 1) hmem
            rw [if_pos hmem, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0]
            exact mul_le_of_le_one_right (abs_nonneg _) hr1
          · rw [if_neg hmem, norm_zero]; exact le_rfl
      _ = ∑ b ∈ I, |f b| := hbij_sum (fun b => |f b|)
  · calc (∑ idx : Fin (2 * N), ‖normBlockVec σ N I f idx‖ ^ 2)
        ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin (2 * N) => (idx : ℕ) + 1 ∈ I),
            (f ((idx : ℕ) + 1)) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun idx _ => ?_
          unfold normBlockVec
          by_cases hmem : (idx : ℕ) + 1 ∈ I
          · obtain ⟨hr0, hr1⟩ := hratio_le1 ((idx : ℕ) + 1) hmem
            rw [if_pos hmem, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
              abs_of_nonneg hr0]
            have hsq1 : (((N : ℝ) / (((idx : ℕ) + 1 : ℕ) : ℝ)) ^ (2 * σ + 1)) ^ 2 ≤ 1 := by
              nlinarith only [hr0, hr1]
            exact mul_le_of_le_one_right (sq_nonneg _) hsq1
          · rw [if_neg hmem, norm_zero, zero_pow two_ne_zero]; exact le_rfl
      _ = ∑ b ∈ I, (f b) ^ 2 := hbij_sum (fun b => (f b) ^ 2)
  · unfold _root_.RHTower.Sieve.dirPoly
    exact continuous_finsetSum _ fun idx _ => by fun_prop

/-- **Thinning of bounded shifts of a `1`-separated finite set:**
every `1`-separated `W : Finset ℝ` with shift `|η_fn ω| ≤ Δ` (`0 ≤ Δ`) contains a subset `W' ⊆ W`
of cardinality `(W.card : ℝ) ≤ (2 * Δ + 2) * (W'.card : ℝ)` whose shifted points `ω + η_fn ω` are
pairwise `1`-separated (and hence injective on `W'`). -/
private lemma exists_oneSeparated_shifted_subset
    (W : Finset ℝ) (hsep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ |x - y|)
    (η_fn : ℝ → ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hη : ∀ ω ∈ W, |η_fn ω| ≤ Δ) :
    ∃ W' : Finset ℝ,
      W' ⊆ W ∧
      (W.card : ℝ) ≤ (2 * Δ + 2) * (W'.card : ℝ) ∧
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x + η_fn x) - (y + η_fn y)|) := by
  classical
  set M : ℕ := ⌈2 * Δ⌉₊ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_ge : 2 * Δ + 1 ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Nat.le_ceil (2 * Δ)]
  have hM_le : (M : ℝ) ≤ 2 * Δ + 2 := by
    rcases eq_or_lt_of_le hΔ0 with rfl | hΔ_pos
    · dsimp only [M]; norm_num
    · have hlt : (⌈2 * Δ⌉₊ : ℝ) < 2 * Δ + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [M]; push_cast; linarith
  let e : Fin W.card ↪o ℝ := W.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin W.card, e i ∈ W := fun i => W.orderEmbOfFin_mem rfl i
  -- Adjacent elements differ by `≥ 1`, hence `e j - e i ≥ (j - i : ℝ)` whenever `i ≤ j`.
  have he_step : ∀ (d : ℕ) (i j : Fin W.card), (j : ℕ) = (i : ℕ) + d →
      (d : ℝ) ≤ e j - e i := by
    intro d
    induction d with
    | zero =>
        intro i j hij
        have heq : i = j := Fin.ext (by omega)
        subst heq; simp
    | succ k ih =>
        intro i j hij
        let mid : Fin W.card := ⟨(i : ℕ) + k, by have := j.isLt; omega⟩
        have h1 : (k : ℝ) ≤ e mid - e i := ih i mid rfl
        have hlt_mj : mid < j := Fin.lt_def.mpr (by dsimp only [mid]; omega)
        have hne_mj : e j ≠ e mid := e.injective.ne hlt_mj.ne'
        have hle_mj : e mid ≤ e j := e.monotone hlt_mj.le
        have h2 : 1 ≤ |e j - e mid| := hsep (e j) (he_mem j) (e mid) (he_mem mid) hne_mj
        rw [abs_of_nonneg (sub_nonneg.mpr hle_mj)] at h2
        push_cast
        linarith
  let I₀ : Finset (Fin W.card) := Finset.univ.filter (fun i : Fin W.card => (i : ℕ) % M = 0)
  let W' : Finset ℝ := I₀.image (fun i => e i)
  have hW'_sub : W' ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact he_mem i
  have hW'_card : W'.card = I₀.card := Finset.card_image_of_injective _ e.injective
  -- Bound `W.card ≤ I₀.card * M` by covering `Fin W.card` with blocks `[i, i + M)` (`i ∈ I₀`).
  have hcard_nat : W.card ≤ I₀.card * M := by
    let fiber : Fin W.card → Finset (Fin W.card) := fun i =>
      Finset.univ.filter (fun idx : Fin W.card => (i : ℕ) ≤ (idx : ℕ) ∧ (idx : ℕ) < (i : ℕ) + M)
    have hcov : (Finset.univ : Finset (Fin W.card)) ⊆ I₀.biUnion fiber := by
      intro idx _
      let q : Fin W.card :=
        ⟨((idx : ℕ) / M) * M, lt_of_le_of_lt (Nat.div_mul_le_self _ _) idx.isLt⟩
      have hq_mem : q ∈ I₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [q]; exact Nat.mul_mod_left _ _
      refine Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [q]
      have hdiv := Nat.div_add_mod (idx : ℕ) M
      have hmod := Nat.mod_lt (idx : ℕ) hM1
      rw [mul_comm ((idx : ℕ) / M) M]
      omega
    have hfib_le : ∀ i ∈ I₀, (fiber i).card ≤ M := by
      intro i _
      have hinj : Set.InjOn (fun a : Fin W.card => (a : ℕ)) (fiber i : Set (Fin W.card)) :=
        fun _ _ _ _ h => Fin.ext h
      have hmaps : Set.MapsTo (fun a : Fin W.card => (a : ℕ))
          (fiber i : Set (Fin W.card)) (Finset.Ico (i : ℕ) ((i : ℕ) + M) : Set ℕ) := by
        intro a ha
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
      calc (fiber i).card ≤ (Finset.Ico (i : ℕ) ((i : ℕ) + M)).card :=
            Finset.card_le_card_of_injOn (fun a : Fin W.card => (a : ℕ)) hmaps hinj
        _ = M := by rw [Nat.card_Ico]; omega
    calc W.card = (Finset.univ : Finset (Fin W.card)).card := by simp
      _ ≤ (I₀.biUnion fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ i ∈ I₀, (fiber i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I₀, M := Finset.sum_le_sum hfib_le
      _ = I₀.card * M := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_real : (W.card : ℝ) ≤ (2 * Δ + 2) * (W'.card : ℝ) := by
    have hr : (W.card : ℝ) ≤ (I₀.card : ℝ) * (M : ℝ) := by exact_mod_cast hcard_nat
    rw [hW'_card, mul_comm (2 * Δ + 2)]
    exact hr.trans (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
  refine ⟨W', hW'_sub, hcard_real, fun x hx y hy hxy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hij_ne : i ≠ j := fun h => hxy (congrArg e h)
  have hi_mod : (i : ℕ) % M = 0 := (Finset.mem_filter.mp hi).2
  have hj_mod : (j : ℕ) % M = 0 := (Finset.mem_filter.mp hj).2
  have hgap_ij : 2 * Δ + 1 ≤ |e i - e j| := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hnat_lt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hlt
      have hM_le_diff : M ≤ (j : ℕ) - (i : ℕ) := by
        obtain ⟨qi, hqi⟩ := Nat.dvd_of_mod_eq_zero hi_mod
        obtain ⟨qj, hqj⟩ := Nat.dvd_of_mod_eq_zero hj_mod
        have hq_lt : qi < qj := by
          by_contra hnot
          have : M * qj ≤ M * qi := Nat.mul_le_mul_left M (not_lt.mp hnot)
          omega
        have : M * (qi + 1) ≤ M * qj := Nat.mul_le_mul_left M hq_lt
        rw [mul_add, mul_one] at this
        omega
      have hstep := he_step ((j : ℕ) - (i : ℕ)) i j (by omega)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (e.monotone hlt.le))]
      have hMr : (M : ℝ) ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hM_le_diff
      linarith
    · exact absurd heq hij_ne
    · have hnat_lt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hgt
      have hM_le_diff : M ≤ (i : ℕ) - (j : ℕ) := by
        obtain ⟨qi, hqi⟩ := Nat.dvd_of_mod_eq_zero hi_mod
        obtain ⟨qj, hqj⟩ := Nat.dvd_of_mod_eq_zero hj_mod
        have hq_lt : qj < qi := by
          by_contra hnot
          have : M * qi ≤ M * qj := Nat.mul_le_mul_left M (not_lt.mp hnot)
          omega
        have : M * (qj + 1) ≤ M * qi := Nat.mul_le_mul_left M hq_lt
        rw [mul_add, mul_one] at this
        omega
      have hstep := he_step ((i : ℕ) - (j : ℕ)) j i (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr (e.monotone hgt.le))]
      have hMr : (M : ℝ) ≤ (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hM_le_diff
      linarith
  have hη_i : |η_fn (e i)| ≤ Δ := hη (e i) (he_mem i)
  have hη_j : |η_fn (e j)| ≤ Δ := hη (e j) (he_mem j)
  have htri1 := abs_add_le
    ((e i + η_fn (e i)) - (e j + η_fn (e j)))
    (-(η_fn (e i) - η_fn (e j)))
  have hsimp : ((e i + η_fn (e i)) - (e j + η_fn (e j))) + (-(η_fn (e i) - η_fn (e j))) =
      e i - e j := by ring
  rw [hsimp, abs_neg] at htri1
  have htri2 := abs_sub (η_fn (e i)) (η_fn (e j))
  linarith

private lemma two_le_log_four_mul_sm {X : ℕ} (hX16 : 16 ≤ X) :
    2 ≤ Real.log (4 * (X : ℝ)) := by
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h := Real.log_le_log (Real.exp_pos 2) he2
  rwa [Real.log_exp] at h

/-- **Single-block shifted-ordinate level-set Montgomery–Vaughan cardinality bound:**
if `W'` has `1`-separated shifted ordinates `x + η_fn x ∈ [-T_max, T_max]` (`T_max ≥ 1`) at each
of which `‖dirPoly (2 N) (normBlockVec σ N I f) (x + η_fn x)‖ ≥ U_low > 0` (`1 ≤ N ≤ 3 X`,
`16 ≤ X`), and `∑_{b ∈ I} f(b)^2 ≤ E₀ N`, then
`(W'.card : ℝ) ≤ 256 * E₀ * (log(4 X))^2 * (T_max + N) * N / U_low^2`. -/
private lemma card_levelSet_shifted_dirPoly_le
    {σ : ℝ} (hσ0 : 0 ≤ σ) {N X : ℕ} (hN1 : 1 ≤ N) (hN3X : N ≤ 3 * X) (hX16 : 16 ≤ X)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ico N (2 * N)) (f : ℕ → ℝ)
    {E₀ : ℝ} (hE₀ : 0 ≤ E₀) (hf_l2 : ∑ b ∈ I, (f b) ^ 2 ≤ E₀ * (N : ℝ))
    (W' : Finset ℝ) (η_fn : ℝ → ℝ)
    {T_max U_low : ℝ} (hT1 : 1 ≤ T_max) (hU : 0 < U_low)
    (hsep' : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x + η_fn x) - (y + η_fn y)|)
    (hT_bd : ∀ x ∈ W', |x + η_fn x| ≤ T_max)
    (hlow : ∀ x ∈ W',
      U_low ≤ ‖_root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) (x + η_fn x)‖) :
    (W'.card : ℝ) ≤
      256 * E₀ * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) * (N : ℝ) / U_low ^ 2 := by
  classical
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_sm hX16
  let sh : ℝ → ℝ := fun x => x + η_fn x
  have hinj : Set.InjOn sh (W' : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep' x hx y hy hne
    change 1 ≤ |sh x - sh y| at h1
    rw [hxy, sub_self, abs_zero] at h1
    linarith
  let T_set : Finset ℝ := W'.image sh
  have hcard_eq : T_set.card = W'.card := Finset.card_image_of_injOn hinj
  have hT_sep : ∀ t₁ ∈ T_set, ∀ t₂ ∈ T_set, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
    exact hsep' x hx y hy (fun h => hne (congrArg sh h))
  have hT_diam : ∀ t₁ ∈ T_set, ∀ t₂ ∈ T_set, |t₁ - t₂| ≤ 2 * T_max := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
    have h1 := hT_bd x hx
    have h2 := hT_bd y hy
    have htri := abs_sub (sh x) (sh y)
    linarith
  have hsum_low :
      (W'.card : ℝ) * U_low ^ 2 ≤
        ∑ t ∈ T_set, ‖_root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) t‖ ^ 2 := by
    rw [← hcard_eq]
    calc (T_set.card : ℝ) * U_low ^ 2
        = ∑ _t ∈ T_set, U_low ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T_set, ‖_root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) t‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          exact pow_le_pow_left₀ hU.le (hlow x hx) 2
  have hmv := _root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le
    (2 * N) (by omega) (normBlockVec σ N I f) (by positivity : 0 ≤ 2 * T_max) hT_sep hT_diam
  -- Bound the Montgomery–Vaughan window factor by `256 * (log(4 X))^2 * (T_max + N)`:
  have hwin_le :
      (2 * T_max + 1 + 4 * ((2 * N : ℕ) : ℝ) * (1 + Real.log ((2 * N : ℕ) : ℝ))) *
        (1 + 2 * Real.log ((2 * N : ℕ) : ℝ)) ≤
      256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) := by
    have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2N_le : ((2 * N : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ 2 := by
      have h1 : ((2 * N : ℕ) : ℝ) ≤ 6 * (X : ℝ) := by
        have : 2 * N ≤ 6 * X := by omega
        exact_mod_cast this
      have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
      nlinarith only [h1, hX16_r]
    have hlog_2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by
      calc Real.log ((2 * N : ℕ) : ℝ)
          ≤ Real.log ((4 * (X : ℝ)) ^ 2) := Real.log_le_log h2N_pos h2N_le
        _ = 2 * Real.log (4 * (X : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have h2N_cast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : 2 * T_max + 1 + 4 * ((2 * N : ℕ) : ℝ) * (1 + Real.log ((2 * N : ℕ) : ℝ)) ≤
        48 * Real.log (4 * (X : ℝ)) * (T_max + (N : ℝ)) := by
      have h1a : 4 * ((2 * N : ℕ) : ℝ) * (1 + Real.log ((2 * N : ℕ) : ℝ)) ≤
          (8 * (N : ℝ)) * (3 * Real.log (4 * (X : ℝ))) := by
        rw [h2N_cast, show (4 : ℝ) * (2 * (N : ℝ)) = 8 * (N : ℝ) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlog_2N, hlog4X_ge2]) (by positivity)
      have h1b : 2 * T_max + 1 ≤ 48 * Real.log (4 * (X : ℝ)) * T_max := by
        nlinarith only [hT1, hlog4X_ge2]
      have h1c : (8 * (N : ℝ)) * (3 * Real.log (4 * (X : ℝ))) ≤
          48 * Real.log (4 * (X : ℝ)) * (N : ℝ) := by
        have : 0 ≤ Real.log (4 * (X : ℝ)) * (N : ℝ) := by positivity
        linarith
      linarith only [h1a, h1b, h1c]
    have h2 : 1 + 2 * Real.log ((2 * N : ℕ) : ℝ) ≤ 5 * Real.log (4 * (X : ℝ)) := by
      linarith only [hlog4X_ge2, hlog_2N]
    calc (2 * T_max + 1 + 4 * ((2 * N : ℕ) : ℝ) * (1 + Real.log ((2 * N : ℕ) : ℝ))) *
          (1 + 2 * Real.log ((2 * N : ℕ) : ℝ))
        ≤ (48 * Real.log (4 * (X : ℝ)) * (T_max + (N : ℝ))) * (5 * Real.log (4 * (X : ℝ))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) := by
          have hTN_pos : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) := by positivity
          nlinarith only [hTN_pos]
  have henergy :
      (∑ idx : Fin (2 * N), ‖normBlockVec σ N I f idx‖ ^ 2) ≤ E₀ * (N : ℝ) :=
    (normBlockVec_l1_and_l2_le hσ0 hN1 hI f).2.1.trans hf_l2
  have hprod_le :
      (W'.card : ℝ) * U_low ^ 2 ≤
        256 * E₀ * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) * (N : ℝ) := by
    refine hsum_low.trans (hmv.trans ?_)
    calc _ ≤ (256 * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ))) * (E₀ * (N : ℝ)) :=
          mul_le_mul hwin_le henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 256 * E₀ * (Real.log (4 * (X : ℝ))) ^ 2 * (T_max + (N : ℝ)) * (N : ℝ) := by ring
  exact (le_div_iff₀ (sq_pos_of_pos hU)).mpr hprod_le

private lemma mellin_line_one_tail_le (m : ℕ) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {T_P : ℝ}, 1 ≤ T_P →
        (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) ≤
        C_t / T_P ^ m := by
  obtain ⟨C_m, hCm_pos, hbd⟩ := exists_bound_smoothDyadicMellinSymbol_strip
    (m + 1) (c₀ := 1) (c₁ := 1) zero_lt_one le_rfl
  set I_sq : ℝ := ∫ η : ℝ, (1 + η ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun η => by positivity
  refine ⟨C_m * (I_sq + 1), by positivity, fun {T_P} hTP1 => ?_⟩
  have hTP_pos : 0 < T_P := lt_of_lt_of_le zero_lt_one hTP1
  have hint_sym : Integrable
      (fun η : ℝ => ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) :=
    (integrable_smoothDyadicMellinSymbol_line zero_lt_one).norm
  have hint_dom : IntegrableOn
      (fun η : ℝ => (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹) ((Set.Icc (-T_P) T_P)ᶜ) :=
    (integrable_inv_one_add_sq.const_mul (C_m / T_P ^ m)).integrableOn
  have hpt : ∀ η ∈ (Set.Icc (-T_P) T_P)ᶜ,
      ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by
    intro η hη
    have h_abs : T_P < |η| := by
      by_contra hle
      exact hη (abs_le.mp (not_lt.mp hle))
    have h1 : T_P ^ m ≤ (1 + |η|) ^ m :=
      pow_le_pow_left₀ hTP_pos.le (by linarith) m
    have h2 : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
      have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      nlinarith only [this, abs_nonneg η]
    have hprod : T_P ^ m * (1 + η ^ 2) ≤ (1 + |η|) ^ (m + 2) := by
      rw [pow_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
        ≤ C_m / (1 + |η|) ^ (m + 2) := hbd 1 ⟨le_rfl, le_rfl⟩ η
      _ ≤ C_m / (T_P ^ m * (1 + η ^ 2)) :=
          div_le_div_of_nonneg_left hCm_pos.le (by positivity) hprod
      _ = (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hm := MeasureTheory.setIntegral_mono_on
    hint_sym.integrableOn hint_dom measurableSet_Icc.compl hpt
  calc (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖)
      ≤ ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := hm
    _ = (C_m / T_P ^ m) * ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (1 + η ^ 2)⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (C_m / T_P ^ m) * I_sq := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
          (Eventually.of_forall fun η => by positivity)
    _ ≤ C_m * (I_sq + 1) / T_P ^ m := by
        have hpos : 0 ≤ C_m / T_P ^ m := by positivity
        calc (C_m / T_P ^ m) * I_sq ≤ (C_m / T_P ^ m) * (I_sq + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hpos
          _ = C_m * (I_sq + 1) / T_P ^ m := by ring

private lemma nat_mul_cpow_sm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [← Complex.ofReal_natCast, Nat.cast_mul, ofReal_mul_cpow_sm ha_pos hb_pos z,
    Complex.ofReal_natCast, Complex.ofReal_natCast]

/-- **Fixed-abscissa (`c = 1`) Mellin localization on a `3`-factor dyadic box:**
for any active box `I₁ ⊆ [M₁, 2 M₁)`, `I₂ ⊆ [M₂, 2 M₂)`, `I₃ ⊆ [M₃, 2 M₃)`
(`X < 8 M₁ M₂ M₃`, `M₁ M₂ M₃ < 3 X`), `T_P ≥ 1`, and `ω ∈ ℝ`, there exists
`η_raw ∈ [-T_P, T_P]` bounding the `w₀`-weighted triple sum by
`C_box X^{-2σ} ‖D₁(ω - η_raw)‖ ‖D₂(ω - η_raw)‖ ‖D₃(ω - η_raw)‖ + C_t A₁ A₂ A₃ X^{1 - 2σ} / T_P^m`. -/
private lemma smoothedBox3_mellin_trunc_le (m : ℕ) :
    ∃ (C_box C_t : ℝ), 0 < C_box ∧ 0 < C_t ∧
      ∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
        {X M₁ M₂ M₃ : ℕ} (hX1 : 1 ≤ X) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂) (hM₃1 : 1 ≤ M₃)
        (hlo : X < 8 * M₁ * M₂ * M₃) (_hhi : M₁ * M₂ * M₃ < 3 * X)
        {I₁ I₂ I₃ : Finset ℕ} (hI₁ : I₁ ⊆ Finset.Ico M₁ (2 * M₁))
        (hI₂ : I₂ ⊆ Finset.Ico M₂ (2 * M₂)) (hI₃ : I₃ ⊆ Finset.Ico M₃ (2 * M₃))
        (f₁ f₂ f₃ : ℕ → ℝ) {A₁ A₂ A₃ : ℝ} (hA₁0 : 0 ≤ A₁) (hA₂0 : 0 ≤ A₂) (hA₃0 : 0 ≤ A₃)
        (hf₁ : ∑ b ∈ I₁, |f₁ b| ≤ A₁ * (M₁ : ℝ))
        (hf₂ : ∑ b ∈ I₂, |f₂ b| ≤ A₂ * (M₂ : ℝ))
        (hf₃ : ∑ b ∈ I₃, |f₃ b| ≤ A₃ * (M₃ : ℝ))
        {T_P : ℝ} (hTP1 : 1 ≤ T_P) (ω : ℝ),
        ∃ η_raw ∈ Set.Icc (-T_P) T_P,
          ‖∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃,
              ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
                ((smoothDyadicWindow (((m₁ * m₂ * m₃ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ ≤
            C_box * (X : ℝ) ^ (-(2 * σ)) *
              ‖_root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) (ω - η_raw)‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) (ω - η_raw)‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * M₃) (normBlockVec σ M₃ I₃ f₃) (ω - η_raw)‖ +
            C_t * A₁ * A₂ * A₃ * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := by
  obtain ⟨C_tail, hCtail_pos, htail_bd⟩ := mellin_line_one_tail_le m
  set I_Φ : ℝ := ∫ η : ℝ, ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
  have hIΦ_nn : 0 ≤ I_Φ := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨16 * (I_Φ + 1), 16 * C_tail, by positivity, by positivity, ?_⟩
  intro σ hσ0 hσ1 X M₁ M₂ M₃ hX1 hM₁1 hM₂1 hM₃1 hlo _hhi I₁ I₂ I₃ hI₁ hI₂ hI₃
    f₁ f₂ f₃ A₁ A₂ A₃ hA₁0 hA₂0 hA₃0 hf₁ hf₂ hf₃ T_P hTP1 ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁1
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂1
  have hM₃_pos : (0 : ℝ) < (M₃ : ℝ) := Nat.cast_pos.mpr hM₃1
  set Y : ℝ := (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ)
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  let D₁ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) t
  let D₂ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) t
  let D₃ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₃) (normBlockVec σ M₃ I₃ f₃) t
  obtain ⟨hD₁_l1, _, hD₁_cont⟩ := normBlockVec_l1_and_l2_le hσ0.le hM₁1 hI₁ f₁
  obtain ⟨hD₂_l1, _, hD₂_cont⟩ := normBlockVec_l1_and_l2_le hσ0.le hM₂1 hI₂ f₂
  obtain ⟨hD₃_l1, _, hD₃_cont⟩ := normBlockVec_l1_and_l2_le hσ0.le hM₃1 hI₃ f₃
  have hΦ_int := integrable_smoothDyadicMellinSymbol_line (c := 1) zero_lt_one
  have hΦ_cont : Continuous (fun η : ℝ => smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
    smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop)
  let G : ℝ → ℂ := fun η =>
    (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
      ((Y ^ (-(2 * σ + 1)) : ℝ) : ℂ) *
      D₁ (ω - η) * D₂ (ω - η) * D₃ (ω - η)
  -- Express the triple sum as `(1 / (2π)) ∫ η : ℝ, G η`:
  have hbox_eq :
      (∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃,
        ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
          ((smoothDyadicWindow (((m₁ * m₂ * m₃ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η : ℝ, G η := by
    let P_set : Finset ((ℕ × ℕ) × ℕ) := (I₁ ×ˢ I₂) ×ˢ I₃
    let term_fn : ((ℕ × ℕ) × ℕ) → ℝ → ℂ := fun p η =>
      ((f₁ p.1.1 * f₂ p.1.2 * f₃ p.2 : ℝ) : ℂ) *
        ((X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
          ((p.1.1 * p.1.2 * p.2 : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
        ((p.1.1 * p.1.2 * p.2 : ℕ) : ℂ) ^ (-s)
    have hp_pos : ∀ p ∈ P_set, 1 ≤ p.1.1 ∧ 1 ≤ p.1.2 ∧ 1 ≤ p.2 := by
      intro p hp
      obtain ⟨hp12, hp3⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
      exact ⟨le_trans hM₁1 (Finset.mem_Ico.mp (hI₁ hp1)).1,
        le_trans hM₂1 (Finset.mem_Ico.mp (hI₂ hp2)).1,
        le_trans hM₃1 (Finset.mem_Ico.mp (hI₃ hp3)).1⟩
    have hterm_int : ∀ p ∈ P_set, Integrable (term_fn p) := by
      intro p hp
      obtain ⟨ha1, hb1, hc1⟩ := hp_pos p hp
      set n : ℕ := p.1.1 * p.1.2 * p.2
      have hn1 : 1 ≤ n := Nat.mul_pos (Nat.mul_pos ha1 hb1) hc1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcont_p : Continuous (term_fn p) := by
        dsimp only [term_fn]
        have hcX : Continuous (fun η : ℝ => (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)
        have hcn : Continuous (fun η : ℝ => (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hnc_ne)
        exact ((continuous_const.mul ((hcX.mul hΦ_cont).mul hcn)).mul continuous_const)
      set C_p : ℝ := |f₁ p.1.1 * f₂ p.1.2 * f₃ p.2| * (X : ℝ) * (n : ℝ) ^ (-1) * (n : ℝ) ^ (-(2 * σ))
      refine Integrable.mono' (hΦ_int.norm.const_mul C_p) hcont_p.aestronglyMeasurable
        (Eventually.of_forall fun η => ?_)
      dsimp only [term_fn]
      change ‖((f₁ p.1.1 * f₂ p.1.2 * f₃ p.2 : ℝ) : ℂ) *
          ((X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
            (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
          (n : ℂ) ^ (-s)‖ ≤ C_p * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_natCast X, ← Complex.ofReal_natCast n,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hr1 : ((1 : ℂ) + (η : ℂ) * Complex.I).re = 1 := by simp
      have hr2 : (-((1 : ℂ) + (η : ℂ) * Complex.I)).re = -1 := by simp
      have hr3 : (-s).re = -(2 * σ) := by simp [s]
      rw [hr1, hr2, hr3, Real.rpow_one]
      dsimp only [C_p]
      exact le_of_eq (by ring)
    have hlhs_prod :
        (∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃,
          ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
            ((smoothDyadicWindow (((m₁ * m₂ * m₃ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ p ∈ P_set, ∫ η : ℝ, term_fn p η := by
      dsimp only [P_set]
      rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₃ hm₃ => ?_
      have hm₁1 : 1 ≤ m₁ := le_trans hM₁1 (Finset.mem_Ico.mp (hI₁ hm₁)).1
      have hm₂1 : 1 ≤ m₂ := le_trans hM₂1 (Finset.mem_Ico.mp (hI₂ hm₂)).1
      have hm₃1 : 1 ≤ m₃ := le_trans hM₃1 (Finset.mem_Ico.mp (hI₃ hm₃)).1
      have hn1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁1 hm₂1) hm₃1
      rw [smoothDyadicWindow_eq_mellin_integral hn1 hX1 (c := 1) zero_lt_one]
      have hpull :
          ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
              (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ∫ η : ℝ,
                  (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
                    smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
                    ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
              (∫ η : ℝ,
                (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
                  smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
                  ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s)) := by ring
      rw [hpull, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
      rfl
    rw [hlhs_prod, ← MeasureTheory.integral_finset_sum P_set hterm_int]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only [G, D₁, D₂, D₃]
    rw [normBlockVec_dirPoly_eq σ hM₁1 hI₁ f₁ ω η,
      normBlockVec_dirPoly_eq σ hM₂1 hI₂ f₂ ω η,
      normBlockVec_dirPoly_eq σ hM₃1 hI₃ f₃ ω η]
    have hY_cancel :
        ((Y ^ (-(2 * σ + 1)) : ℝ) : ℂ) *
          ((M₁ : ℝ) ^ (2 * σ + 1) : ℂ) *
          ((M₂ : ℝ) ^ (2 * σ + 1) : ℂ) *
          ((M₃ : ℝ) ^ (2 * σ + 1) : ℂ) = 1 := by
      have hYr : Y ^ (-(2 * σ + 1)) *
          ((M₁ : ℝ) ^ (2 * σ + 1) * (M₂ : ℝ) ^ (2 * σ + 1) * (M₃ : ℝ) ^ (2 * σ + 1)) = 1 := by
        have hmul : (M₁ : ℝ) ^ (2 * σ + 1) * (M₂ : ℝ) ^ (2 * σ + 1) * (M₃ : ℝ) ^ (2 * σ + 1) =
            Y ^ (2 * σ + 1) := by
          dsimp only [Y]
          rw [Real.mul_rpow (mul_nonneg hM₁_pos.le hM₂_pos.le) hM₃_pos.le,
            Real.mul_rpow hM₁_pos.le hM₂_pos.le]
        rw [hmul, ← Real.rpow_add hY_pos, neg_add_cancel, Real.rpow_zero]
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) hYr
      push_cast at hc
      calc _ = ((Y ^ (-(2 * σ + 1)) : ℝ) : ℂ) *
              (((M₁ : ℝ) ^ (2 * σ + 1) : ℂ) * ((M₂ : ℝ) ^ (2 * σ + 1) : ℂ) *
                ((M₃ : ℝ) ^ (2 * σ + 1) : ℂ)) := by ring
        _ = 1 := hc
    set z_η : ℂ := -s - ((1 : ℂ) + (η : ℂ) * Complex.I)
    have hsum_eq :
        (∑ p ∈ P_set, term_fn p η) =
          (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
            (∑ m₁ ∈ I₁, ((f₁ m₁ : ℝ) : ℂ) * (m₁ : ℂ) ^ z_η) *
            (∑ m₂ ∈ I₂, ((f₂ m₂ : ℝ) : ℂ) * (m₂ : ℂ) ^ z_η) *
            (∑ m₃ ∈ I₃, ((f₃ m₃ : ℝ) : ℂ) * (m₃ : ℂ) ^ z_η) := by
      dsimp only [P_set, term_fn]
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ =>
        Finset.sum_congr rfl fun m₃ hm₃ => ?_
      have hm₁1 : 1 ≤ m₁ := le_trans hM₁1 (Finset.mem_Ico.mp (hI₁ hm₁)).1
      have hm₂1 : 1 ≤ m₂ := le_trans hM₂1 (Finset.mem_Ico.mp (hI₂ hm₂)).1
      have hm₃1 : 1 ≤ m₃ := le_trans hM₃1 (Finset.mem_Ico.mp (hI₃ hm₃)).1
      have hn_ne : ((m₁ * m₂ * m₃ : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hm₁1 hm₂1) hm₃1).ne'
      have hcp :
          ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) *
            ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s) =
          (m₁ : ℂ) ^ z_η * (m₂ : ℂ) ^ z_η * (m₃ : ℂ) ^ z_η := by
        rw [← Complex.cpow_add _ _ hn_ne,
          show -((1 : ℂ) + (η : ℂ) * Complex.I) + (-s) = z_η by dsimp only [z_η]; ring,
          nat_mul_cpow_sm (Nat.mul_pos hm₁1 hm₂1) hm₃1 z_η,
          nat_mul_cpow_sm hm₁1 hm₂1 z_η]
      calc ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
              ((X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
                smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
                ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s)
          = ((f₁ m₁ : ℝ) : ℂ) * ((f₂ m₂ : ℝ) : ℂ) * ((f₃ m₃ : ℝ) : ℂ) *
              (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
              smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
              (((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) *
                ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-s)) := by push_cast; ring
        _ = _ := by rw [hcp]; ring
    rw [hsum_eq]
    calc (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
            (∑ m₁ ∈ I₁, ((f₁ m₁ : ℝ) : ℂ) * (m₁ : ℂ) ^ z_η) *
            (∑ m₂ ∈ I₂, ((f₂ m₂ : ℝ) : ℂ) * (m₂ : ℂ) ^ z_η) *
            (∑ m₃ ∈ I₃, ((f₃ m₃ : ℝ) : ℂ) * (m₃ : ℂ) ^ z_η)
        = (((Y ^ (-(2 * σ + 1)) : ℝ) : ℂ) *
            ((M₁ : ℝ) ^ (2 * σ + 1) : ℂ) *
            ((M₂ : ℝ) ^ (2 * σ + 1) : ℂ) *
            ((M₃ : ℝ) ^ (2 * σ + 1) : ℂ)) *
            ((X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
              smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
              (∑ m₁ ∈ I₁, ((f₁ m₁ : ℝ) : ℂ) * (m₁ : ℂ) ^ z_η) *
              (∑ m₂ ∈ I₂, ((f₂ m₂ : ℝ) : ℂ) * (m₂ : ℂ) ^ z_η) *
              (∑ m₃ ∈ I₃, ((f₃ m₃ : ℝ) : ℂ) * (m₃ : ℂ) ^ z_η)) := by
          rw [hY_cancel, one_mul]
      _ = _ := by dsimp only [z_η]; ring
  -- Bound the prefactor `(1 / (2π)) * X * Y^{-(2σ + 1)} ≤ 16 * X^{-2σ}`:
  have hY_gt : (X : ℝ) / 8 ≤ Y := by
    have hr : (X : ℝ) ≤ 8 * (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ) := by
      have : X ≤ 8 * M₁ * M₂ * M₃ := hlo.le
      exact_mod_cast this
    dsimp only [Y]; linarith
  have hY_pow : Y ^ (-(2 * σ)) ≤ 8 * (X : ℝ) ^ (-(2 * σ)) := by
    calc Y ^ (-(2 * σ))
        ≤ ((X : ℝ) / 8) ^ (-(2 * σ)) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hX_pos (by norm_num)) hY_gt (by linarith)
      _ = (X : ℝ) ^ (-(2 * σ)) / (8 : ℝ) ^ (-(2 * σ)) :=
          Real.div_rpow hX_pos.le (by norm_num) _
      _ = (8 : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), neg_neg, mul_comm]
      _ ≤ 8 * (X : ℝ) ^ (-(2 * σ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
            (by linarith)).trans_eq (Real.rpow_one 8)
  have hpref_16 : (1 / (2 * Real.pi)) * ((X : ℝ) * Y ^ (-(2 * σ + 1))) ≤
      16 * (X : ℝ) ^ (-(2 * σ)) := by
    have hY_split : (X : ℝ) * Y ^ (-(2 * σ + 1)) = ((X : ℝ) / Y) * Y ^ (-(2 * σ)) := by
      rw [show -(2 * σ + 1) = -1 + -(2 * σ) by ring, Real.rpow_add hY_pos,
        Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
    have hXY_le8 : (X : ℝ) / Y ≤ 8 := (div_le_iff₀ hY_pos).mpr (by linarith)
    have h2pi_ge4 : (4 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
    have hdiv_le : 1 / (2 * Real.pi) ≤ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) h2pi_ge4
    rw [hY_split]
    calc (1 / (2 * Real.pi)) * (((X : ℝ) / Y) * Y ^ (-(2 * σ)))
        ≤ (1 / 4 : ℝ) * (8 * (8 * (X : ℝ) ^ (-(2 * σ)))) := by
          refine mul_le_mul hdiv_le (mul_le_mul hXY_le8 hY_pow (Real.rpow_nonneg hY_pos.le _) (by norm_num))
            (by positivity) (by norm_num)
      _ = 16 * (X : ℝ) ^ (-(2 * σ)) := by ring
  -- Pointwise norm of `G η`:
  have hG_norm : ∀ η : ℝ,
      ‖G η‖ =
        ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
          (‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖) := by
    intro η
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      ← Complex.ofReal_natCast X, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hY_pos.le _)]
    have hr1 : ((1 : ℂ) + (η : ℂ) * Complex.I).re = 1 := by simp
    rw [hr1, Real.rpow_one]
    ring
  have hD_prod_le : ∀ η : ℝ,
      ‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖ ≤ A₁ * A₂ * A₃ * Y := by
    intro η
    have h1 : ‖D₁ (ω - η)‖ ≤ A₁ * (M₁ : ℝ) := (hD₁_l1 _).trans hf₁
    have h2 : ‖D₂ (ω - η)‖ ≤ A₂ * (M₂ : ℝ) := (hD₂_l1 _).trans hf₂
    have h3 : ‖D₃ (ω - η)‖ ≤ A₃ * (M₃ : ℝ) := (hD₃_l1 _).trans hf₃
    calc ‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖
        ≤ (A₁ * (M₁ : ℝ)) * (A₂ * (M₂ : ℝ)) * (A₃ * (M₃ : ℝ)) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)
      _ = A₁ * A₂ * A₃ * Y := by dsimp only [Y]; ring
  have hG_int : Integrable G := by
    have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG_cont : Continuous G := by
      dsimp only [G]
      have hcX : Continuous (fun η : ℝ => (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)
      exact (((((hcX.mul hΦ_cont).mul continuous_const).mul
        (hD₁_cont.comp (continuous_const.sub continuous_id))).mul
        (hD₂_cont.comp (continuous_const.sub continuous_id))).mul
        (hD₃_cont.comp (continuous_const.sub continuous_id)))
    refine Integrable.mono'
      (hΦ_int.norm.const_mul (((X : ℝ) * Y ^ (-(2 * σ + 1))) * (A₁ * A₂ * A₃ * Y)))
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [hG_norm η]
    calc ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
            ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
            (‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖)
        ≤ ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
            ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
            (A₁ * A₂ * A₃ * Y) :=
          mul_le_mul_of_nonneg_left (hD_prod_le η) (by positivity)
      _ = (((X : ℝ) * Y ^ (-(2 * σ + 1))) * (A₁ * A₂ * A₃ * Y)) *
            ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
  -- Pick `η_raw ∈ [-T_P, T_P]` maximizing `η ↦ ‖D₁(ω - η)‖ * ‖D₂(ω - η)‖ * ‖D₃(ω - η)‖`:
  let P_amp : ℝ → ℝ := fun η => ‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖
  have hP_cont : Continuous P_amp :=
    (((hD₁_cont.comp (continuous_const.sub continuous_id)).norm.mul
      (hD₂_cont.comp (continuous_const.sub continuous_id)).norm).mul
      (hD₃_cont.comp (continuous_const.sub continuous_id)).norm)
  obtain ⟨η_raw, hη_mem, hη_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -T_P ≤ T_P)) hP_cont.continuousOn
  refine ⟨η_raw, hη_mem, ?_⟩
  rw [hbox_eq, ← MeasureTheory.integral_add_compl measurableSet_Icc hG_int, mul_add]
  have htri_int := norm_add_le
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η in Set.Icc (-T_P) T_P, G η)
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η in (Set.Icc (-T_P) T_P)ᶜ, G η)
  -- Bound main window `[-T_P, T_P]`:
  have hmain_le :
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η in Set.Icc (-T_P) T_P, G η‖ ≤
        16 * (I_Φ + 1) * (X : ℝ) ^ (-(2 * σ)) *
          ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_norm_le :
        ‖∫ η in Set.Icc (-T_P) T_P, G η‖ ≤
          ((X : ℝ) * Y ^ (-(2 * σ + 1))) * P_amp η_raw * I_Φ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hm := MeasureTheory.setIntegral_mono_on hG_int.norm.integrableOn
        ((hΦ_int.norm.const_mul (((X : ℝ) * Y ^ (-(2 * σ + 1))) * P_amp η_raw)).integrableOn)
        measurableSet_Icc fun η hη => by
          rw [hG_norm η]
          calc ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * P_amp η
              ≤ ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * P_amp η_raw :=
                mul_le_mul_of_nonneg_left (hη_max hη) (by positivity)
            _ = (((X : ℝ) * Y ^ (-(2 * σ + 1))) * P_amp η_raw) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
      refine hm.trans ?_
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [P_amp]; positivity)
      exact MeasureTheory.setIntegral_le_integral hΦ_int.norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    calc (1 / (2 * Real.pi)) * ‖∫ η in Set.Icc (-T_P) T_P, G η‖
        ≤ (1 / (2 * Real.pi)) * (((X : ℝ) * Y ^ (-(2 * σ + 1))) * P_amp η_raw * I_Φ) :=
          mul_le_mul_of_nonneg_left hint_norm_le (by positivity)
      _ = ((1 / (2 * Real.pi)) * ((X : ℝ) * Y ^ (-(2 * σ + 1)))) * (I_Φ * P_amp η_raw) := by ring
      _ ≤ (16 * (X : ℝ) ^ (-(2 * σ))) * ((I_Φ + 1) * P_amp η_raw) :=
          mul_le_mul hpref_16
            (mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [P_amp]; positivity))
            (by dsimp only [P_amp]; positivity) (by positivity)
      _ = 16 * (I_Φ + 1) * (X : ℝ) ^ (-(2 * σ)) *
            ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖ := by
          dsimp only [P_amp]; ring
  -- Bound complement `(|η| > T_P)`:
  have hcompl_le :
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η in (Set.Icc (-T_P) T_P)ᶜ, G η‖ ≤
        16 * C_tail * A₁ * A₂ * A₃ * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hY_cancel_tail : ((X : ℝ) * Y ^ (-(2 * σ + 1))) * Y = (X : ℝ) * Y ^ (-(2 * σ)) := by
      calc ((X : ℝ) * Y ^ (-(2 * σ + 1))) * Y
          = (X : ℝ) * (Y ^ (-(2 * σ + 1)) * Y ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (X : ℝ) * Y ^ (-(2 * σ)) := by
            rw [← Real.rpow_add hY_pos]; congr 2; ring
    have hint_compl :
        ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, G η‖ ≤
          ((X : ℝ) * Y ^ (-(2 * σ))) * (A₁ * A₂ * A₃) * (C_tail / T_P ^ m) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hm := MeasureTheory.setIntegral_mono_on hG_int.norm.integrableOn
        ((hΦ_int.norm.const_mul (((X : ℝ) * Y ^ (-(2 * σ))) * (A₁ * A₂ * A₃))).integrableOn)
        measurableSet_Icc.compl fun η _ => by
          rw [hG_norm η]
          calc ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
                  (‖D₁ (ω - η)‖ * ‖D₂ (ω - η)‖ * ‖D₃ (ω - η)‖)
              ≤ ((X : ℝ) * Y ^ (-(2 * σ + 1))) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
                  (A₁ * A₂ * A₃ * Y) :=
                mul_le_mul_of_nonneg_left (hD_prod_le η) (by positivity)
            _ = ((((X : ℝ) * Y ^ (-(2 * σ + 1))) * Y) * (A₁ * A₂ * A₃)) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
            _ = (((X : ℝ) * Y ^ (-(2 * σ))) * (A₁ * A₂ * A₃)) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by
                rw [hY_cancel_tail]
      refine hm.trans ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htail_bd hTP1) (by positivity)
    have hX_12σ : (X : ℝ) * (8 * (X : ℝ) ^ (-(2 * σ))) = 8 * (X : ℝ) ^ (1 - 2 * σ) := by
      have : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) = (X : ℝ) ^ (1 - 2 * σ) := by
        rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      calc (X : ℝ) * (8 * (X : ℝ) ^ (-(2 * σ))) = 8 * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by ring
        _ = 8 * (X : ℝ) ^ (1 - 2 * σ) := by rw [this]
    have h2pi_ge1 : (1 / 2 : ℝ) ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
    have hdiv_le2 : 1 / (2 * Real.pi) ≤ (2 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by have := Real.pi_gt_three; linarith)
    calc (1 / (2 * Real.pi)) * ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, G η‖
        ≤ 2 * (((X : ℝ) * (8 * (X : ℝ) ^ (-(2 * σ)))) * (A₁ * A₂ * A₃) * (C_tail / T_P ^ m)) := by
          refine mul_le_mul hdiv_le2 ?_ (norm_nonneg _) zero_le_two
          refine hint_compl.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY_pow hX_pos.le) (by positivity))
            (by positivity)
      _ = 16 * C_tail * A₁ * A₂ * A₃ * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := by
          rw [hX_12σ]; ring
  exact htri_int.trans (add_le_add hmain_le hcompl_le)

/-- **Two-factor specialization of `smoothedBox3_mellin_trunc_le`** (obtained by setting
`M₃ = 1, I₃ = {1}, f₃ ≡ 1, A₃ = 1`). -/
private lemma smoothedBox2_mellin_trunc_le (m : ℕ) :
    ∃ (C_box C_t : ℝ), 0 < C_box ∧ 0 < C_t ∧
      ∀ {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
        {X M₁ M₂ : ℕ} (hX1 : 1 ≤ X) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
        (hlo : X < 4 * M₁ * M₂) (hhi : M₁ * M₂ < 3 * X)
        {I₁ I₂ : Finset ℕ} (hI₁ : I₁ ⊆ Finset.Ico M₁ (2 * M₁))
        (hI₂ : I₂ ⊆ Finset.Ico M₂ (2 * M₂))
        (f₁ f₂ : ℕ → ℝ) {A₁ A₂ : ℝ} (hA₁0 : 0 ≤ A₁) (hA₂0 : 0 ≤ A₂)
        (hf₁ : ∑ b ∈ I₁, |f₁ b| ≤ A₁ * (M₁ : ℝ))
        (hf₂ : ∑ b ∈ I₂, |f₂ b| ≤ A₂ * (M₂ : ℝ))
        {T_P : ℝ} (hTP1 : 1 ≤ T_P) (ω : ℝ),
        ∃ η_raw ∈ Set.Icc (-T_P) T_P,
          ‖∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂,
              ((f₁ m₁ * f₂ m₂ : ℝ) : ℂ) *
                ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((m₁ * m₂ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖ ≤
            C_box * (X : ℝ) ^ (-(2 * σ)) *
              ‖_root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) (ω - η_raw)‖ *
              ‖_root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) (ω - η_raw)‖ +
            C_t * A₁ * A₂ * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := by
  obtain ⟨C_box, C_t, hCb, hCt, h3⟩ := smoothedBox3_mellin_trunc_le m
  refine ⟨C_box, C_t, hCb, hCt, ?_⟩
  intro σ hσ0 hσ1 X M₁ M₂ hX1 hM₁1 hM₂1 hlo hhi I₁ I₂ hI₁ hI₂ f₁ f₂ A₁ A₂ hA₁0 hA₂0 hf₁ hf₂ T_P hTP1 ω
  have hI₃ : ({1} : Finset ℕ) ⊆ Finset.Ico 1 (2 * 1) := by
    intro b hb; rw [Finset.mem_singleton.mp hb]; exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  obtain ⟨η_raw, hη_mem, hbd⟩ := h3 hσ0 hσ1 hX1 hM₁1 hM₂1 (le_rfl : 1 ≤ 1)
    (by omega : X < 8 * M₁ * M₂ * 1) (by omega : M₁ * M₂ * 1 < 3 * X)
    hI₁ hI₂ hI₃ f₁ f₂ (fun _ => (1 : ℝ)) hA₁0 hA₂0 zero_le_one hf₁ hf₂ (by simp) hTP1 ω
  have hD₃_le1 :
      ‖_root_.RHTower.Sieve.dirPoly (2 * 1) (normBlockVec σ 1 {1} (fun _ => (1 : ℝ))) (ω - η_raw)‖ ≤ 1 := by
    have h1 := (normBlockVec_l1_and_l2_le hσ0.le (le_rfl : 1 ≤ 1) hI₃ (fun _ => (1 : ℝ))).1 (ω - η_raw)
    simpa using h1
  refine ⟨η_raw, hη_mem, ?_⟩
  simp only [Finset.sum_singleton, mul_one] at hbd
  calc _ ≤ C_box * (X : ℝ) ^ (-(2 * σ)) *
            ‖_root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) (ω - η_raw)‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) (ω - η_raw)‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * 1) (normBlockVec σ 1 {1} (fun _ => (1 : ℝ))) (ω - η_raw)‖ +
          C_t * A₁ * A₂ * 1 * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := hbd
    _ ≤ C_box * (X : ℝ) ^ (-(2 * σ)) *
          ‖_root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) (ω - η_raw)‖ *
          ‖_root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) (ω - η_raw)‖ * 1 +
        C_t * A₁ * A₂ * 1 * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m := by
        have hnn : 0 ≤ C_box * (X : ℝ) ^ (-(2 * σ)) *
            ‖_root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) (ω - η_raw)‖ *
            ‖_root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) (ω - η_raw)‖ := by
          positivity
        have hm := mul_le_mul_of_nonneg_left hD₃_le1 hnn
        linarith only [hm]
    _ = _ := by ring


/-! ### Smoothed Reference Mode Decay and Total-Variation-`2` Kuzmin–Landau Cancellation -/

private lemma norm_smoothedDyadicSmoothMode_le_div_omega
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ {X : ℕ} (_hX1 : 1 ≤ X) {ω : ℝ} (hω : ω ≠ 0),
        ‖smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ ≤
          C_S * (X : ℝ) ^ (1 - 2 * σ) / |ω| := by
  have hc0 : 0 < 1 - 2 * σ := by linarith
  obtain ⟨C₀, hC₀_pos, hbd⟩ := exists_bound_smoothDyadicMellinSymbol_strip
    0 (c₀ := 1 - 2 * σ) (c₁ := 1 - 2 * σ) hc0 le_rfl
  refine ⟨C₀, hC₀_pos, fun {X} hX1 {ω} hω => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
  rw [smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.2.2 X hX1 s, norm_mul,
    ← Complex.ofReal_natCast X, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
  have h1s_eq : 1 - s = ((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
    dsimp only [s]; push_cast; ring
  have h1s_re : (1 - s).re = 1 - 2 * σ := by rw [h1s_eq]; simp
  rw [h1s_re, h1s_eq]
  have hsym := hbd (1 - 2 * σ) ⟨le_rfl, le_rfl⟩ ω
  rw [pow_one] at hsym
  have hsym' : ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ ≤
      C₀ / |ω| :=
    hsym.trans (div_le_div_of_nonneg_left hC₀_pos.le hω_pos (by linarith))
  calc (X : ℝ) ^ (1 - 2 * σ) *
          ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖
      ≤ (X : ℝ) ^ (1 - 2 * σ) * (C₀ / |ω|) :=
        mul_le_mul_of_nonneg_left hsym' (Real.rpow_nonneg hX_pos.le _)
    _ = C₀ * (X : ℝ) ^ (1 - 2 * σ) / |ω| := by ring

private lemma conj_nat_cpow_sm {m : ℕ} (hm1 : 1 ≤ m) (z : ℂ) :
    starRingEnd ℂ ((m : ℂ) ^ z) = (m : ℂ) ^ (starRingEnd ℂ z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [← Complex.ofReal_natCast,
    Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hm_pos.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

private lemma norm_dirichletBlock_two_sm
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {ω : ℝ} (hω : ω ≠ 0)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hM : M ≤ 2 * N)
    (htN : 3 * |ω| ≤ 4 * Real.pi * (N : ℝ)) :
    let s : ℂ := ((sigma : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ ≤
      (6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma) ∧
    ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ ≤
      2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (M : ℝ) := by
  intro s
  have ht : 0 < |ω| := abs_pos.mpr hω
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have habs : |ω| = -ω := abs_of_neg hneg
    have hrw1 : (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)) =
        ∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; dsimp only [s]; rw [habs]; push_cast; ring
    have hrw2 : (∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) =
        ∑ m ∈ Finset.Ico N M,
          (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 2; dsimp only [s]; rw [habs]; push_cast; ring
    rw [hrw1, hrw2]
    exact ⟨_root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
        hsigma |ω| ht N M hN hNM hM htN,
      _root_.RHTower.Sieve.norm_dirichletBlock_log_sigma_le_kuzminLandau
        hsigma |ω| ht N M hN hNM hM htN⟩
  · have habs : |ω| = ω := abs_of_pos hpos
    have hconj1 :
        ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ =
          ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ))‖ := by
      rw [← Complex.norm_conj (∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)), map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [conj_nat_cpow_sm (le_trans hN (Finset.mem_Ico.mp hm).1)]
      congr 1; dsimp only [s]; rw [habs]
      simp only [map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hconj2 :
        ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ =
          ‖∑ m ∈ Finset.Ico N M,
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-(sigma : ℂ) - Complex.I * ((|ω| : ℝ) : ℂ))‖ := by
      rw [← Complex.norm_conj (∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)),
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_mul, Complex.conj_ofReal, conj_nat_cpow_sm (le_trans hN (Finset.mem_Ico.mp hm).1)]
      congr 2; dsimp only [s]; rw [habs]
      simp only [map_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj1, hconj2]
    exact ⟨_root_.RHTower.Sieve.norm_dirichletBlock_sigma_le_kuzminLandau
        hsigma |ω| ht N M hN hNM hM htN,
      _root_.RHTower.Sieve.norm_dirichletBlock_log_sigma_le_kuzminLandau
        hsigma |ω| ht N M hN hNM hM htN⟩

/-- Extension of two-sided Kuzmin–Landau cancellation from `M ≤ 2 N` to `M ≤ 4 N` by splitting
`[N, M)` at `min M (2 N)`. -/
private lemma norm_dirichletBlock_upto_four_sm
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {ω : ℝ} (hω : ω ≠ 0)
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hM4 : M ≤ 4 * N)
    (htN : 3 * |ω| ≤ 4 * Real.pi * (N : ℝ)) :
    let s : ℂ := ((sigma : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    ‖∑ m ∈ Finset.Ico N M, (m : ℂ) ^ (-s)‖ ≤
      3 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) ∧
    ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖ ≤
      6 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (4 * (N : ℝ)) := by
  intro s
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h4N_ge1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg h4N_ge1
  set K : ℕ := min M (2 * N)
  have hNK : N ≤ K := le_min hNM (by omega)
  have hKM : K ≤ M := min_le_left M (2 * N)
  have hK_2N : K ≤ 2 * N := min_le_right M (2 * N)
  obtain ⟨hb1_u, hb1_l⟩ := norm_dirichletBlock_two_sm hsigma hω hN hNK hK_2N htN
  have hlogK_le : Real.log (K : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr (le_trans hN hNK))
      (by
        calc (K : ℝ) ≤ ((4 * N : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          _ = 4 * (N : ℝ) := by push_cast; ring)
  have hsplit_u := (Finset.sum_Ico_consecutive (fun m : ℕ => (m : ℂ) ^ (-s)) hNK hKM).symm
  have hsplit_l := (Finset.sum_Ico_consecutive
    (fun m : ℕ => (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) hNK hKM).symm
  rw [hsplit_u, hsplit_l]
  by_cases hle2 : M ≤ 2 * N
  · have hKM_eq : K = M := min_eq_left hle2
    rw [hKM_eq, Finset.Ico_self, Finset.sum_empty, add_zero, add_zero]
    rw [hKM_eq] at hb1_u hb1_l hlogK_le
    have hbase_nn : 0 ≤ (6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma) := by
      have : 0 < |ω| := abs_pos.mpr hω; positivity
    refine ⟨by linarith, ?_⟩
    calc ‖∑ m ∈ Finset.Ico N M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖
        ≤ 2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (M : ℝ) := hb1_l
      _ ≤ 2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogK_le (by positivity)
      _ ≤ 6 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (4 * (N : ℝ)) := by
          nlinarith only [hbase_nn, hlog4N_nn]
  · have h2N_lt : 2 * N < M := not_le.mp hle2
    have hK_eq : K = 2 * N := min_eq_right h2N_lt.le
    have h2N1 : 1 ≤ 2 * N := by omega
    have hM_le_2K : M ≤ 2 * (2 * N) := by omega
    have ht2N : 3 * |ω| ≤ 4 * Real.pi * ((2 * N : ℕ) : ℝ) := by
      push_cast; nlinarith only [htN, Real.pi_pos, hN_pos]
    obtain ⟨hb2_u, hb2_l⟩ := norm_dirichletBlock_two_sm hsigma hω h2N1 h2N_lt.le hM_le_2K ht2N
    rw [hK_eq]
    rw [hK_eq] at hb1_u hb1_l hlogK_le
    -- Bound `(2 N)` block factor by `2` times the `N` block factor:
    have h2N_fac :
        (6 * Real.pi * ((2 * N : ℕ) : ℝ) / |ω| + 1) * ((2 * N : ℕ) : ℝ) ^ (-sigma) ≤
          2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) := by
      have hω_pos : 0 < |ω| := abs_pos.mpr hω
      have hrpow_le : ((2 * N : ℕ) : ℝ) ^ (-sigma) ≤ (N : ℝ) ^ (-sigma) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr (by omega)) (by linarith)
      have hlin_le : 6 * Real.pi * ((2 * N : ℕ) : ℝ) / |ω| + 1 ≤
          2 * (6 * Real.pi * (N : ℝ) / |ω| + 1) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have hq_nn : 0 ≤ 6 * Real.pi * (N : ℝ) / |ω| := by positivity
        linarith [show 6 * Real.pi * (2 * (N : ℝ)) / |ω| = 2 * (6 * Real.pi * (N : ℝ) / |ω|) by ring]
      calc (6 * Real.pi * ((2 * N : ℕ) : ℝ) / |ω| + 1) * ((2 * N : ℕ) : ℝ) ^ (-sigma)
          ≤ (2 * (6 * Real.pi * (N : ℝ) / |ω| + 1)) * (N : ℝ) ^ (-sigma) :=
            mul_le_mul hlin_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ = 2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) := by ring
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (le_trans hN hNM)) (by exact_mod_cast hM4)
    have htri_u := norm_add_le
      (∑ m ∈ Finset.Ico N (2 * N), (m : ℂ) ^ (-s))
      (∑ m ∈ Finset.Ico (2 * N) M, (m : ℂ) ^ (-s))
    have htri_l := norm_add_le
      (∑ m ∈ Finset.Ico N (2 * N), (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s))
      (∑ m ∈ Finset.Ico (2 * N) M, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s))
    refine ⟨by linarith [htri_u, hb1_u, hb2_u, h2N_fac], ?_⟩
    have hl1 :
        2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) *
            Real.log ((2 * N : ℕ) : ℝ) ≤
          2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (4 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogK_le (by have := abs_pos.mpr hω; positivity)
    have hl2 :
        2 * ((6 * Real.pi * ((2 * N : ℕ) : ℝ) / |ω| + 1) * ((2 * N : ℕ) : ℝ) ^ (-sigma)) *
            Real.log (M : ℝ) ≤
          4 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) * Real.log (4 * (N : ℝ)) := by
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (le_trans hN hNM))
      calc 2 * ((6 * Real.pi * ((2 * N : ℕ) : ℝ) / |ω| + 1) * ((2 * N : ℕ) : ℝ) ^ (-sigma)) *
              Real.log (M : ℝ)
          ≤ 2 * (2 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma))) *
              Real.log (4 * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2N_fac zero_le_two) hlogM_le hlogM_nn
              (by have := abs_pos.mpr hω; positivity)
        _ = 4 * ((6 * Real.pi * (N : ℝ) / |ω| + 1) * (N : ℝ) ^ (-sigma)) *
              Real.log (4 * (N : ℝ)) := by ring
    linarith [htri_l, hb1_l, hb2_l, hl1, hl2]

private lemma prefix_fiber_bounds_three {X N b : ℕ}
    (hb1 : 1 ≤ b) (hbX : b ≤ X) (hXN : X + 1 ≤ N) (hN3X : N ≤ 3 * X) :
    let M₁ := (X - 1) / b + 1
    let M₃ := (N - 1) / b + 1
    1 ≤ M₁ ∧ M₁ ≤ M₃ ∧ M₃ ≤ 4 * M₁ ∧
      (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) ∧ (M₁ : ℝ) ≤ 2 * (X : ℝ) / (b : ℝ) ∧
      4 * (M₁ : ℝ) ≤ 8 * (X : ℝ) := by
  intro M₁ M₃
  have hX1 : 1 ≤ X := le_trans hb1 hbX
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hM₁_ge1 : 1 ≤ M₁ := Nat.le_add_left 1 _
  have hM₁₃ : M₁ ≤ M₃ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  have hdiv1 := Nat.div_add_mod (X - 1) b
  have hmod1 : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
  have hM₃_le : M₃ ≤ 4 * M₁ := by
    have hlt_div : (N - 1) / b < 3 * ((X - 1) / b) + 3 := by
      rw [Nat.div_lt_iff_lt_mul hb1, add_mul, mul_assoc, mul_comm ((X - 1) / b) b]
      omega
    dsimp only [M₁, M₃]; omega
  have hmul1 : b * M₁ = b * ((X - 1) / b) + b := by dsimp only [M₁]; ring
  have hlo_nat : X ≤ b * M₁ := by omega
  have hhi_nat : b * M₁ ≤ 2 * X := by omega
  have hlo_r : (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) :=
    (div_le_iff₀' hb_pos).mpr (by exact_mod_cast hlo_nat)
  have hhi_r : (M₁ : ℝ) ≤ 2 * (X : ℝ) / (b : ℝ) :=
    (le_div_iff₀' hb_pos).mpr (by exact_mod_cast hhi_nat)
  have h4M₁ : 4 * (M₁ : ℝ) ≤ 8 * (X : ℝ) := by
    have h2 : 2 * (X : ℝ) / (b : ℝ) ≤ 2 * (X : ℝ) :=
      div_le_self (by positivity) (Nat.one_le_cast.mpr hb1)
    linarith
  exact ⟨hM₁_ge1, hM₁₃, hM₃_le, hlo_r, hhi_r, h4M₁⟩

private lemma harmonic_Icc_le_two_log4X {X V : ℕ} (hX16 : 16 ≤ X) (hVX : V ≤ 3 * X) :
    (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ)) ≤ 2 * Real.log (4 * (X : ℝ)) := by
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_sm hX16
  rcases eq_or_ne V 0 with rfl | hV0
  · simp; positivity
  · have hV1 : 1 ≤ V := Nat.pos_of_ne_zero hV0
    have hsplit : Finset.Icc 1 V = insert 1 (Finset.Icc 2 V) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ∀ b ∈ Finset.Icc 2 V,
        (1 : ℝ) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ) := by
      intro b hb
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
      have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp := Real.add_one_le_exp (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ))
      rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log hb1_pos] at hexp
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hdiff : (b : ℝ) / ((b - 1 : ℕ) : ℝ) - 1 = 1 / ((b - 1 : ℕ) : ℝ) := by
        rw [div_sub_one hb1_pos.ne', hcast]; ring
      have hle1 : (1 : ℝ) / (b : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hb1_pos (Nat.cast_le.mpr (by omega))
      linarith
    have htel : ∀ K : ℕ, 1 ≤ K →
        (∑ b ∈ Finset.Icc 2 K, (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ))) =
          Real.log (K : ℝ) := by
      intro K hK1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK1
      induction d with
      | zero => simp
      | succ d ih =>
          have hset : Finset.Icc 2 (1 + (d + 1)) = insert (1 + d + 1) (Finset.Icc 2 (1 + d)) := by
            ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), ih (by omega),
            show (1 + d + 1 - 1 : ℕ) = 1 + d by omega, show 1 + (d + 1) = 1 + d + 1 by omega]
          ring
    have hsum_le := (Finset.sum_le_sum hstep).trans_eq (htel V hV1)
    have hlogV_le : Real.log (V : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hV1)
        (by
          have h1 : (V : ℝ) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hVX
          push_cast at h1
          linarith)
    simp only [Nat.cast_one, div_one]
    linarith

/-- **Smoothed linear Type-I `(log * μ_{≤ V})` Kuzmin–Landau bound via total variation `2`:**
valid whenever `1 ≤ V ≤ X`, `16 ≤ X`, `ω ≠ 0`, and `3 |ω| V ≤ 4π X` (in particular at `V = 1`
across the entire linear horizon `0 < |ω| ≤ X`). -/
private lemma norm_smoothedLogMoebius_le
    {σ : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ < 1 / 2)
    {X V : ℕ} (hX16 : 16 ≤ X) (hV1 : 1 ≤ V) (hVX : V ≤ X)
    {ω : ℝ} (hω : ω ≠ 0) (hnyq : 3 * |ω| * (V : ℝ) ≤ 4 * Real.pi * (X : ℝ)) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    ‖∑ n ∈ Finset.Icc X (3 * X),
        (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
          ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      2400 * (Real.log (4 * (X : ℝ))) ^ 2 *
        ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (V : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
  intro s
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_sm hX16
  let c_seq : ℕ → ℂ := fun n =>
    (((ArithmeticFunction.log *
        _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
      (n : ℂ) ^ (-s)
  have hrw :
      (∑ n ∈ Finset.Icc X (3 * X),
        (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
          ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Icc X (3 * X), c_seq n * ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [c_seq]; ring
  rw [hrw]
  set B_pref : ℝ :=
    1200 * (Real.log (4 * (X : ℝ))) ^ 2 *
      ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (V : ℝ) * (X : ℝ) ^ (-(2 * σ)))
  have hB_nn : 0 ≤ B_pref := by dsimp only [B_pref]; positivity
  refine (norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix c_seq hX1 hB_nn ?_).trans_eq
    (by dsimp only [B_pref]; ring)
  intro N hXN hN3X
  have hN1 : 1 ≤ N := by omega
  have hconv_eq :
      (∑ n ∈ Finset.Ico X N, c_seq n) =
        ∑ b ∈ Finset.Icc 1 V,
          ((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℝ) : ℂ) *
            ((b : ℂ) ^ (-s) *
              ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((N - 1) / b + 1),
                (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)) := by
    dsimp only [c_seq]
    have h1 : (∑ n ∈ Finset.Ico X N,
        (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
          (n : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Ico X N,
          (∑ p ∈ n.divisorsAntidiagonal,
            ((ArithmeticFunction.log p.1 : ℝ) : ℂ) *
              ((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V p.2 : ℝ) : ℂ)) *
            (n : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    rw [h1, _root_.RHTower.Sieve.sum_conv_mul_Ico_eq hX1 hN1 (by omega : N - 1 ≤ 3 * X)
      (fun a => ((ArithmeticFunction.log a : ℝ) : ℂ))
      (fun b => ((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℝ) : ℂ))
      (fun n => (n : ℂ) ^ (-s))]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : V ≤ 3 * X))]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
      rw [nat_mul_cpow_sm hm1 hb1 (-s), ArithmeticFunction.log_apply]
      ring
    · intro b hb hnot
      rw [Finset.mem_Icc] at hb hnot
      rw [_root_.RHTower.Sieve.truncAF_apply_of_gt (by omega : V < b), Complex.ofReal_zero, zero_mul]
  rw [hconv_eq]
  have hfib_le : ∀ b ∈ Finset.Icc 1 V,
      ‖((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℝ) : ℂ) *
        ((b : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Ico ((X - 1) / b + 1) ((N - 1) / b + 1),
            (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s))‖ ≤
      12 * Real.log (4 * (X : ℝ)) *
        (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) +
          (X : ℝ) ^ (-(2 * σ))) := by
    intro b hb
    obtain ⟨hb1, hbV⟩ := Finset.mem_Icc.mp hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    set M₁ : ℕ := (X - 1) / b + 1
    set M₃ : ℕ := (N - 1) / b + 1
    obtain ⟨hM₁1, hM₁₃, hM₃4, hM₁_lo, hM₁_hi, h4M₁_le⟩ :=
      prefix_fiber_bounds_three hb1 (le_trans hbV hVX) hXN hN3X
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁1
    have htM₁ : 3 * |ω| ≤ 4 * Real.pi * (M₁ : ℝ) := by
      have h1 : 3 * |ω| * (b : ℝ) ≤ 3 * |ω| * (V : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbV) (by positivity)
      have h2 : 4 * Real.pi * (X : ℝ) ≤ 4 * Real.pi * ((b : ℝ) * (M₁ : ℝ)) := by
        have hbm : (X : ℝ) ≤ (b : ℝ) * (M₁ : ℝ) := (div_le_iff₀' hb_pos).mp hM₁_lo
        exact mul_le_mul_of_nonneg_left hbm (by positivity)
      have h3 : (3 * |ω|) * (b : ℝ) ≤ (4 * Real.pi * (M₁ : ℝ)) * (b : ℝ) := by linarith
      exact le_of_mul_le_mul_right h3 hb_pos
    have hkl := (norm_dirichletBlock_upto_four_sm (by positivity : 0 ≤ 2 * σ)
      hω hM₁1 hM₁₃ hM₃4 htM₁).2
    have hlog_4M₁ : Real.log (4 * (M₁ : ℝ)) ≤ 2 * Real.log (4 * (X : ℝ)) := by
      have h8X : 8 * (X : ℝ) ≤ (4 * (X : ℝ)) ^ 2 := by
        have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
        nlinarith only [hX16_r]
      calc Real.log (4 * (M₁ : ℝ))
          ≤ Real.log ((4 * (X : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) (h4M₁_le.trans h8X)
        _ = 2 * Real.log (4 * (X : ℝ)) := by rw [Real.log_pow]; norm_num
    have hmu_le1 :
        ‖((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact _root_.RHTower.Sieve.abs_truncAF_moebius_le_one V b
    have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      have : (-s).re = -(2 * σ) := by simp [s]
      rw [this]
    have hbm_pow : (b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) := by
      rw [← Real.mul_rpow hb_pos.le hM₁_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hX_pos ((div_le_iff₀' hb_pos).mp hM₁_lo) (by linarith)
    have hmain_b :
        (b : ℝ) ^ (-(2 * σ)) * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) ≤
          12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) +
            (X : ℝ) ^ (-(2 * σ)) := by
      have hprod_eq :
          (b : ℝ) ^ (-(2 * σ)) * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) =
            (6 * Real.pi / |ω|) * (M₁ : ℝ) * ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) +
              ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) := by ring
      have h1 : (M₁ : ℝ) * ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) ≤
          (2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ)) :=
        mul_le_mul hM₁_hi hbm_pow (by positivity) (by positivity)
      have hX_id : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) = (X : ℝ) ^ (1 - 2 * σ) := by
        rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
      have h2 : (6 * Real.pi / |ω|) * ((2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ))) =
          12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) := by
        calc (6 * Real.pi / |ω|) * ((2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ)))
            = (12 * Real.pi / |ω|) * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) * (1 / (b : ℝ)) := by ring
          _ = 12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) := by rw [hX_id]; ring
      rw [hprod_eq]
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * Real.pi / |ω|)
      rw [mul_assoc (6 * Real.pi / |ω|) (M₁ : ℝ), h2] at hm
      linarith only [hm, hbm_pow]
    rw [norm_mul, norm_mul, hb_norm]
    have hlog_nn : 0 ≤ Real.log (4 * (M₁ : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (M₁ : ℝ) := Nat.one_le_cast.mpr hM₁1; linarith)
    calc ‖((_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V b : ℝ) : ℂ)‖ *
            ((b : ℝ) ^ (-(2 * σ)) *
              ‖∑ m ∈ Finset.Ico M₁ M₃, (Real.log (m : ℝ) : ℂ) * (m : ℂ) ^ (-s)‖)
        ≤ 1 * ((b : ℝ) ^ (-(2 * σ)) *
            (6 * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) *
              Real.log (4 * (M₁ : ℝ)))) :=
          mul_le_mul hmu_le1 (mul_le_mul_of_nonneg_left hkl (by positivity)) (by positivity) zero_le_one
      _ = 6 * Real.log (4 * (M₁ : ℝ)) *
            ((b : ℝ) ^ (-(2 * σ)) *
              ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ)))) := by ring
      _ ≤ 6 * (2 * Real.log (4 * (X : ℝ))) *
            (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) +
              (X : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_4M₁ (by norm_num)) hmain_b
            (by positivity) (by positivity)
      _ = 12 * Real.log (4 * (X : ℝ)) *
            (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) +
              (X : ℝ) ^ (-(2 * σ))) := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hfib_le).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hharm := harmonic_Icc_le_two_log4X hX16 (by omega : V ≤ 3 * X)
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hterm1 :
      12 * Real.log (4 * (X : ℝ)) *
          (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) *
            (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ))) ≤
        1152 * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) := by
    calc 12 * Real.log (4 * (X : ℝ)) *
            (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) *
              (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ)))
        ≤ 12 * Real.log (4 * (X : ℝ)) *
            (12 * 4 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (2 * Real.log (4 * (X : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith only [hpi4]) (by positivity))
            hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 1152 * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) := by ring
  have hterm2 :
      12 * Real.log (4 * (X : ℝ)) * ((V : ℝ) * (X : ℝ) ^ (-(2 * σ))) ≤
        12 * (Real.log (4 * (X : ℝ))) ^ 2 * ((V : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
    have hV_nn : 0 ≤ (V : ℝ) * (X : ℝ) ^ (-(2 * σ)) := by positivity
    nlinarith only [hlog4X_ge2, hV_nn]
  dsimp only [B_pref]
  have hq1 : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) := by positivity
  have hq2 : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 * ((V : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by positivity
  linarith [hterm1, hterm2, hq1, hq2,
    show 12 * Real.log (4 * (X : ℝ)) *
        (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) *
          (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ)) +
          (V : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
      12 * Real.log (4 * (X : ℝ)) *
        (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) *
          (∑ b ∈ Finset.Icc 1 V, (1 : ℝ) / (b : ℝ))) +
      12 * Real.log (4 * (X : ℝ)) * ((V : ℝ) * (X : ℝ) ^ (-(2 * σ))) by ring,
    show 1200 * (Real.log (4 * (X : ℝ))) ^ 2 *
        ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (V : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
      1200 * ((Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) +
      1200 * ((Real.log (4 * (X : ℝ))) ^ 2 * ((V : ℝ) * (X : ℝ) ^ (-(2 * σ)))) by ring]

/-- **Smoothed small-box `3`-factor Kuzmin–Landau bound via total variation `2`:**
for any dyadic box `I₁ ⊆ [A, 2 A)`, `I₂ ⊆ [D, 2 D)` with `4 A D ≤ B_max ≤ X` and
`3 |ω| B_max ≤ 4π X`, summing `Λ(a) μ_{≤ V}(d) w₀(a d m / X) (a d m)^{-s}` over `a ∈ I₁`,
`d ∈ I₂`, and `1 ≤ m ≤ 3 X` cancels to `O(log(4 X) (X^{1 - 2σ} / |ω| + B_max X^{-2σ}))`. -/
private lemma norm_smoothedSmallBox3_le
    {σ : ℝ} (hσ0 : 0 < σ) (_hσ1 : σ < 1 / 2)
    {X V A D B_max : ℕ} (hX16 : 16 ≤ X) (hA1 : 1 ≤ A) (hD1 : 1 ≤ D)
    (hAD_le : 4 * A * D ≤ B_max) (hBX : B_max ≤ X)
    {I₁ I₂ : Finset ℕ} (hI₁ : I₁ ⊆ Finset.Ico A (2 * A)) (hI₂ : I₂ ⊆ Finset.Ico D (2 * D))
    {ω : ℝ} (hω : ω ≠ 0) (hnyq : 3 * |ω| * (B_max : ℝ) ≤ 4 * Real.pi * (X : ℝ)) :
    let s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    ‖∑ a ∈ I₁, ∑ d ∈ I₂, ∑ m ∈ Finset.Icc 1 (3 * X),
        ((ArithmeticFunction.vonMangoldt a *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
          ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((a * d * m : ℕ) : ℂ) ^ (-s)‖ ≤
      300 * Real.log (4 * (X : ℝ)) *
        ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
  classical
  intro s
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  -- Bound each fixed `(a, d)` fiber over `m ∈ Icc 1 (3 * X)` via `norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix`:
  have hfiber_ad : ∀ a ∈ I₁, ∀ d ∈ I₂,
      ‖∑ m ∈ Finset.Icc 1 (3 * X),
        ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((a * d * m : ℕ) : ℂ) ^ (-s)‖ ≤
      6 * (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / ((a * d : ℕ) : ℝ)) +
        (X : ℝ) ^ (-(2 * σ))) := by
    intro a ha d hd
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI₁ ha)
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp (hI₂ hd)
    set b : ℕ := a * d
    have hb1 : 1 ≤ b := Nat.mul_pos (le_trans hA1 ha_lo) (le_trans hD1 hd_lo)
    have hb_lt : b < 4 * A * D := by
      have : a * d < (2 * A) * (2 * D) := Nat.mul_lt_mul'' ha_hi hd_hi
      dsimp only [b]; omega
    have hb_leB : b ≤ B_max := le_trans hb_lt.le hAD_le
    have hbX : b ≤ X := le_trans hb_leB hBX
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    let c_b : ℕ → ℂ := fun n => if b ∣ n then (n : ℂ) ^ (-s) else 0
    -- Identify `∑_{m = 1}^{3 X} w₀(b m / X) (b m)^{-s}` with `∑_{n = X}^{3 X} c_b(n) w₀(n / X)`:
    have hsum_cb :
        (∑ m ∈ Finset.Icc 1 (3 * X),
          ((smoothDyadicWindow (((b * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            ((b * m : ℕ) : ℂ) ^ (-s)) =
        ∑ n ∈ Finset.Icc X (3 * X),
          c_b n * ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
      let m_act := (Finset.Icc 1 (3 * X)).filter (fun m => X ≤ b * m ∧ b * m ≤ 3 * X)
      have hl : (∑ m ∈ Finset.Icc 1 (3 * X),
          ((smoothDyadicWindow (((b * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ((b * m : ℕ) : ℂ) ^ (-s)) =
          ∑ m ∈ m_act,
            ((smoothDyadicWindow (((b * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ((b * m : ℕ) : ℂ) ^ (-s) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
        rw [Finset.mem_filter] at hnot
        by_cases hlo_m : b * m ≤ X
        · rw [hle1 (((b * m : ℕ) : ℝ) / (X : ℝ)) ((div_le_one hX_pos).mpr (Nat.cast_le.mpr hlo_m)),
            Complex.ofReal_zero, zero_mul]
        · have hhi_m : 3 * X ≤ b * m := by omega
          have hge3_m : (3 : ℝ) ≤ ((b * m : ℕ) : ℝ) / (X : ℝ) := by
            rw [le_div_iff₀ hX_pos]; exact_mod_cast hhi_m
          rw [hge3 _ hge3_m, Complex.ofReal_zero, zero_mul]
      let n_act := (Finset.Icc X (3 * X)).filter (b ∣ ·)
      have hr : (∑ n ∈ Finset.Icc X (3 * X),
          c_b n * ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) =
          ∑ n ∈ n_act,
            (n : ℂ) ^ (-s) * ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
        dsimp only [c_b, n_act]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      rw [hl, hr]
      refine Finset.sum_nbij' (fun m => b * m) (fun n => n / b) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨_, hlo_m, hhi_m⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo_m, hhi_m⟩, dvd_mul_right b m⟩
      · intro n hn
        obtain ⟨hn_icc, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
        have hmul_eq : b * (n / b) = n := Nat.mul_div_cancel' hdvd
        have hq1 : 1 ≤ n / b := by
          rcases eq_or_ne (n / b) 0 with h0 | hne
          · exfalso; rw [h0, mul_zero] at hmul_eq; omega
          · omega
        have hq_hi : n / b ≤ 3 * X := le_trans (Nat.div_le_self n b) hn_hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_hi⟩, by omega, by omega⟩
      · intro m _; exact Nat.mul_div_cancel_left m hb1
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro m _; ring
    change ‖∑ m ∈ Finset.Icc 1 (3 * X),
        ((smoothDyadicWindow (((b * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ((b * m : ℕ) : ℂ) ^ (-s)‖ ≤ _
    rw [hsum_cb]
    set B_fib : ℝ :=
      3 * (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) + (X : ℝ) ^ (-(2 * σ)))
    refine (norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix c_b hX1 (by dsimp only [B_fib]; positivity)
      ?_).trans_eq (by dsimp only [B_fib]; ring)
    intro N hXN hN3X
    set M₁ : ℕ := (X - 1) / b + 1
    set M₃ : ℕ := (N - 1) / b + 1
    obtain ⟨hM₁1, hM₁₃, hM₃4, hM₁_lo, hM₁_hi, _⟩ :=
      prefix_fiber_bounds_three hb1 hbX hXN hN3X
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁1
    -- Identify `∑_{X ≤ n < N} c_b(n)` with `b^{-s} ∑_{M₁ ≤ m < M₃} m^{-s}`:
    have hpref_eq :
        (∑ n ∈ Finset.Ico X N, c_b n) =
          (b : ℂ) ^ (-s) * ∑ m ∈ Finset.Ico M₁ M₃, (m : ℂ) ^ (-s) := by
      dsimp only [c_b]
      rw [← Finset.sum_filter, Finset.mul_sum]
      symm
      refine Finset.sum_nbij' (fun m => b * m) (fun n => n / b) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
        have hdiv1 := Nat.div_add_mod (X - 1) b
        have hmod1 := Nat.mod_lt (X - 1) hb1
        have hlo_bm : X ≤ b * m := by
          have : b * M₁ ≤ b * m := Nat.mul_le_mul_left b hm_lo
          have hbm1 : b * M₁ = b * ((X - 1) / b) + b := by dsimp only [M₁]; ring
          omega
        have hhi_bm : b * m < N := by
          have hm_le : m ≤ (N - 1) / b := by dsimp only [M₃] at hm_hi; omega
          have : b * m ≤ b * ((N - 1) / b) := Nat.mul_le_mul_left b hm_le
          have hle_N1 : b * ((N - 1) / b) ≤ N - 1 := Nat.mul_div_le (N - 1) b
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo_bm, hhi_bm⟩, dvd_mul_right b m⟩
      · intro n hn
        obtain ⟨hn_ico, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn_ico
        have hmul_eq : b * (n / b) = n := Nat.mul_div_cancel' hdvd
        have hlo_q : M₁ ≤ n / b := by
          dsimp only [M₁]
          have : X - 1 < (n / b) * b := by rw [mul_comm, hmul_eq]; omega
          exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb1).mpr this)
        have hhi_q : n / b < M₃ := by
          dsimp only [M₃]
          have : n / b ≤ (N - 1) / b := Nat.div_le_div_right (by omega : n ≤ N - 1)
          omega
        exact Finset.mem_Ico.mpr ⟨hlo_q, hhi_q⟩
      · intro m _; exact Nat.mul_div_cancel_left m hb1
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro m hm; exact (nat_mul_cpow_sm hb1 (le_trans hM₁1 (Finset.mem_Ico.mp hm).1) (-s)).symm
    rw [hpref_eq, norm_mul]
    have hb_norm : ‖(b : ℂ) ^ (-s)‖ = (b : ℝ) ^ (-(2 * σ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      have : (-s).re = -(2 * σ) := by simp [s]
      rw [this]
    have htM₁ : 3 * |ω| ≤ 4 * Real.pi * (M₁ : ℝ) := by
      have h1 : 3 * |ω| * (b : ℝ) ≤ 3 * |ω| * (B_max : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb_leB) (by positivity)
      have h2 : 4 * Real.pi * (X : ℝ) ≤ 4 * Real.pi * ((b : ℝ) * (M₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' hb_pos).mp hM₁_lo) (by positivity)
      exact le_of_mul_le_mul_right (by linarith : (3 * |ω|) * (b : ℝ) ≤ (4 * Real.pi * (M₁ : ℝ)) * (b : ℝ))
        hb_pos
    have hkl := (norm_dirichletBlock_upto_four_sm (by positivity : 0 ≤ 2 * σ)
      hω hM₁1 hM₁₃ hM₃4 htM₁).1
    have hbm_pow : (b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)) ≤ (X : ℝ) ^ (-(2 * σ)) := by
      rw [← Real.mul_rpow hb_pos.le hM₁_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hX_pos ((div_le_iff₀' hb_pos).mp hM₁_lo) (by linarith)
    have hX_id : (X : ℝ) * (X : ℝ) ^ (-(2 * σ)) = (X : ℝ) ^ (1 - 2 * σ) := by
      rw [show (1 : ℝ) - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
    have hmain_b :
        (b : ℝ) ^ (-(2 * σ)) * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) ≤
          12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) +
            (X : ℝ) ^ (-(2 * σ)) := by
      have hprod_eq :
          (b : ℝ) ^ (-(2 * σ)) * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ))) =
            (6 * Real.pi / |ω|) * ((M₁ : ℝ) * ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ)))) +
              ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) := by ring
      have h1 : (M₁ : ℝ) * ((b : ℝ) ^ (-(2 * σ)) * (M₁ : ℝ) ^ (-(2 * σ))) ≤
          (2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ)) :=
        mul_le_mul hM₁_hi hbm_pow (by positivity) (by positivity)
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * Real.pi / |ω|)
      have h2 : (6 * Real.pi / |ω|) * ((2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ))) =
          12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) := by
        calc (6 * Real.pi / |ω|) * ((2 * (X : ℝ) / (b : ℝ)) * (X : ℝ) ^ (-(2 * σ)))
            = (12 * Real.pi / |ω|) * ((X : ℝ) * (X : ℝ) ^ (-(2 * σ))) * (1 / (b : ℝ)) := by ring
          _ = 12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / (b : ℝ)) := by rw [hX_id]; ring
      rw [h2] at hm
      rw [hprod_eq]
      linarith only [hm, hbm_pow]
    rw [hb_norm]
    calc (b : ℝ) ^ (-(2 * σ)) * ‖∑ m ∈ Finset.Ico M₁ M₃, (m : ℂ) ^ (-s)‖
        ≤ (b : ℝ) ^ (-(2 * σ)) *
            (3 * ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ)))) :=
          mul_le_mul_of_nonneg_left hkl (by positivity)
      _ = 3 * ((b : ℝ) ^ (-(2 * σ)) *
            ((6 * Real.pi * (M₁ : ℝ) / |ω| + 1) * (M₁ : ℝ) ^ (-(2 * σ)))) := by ring
      _ ≤ B_fib := mul_le_mul_of_nonneg_left hmain_b (by norm_num)
  -- Pull `Λ(a) μ_{≤ V}(d)` out of `∑ m` and sum `hfiber_ad` over `a ∈ I₁, d ∈ I₂`:
  have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
    Real.log_nonneg (by have : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16; linarith)
  have hpull_ad :
      (∑ a ∈ I₁, ∑ d ∈ I₂, ∑ m ∈ Finset.Icc 1 (3 * X),
        ((ArithmeticFunction.vonMangoldt a *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
          ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((a * d * m : ℕ) : ℂ) ^ (-s)) =
      ∑ a ∈ I₁, ∑ d ∈ I₂,
        ((ArithmeticFunction.vonMangoldt a *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
          (∑ m ∈ Finset.Icc 1 (3 * X),
            ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              ((a * d * m : ℕ) : ℂ) ^ (-s)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull_ad]
  have hcoef_le : ∀ a ∈ I₁, ∀ d ∈ I₂,
      ‖((ArithmeticFunction.vonMangoldt a *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ)‖ ≤
      Real.log (4 * (X : ℝ)) := by
    intro a ha d _
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI₁ ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (le_trans hA1 ha_lo)
    have ha_4X : (a : ℝ) ≤ 4 * (X : ℝ) := by
      have : a ≤ 4 * X := by omega
      exact_mod_cast this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt a *
            |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d|
        ≤ Real.log (4 * (X : ℝ)) * 1 :=
          mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ha_pos ha_4X))
            (_root_.RHTower.Sieve.abs_truncAF_moebius_le_one V d)
            (abs_nonneg _) hlog4X_nn
      _ = Real.log (4 * (X : ℝ)) := mul_one _
  have hinv_I₁ : (∑ a ∈ I₁, (1 : ℝ) / (a : ℝ)) ≤ 1 := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA1
    have hcard : (I₁.card : ℝ) ≤ (A : ℝ) := by
      have hc : I₁.card ≤ (Finset.Ico A (2 * A)).card := Finset.card_le_card hI₁
      rw [Nat.card_Ico, show 2 * A - A = A by omega] at hc
      exact_mod_cast hc
    calc (∑ a ∈ I₁, (1 : ℝ) / (a : ℝ))
        ≤ ∑ _a ∈ I₁, (1 : ℝ) / (A : ℝ) := by
          refine Finset.sum_le_sum fun a ha =>
            one_div_le_one_div_of_le hA_pos (Nat.cast_le.mpr (Finset.mem_Ico.mp (hI₁ ha)).1)
      _ = (I₁.card : ℝ) * ((1 : ℝ) / (A : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * ((1 : ℝ) / (A : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := mul_one_div_cancel hA_pos.ne'
  have hinv_I₂ : (∑ d ∈ I₂, (1 : ℝ) / (d : ℝ)) ≤ 1 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
    have hcard : (I₂.card : ℝ) ≤ (D : ℝ) := by
      have hc : I₂.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_le_card hI₂
      rw [Nat.card_Ico, show 2 * D - D = D by omega] at hc
      exact_mod_cast hc
    calc (∑ d ∈ I₂, (1 : ℝ) / (d : ℝ))
        ≤ ∑ _d ∈ I₂, (1 : ℝ) / (D : ℝ) := by
          refine Finset.sum_le_sum fun d hd =>
            one_div_le_one_div_of_le hD_pos (Nat.cast_le.mpr (Finset.mem_Ico.mp (hI₂ hd)).1)
      _ = (I₂.card : ℝ) * ((1 : ℝ) / (D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((1 : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1 := mul_one_div_cancel hD_pos.ne'
  have hinv_AD : (∑ a ∈ I₁, ∑ d ∈ I₂, (1 : ℝ) / ((a * d : ℕ) : ℝ)) ≤ 1 := by
    have hfac : (∑ a ∈ I₁, ∑ d ∈ I₂, (1 : ℝ) / ((a * d : ℕ) : ℝ)) =
        (∑ a ∈ I₁, (1 : ℝ) / (a : ℝ)) * (∑ d ∈ I₂, (1 : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [hfac]
    calc (∑ a ∈ I₁, (1 : ℝ) / (a : ℝ)) * (∑ d ∈ I₂, (1 : ℝ) / (d : ℝ))
        ≤ 1 * 1 := mul_le_mul hinv_I₁ hinv_I₂ (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hcard_AD : (I₁.card : ℝ) * (I₂.card : ℝ) ≤ (B_max : ℝ) := by
    have hc1 : I₁.card ≤ A := by
      have h := Finset.card_le_card hI₁; rw [Nat.card_Ico] at h; omega
    have hc2 : I₂.card ≤ D := by
      have h := Finset.card_le_card hI₂; rw [Nat.card_Ico] at h; omega
    have hmul : I₁.card * I₂.card ≤ B_max :=
      le_trans (Nat.mul_le_mul hc1 hc2)
        (le_trans (by nlinarith : A * D ≤ 4 * A * D) hAD_le)
    exact_mod_cast hmul
  calc ‖∑ a ∈ I₁, ∑ d ∈ I₂,
          ((ArithmeticFunction.vonMangoldt a *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
            (∑ m ∈ Finset.Icc 1 (3 * X),
              ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((a * d * m : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑ a ∈ I₁, ∑ d ∈ I₂,
          (Real.log (4 * (X : ℝ)) *
            (6 * (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * (1 / ((a * d : ℕ) : ℝ)) +
              (X : ℝ) ^ (-(2 * σ))))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [norm_mul]
        exact mul_le_mul (hcoef_le a ha d hd) (hfiber_ad a ha d hd) (norm_nonneg _) hlog4X_nn
    _ = 6 * Real.log (4 * (X : ℝ)) *
          (12 * Real.pi * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) *
              (∑ a ∈ I₁, ∑ d ∈ I₂, (1 : ℝ) / ((a * d : ℕ) : ℝ)) +
            ((I₁.card : ℝ) * (I₂.card : ℝ)) * (X : ℝ) ^ (-(2 * σ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 6 * Real.log (4 * (X : ℝ)) *
          (12 * 4 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * 1 +
            (B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
        have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith only [hpi4]) (by positivity))
            hinv_AD (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
        · exact mul_le_mul_of_nonneg_right hcard_AD (Real.rpow_nonneg hX_pos.le _)
    _ ≤ 300 * Real.log (4 * (X : ℝ)) *
          ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
        have hq1 : 0 ≤ Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) := by positivity
        have hq2 : 0 ≤ Real.log (4 * (X : ℝ)) * ((B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by positivity
        linarith only [hq1, hq2,
          show 6 * Real.log (4 * (X : ℝ)) *
              (12 * 4 * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) * 1 + (B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
            288 * (Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) +
            6 * (Real.log (4 * (X : ℝ)) * ((B_max : ℝ) * (X : ℝ) ^ (-(2 * σ)))) by ring,
          show 300 * Real.log (4 * (X : ℝ)) *
              ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_max : ℝ) * (X : ℝ) ^ (-(2 * σ))) =
            300 * (Real.log (4 * (X : ℝ)) * ((X : ℝ) ^ (1 - 2 * σ) / |ω|)) +
            300 * (Real.log (4 * (X : ℝ)) * ((B_max : ℝ) * (X : ℝ) ^ (-(2 * σ)))) by ring]


/-! ### Uniform Factor Moments, Dyadic Deficiency Binning, and Single-Factor Box Large-Values Bounds -/

private lemma factor_moments_on_dyadic_box
    {X V N : ℕ} (hX16 : 16 ≤ X) (hN1 : 1 ≤ N) (hN3X : N ≤ 3 * X)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ico N (2 * N)) :
    let L : ℝ := Real.log (4 * (X : ℝ))
    (∑ a ∈ I, |ArithmeticFunction.vonMangoldt a| ≤ 16 * L ^ 2 * (N : ℝ) ∧
      ∑ a ∈ I, (ArithmeticFunction.vonMangoldt a) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ)) ∧
    (∑ a ∈ I, |((ArithmeticFunction.vonMangoldt -
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) a)| ≤ 16 * L ^ 2 * (N : ℝ) ∧
      ∑ a ∈ I, (((ArithmeticFunction.vonMangoldt -
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) a)) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ)) ∧
    (∑ d ∈ I, |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d| ≤
        16 * L ^ 2 * (N : ℝ) ∧
      ∑ d ∈ I, (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d) ^ 2 ≤
        256 * L ^ 3 * (N : ℝ)) ∧
    (∑ m ∈ I, |(1 : ℝ)| ≤ 16 * L ^ 2 * (N : ℝ) ∧
      ∑ m ∈ I, ((1 : ℝ)) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ)) ∧
    (∑ b ∈ I, |(((1 : ArithmeticFunction ℝ) -
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) b)| ≤
        16 * L ^ 2 * (N : ℝ) ∧
      ∑ b ∈ I, ((((1 : ArithmeticFunction ℝ) -
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) b)) ^ 2 ≤
        256 * L ^ 3 * (N : ℝ)) := by
  intro L
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hL_ge2 : 2 ≤ L := two_le_log_four_mul_sm hX16
  have hcard_I : (I.card : ℝ) ≤ (N : ℝ) := by
    have hc : I.card ≤ (Finset.Ico N (2 * N)).card := Finset.card_le_card hI
    rw [Nat.card_Ico, show 2 * N - N = N by omega] at hc
    exact_mod_cast hc
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hvm_pt : ∀ a ∈ I, ArithmeticFunction.vonMangoldt a ≤ 2 * L := by
    intro a ha
    obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (hI ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (le_trans hN1 ha_lo)
    have ha_le : (a : ℝ) ≤ (4 * (X : ℝ)) ^ 2 := by
      have h6 : (a : ℝ) ≤ 6 * (X : ℝ) := by have : a ≤ 6 * X := by omega; exact_mod_cast this
      nlinarith only [h6, hX16_r]
    calc ArithmeticFunction.vonMangoldt a
        ≤ Real.log (a : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log ((4 * (X : ℝ)) ^ 2) := Real.log_le_log ha_pos ha_le
      _ = 2 * L := by dsimp only [L]; rw [Real.log_pow]; norm_num
  -- 1. `vonMangoldt`:
  have h1_l1 : ∑ a ∈ I, |ArithmeticFunction.vonMangoldt a| ≤ 16 * L ^ 2 * (N : ℝ) := by
    calc (∑ a ∈ I, |ArithmeticFunction.vonMangoldt a|)
        ≤ ∑ _a ∈ I, (2 * L) := Finset.sum_le_sum fun a ha => by
          rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact hvm_pt a ha
      _ = (I.card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * L) := mul_le_mul_of_nonneg_right hcard_I (by linarith)
      _ ≤ 16 * L ^ 2 * (N : ℝ) := by nlinarith only [hL_ge2, hN_nn]
  have h1_l2 : ∑ a ∈ I, (ArithmeticFunction.vonMangoldt a) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ) := by
    calc (∑ a ∈ I, (ArithmeticFunction.vonMangoldt a) ^ 2)
        ≤ ∑ _a ∈ I, (2 * L) ^ 2 := Finset.sum_le_sum fun a ha =>
          pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg (hvm_pt a ha) 2
      _ = (I.card : ℝ) * (4 * L ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (N : ℝ) * (4 * L ^ 2) := mul_le_mul_of_nonneg_right hcard_I (by positivity)
      _ ≤ 256 * L ^ 3 * (N : ℝ) := by
          have : 0 ≤ L ^ 2 * (N : ℝ) := by positivity
          nlinarith only [hL_ge2, this]
  -- 2. `vonMangoldt - truncAF vonMangoldt V`:
  have h2_l1 : ∑ a ∈ I, |((ArithmeticFunction.vonMangoldt -
      _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) a)| ≤ 16 * L ^ 2 * (N : ℝ) :=
    (Finset.sum_le_sum fun a _ =>
      (_root_.RHTower.Sieve.abs_vonMangoldt_sub_truncAF_le V a).trans
        (le_abs_self _)).trans h1_l1
  have h2_l2 : ∑ a ∈ I, (((ArithmeticFunction.vonMangoldt -
      _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) a)) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ) :=
    (Finset.sum_le_sum fun a _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (_root_.RHTower.Sieve.abs_vonMangoldt_sub_truncAF_le V a) 2).trans h1_l2
  -- 3 & 4. Unit-bounded weights (`truncAF moebius V` and `1`):
  have hunit_l1 : ∑ _b ∈ I, (1 : ℝ) ≤ 16 * L ^ 2 * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (1 : ℝ) ≤ 16 * L ^ 2 := by nlinarith only [hL_ge2]
    calc (I.card : ℝ) ≤ (N : ℝ) := hcard_I
      _ = 1 * (N : ℝ) := (one_mul _).symm
      _ ≤ (16 * L ^ 2) * (N : ℝ) := mul_le_mul_of_nonneg_right this hN_nn
  have hunit_l2 : ∑ _b ∈ I, (1 : ℝ) ≤ 256 * L ^ 3 * (N : ℝ) := by
    refine hunit_l1.trans ?_
    have : 0 ≤ L ^ 2 * (N : ℝ) := by positivity
    nlinarith only [hL_ge2, this]
  have h3_l1 : ∑ d ∈ I, |_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d| ≤
      16 * L ^ 2 * (N : ℝ) :=
    (Finset.sum_le_sum fun d _ => _root_.RHTower.Sieve.abs_truncAF_moebius_le_one V d).trans hunit_l1
  have h3_l2 : ∑ d ∈ I, (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d) ^ 2 ≤
      256 * L ^ 3 * (N : ℝ) :=
    (Finset.sum_le_sum fun d _ => by
      rw [← sq_abs]
      have h1 := _root_.RHTower.Sieve.abs_truncAF_moebius_le_one V d
      nlinarith only [h1, abs_nonneg (_root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d)]).trans hunit_l2
  -- 5. `1 - ζ * truncAF moebius V` via `sum_card_divisors_sq_le` and Cauchy–Schwarz:
  have hinvSum_le : _root_.RHTower.Sieve.invSum (2 * N) ≤ 3 * L := by
    unfold _root_.RHTower.Sieve.invSum
    have hsplit : Finset.Icc 1 (2 * N) = insert 1 (Finset.Icc 2 (2 * N)) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ∀ b ∈ Finset.Icc 2 (2 * N),
        (1 : ℝ) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ) := by
      intro b hb
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
      have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp := Real.add_one_le_exp (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ))
      rw [Real.exp_sub, Real.exp_log hb_pos, Real.exp_log hb1_pos] at hexp
      have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hdiff : (b : ℝ) / ((b - 1 : ℕ) : ℝ) - 1 = 1 / ((b - 1 : ℕ) : ℝ) := by
        rw [div_sub_one hb1_pos.ne', hcast]; ring
      have hle1 : (1 : ℝ) / (b : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hb1_pos (Nat.cast_le.mpr (by omega))
      linarith
    have htel : ∀ K : ℕ, 1 ≤ K →
        (∑ b ∈ Finset.Icc 2 K, (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ))) = Real.log (K : ℝ) := by
      intro K hK1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK1
      induction d with
      | zero => simp
      | succ d ih =>
          have hset : Finset.Icc 2 (1 + (d + 1)) = insert (1 + d + 1) (Finset.Icc 2 (1 + d)) := by
            ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), ih (by omega),
            show (1 + d + 1 - 1 : ℕ) = 1 + d by omega, show 1 + (d + 1) = 1 + d + 1 by omega]
          ring
    have hsum_le := (Finset.sum_le_sum hstep).trans_eq (htel (2 * N) (by omega))
    have h2N_le : ((2 * N : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ 2 := by
      have h6 : ((2 * N : ℕ) : ℝ) ≤ 6 * (X : ℝ) := by have : 2 * N ≤ 6 * X := by omega; exact_mod_cast this
      nlinarith only [h6, hX16_r]
    have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * L := by
      calc Real.log ((2 * N : ℕ) : ℝ)
          ≤ Real.log ((4 * (X : ℝ)) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h2N_le
        _ = 2 * L := by dsimp only [L]; rw [Real.log_pow]; norm_num
    simp only [Nat.cast_one, div_one]
    linarith
  let g_short : ℕ → ℝ := fun b =>
    (((1 : ArithmeticFunction ℝ) -
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) b)
  have h5_l2 : ∑ b ∈ I, (g_short b) ^ 2 ≤ 256 * L ^ 3 * (N : ℝ) := by
    have hsub_icc : I ⊆ Finset.Icc 1 (2 * N) := fun b hb => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (hI hb)
      exact Finset.mem_Icc.mpr ⟨le_trans hN1 hlo, by omega⟩
    have hpt_sq : ∀ b ∈ I, (g_short b) ^ 2 ≤ 4 * ((b.divisors.card : ℕ) : ℝ) ^ 2 := by
      intro b hb
      have hb1 : 1 ≤ b := le_trans hN1 (Finset.mem_Ico.mp (hI hb)).1
      have hd1 : (1 : ℝ) ≤ ((b.divisors.card : ℕ) : ℝ) := by
        have hmem : 1 ∈ b.divisors := Nat.mem_divisors.mpr ⟨one_dvd b, by omega⟩
        exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
      have habs := _root_.RHTower.Sieve.abs_one_sub_zeta_mul_moebius_le V b
      change |g_short b| ≤ 1 + (b.divisors.card : ℝ) at habs
      have hle2 : |g_short b| ≤ 2 * ((b.divisors.card : ℕ) : ℝ) := by linarith
      rw [← sq_abs (g_short b)]
      calc |g_short b| ^ 2 ≤ (2 * ((b.divisors.card : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hle2 2
        _ = 4 * ((b.divisors.card : ℕ) : ℝ) ^ 2 := by ring
    calc (∑ b ∈ I, (g_short b) ^ 2)
        ≤ ∑ b ∈ I, 4 * ((b.divisors.card : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum hpt_sq
      _ ≤ ∑ b ∈ Finset.Icc 1 (2 * N), 4 * ((b.divisors.card : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => by positivity)
      _ = 4 * ∑ b ∈ Finset.Icc 1 (2 * N), ((b.divisors.card : ℕ) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (((2 * N : ℕ) : ℝ) * (_root_.RHTower.Sieve.invSum (2 * N)) ^ 3) :=
          mul_le_mul_of_nonneg_left (_root_.RHTower.Sieve.sum_card_divisors_sq_le (2 * N)) (by norm_num)
      _ ≤ 4 * ((2 * (N : ℝ)) * (3 * L) ^ 3) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _) hinvSum_le 3)
              (by positivity))
            (by norm_num)
      _ = 216 * L ^ 3 * (N : ℝ) := by ring
      _ ≤ 256 * L ^ 3 * (N : ℝ) := by
          have : 0 ≤ L ^ 3 * (N : ℝ) := by positivity
          linarith
  have h5_l1 : ∑ b ∈ I, |g_short b| ≤ 16 * L ^ 2 * (N : ℝ) := by
    have hcs : (∑ b ∈ I, |g_short b|) ^ 2 ≤ (I.card : ℝ) * ∑ b ∈ I, |g_short b| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [sq_abs] at hcs
    have hsq_le : (∑ b ∈ I, |g_short b|) ^ 2 ≤ (16 * L ^ 2 * (N : ℝ)) ^ 2 := by
      calc (∑ b ∈ I, |g_short b|) ^ 2
          ≤ (N : ℝ) * (256 * L ^ 3 * (N : ℝ)) :=
            hcs.trans (mul_le_mul hcard_I h5_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN_nn)
        _ = 256 * L ^ 3 * (N : ℝ) ^ 2 := by ring
        _ ≤ 256 * L ^ 4 * (N : ℝ) ^ 2 := by
            have : 0 ≤ L ^ 3 * (N : ℝ) ^ 2 := by positivity
            nlinarith only [hL_ge2, this]
        _ = (16 * L ^ 2 * (N : ℝ)) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith only [hsq_le])
  exact ⟨⟨h1_l1, h1_l2⟩, ⟨h2_l1, h2_l2⟩, ⟨h3_l1, h3_l2⟩,
    ⟨by simpa using hunit_l1, by simpa using hunit_l2⟩, ⟨h5_l1, h5_l2⟩⟩

private lemma dyadic_deficiency_bin_bounds
    {X N : ℕ} (hX16 : 16 ≤ X) (hN1 : 1 ≤ N)
    {val : ℝ} (hval_pos : 0 < val)
    (hval_hi : val ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (N : ℝ)) :
    let U_ceil : ℝ := 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (N : ℝ)
    let k : ℕ := ⌊Real.log (U_ceil / val) / Real.log 2⌋₊
    let a : ℝ := (k : ℝ) * Real.log 2 / Real.log (X : ℝ)
    0 ≤ a ∧ (N : ℝ) * (X : ℝ) ^ (-a) ≤ val ∧ (X : ℝ) ^ a ≤ U_ceil / val ∧
      (a ≤ 1 → k < 2 * ⌈Real.log (4 * (X : ℝ))⌉₊) := by
  intro U_ceil k a
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_sm hX16
  have hU_pos : 0 < U_ceil := by
    dsimp only [U_ceil]; have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1; positivity
  have hratio_ge1 : 1 ≤ U_ceil / val := (one_le_div hval_pos).mpr hval_hi
  have hq_nn : 0 ≤ Real.log (U_ceil / val) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hfl_le : (k : ℝ) * Real.log 2 ≤ Real.log (U_ceil / val) :=
    (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hq_nn)
  have hfl_lt : Real.log (U_ceil / val) < ((k : ℝ) + 1) * Real.log 2 :=
    (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
  have hXa_eq : (X : ℝ) ^ a = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos hX_pos]
    dsimp only [a]
    congr 1
    field_simp [hlogX_pos.ne']
  have hX_neg_a : (X : ℝ) ^ (-a) = (Real.exp ((k : ℝ) * Real.log 2))⁻¹ := by
    rw [Real.rpow_neg hX_pos.le, hXa_eq]
  have hXa_le : (X : ℝ) ^ a ≤ U_ceil / val := by
    rw [hXa_eq, ← Real.exp_log (div_pos hU_pos hval_pos)]
    exact Real.exp_le_exp.mpr hfl_le
  have hval_ge : (N : ℝ) * (X : ℝ) ^ (-a) ≤ val := by
    have hexp_lt : U_ceil / val < 2 * Real.exp ((k : ℝ) * Real.log 2) := by
      have h1 := Real.exp_lt_exp.mpr hfl_lt
      rw [Real.exp_log (div_pos hU_pos hval_pos), add_mul, one_mul, Real.exp_add,
        Real.exp_log zero_lt_two, mul_comm _ 2] at h1
      exact h1
    have hval_gt : (U_ceil / 2) * (Real.exp ((k : ℝ) * Real.log 2))⁻¹ ≤ val := by
      have hexp_pos : 0 < Real.exp ((k : ℝ) * Real.log 2) := Real.exp_pos _
      rw [div_mul_eq_div_div, div_le_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hval_pos).mp hexp_lt
      linarith
    rw [hX_neg_a]
    refine le_trans ?_ hval_gt
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [U_ceil]
    have hN_nn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith only [hL_ge2, hN_nn]
  refine ⟨ha0, hval_ge, hXa_le, fun ha1 => ?_⟩
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by
    have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) h4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hl
    norm_num at hl; exact hl
  have hk_lt_r : (k : ℝ) < ((2 * ⌈Real.log (4 * (X : ℝ))⌉₊ : ℕ) : ℝ) := by
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have : a * Real.log (X : ℝ) = (k : ℝ) * Real.log 2 := by
        dsimp only [a]; exact div_mul_cancel₀ _ hlogX_pos.ne'
      nlinarith only [ha1, hlogX_pos, this]
    have hlogX_lt : Real.log (X : ℝ) < Real.log (4 * (X : ℝ)) :=
      Real.log_lt_log hX_pos (by linarith)
    have hceil_ge : Real.log (4 * (X : ℝ)) ≤ (⌈Real.log (4 * (X : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) * Real.log 2 < ((2 * ⌈Real.log (4 * (X : ℝ))⌉₊ : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      nlinarith only [h1, hlogX_lt, hceil_ge, h2log2, hL_ge2]
    exact lt_of_mul_lt_mul_right h2 hlog2_pos.le
  exact_mod_cast hk_lt_r


private lemma card_singleFactor_bin_le
    {σ β₂ δ a : ℝ} (hσ0 : 0 < σ) (hβ₂1 : β₂ ≤ 1) (hδ0 : 0 < δ) (hδ_le : δ ≤ β₂) (ha0 : 0 ≤ a)
    {X N : ℕ} (hX16 : 16 ≤ X) (hN1 : 1 ≤ N) (hN3X : N ≤ 3 * X)
    {I : Finset ℕ} (hI : I ⊆ Finset.Ico N (2 * N)) (f : ℕ → ℝ)
    (hf_l2 : ∑ b ∈ I, (f b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (N : ℝ))
    (W_bin : Finset ℝ) (hsep : ∀ x ∈ W_bin, ∀ y ∈ W_bin, x ≠ y → 1 ≤ |x - y|)
    (hω_bd : ∀ ω ∈ W_bin, |ω| ≤ (X : ℝ) ^ β₂)
    (η_fn : ℝ → ℝ) (hη_bd : ∀ ω ∈ W_bin, |η_fn ω| ≤ (X : ℝ) ^ δ)
    (hlow : ∀ ω ∈ W_bin,
      (N : ℝ) * (X : ℝ) ^ (-a) ≤
        ‖_root_.RHTower.Sieve.dirPoly (2 * N) (normBlockVec σ N I f) (ω + η_fn ω)‖) :
    let ν : ℝ := Real.log (N : ℝ) / Real.log (X : ℝ)
    (W_bin.card : ℝ) ≤
      786432 * (Real.log (4 * (X : ℝ))) ^ 5 *
        (X : ℝ) ^ (δ + max (β₂ - ν + 2 * a) (2 * a)) := by
  intro ν
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ0.le
  have hXδ_le_β : (X : ℝ) ^ δ ≤ (X : ℝ) ^ β₂ := Real.rpow_le_rpow_of_exponent_le hX_ge1 hδ_le
  have hXβ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ β₂ := le_trans hXδ_ge1 hXδ_le_β
  obtain ⟨W', hW'_sub, hW_card, hsep'⟩ := exists_oneSeparated_shifted_subset
    W_bin hsep η_fn (by positivity : 0 ≤ (X : ℝ) ^ δ) hη_bd
  have hT_bd : ∀ x ∈ W', |x + η_fn x| ≤ 2 * (X : ℝ) ^ β₂ := fun x hx => by
    have h1 := hω_bd x (hW'_sub hx)
    have h2 := hη_bd x (hW'_sub hx)
    have ht := abs_add_le x (η_fn x)
    linarith
  have hU_pos : 0 < (N : ℝ) * (X : ℝ) ^ (-a) := mul_pos hN_pos (Real.rpow_pos_of_pos hX_pos _)
  have hmv := card_levelSet_shifted_dirPoly_le hσ0.le hN1 hN3X hX16 hI f
    (E₀ := 256 * (Real.log (4 * (X : ℝ))) ^ 3) (by positivity) hf_l2
    W' η_fn (T_max := 2 * (X : ℝ) ^ β₂) (U_low := (N : ℝ) * (X : ℝ) ^ (-a))
    (by linarith) hU_pos hsep' hT_bd (fun x hx => hlow x (hW'_sub hx))
  have hN_rpow : (N : ℝ) = (X : ℝ) ^ ν := by
    rw [Real.rpow_def_of_pos hX_pos]
    dsimp only [ν]
    rw [mul_div_cancel₀ _ hlogX_pos.ne', Real.exp_log hN_pos]
  have hratio_eq :
      (2 * (X : ℝ) ^ β₂ + (N : ℝ)) * (N : ℝ) / ((N : ℝ) * (X : ℝ) ^ (-a)) ^ 2 ≤
        3 * (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a)) := by
    have hinv_a : 1 / ((X : ℝ) ^ (-a)) ^ 2 = (X : ℝ) ^ (2 * a) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (-a)) 2, ← Real.rpow_mul hX_pos.le,
        one_div, ← Real.rpow_neg hX_pos.le]
      congr 1; push_cast; ring
    have halg :
        (2 * (X : ℝ) ^ β₂ + (N : ℝ)) * (N : ℝ) / ((N : ℝ) * (X : ℝ) ^ (-a)) ^ 2 =
          (2 * ((X : ℝ) ^ β₂ * ((N : ℝ))⁻¹) + 1) * (1 / ((X : ℝ) ^ (-a)) ^ 2) := by
      rw [mul_pow, ← div_div, mul_div_assoc,
        show (N : ℝ) / (N : ℝ) ^ 2 = ((N : ℝ))⁻¹ by
          rw [sq, div_mul_eq_div_div, div_self hN_pos.ne', one_div],
        div_eq_mul_one_div, add_mul, mul_assoc, mul_inv_cancel₀ hN_pos.ne']
    rw [halg, hinv_a, hN_rpow, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos,
      add_mul, mul_assoc, ← Real.rpow_add hX_pos, one_mul, ← sub_eq_add_neg]
    have hm1 : (X : ℝ) ^ (β₂ - ν + 2 * a) ≤ (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a)) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_max_left _ _)
    have hm2 : (X : ℝ) ^ (2 * a) ≤ (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a)) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_max_right _ _)
    linarith only [hm1, hm2]
  have h2Xδ : 2 * (X : ℝ) ^ δ + 2 ≤ 4 * (X : ℝ) ^ δ := by linarith only [hXδ_ge1]
  have hW'_le :
      (W'.card : ℝ) ≤
        196608 * (Real.log (4 * (X : ℝ))) ^ 5 *
          (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a)) := by
    calc (W'.card : ℝ)
        ≤ 65536 * (Real.log (4 * (X : ℝ))) ^ 5 *
            ((2 * (X : ℝ) ^ β₂ + (N : ℝ)) * (N : ℝ) / ((N : ℝ) * (X : ℝ) ^ (-a)) ^ 2) := by
          refine hmv.trans_eq ?_; ring
      _ ≤ 65536 * (Real.log (4 * (X : ℝ))) ^ 5 *
            (3 * (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a))) :=
          mul_le_mul_of_nonneg_left hratio_eq (by positivity)
      _ = 196608 * (Real.log (4 * (X : ℝ))) ^ 5 *
            (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a)) := by ring
  calc (W_bin.card : ℝ)
      ≤ (4 * (X : ℝ) ^ δ) * (W'.card : ℝ) :=
        hW_card.trans (mul_le_mul_of_nonneg_right h2Xδ (Nat.cast_nonneg _))
    _ ≤ (4 * (X : ℝ) ^ δ) *
          (196608 * (Real.log (4 * (X : ℝ))) ^ 5 *
            (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a))) :=
        mul_le_mul_of_nonneg_left hW'_le (by positivity)
    _ = 786432 * (Real.log (4 * (X : ℝ))) ^ 5 *
          ((X : ℝ) ^ δ * (X : ℝ) ^ (max (β₂ - ν + 2 * a) (2 * a))) := by ring
    _ = 786432 * (Real.log (4 * (X : ℝ))) ^ 5 *
          (X : ℝ) ^ (δ + max (β₂ - ν + 2 * a) (2 * a)) := by
        rw [← Real.rpow_add hX_pos]

private lemma tendsto_polylog_mul_rpow_neg_zero (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ d * (X : ℝ) ^ (-γ)) atTop (nhds 0) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [pow_zero, one_mul]
    exact (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    set ε : ℝ := γ / (2 * (d : ℝ))
    have hε_pos : 0 < ε := div_pos hγ (by positivity)
    have hhalf_pos : 0 < γ / 2 := half_pos hγ
    set C_d : ℝ := ((4 : ℝ) ^ ε / ε) ^ d
    have hlim : Tendsto (fun X : ℕ => C_d * (X : ℝ) ^ (-(γ / 2))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (((tendsto_rpow_neg_atTop hhalf_pos).comp tendsto_natCast_atTop_atTop).const_mul C_d)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 16] with X hX16
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4X_pos : (0 : ℝ) < 4 * (X : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_nonneg (by have : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16; linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    have hlog_le : Real.log (4 * (X : ℝ)) ≤ ((4 : ℝ) ^ ε / ε) * (X : ℝ) ^ ε := by
      have hexp := Real.add_one_le_exp (ε * Real.log (4 * (X : ℝ)))
      rw [mul_comm ε, ← Real.rpow_def_of_pos h4X_pos] at hexp
      have h1 : Real.log (4 * (X : ℝ)) ≤ (4 * (X : ℝ)) ^ ε / ε :=
        (le_div_iff₀ hε_pos).mpr (by linarith)
      rwa [Real.mul_rpow (by norm_num) hX_pos.le, mul_div_right_comm] at h1
    have hpow_d : ((X : ℝ) ^ ε) ^ d = (X : ℝ) ^ (γ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      congr 1; dsimp only [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd_pos.ne']
    calc (Real.log (4 * (X : ℝ))) ^ d * (X : ℝ) ^ (-γ)
        ≤ (((4 : ℝ) ^ ε / ε) * (X : ℝ) ^ ε) ^ d * (X : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le d) (by positivity)
      _ = C_d * (((X : ℝ) ^ ε) ^ d * (X : ℝ) ^ (-γ)) := by dsimp only [C_d]; rw [mul_pow]; ring
      _ = C_d * (X : ℝ) ^ (-(γ / 2)) := by
          rw [hpow_d, ← Real.rpow_add hX_pos]; congr 2; ring

/-- **Single large `3`-factor box large-values cardinality bound via Mellin localization +
`threeFactor_simplex_dominance_slack`:**
for fixed `(σ, α, β₂, c_box)` with `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `α < β₂ ≤ 1`, and `c_box > 0`,
there exists `X₀ ≥ 16` such that for every `X ≥ X₀`, every active large `3`-factor box
`(M₁, M₂, M₃)` (`X < 8 M₁ M₂ M₃`, `M₁ M₂ M₃ < 3 X`, `ν₁, ν₂ ≤ 1 / 2`,
`1 - β₂ - η₀ / 8 ≤ ν₁ + ν₂`), and every `1`-separated `W_box ⊆ [-X^{β₂}, X^{β₂}]` on which the
box sum has norm `≥ c_box X^{1 - 2σ - α} / (log(4 X))^3`,
`(W_box.card : ℝ) ≤ 50331648 * (log(4 X))^8 * X^{β₂ - 3 * η₀ / 4}`. -/
private lemma card_smoothedBox3_largeValues_le
    {σ α β₂ c_box : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hαβ₂ : α < β₂) (hβ₂1 : β₂ ≤ 1)
    (hc_pos : 0 < c_box) :
    let η₀ : ℝ := simplexDominanceGap α β₂
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ {X M₁ M₂ M₃ : ℕ} (_hX : X₀ ≤ X)
        (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂) (hM₃1 : 1 ≤ M₃)
        (hM₁3X : M₁ ≤ 3 * X) (hM₂3X : M₂ ≤ 3 * X) (hM₃3X : M₃ ≤ 3 * X)
        (hlo : X < 8 * M₁ * M₂ * M₃) (hhi : M₁ * M₂ * M₃ < 3 * X)
        (hν₁_half : Real.log (M₁ : ℝ) / Real.log (X : ℝ) ≤ 1 / 2)
        (hν₂_half : Real.log (M₂ : ℝ) / Real.log (X : ℝ) ≤ 1 / 2)
        (h12_ge : 1 - β₂ - η₀ / 8 ≤
          Real.log (M₁ : ℝ) / Real.log (X : ℝ) + Real.log (M₂ : ℝ) / Real.log (X : ℝ))
        {I₁ I₂ I₃ : Finset ℕ}
        (hI₁ : I₁ ⊆ Finset.Ico M₁ (2 * M₁))
        (hI₂ : I₂ ⊆ Finset.Ico M₂ (2 * M₂))
        (hI₃ : I₃ ⊆ Finset.Ico M₃ (2 * M₃))
        {f₁ f₂ f₃ : ℕ → ℝ}
        (hf₁_l1 : ∑ b ∈ I₁, |f₁ b| ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M₁ : ℝ))
        (hf₂_l1 : ∑ b ∈ I₂, |f₂ b| ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M₂ : ℝ))
        (hf₃_l1 : ∑ b ∈ I₃, |f₃ b| ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M₃ : ℝ))
        (hf₁_l2 : ∑ b ∈ I₁, (f₁ b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M₁ : ℝ))
        (hf₂_l2 : ∑ b ∈ I₂, (f₂ b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M₂ : ℝ))
        (hf₃_l2 : ∑ b ∈ I₃, (f₃ b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M₃ : ℝ))
        (W_box : Finset ℝ)
        (hsep : ∀ x ∈ W_box, ∀ y ∈ W_box, x ≠ y → 1 ≤ |x - y|)
        (hω_bd : ∀ ω ∈ W_box, |ω| ≤ (X : ℝ) ^ β₂)
        (hbig : ∀ ω ∈ W_box,
          c_box * (X : ℝ) ^ (1 - 2 * σ - α) / (Real.log (4 * (X : ℝ))) ^ 3 ≤
            ‖∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂, ∑ m₃ ∈ I₃,
              ((f₁ m₁ * f₂ m₂ * f₃ m₃ : ℝ) : ℂ) *
                ((smoothDyadicWindow (((m₁ * m₂ * m₃ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((m₁ * m₂ * m₃ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖),
        (W_box.card : ℝ) ≤
          50331648 * (Real.log (4 * (X : ℝ))) ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4) := by
  classical
  intro η₀
  have hη₀_pos : 0 < η₀ := (simplexDominanceGap_pos hα_half hαβ₂).1
  have hη₀_le : η₀ ≤ 1 / 3 := by
    dsimp only [η₀, simplexDominanceGap]
    have hm : min (1 - 2 * α) (min (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α))) ≤ 1 - 2 * α :=
      min_le_left _ _
    linarith
  set δ : ℝ := η₀ / 32
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_β₂ : δ ≤ β₂ := by
    have : 3 * η₀ ≤ 2 * (β₂ - α) := by
      dsimp only [η₀, simplexDominanceGap]
      have h1 := min_le_right (1 - 2 * α) (min (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α)))
      have h2 := min_le_right (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α))
      linarith
    dsimp only [δ]; linarith
  set m_ord : ℕ := ⌈2 / δ⌉₊ + 1
  obtain ⟨C_box, C_t, hCb_pos, hCt_pos, hmellin3⟩ := smoothedBox3_mellin_trunc_le m_ord
  -- Asymptotic thresholds so that:
  -- (a) Mellin tail `4096 * C_t * L^6 * X^{1 - 2σ - m_ord * δ} ≤ (c_box / 2) * X^{1 - 2σ - α} / L^3`,
  -- (b) `log 8 / log X ≤ η₀ / 16` (`τ_s = η₀ / 16`),
  -- (c) `log ((24576 * C_box / c_box) * L^9) / log X ≤ η₀ / 16` (`τ_a = η₀ / 16`).
  have hlim_tail :
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-1 : ℝ)) atTop (nhds 0) :=
    tendsto_polylog_mul_rpow_neg_zero 9 zero_lt_one
  have hev_tail : ∀ᶠ X : ℕ in atTop,
      4096 * C_t * (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-1 : ℝ) ≤ c_box / 2 := by
    have h1 := (hlim_tail.const_mul (4096 * C_t))
    rw [mul_zero] at h1
    have hmem : Set.Iio (c_box / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (half_pos hc_pos)
    filter_upwards [h1.eventually hmem] with X hX
    have heq : (4096 * C_t) * ((Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-1 : ℝ)) =
        4096 * C_t * (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-1 : ℝ) := by ring
    exact le_of_lt (heq ▸ hX)
  have hlim_tau :
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-(η₀ / 16))) atTop (nhds 0) :=
    tendsto_polylog_mul_rpow_neg_zero 9 (by positivity : 0 < η₀ / 16)
  have hev_tau_a : ∀ᶠ X : ℕ in atTop,
      (24576 * C_box / c_box) * (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-(η₀ / 16)) ≤ 1 := by
    have h1 := hlim_tau.const_mul (24576 * C_box / c_box)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with X hX
    have heq : (24576 * C_box / c_box) * ((Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-(η₀ / 16))) =
        (24576 * C_box / c_box) * (Real.log (4 * (X : ℝ))) ^ 9 * (X : ℝ) ^ (-(η₀ / 16)) := by ring
    exact le_of_lt (heq ▸ hX)
  have hlim_ts :
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 0 * (X : ℝ) ^ (-(η₀ / 16))) atTop (nhds 0) :=
    tendsto_polylog_mul_rpow_neg_zero 0 (by positivity : 0 < η₀ / 16)
  have hev_tau_s : ∀ᶠ X : ℕ in atTop, (8 : ℝ) * (X : ℝ) ^ (-(η₀ / 16)) ≤ 1 := by
    have h1 := hlim_ts.const_mul 8
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with X hX
    simp only [pow_zero, one_mul] at hX
    exact le_of_lt hX
  obtain ⟨X₀, hX₀_all⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 16).and (hev_tail.and (hev_tau_a.and hev_tau_s)))
  refine ⟨max 16 X₀, le_max_left 16 X₀, ?_⟩
  intro X M₁ M₂ M₃ hX_ge hM₁1 hM₂1 hM₃1 hM₁3X hM₂3X hM₃3X hlo hhi
    hν₁_half hν₂_half h12_ge I₁ I₂ I₃ hI₁ hI₂ hI₃ f₁ f₂ f₃
    hf₁_l1 hf₂_l1 hf₃_l1 hf₁_l2 hf₂_l2 hf₃_l2 W_box hsep hω_bd hbig
  obtain ⟨hX16, htail_X, htau_a_X, htau_s_X⟩ := hX₀_all X (le_trans (le_max_right 16 X₀) hX_ge)
  have hX1 : 1 ≤ X := by omega
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge2 : 2 ≤ L := by
    dsimp only [L]
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9; nlinarith only [hX16_r, he1]
    have h := Real.log_le_log (Real.exp_pos 2) he2; rwa [Real.log_exp] at h
  set T_P : ℝ := (X : ℝ) ^ δ
  have hTP1 : 1 ≤ T_P := Real.one_le_rpow hX_ge1 hδ_pos.le
  -- Bound Mellin tail `4096 * C_t * L^6 * X^{1 - 2σ} / T_P^{m_ord} ≤ (c_box / 2) * X^{1 - 2σ - α} / L^3`:
  have htail_small :
      C_t * (16 * L ^ 2) * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m_ord ≤
        (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 := by
    have hm_δ : 2 ≤ (m_ord : ℝ) * δ := by
      have hc : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : (2 / δ) * δ ≤ (m_ord : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
        dsimp only [m_ord]; push_cast; linarith
      rwa [div_mul_cancel₀ 2 hδ_pos.ne'] at h1
    have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ T_P ^ m_ord := by
      rw [show T_P ^ m_ord = (X : ℝ) ^ (δ * (m_ord : ℝ)) from by
        dsimp only [T_P]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hX_exp : (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 : ℝ) ≤
        (X : ℝ) ^ (-1 : ℝ) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hL_pos : 0 < L ^ 3 := by positivity
    rw [le_div_iff₀ hL_pos]
    calc (C_t * (16 * L ^ 2) * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m_ord) * L ^ 3
        ≤ (C_t * (16 * L ^ 2) * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) /
            (X : ℝ) ^ (2 : ℝ)) * L ^ 3 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hTP_pow) hL_pos.le
      _ = 4096 * C_t * L ^ 9 * ((X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 : ℝ)) := by ring
      _ ≤ 4096 * C_t * L ^ 9 * ((X : ℝ) ^ (-1 : ℝ) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left hX_exp (by positivity)
      _ = (4096 * C_t * L ^ 9 * (X : ℝ) ^ (-1 : ℝ)) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
      _ ≤ (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right htail_X (by positivity)
  -- For every `ω ∈ W_box`, choose `η_fn ω ∈ [-T_P, T_P]` where the 3-factor product is large:
  let D₁ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) t
  let D₂ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) t
  let D₃ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₃) (normBlockVec σ M₃ I₃ f₃) t
  have hex_η : ∀ ω : ℝ, ∃ η : ℝ,
      |η| ≤ T_P ∧
      (ω ∈ W_box →
        (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 ≤
          ‖D₁ (ω + η)‖ * ‖D₂ (ω + η)‖ * ‖D₃ (ω + η)‖) := by
    intro ω
    by_cases hmem : ω ∈ W_box
    · obtain ⟨η_raw, hη_icc, hbd⟩ := hmellin3 hσ0 hσ1 hX1 hM₁1 hM₂1 hM₃1 hlo hhi
        hI₁ hI₂ hI₃ f₁ f₂ f₃ (by positivity) (by positivity) (by positivity)
        hf₁_l1 hf₂_l1 hf₃_l1 hTP1 ω
      refine ⟨-η_raw, ?_, fun _ => ?_⟩
      · rw [abs_neg]; exact abs_le.mpr hη_icc
      · have hlow_ω := (hbig ω hmem).trans hbd
        have h1 : (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤
            C_box * (X : ℝ) ^ (-(2 * σ)) *
              (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖) := by
          have : c_box * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 -
              (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 =
              (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 := by ring
          linarith [hlow_ω, htail_small, this,
            show C_box * (X : ℝ) ^ (-(2 * σ)) * ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖ =
              C_box * (X : ℝ) ^ (-(2 * σ)) *
                (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖) by ring]
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ (1 / C_box) * (X : ℝ) ^ (2 * σ))
        have hlhs_s :
            ((1 / C_box) * (X : ℝ) ^ (2 * σ)) * ((c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3) =
              (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 := by
          have hxr : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ (1 - α) := by
            rw [← Real.rpow_add hX_pos]; congr 1; ring
          calc ((1 / C_box) * (X : ℝ) ^ (2 * σ)) * ((c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3)
              = (c_box / (2 * C_box)) * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α)) / L ^ 3 := by
                rw [div_eq_mul_inv c_box (2 * C_box), mul_inv]; ring
            _ = (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 := by rw [hxr]
        have hrhs_s :
            ((1 / C_box) * (X : ℝ) ^ (2 * σ)) *
                (C_box * (X : ℝ) ^ (-(2 * σ)) *
                  (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖)) =
              ‖D₁ (ω + -η_raw)‖ * ‖D₂ (ω + -η_raw)‖ * ‖D₃ (ω + -η_raw)‖ := by
          have hxr : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) = 1 := by
            rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
          rw [← sub_eq_add_neg]
          calc ((1 / C_box) * (X : ℝ) ^ (2 * σ)) *
                  (C_box * (X : ℝ) ^ (-(2 * σ)) *
                    (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖))
              = ((1 / C_box) * C_box) * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ))) *
                  (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖) := by ring
            _ = ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ * ‖D₃ (ω - η_raw)‖ := by
                rw [one_div_mul_cancel hCb_pos.ne', hxr, one_mul, one_mul]
        rwa [hlhs_s, hrhs_s] at hm
    · exact ⟨0, by rw [abs_zero]; positivity, fun h => absurd h hmem⟩
  let η_fn : ℝ → ℝ := fun ω => Classical.choose (hex_η ω)
  have hη_bd : ∀ ω : ℝ, |η_fn ω| ≤ T_P := fun ω => (Classical.choose_spec (hex_η ω)).1
  have hη_prod : ∀ ω ∈ W_box,
      (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 ≤
        ‖D₁ (ω + η_fn ω)‖ * ‖D₂ (ω + η_fn ω)‖ * ‖D₃ (ω + η_fn ω)‖ :=
    fun ω hω => (Classical.choose_spec (hex_η ω)).2 hω
  -- Pointwise `ℓ¹` ceilings `‖D_i(t)‖ ≤ 16 L^2 M_i`:
  have hD₁_hi : ∀ t : ℝ, ‖D₁ t‖ ≤ 16 * L ^ 2 * (M₁ : ℝ) :=
    fun t => ((normBlockVec_l1_and_l2_le hσ0.le hM₁1 hI₁ f₁).1 t).trans hf₁_l1
  have hD₂_hi : ∀ t : ℝ, ‖D₂ t‖ ≤ 16 * L ^ 2 * (M₂ : ℝ) :=
    fun t => ((normBlockVec_l1_and_l2_le hσ0.le hM₂1 hI₂ f₂).1 t).trans hf₂_l1
  have hD₃_hi : ∀ t : ℝ, ‖D₃ t‖ ≤ 16 * L ^ 2 * (M₃ : ℝ) :=
    fun t => ((normBlockVec_l1_and_l2_le hσ0.le hM₃1 hI₃ f₃).1 t).trans hf₃_l1
  -- Simplex log-scales `ν₁, ν₂, ν₃`:
  set ν₁ : ℝ := Real.log (M₁ : ℝ) / Real.log (X : ℝ)
  set ν₂ : ℝ := Real.log (M₂ : ℝ) / Real.log (X : ℝ)
  set ν₃ : ℝ := Real.log (M₃ : ℝ) / Real.log (X : ℝ)
  have hν₁0 : 0 ≤ ν₁ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₁1)) hlogX_pos.le
  have hν₂0 : 0 ≤ ν₂ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₂1)) hlogX_pos.le
  have hν₃0 : 0 ≤ ν₃ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₃1)) hlogX_pos.le
  have hlog8_le : Real.log 8 / Real.log (X : ℝ) ≤ η₀ / 16 := by
    have h8_le : (8 : ℝ) ≤ (X : ℝ) ^ (η₀ / 16) := by
      have hpos : 0 < (X : ℝ) ^ (η₀ / 16) := Real.rpow_pos_of_pos hX_pos _
      have hm := mul_le_mul_of_nonneg_right htau_s_X hpos.le
      rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
      exact hm
    have hl := Real.log_le_log (by norm_num) h8_le
    rw [Real.log_rpow hX_pos] at hl
    exact (div_le_iff₀ hlogX_pos).mpr (by linarith)
  have hν_sum_eq : ν₁ + ν₂ + ν₃ = Real.log (((M₁ * M₂ * M₃ : ℕ) : ℝ)) / Real.log (X : ℝ) := by
    dsimp only [ν₁, ν₂, ν₃]
    rw [Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (mul_pos (Nat.cast_pos.mpr hM₁1) (Nat.cast_pos.mpr hM₂1)).ne'
        (Nat.cast_pos.mpr hM₃1).ne',
      Real.log_mul (Nat.cast_pos.mpr hM₁1).ne' (Nat.cast_pos.mpr hM₂1).ne',
      add_div, add_div]
  have hν_sum_lo : 1 - η₀ / 16 ≤ ν₁ + ν₂ + ν₃ := by
    have hgt : (X : ℝ) ≤ 8 * (((M₁ * M₂ * M₃ : ℕ) : ℝ)) := by
      have : X ≤ 8 * (M₁ * M₂ * M₃) := by omega
      exact_mod_cast this
    have hl := Real.log_le_log hX_pos hgt
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hM₁1 hM₂1) hM₃1)).ne'] at hl
    have hdiv := (div_le_div_iff_of_pos_right hlogX_pos).mpr hl
    rw [div_self hlogX_pos.ne', add_div, ← hν_sum_eq] at hdiv
    linarith
  have hν_sum_hi : ν₁ + ν₂ + ν₃ ≤ 1 + η₀ / 16 := by
    have hlt : (((M₁ * M₂ * M₃ : ℕ) : ℝ)) ≤ 8 * (X : ℝ) := by
      have : M₁ * M₂ * M₃ ≤ 8 * X := by omega
      exact_mod_cast this
    have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hM₁1 hM₂1) hM₃1)) hlt
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
    have hdiv := (div_le_div_iff_of_pos_right hlogX_pos).mpr hl
    rw [add_div, div_self hlogX_pos.ne', ← hν_sum_eq] at hdiv
    linarith
  -- Deficiency bin assignment `(k₁ ω, k₂ ω, k₃ ω)` for `ω ∈ W_box`:
  set K_bins : ℕ := 2 * ⌈L⌉₊
  let bin3 : ℝ → (ℕ × ℕ) × ℕ := fun ω =>
    ((⌊Real.log ((16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω + η_fn ω)‖) / Real.log 2⌋₊,
      ⌊Real.log ((16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω + η_fn ω)‖) / Real.log 2⌋₊),
     ⌊Real.log ((16 * L ^ 2 * (M₃ : ℝ)) / ‖D₃ (ω + η_fn ω)‖) / Real.log 2⌋₊)
  let B_grid : Finset ((ℕ × ℕ) × ℕ) :=
    (Finset.range K_bins ×ˢ Finset.range K_bins) ×ˢ Finset.range K_bins
  have hmaps_grid : ∀ ω ∈ W_box, bin3 ω ∈ B_grid := by
    intro ω hω
    have hprod_pos : 0 < (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 := by positivity
    have hprod := hη_prod ω hω
    have h1_pos : 0 < ‖D₁ (ω + η_fn ω)‖ := by
      by_contra h0
      have hz : ‖D₁ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, zero_mul, zero_mul] at hprod; linarith
    have h2_pos : 0 < ‖D₂ (ω + η_fn ω)‖ := by
      by_contra h0
      have hz : ‖D₂ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, mul_zero, zero_mul] at hprod; linarith
    have h3_pos : 0 < ‖D₃ (ω + η_fn ω)‖ := by
      by_contra h0
      have hz : ‖D₃ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, mul_zero] at hprod; linarith
    obtain ⟨ha₁0, _, hXa₁, hk₁_lt⟩ := dyadic_deficiency_bin_bounds hX16 hM₁1 h1_pos (hD₁_hi _)
    obtain ⟨ha₂0, _, hXa₂, hk₂_lt⟩ := dyadic_deficiency_bin_bounds hX16 hM₂1 h2_pos (hD₂_hi _)
    obtain ⟨ha₃0, _, hXa₃, hk₃_lt⟩ := dyadic_deficiency_bin_bounds hX16 hM₃1 h3_pos (hD₃_hi _)
    set a₁ : ℝ := ((bin3 ω).1.1 : ℝ) * Real.log 2 / Real.log (X : ℝ)
    set a₂ : ℝ := ((bin3 ω).1.2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
    set a₃ : ℝ := ((bin3 ω).2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
    -- Bound `X^{a₁ + a₂ + a₃} ≤ (24576 * C_box / c_box) * L^9 * X^α ≤ X^{α + η₀ / 16}`:
    have hXa_sum : (X : ℝ) ^ (a₁ + a₂ + a₃) ≤ (X : ℝ) ^ (α + η₀ / 16) := by
      have hMMM : (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ) ≤ 3 * (X : ℝ) := by
        have : M₁ * M₂ * M₃ ≤ 3 * X := hhi.le; exact_mod_cast this
      have h1 : (X : ℝ) ^ (a₁ + a₂ + a₃) ≤
          ((16 * L ^ 2 * (M₁ : ℝ)) * (16 * L ^ 2 * (M₂ : ℝ)) * (16 * L ^ 2 * (M₃ : ℝ))) /
            (‖D₁ (ω + η_fn ω)‖ * ‖D₂ (ω + η_fn ω)‖ * ‖D₃ (ω + η_fn ω)‖) := by
        rw [Real.rpow_add hX_pos, Real.rpow_add hX_pos]
        calc (X : ℝ) ^ a₁ * (X : ℝ) ^ a₂ * (X : ℝ) ^ a₃
            ≤ ((16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω + η_fn ω)‖) *
                ((16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω + η_fn ω)‖) *
                ((16 * L ^ 2 * (M₃ : ℝ)) / ‖D₃ (ω + η_fn ω)‖) :=
              mul_le_mul (mul_le_mul hXa₁ hXa₂ (by positivity) (by positivity)) hXa₃
                (by positivity) (by positivity)
          _ = _ := by field_simp [h1_pos.ne', h2_pos.ne', h3_pos.ne']
      have h2 : ((16 * L ^ 2 * (M₁ : ℝ)) * (16 * L ^ 2 * (M₂ : ℝ)) * (16 * L ^ 2 * (M₃ : ℝ))) /
            (‖D₁ (ω + η_fn ω)‖ * ‖D₂ (ω + η_fn ω)‖ * ‖D₃ (ω + η_fn ω)‖) ≤
          (24576 * C_box / c_box) * L ^ 9 * (X : ℝ) ^ α := by
        calc _ ≤ (4096 * L ^ 6 * (3 * (X : ℝ))) /
                  ((c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3) := by
                refine div_le_div₀ (by positivity) ?_ hprod_pos hprod
                calc (16 * L ^ 2 * (M₁ : ℝ)) * (16 * L ^ 2 * (M₂ : ℝ)) * (16 * L ^ 2 * (M₃ : ℝ))
                    = 4096 * L ^ 6 * ((M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ)) := by ring
                  _ ≤ 4096 * L ^ 6 * (3 * (X : ℝ)) :=
                      mul_le_mul_of_nonneg_left hMMM (by positivity)
          _ = (24576 * C_box / c_box) * L ^ 9 * ((X : ℝ) / (X : ℝ) ^ (1 - α)) := by
              rw [div_div_eq_mul_div, ← div_div, div_div_eq_mul_div]; ring
          _ = (24576 * C_box / c_box) * L ^ 9 * (X : ℝ) ^ α := by
              congr 1
              nth_rw 1 [← Real.rpow_one (X : ℝ)]
              rw [← Real.rpow_sub hX_pos]
              congr 1; ring
      have h3 : (24576 * C_box / c_box) * L ^ 9 ≤ (X : ℝ) ^ (η₀ / 16) := by
        have hpos : 0 < (X : ℝ) ^ (η₀ / 16) := Real.rpow_pos_of_pos hX_pos _
        have hm := mul_le_mul_of_nonneg_right htau_a_X hpos.le
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
        exact hm
      calc (X : ℝ) ^ (a₁ + a₂ + a₃)
          ≤ (24576 * C_box / c_box) * L ^ 9 * (X : ℝ) ^ α := h1.trans h2
        _ ≤ (X : ℝ) ^ (η₀ / 16) * (X : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (α + η₀ / 16) := by rw [← Real.rpow_add hX_pos, add_comm]
    have ha_sum_le : a₁ + a₂ + a₃ ≤ α + η₀ / 16 := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hXa_sum
      rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at hl
      exact le_of_mul_le_mul_right hl hlogX_pos
    have ha_all_le1 : a₁ + a₂ + a₃ ≤ 1 := by linarith
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hk₁_lt (by linarith)),
         Finset.mem_range.mpr (hk₂_lt (by linarith))⟩,
       Finset.mem_range.mpr (hk₃_lt (by linarith))⟩
  -- Partition `W_box` across `q ∈ B_grid`:
  have hpart : W_box.card = ∑ q ∈ B_grid, (W_box.filter (fun ω => bin3 ω = q)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨bin3 ω, hmaps_grid ω h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro q₁ _ q₂ _ hne
      rw [Finset.disjoint_left]
      intro ω h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Bound each bin `(W_box.filter (fun ω => bin3 ω = q)).card`:
  have hbin_le : ∀ q ∈ B_grid,
      ((W_box.filter (fun ω => bin3 ω = q)).card : ℝ) ≤
        786432 * L ^ 5 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4) := by
    intro q _
    set W_q := W_box.filter (fun ω => bin3 ω = q)
    by_cases hempty : W_q.card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    · obtain ⟨ω₀, hω₀_q⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      obtain ⟨hω₀, hbin_eq₀⟩ := Finset.mem_filter.mp hω₀_q
      -- Every `ω ∈ W_q` satisfies `0 < ‖D_i(ω + η_fn ω)‖ ≤ 16 L^2 M_i` and `bin3 ω = q`:
      set a₁ : ℝ := (q.1.1 : ℝ) * Real.log 2 / Real.log (X : ℝ)
      set a₂ : ℝ := (q.1.2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
      set a₃ : ℝ := (q.2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
      have hpos_of_W : ∀ ω ∈ W_box,
          0 < ‖D₁ (ω + η_fn ω)‖ ∧ 0 < ‖D₂ (ω + η_fn ω)‖ ∧ 0 < ‖D₃ (ω + η_fn ω)‖ := by
        intro ω hω
        have hp_pos : 0 < (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 := by positivity
        have hp := hη_prod ω hω
        refine ⟨?_, ?_, ?_⟩
        · by_contra h0
          have hz : ‖D₁ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
          rw [hz, zero_mul, zero_mul] at hp; linarith
        · by_contra h0
          have hz : ‖D₂ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
          rw [hz, mul_zero, zero_mul] at hp; linarith
        · by_contra h0
          have hz : ‖D₃ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
          rw [hz, mul_zero] at hp; linarith
      obtain ⟨hp1_0, hp2_0, hp3_0⟩ := hpos_of_W ω₀ hω₀
      obtain ⟨ha₁0_w, _, hXa₁, _⟩ := dyadic_deficiency_bin_bounds hX16 hM₁1 hp1_0 (hD₁_hi _)
      obtain ⟨ha₂0_w, _, hXa₂, _⟩ := dyadic_deficiency_bin_bounds hX16 hM₂1 hp2_0 (hD₂_hi _)
      obtain ⟨ha₃0_w, _, hXa₃, _⟩ := dyadic_deficiency_bin_bounds hX16 hM₃1 hp3_0 (hD₃_hi _)
      have heq_q1 : (bin3 ω₀).1.1 = q.1.1 := congrArg (fun p => p.1.1) hbin_eq₀
      have heq_q2 : (bin3 ω₀).1.2 = q.1.2 := congrArg (fun p => p.1.2) hbin_eq₀
      have heq_q3 : (bin3 ω₀).2 = q.2 := congrArg (fun p => p.2) hbin_eq₀
      have ha₁0 : 0 ≤ a₁ := by dsimp only [a₁]; rw [← heq_q1]; exact ha₁0_w
      have ha₂0 : 0 ≤ a₂ := by dsimp only [a₂]; rw [← heq_q2]; exact ha₂0_w
      have ha₃0 : 0 ≤ a₃ := by dsimp only [a₃]; rw [← heq_q3]; exact ha₃0_w
      have ha_sum : a₁ + a₂ + a₃ ≤ α + η₀ / 16 := by
        have hMMM : (M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ) ≤ 3 * (X : ℝ) := by
          have : M₁ * M₂ * M₃ ≤ 3 * X := hhi.le; exact_mod_cast this
        have hXa₁' : (X : ℝ) ^ a₁ ≤ (16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω₀ + η_fn ω₀)‖ := by
          dsimp only [a₁]; rw [← heq_q1]; exact hXa₁
        have hXa₂' : (X : ℝ) ^ a₂ ≤ (16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω₀ + η_fn ω₀)‖ := by
          dsimp only [a₂]; rw [← heq_q2]; exact hXa₂
        have hXa₃' : (X : ℝ) ^ a₃ ≤ (16 * L ^ 2 * (M₃ : ℝ)) / ‖D₃ (ω₀ + η_fn ω₀)‖ := by
          dsimp only [a₃]; rw [← heq_q3]; exact hXa₃
        have hprod := hη_prod ω₀ hω₀
        have hp_pos : 0 < (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3 := by positivity
        have h1 : (X : ℝ) ^ (a₁ + a₂ + a₃) ≤
            (4096 * L ^ 6 * (3 * (X : ℝ))) / ((c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3) := by
          rw [Real.rpow_add hX_pos, Real.rpow_add hX_pos]
          calc (X : ℝ) ^ a₁ * (X : ℝ) ^ a₂ * (X : ℝ) ^ a₃
              ≤ ((16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω₀ + η_fn ω₀)‖) *
                  ((16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω₀ + η_fn ω₀)‖) *
                  ((16 * L ^ 2 * (M₃ : ℝ)) / ‖D₃ (ω₀ + η_fn ω₀)‖) :=
                mul_le_mul (mul_le_mul hXa₁' hXa₂' (by positivity) (by positivity)) hXa₃'
                  (by positivity) (by positivity)
            _ = ((16 * L ^ 2 * (M₁ : ℝ)) * (16 * L ^ 2 * (M₂ : ℝ)) * (16 * L ^ 2 * (M₃ : ℝ))) /
                  (‖D₁ (ω₀ + η_fn ω₀)‖ * ‖D₂ (ω₀ + η_fn ω₀)‖ * ‖D₃ (ω₀ + η_fn ω₀)‖) := by
                field_simp [hp1_0.ne', hp2_0.ne', hp3_0.ne']
            _ ≤ _ := div_le_div₀ (by positivity)
                (by calc _ = 4096 * L ^ 6 * ((M₁ : ℝ) * (M₂ : ℝ) * (M₃ : ℝ)) := by ring
                      _ ≤ 4096 * L ^ 6 * (3 * (X : ℝ)) :=
                          mul_le_mul_of_nonneg_left hMMM (by positivity))
                hp_pos hprod
        have h2 : (4096 * L ^ 6 * (3 * (X : ℝ))) / ((c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 3) ≤
            (X : ℝ) ^ (α + η₀ / 16) := by
          have h3 : (24576 * C_box / c_box) * L ^ 9 ≤ (X : ℝ) ^ (η₀ / 16) := by
            have hpos : 0 < (X : ℝ) ^ (η₀ / 16) := Real.rpow_pos_of_pos hX_pos _
            have hm := mul_le_mul_of_nonneg_right htau_a_X hpos.le
            rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
            exact hm
          calc _ = (24576 * C_box / c_box) * L ^ 9 * ((X : ℝ) / (X : ℝ) ^ (1 - α)) := by
                  rw [div_div_eq_mul_div, ← div_div, div_div_eq_mul_div]; ring
            _ = (24576 * C_box / c_box) * L ^ 9 * (X : ℝ) ^ α := by
                congr 1; nth_rw 1 [← Real.rpow_one (X : ℝ)]; rw [← Real.rpow_sub hX_pos]; congr 1; ring
            _ ≤ (X : ℝ) ^ (η₀ / 16) * (X : ℝ) ^ α :=
                mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)
            _ = (X : ℝ) ^ (α + η₀ / 16) := by rw [← Real.rpow_add hX_pos, add_comm]
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) (h1.trans h2)
        rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at hl
        exact le_of_mul_le_mul_right hl hlogX_pos
      -- Apply `threeFactor_simplex_dominance_slack`:
      have hdom := threeFactor_simplex_dominance_slack hα0 hα_half hαβ₂ hβ₂1
        hν₁0 hν₂0 hν₃0 hν_sum_lo hν_sum_hi hν₁_half hν₂_half h12_ge
        ha₁0 ha₂0 ha₃0 ha_sum (by positivity) (by positivity)
      dsimp only at hdom
      have hsep_q : ∀ x ∈ W_q, ∀ y ∈ W_q, x ≠ y → 1 ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      have hω_q : ∀ ω ∈ W_q, |ω| ≤ (X : ℝ) ^ β₂ :=
        fun ω hω => hω_bd ω (Finset.mem_filter.mp hω).1
      have hη_q : ∀ ω ∈ W_q, |η_fn ω| ≤ (X : ℝ) ^ δ := fun ω _ => hη_bd ω
      rcases hdom with hwin1 | hwin2 | hwin3
      · have hlow1 : ∀ ω ∈ W_q, (M₁ : ℝ) * (X : ℝ) ^ (-a₁) ≤ ‖D₁ (ω + η_fn ω)‖ := by
          intro ω hω
          obtain ⟨hω_b, hbin_ω⟩ := Finset.mem_filter.mp hω
          have h1 := (dyadic_deficiency_bin_bounds hX16 hM₁1 (hpos_of_W ω hω_b).1 (hD₁_hi _)).2.1
          have hq_eq : (bin3 ω).1.1 = q.1.1 := congrArg (fun p => p.1.1) hbin_ω
          dsimp only [a₁]; rw [← hq_eq]; exact h1
        refine (card_singleFactor_bin_le hσ0 hβ₂1 hδ_pos hδ_le_β₂ ha₁0
          hX16 hM₁1 hM₁3X hI₁ f₁ hf₁_l2 W_q hsep_q hω_q η_fn hη_q hlow1).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_) (by positivity)
        dsimp only [δ, η₀] at hwin1 ⊢; linarith
      · have hlow2 : ∀ ω ∈ W_q, (M₂ : ℝ) * (X : ℝ) ^ (-a₂) ≤ ‖D₂ (ω + η_fn ω)‖ := by
          intro ω hω
          obtain ⟨hω_b, hbin_ω⟩ := Finset.mem_filter.mp hω
          have h1 := (dyadic_deficiency_bin_bounds hX16 hM₂1 (hpos_of_W ω hω_b).2.1 (hD₂_hi _)).2.1
          have hq_eq : (bin3 ω).1.2 = q.1.2 := congrArg (fun p => p.1.2) hbin_ω
          dsimp only [a₂]; rw [← hq_eq]; exact h1
        refine (card_singleFactor_bin_le hσ0 hβ₂1 hδ_pos hδ_le_β₂ ha₂0
          hX16 hM₂1 hM₂3X hI₂ f₂ hf₂_l2 W_q hsep_q hω_q η_fn hη_q hlow2).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_) (by positivity)
        dsimp only [δ, η₀] at hwin2 ⊢; linarith
      · have hlow3 : ∀ ω ∈ W_q, (M₃ : ℝ) * (X : ℝ) ^ (-a₃) ≤ ‖D₃ (ω + η_fn ω)‖ := by
          intro ω hω
          obtain ⟨hω_b, hbin_ω⟩ := Finset.mem_filter.mp hω
          have h1 := (dyadic_deficiency_bin_bounds hX16 hM₃1 (hpos_of_W ω hω_b).2.2 (hD₃_hi _)).2.1
          have hq_eq : (bin3 ω).2 = q.2 := congrArg (fun p => p.2) hbin_ω
          dsimp only [a₃]; rw [← hq_eq]; exact h1
        refine (card_singleFactor_bin_le hσ0 hβ₂1 hδ_pos hδ_le_β₂ ha₃0
          hX16 hM₃1 hM₃3X hI₃ f₃ hf₃_l2 W_q hsep_q hω_q η_fn hη_q hlow3).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_) (by positivity)
        dsimp only [δ, η₀] at hwin3 ⊢; linarith
  -- Sum over `B_grid.card = K_bins^3 ≤ (4 L)^3 = 64 L^3`:
  have hgrid_card : (B_grid.card : ℝ) ≤ 64 * L ^ 3 := by
    have hK_le : (K_bins : ℝ) ≤ 4 * L := by
      have hc : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [K_bins]; push_cast; linarith
    have hc : (B_grid.card : ℝ) = (K_bins : ℝ) ^ 3 := by
      dsimp only [B_grid]
      rw [Finset.card_product, Finset.card_product, Finset.card_range]
      push_cast; ring
    rw [hc]
    calc (K_bins : ℝ) ^ 3 ≤ (4 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 3
      _ = 64 * L ^ 3 := by ring
  rw [hpart, Nat.cast_sum]
  calc (∑ q ∈ B_grid, ((W_box.filter (fun ω => bin3 ω = q)).card : ℝ))
      ≤ ∑ _q ∈ B_grid, (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) := Finset.sum_le_sum hbin_le
    _ = (B_grid.card : ℝ) * (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (64 * L ^ 3) * (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) :=
        mul_le_mul_of_nonneg_right hgrid_card (by positivity)
    _ = 50331648 * L ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4) := by ring


/-- **Single high-Type-II `2`-factor box large-values cardinality bound via Mellin localization +
`twoFactor_simplex_dominance_slack`:**
for fixed `(σ, α, β₂, c_box)` with `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `α < β₂ ≤ 1`, and `c_box > 0`,
there exists `X₀ ≥ 16` such that for every `X ≥ X₀`, every active high-Type-II `2`-factor box
`(M₁, M₂)` (`X < 4 M₁ M₂`, `M₁ M₂ < 3 X`, `min(1 / 2, 1 - β₂) - η₀ / 8 ≤ ν₁, ν₂`), and every
`1`-separated `W_box ⊆ [-X^{β₂}, X^{β₂}]` on which the box sum has norm
`≥ c_box X^{1 - 2σ - α} / (log(4 X))^2`,
`(W_box.card : ℝ) ≤ 12582912 * (log(4 X))^7 * X^{β₂ - η₀ / 2}`. -/
private lemma card_smoothedBox2_largeValues_le
    {σ α β₂ c_box : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (_hα0 : 0 < α) (hα_half : α < 1 / 2) (hαβ₂ : α < β₂) (hβ₂1 : β₂ ≤ 1)
    (hc_pos : 0 < c_box) :
    let η₀ : ℝ := simplexDominanceGap α β₂
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ {X M₁ M₂ : ℕ} (_hX : X₀ ≤ X)
        (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
        (hM₁3X : M₁ ≤ 3 * X) (hM₂3X : M₂ ≤ 3 * X)
        (hlo : X < 4 * M₁ * M₂) (hhi : M₁ * M₂ < 3 * X)
        (hν₁_ge : min (1 / 2) (1 - β₂) - η₀ / 8 ≤ Real.log (M₁ : ℝ) / Real.log (X : ℝ))
        (hν₂_ge : min (1 / 2) (1 - β₂) - η₀ / 8 ≤ Real.log (M₂ : ℝ) / Real.log (X : ℝ))
        {I₁ I₂ : Finset ℕ}
        (hI₁ : I₁ ⊆ Finset.Ico M₁ (2 * M₁))
        (hI₂ : I₂ ⊆ Finset.Ico M₂ (2 * M₂))
        {f₁ f₂ : ℕ → ℝ}
        (hf₁_l1 : ∑ b ∈ I₁, |f₁ b| ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M₁ : ℝ))
        (hf₂_l1 : ∑ b ∈ I₂, |f₂ b| ≤ 16 * (Real.log (4 * (X : ℝ))) ^ 2 * (M₂ : ℝ))
        (hf₁_l2 : ∑ b ∈ I₁, (f₁ b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M₁ : ℝ))
        (hf₂_l2 : ∑ b ∈ I₂, (f₂ b) ^ 2 ≤ 256 * (Real.log (4 * (X : ℝ))) ^ 3 * (M₂ : ℝ))
        (W_box : Finset ℝ)
        (hsep : ∀ x ∈ W_box, ∀ y ∈ W_box, x ≠ y → 1 ≤ |x - y|)
        (hω_bd : ∀ ω ∈ W_box, |ω| ≤ (X : ℝ) ^ β₂)
        (hbig : ∀ ω ∈ W_box,
          c_box * (X : ℝ) ^ (1 - 2 * σ - α) / (Real.log (4 * (X : ℝ))) ^ 2 ≤
            ‖∑ m₁ ∈ I₁, ∑ m₂ ∈ I₂,
              ((f₁ m₁ * f₂ m₂ : ℝ) : ℂ) *
                ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((m₁ * m₂ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))‖),
        (W_box.card : ℝ) ≤
          12582912 * (Real.log (4 * (X : ℝ))) ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
  classical
  intro η₀
  have hη₀_pos : 0 < η₀ := (simplexDominanceGap_pos hα_half hαβ₂).1
  have hη₀_le : η₀ ≤ 1 / 3 := by
    dsimp only [η₀, simplexDominanceGap]
    have hm : min (1 - 2 * α) (min (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α))) ≤ 1 - 2 * α :=
      min_le_left _ _
    linarith
  set δ : ℝ := η₀ / 32
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_β₂ : δ ≤ β₂ := by
    have : 3 * η₀ ≤ 2 * (β₂ - α) := by
      dsimp only [η₀, simplexDominanceGap]
      have h1 := min_le_right (1 - 2 * α) (min (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α)))
      have h2 := min_le_right (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α))
      linarith
    dsimp only [δ]; linarith
  set m_ord : ℕ := ⌈2 / δ⌉₊ + 1
  obtain ⟨C_box, C_t, hCb_pos, hCt_pos, hmellin2⟩ := smoothedBox2_mellin_trunc_le m_ord
  have hev_tail : ∀ᶠ X : ℕ in atTop,
      256 * C_t * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-1 : ℝ) ≤ c_box / 2 := by
    have h1 := (tendsto_polylog_mul_rpow_neg_zero 6 zero_lt_one).const_mul (256 * C_t)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds (half_pos hc_pos))] with X hX
    have heq : (256 * C_t) * ((Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-1 : ℝ)) =
        256 * C_t * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-1 : ℝ) := by ring
    exact le_of_lt (heq ▸ hX)
  have hev_tau_a : ∀ᶠ X : ℕ in atTop,
      (1536 * C_box / c_box) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-(η₀ / 16)) ≤ 1 := by
    have h1 := (tendsto_polylog_mul_rpow_neg_zero 6 (by positivity : 0 < η₀ / 16)).const_mul
      (1536 * C_box / c_box)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with X hX
    have heq : (1536 * C_box / c_box) * ((Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-(η₀ / 16))) =
        (1536 * C_box / c_box) * (Real.log (4 * (X : ℝ))) ^ 6 * (X : ℝ) ^ (-(η₀ / 16)) := by ring
    exact le_of_lt (heq ▸ hX)
  have hev_tau_s : ∀ᶠ X : ℕ in atTop, (4 : ℝ) * (X : ℝ) ^ (-(η₀ / 16)) ≤ 1 := by
    have h1 := (tendsto_polylog_mul_rpow_neg_zero 0 (by positivity : 0 < η₀ / 16)).const_mul 4
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with X hX
    simp only [pow_zero, one_mul] at hX
    exact le_of_lt hX
  obtain ⟨X₀, hX₀_all⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 16).and (hev_tail.and (hev_tau_a.and hev_tau_s)))
  refine ⟨max 16 X₀, le_max_left 16 X₀, ?_⟩
  intro X M₁ M₂ hX_ge hM₁1 hM₂1 hM₁3X hM₂3X hlo hhi hν₁_ge hν₂_ge
    I₁ I₂ hI₁ hI₂ f₁ f₂ hf₁_l1 hf₂_l1 hf₁_l2 hf₂_l2 W_box hsep hω_bd hbig
  obtain ⟨hX16, htail_X, htau_a_X, htau_s_X⟩ := hX₀_all X (le_trans (le_max_right 16 X₀) hX_ge)
  have hX1 : 1 ≤ X := by omega
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  set L : ℝ := Real.log (4 * (X : ℝ))
  have hL_ge2 : 2 ≤ L := by
    dsimp only [L]
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9; nlinarith only [hX16_r, he1]
    have h := Real.log_le_log (Real.exp_pos 2) he2; rwa [Real.log_exp] at h
  set T_P : ℝ := (X : ℝ) ^ δ
  have hTP1 : 1 ≤ T_P := Real.one_le_rpow hX_ge1 hδ_pos.le
  have htail_small :
      C_t * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m_ord ≤
        (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 := by
    have hm_δ : 2 ≤ (m_ord : ℝ) * δ := by
      have hc : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : (2 / δ) * δ ≤ (m_ord : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
        dsimp only [m_ord]; push_cast; linarith
      rwa [div_mul_cancel₀ 2 hδ_pos.ne'] at h1
    have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ T_P ^ m_ord := by
      rw [show T_P ^ m_ord = (X : ℝ) ^ (δ * (m_ord : ℝ)) from by
        dsimp only [T_P]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hX_exp : (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 : ℝ) ≤
        (X : ℝ) ^ (-1 : ℝ) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have hL_pos : 0 < L ^ 2 := by positivity
    rw [le_div_iff₀ hL_pos]
    calc (C_t * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) / T_P ^ m_ord) * L ^ 2
        ≤ (C_t * (16 * L ^ 2) * (16 * L ^ 2) * (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 : ℝ)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hTP_pow) hL_pos.le
      _ = 256 * C_t * L ^ 6 * ((X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ (2 : ℝ)) := by ring
      _ ≤ 256 * C_t * L ^ 6 * ((X : ℝ) ^ (-1 : ℝ) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left hX_exp (by positivity)
      _ = (256 * C_t * L ^ 6 * (X : ℝ) ^ (-1 : ℝ)) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
      _ ≤ (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right htail_X (by positivity)
  let D₁ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₁) (normBlockVec σ M₁ I₁ f₁) t
  let D₂ : ℝ → ℂ := fun t => _root_.RHTower.Sieve.dirPoly (2 * M₂) (normBlockVec σ M₂ I₂ f₂) t
  have hex_η : ∀ ω : ℝ, ∃ η : ℝ,
      |η| ≤ T_P ∧
      (ω ∈ W_box →
        (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 ≤
          ‖D₁ (ω + η)‖ * ‖D₂ (ω + η)‖) := by
    intro ω
    by_cases hmem : ω ∈ W_box
    · obtain ⟨η_raw, hη_icc, hbd⟩ := hmellin2 hσ0 hσ1 hX1 hM₁1 hM₂1 hlo hhi
        hI₁ hI₂ f₁ f₂ (by positivity) (by positivity) hf₁_l1 hf₂_l1 hTP1 ω
      refine ⟨-η_raw, ?_, fun _ => ?_⟩
      · rw [abs_neg]; exact abs_le.mpr hη_icc
      · have hlow_ω := (hbig ω hmem).trans hbd
        have h1 : (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤
            C_box * (X : ℝ) ^ (-(2 * σ)) * (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖) := by
          linarith [hlow_ω, htail_small,
            show c_box * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 -
                (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 =
                (c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 by ring,
            show C_box * (X : ℝ) ^ (-(2 * σ)) * ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ =
                C_box * (X : ℝ) ^ (-(2 * σ)) * (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖) by ring]
        have hm := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ (1 / C_box) * (X : ℝ) ^ (2 * σ))
        have hlhs_s :
            ((1 / C_box) * (X : ℝ) ^ (2 * σ)) * ((c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) =
              (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 := by
          have hxr : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ (1 - α) := by
            rw [← Real.rpow_add hX_pos]; congr 1; ring
          calc ((1 / C_box) * (X : ℝ) ^ (2 * σ)) * ((c_box / 2) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2)
              = (c_box / (2 * C_box)) * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α)) / L ^ 2 := by
                rw [div_eq_mul_inv c_box (2 * C_box), mul_inv]; ring
            _ = (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 := by rw [hxr]
        have hrhs_s :
            ((1 / C_box) * (X : ℝ) ^ (2 * σ)) *
                (C_box * (X : ℝ) ^ (-(2 * σ)) * (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖)) =
              ‖D₁ (ω + -η_raw)‖ * ‖D₂ (ω + -η_raw)‖ := by
          have hxr : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) = 1 := by
            rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
          rw [← sub_eq_add_neg]
          calc ((1 / C_box) * (X : ℝ) ^ (2 * σ)) *
                  (C_box * (X : ℝ) ^ (-(2 * σ)) * (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖))
              = ((1 / C_box) * C_box) * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ))) *
                  (‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖) := by ring
            _ = ‖D₁ (ω - η_raw)‖ * ‖D₂ (ω - η_raw)‖ := by
                rw [one_div_mul_cancel hCb_pos.ne', hxr, one_mul, one_mul]
        rwa [hlhs_s, hrhs_s] at hm
    · exact ⟨0, by rw [abs_zero]; positivity, fun h => absurd h hmem⟩
  let η_fn : ℝ → ℝ := fun ω => Classical.choose (hex_η ω)
  have hη_bd : ∀ ω : ℝ, |η_fn ω| ≤ T_P := fun ω => (Classical.choose_spec (hex_η ω)).1
  have hη_prod : ∀ ω ∈ W_box,
      (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 ≤
        ‖D₁ (ω + η_fn ω)‖ * ‖D₂ (ω + η_fn ω)‖ :=
    fun ω hω => (Classical.choose_spec (hex_η ω)).2 hω
  have hD₁_hi : ∀ t : ℝ, ‖D₁ t‖ ≤ 16 * L ^ 2 * (M₁ : ℝ) :=
    fun t => ((normBlockVec_l1_and_l2_le hσ0.le hM₁1 hI₁ f₁).1 t).trans hf₁_l1
  have hD₂_hi : ∀ t : ℝ, ‖D₂ t‖ ≤ 16 * L ^ 2 * (M₂ : ℝ) :=
    fun t => ((normBlockVec_l1_and_l2_le hσ0.le hM₂1 hI₂ f₂).1 t).trans hf₂_l1
  set ν₁ : ℝ := Real.log (M₁ : ℝ) / Real.log (X : ℝ)
  set ν₂ : ℝ := Real.log (M₂ : ℝ) / Real.log (X : ℝ)
  have hν₁0 : 0 ≤ ν₁ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₁1)) hlogX_pos.le
  have hν₂0 : 0 ≤ ν₂ := div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₂1)) hlogX_pos.le
  have hlog4_le : Real.log 4 / Real.log (X : ℝ) ≤ η₀ / 16 := by
    have h4_le : (4 : ℝ) ≤ (X : ℝ) ^ (η₀ / 16) := by
      have hpos : 0 < (X : ℝ) ^ (η₀ / 16) := Real.rpow_pos_of_pos hX_pos _
      have hm := mul_le_mul_of_nonneg_right htau_s_X hpos.le
      rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
      exact hm
    have hl := Real.log_le_log (by norm_num) h4_le
    rw [Real.log_rpow hX_pos] at hl
    exact (div_le_iff₀ hlogX_pos).mpr (by linarith)
  have hν_sum_eq : ν₁ + ν₂ = Real.log (((M₁ * M₂ : ℕ) : ℝ)) / Real.log (X : ℝ) := by
    dsimp only [ν₁, ν₂]
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hM₁1).ne' (Nat.cast_pos.mpr hM₂1).ne', add_div]
  have hν_sum_lo : 1 - η₀ / 16 ≤ ν₁ + ν₂ := by
    have hgt : (X : ℝ) ≤ 4 * (((M₁ * M₂ : ℕ) : ℝ)) := by
      have : X ≤ 4 * (M₁ * M₂) := by omega; exact_mod_cast this
    have hl := Real.log_le_log hX_pos hgt
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos hM₁1 hM₂1)).ne'] at hl
    have hdiv := (div_le_div_iff_of_pos_right hlogX_pos).mpr hl
    rw [div_self hlogX_pos.ne', add_div, ← hν_sum_eq] at hdiv
    linarith
  have hν_sum_hi : ν₁ + ν₂ ≤ 1 + η₀ / 16 := by
    have hlt : (((M₁ * M₂ : ℕ) : ℝ)) ≤ 4 * (X : ℝ) := by
      have : M₁ * M₂ ≤ 4 * X := by omega; exact_mod_cast this
    have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hM₁1 hM₂1)) hlt
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at hl
    have hdiv := (div_le_div_iff_of_pos_right hlogX_pos).mpr hl
    rw [add_div, div_self hlogX_pos.ne', ← hν_sum_eq] at hdiv
    linarith
  set K_bins : ℕ := 2 * ⌈L⌉₊
  let bin2 : ℝ → ℕ × ℕ := fun ω =>
    (⌊Real.log ((16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω + η_fn ω)‖) / Real.log 2⌋₊,
     ⌊Real.log ((16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω + η_fn ω)‖) / Real.log 2⌋₊)
  let B_grid : Finset (ℕ × ℕ) := Finset.range K_bins ×ˢ Finset.range K_bins
  have hpos_of_W : ∀ ω ∈ W_box, 0 < ‖D₁ (ω + η_fn ω)‖ ∧ 0 < ‖D₂ (ω + η_fn ω)‖ := by
    intro ω hω
    have hp_pos : 0 < (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 := by positivity
    have hp := hη_prod ω hω
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hz : ‖D₁ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, zero_mul] at hp; linarith
    · by_contra h0
      have hz : ‖D₂ (ω + η_fn ω)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, mul_zero] at hp; linarith
  have ha_sum_of_W : ∀ ω ∈ W_box,
      ((bin2 ω).1 : ℝ) * Real.log 2 / Real.log (X : ℝ) +
        ((bin2 ω).2 : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ α + η₀ / 16 := by
    intro ω hω
    obtain ⟨hp1, hp2⟩ := hpos_of_W ω hω
    obtain ⟨_, _, hXa₁, _⟩ := dyadic_deficiency_bin_bounds hX16 hM₁1 hp1 (hD₁_hi _)
    obtain ⟨_, _, hXa₂, _⟩ := dyadic_deficiency_bin_bounds hX16 hM₂1 hp2 (hD₂_hi _)
    set a₁ : ℝ := ((bin2 ω).1 : ℝ) * Real.log 2 / Real.log (X : ℝ)
    set a₂ : ℝ := ((bin2 ω).2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
    have hMM : (M₁ : ℝ) * (M₂ : ℝ) ≤ 3 * (X : ℝ) := by
      have : M₁ * M₂ ≤ 3 * X := hhi.le; exact_mod_cast this
    have hp_pos : 0 < (c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2 := by positivity
    have h1 : (X : ℝ) ^ (a₁ + a₂) ≤
        (256 * L ^ 4 * (3 * (X : ℝ))) / ((c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2) := by
      rw [Real.rpow_add hX_pos]
      calc (X : ℝ) ^ a₁ * (X : ℝ) ^ a₂
          ≤ ((16 * L ^ 2 * (M₁ : ℝ)) / ‖D₁ (ω + η_fn ω)‖) *
              ((16 * L ^ 2 * (M₂ : ℝ)) / ‖D₂ (ω + η_fn ω)‖) :=
            mul_le_mul hXa₁ hXa₂ (by positivity) (by positivity)
        _ = ((16 * L ^ 2 * (M₁ : ℝ)) * (16 * L ^ 2 * (M₂ : ℝ))) /
              (‖D₁ (ω + η_fn ω)‖ * ‖D₂ (ω + η_fn ω)‖) := by
            field_simp [hp1.ne', hp2.ne']
        _ ≤ _ := div_le_div₀ (by positivity)
            (by calc _ = 256 * L ^ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
                  _ ≤ 256 * L ^ 4 * (3 * (X : ℝ)) := mul_le_mul_of_nonneg_left hMM (by positivity))
            hp_pos (hη_prod ω hω)
    have h3 : (1536 * C_box / c_box) * L ^ 6 ≤ (X : ℝ) ^ (η₀ / 16) := by
      have hpos : 0 < (X : ℝ) ^ (η₀ / 16) := Real.rpow_pos_of_pos hX_pos _
      have hm := mul_le_mul_of_nonneg_right htau_a_X hpos.le
      rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
      exact hm
    have h2 : (256 * L ^ 4 * (3 * (X : ℝ))) / ((c_box / (2 * C_box)) * (X : ℝ) ^ (1 - α) / L ^ 2) ≤
        (X : ℝ) ^ (α + η₀ / 16) := by
      calc _ = (1536 * C_box / c_box) * L ^ 6 * ((X : ℝ) / (X : ℝ) ^ (1 - α)) := by
              rw [div_div_eq_mul_div, ← div_div, div_div_eq_mul_div]; ring
        _ = (1536 * C_box / c_box) * L ^ 6 * (X : ℝ) ^ α := by
            congr 1; nth_rw 1 [← Real.rpow_one (X : ℝ)]; rw [← Real.rpow_sub hX_pos]; congr 1; ring
        _ ≤ (X : ℝ) ^ (η₀ / 16) * (X : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (α + η₀ / 16) := by rw [← Real.rpow_add hX_pos, add_comm]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) (h1.trans h2)
    rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at hl
    exact le_of_mul_le_mul_right hl hlogX_pos
  have hmaps_grid : ∀ ω ∈ W_box, bin2 ω ∈ B_grid := by
    intro ω hω
    obtain ⟨hp1, hp2⟩ := hpos_of_W ω hω
    obtain ⟨ha₁0, _, _, hk₁_lt⟩ := dyadic_deficiency_bin_bounds hX16 hM₁1 hp1 (hD₁_hi _)
    obtain ⟨ha₂0, _, _, hk₂_lt⟩ := dyadic_deficiency_bin_bounds hX16 hM₂1 hp2 (hD₂_hi _)
    have ha_sum := ha_sum_of_W ω hω
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hk₁_lt (by linarith)),
       Finset.mem_range.mpr (hk₂_lt (by linarith))⟩
  have hpart : W_box.card = ∑ q ∈ B_grid, (W_box.filter (fun ω => bin2 ω = q)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ω
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨bin2 ω, hmaps_grid ω h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro q₁ _ q₂ _ hne
      rw [Finset.disjoint_left]
      intro ω h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbin_le : ∀ q ∈ B_grid,
      ((W_box.filter (fun ω => bin2 ω = q)).card : ℝ) ≤
        786432 * L ^ 5 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
    intro q _
    set W_q := W_box.filter (fun ω => bin2 ω = q)
    by_cases hempty : W_q.card = 0
    · rw [hempty, Nat.cast_zero]; positivity
    · obtain ⟨ω₀, hω₀_q⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      obtain ⟨hω₀, hbin_eq₀⟩ := Finset.mem_filter.mp hω₀_q
      set a₁ : ℝ := (q.1 : ℝ) * Real.log 2 / Real.log (X : ℝ)
      set a₂ : ℝ := (q.2 : ℝ) * Real.log 2 / Real.log (X : ℝ)
      have ha₁0 : 0 ≤ a₁ := by dsimp only [a₁]; positivity
      have ha₂0 : 0 ≤ a₂ := by dsimp only [a₂]; positivity
      have ha_sum : a₁ + a₂ ≤ α + η₀ / 16 := by
        have h := ha_sum_of_W ω₀ hω₀
        have h1 : (bin2 ω₀).1 = q.1 := congrArg Prod.fst hbin_eq₀
        have h2 : (bin2 ω₀).2 = q.2 := congrArg Prod.snd hbin_eq₀
        dsimp only [a₁, a₂]; rwa [← h1, ← h2]
      have hdom := twoFactor_simplex_dominance_slack hα_half hαβ₂ hβ₂1
        hν₁0 hν₂0 hν_sum_lo hν_sum_hi hν₁_ge hν₂_ge
        ha₁0 ha₂0 ha_sum (by positivity) (by positivity)
      dsimp only at hdom
      have hsep_q : ∀ x ∈ W_q, ∀ y ∈ W_q, x ≠ y → 1 ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      have hω_q : ∀ ω ∈ W_q, |ω| ≤ (X : ℝ) ^ β₂ :=
        fun ω hω => hω_bd ω (Finset.mem_filter.mp hω).1
      have hη_q : ∀ ω ∈ W_q, |η_fn ω| ≤ (X : ℝ) ^ δ := fun ω _ => hη_bd ω
      rcases hdom with hwin1 | hwin2
      · have hlow1 : ∀ ω ∈ W_q, (M₁ : ℝ) * (X : ℝ) ^ (-a₁) ≤ ‖D₁ (ω + η_fn ω)‖ := by
          intro ω hω
          obtain ⟨hω_b, hbin_ω⟩ := Finset.mem_filter.mp hω
          have h1 := (dyadic_deficiency_bin_bounds hX16 hM₁1 (hpos_of_W ω hω_b).1 (hD₁_hi _)).2.1
          have hq_eq : (bin2 ω).1 = q.1 := congrArg Prod.fst hbin_ω
          dsimp only [a₁]; rw [← hq_eq]; exact h1
        refine (card_singleFactor_bin_le hσ0 hβ₂1 hδ_pos hδ_le_β₂ ha₁0
          hX16 hM₁1 hM₁3X hI₁ f₁ hf₁_l2 W_q hsep_q hω_q η_fn hη_q hlow1).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_) (by positivity)
        dsimp only [δ, η₀] at hwin1 ⊢; linarith
      · have hlow2 : ∀ ω ∈ W_q, (M₂ : ℝ) * (X : ℝ) ^ (-a₂) ≤ ‖D₂ (ω + η_fn ω)‖ := by
          intro ω hω
          obtain ⟨hω_b, hbin_ω⟩ := Finset.mem_filter.mp hω
          have h1 := (dyadic_deficiency_bin_bounds hX16 hM₂1 (hpos_of_W ω hω_b).2 (hD₂_hi _)).2.1
          have hq_eq : (bin2 ω).2 = q.2 := congrArg Prod.snd hbin_ω
          dsimp only [a₂]; rw [← hq_eq]; exact h1
        refine (card_singleFactor_bin_le hσ0 hβ₂1 hδ_pos hδ_le_β₂ ha₂0
          hX16 hM₂1 hM₂3X hI₂ f₂ hf₂_l2 W_q hsep_q hω_q η_fn hη_q hlow2).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 ?_) (by positivity)
        dsimp only [δ, η₀] at hwin2 ⊢; linarith
  have hgrid_card : (B_grid.card : ℝ) ≤ 16 * L ^ 2 := by
    have hK_le : (K_bins : ℝ) ≤ 4 * L := by
      have hc : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [K_bins]; push_cast; linarith
    have hc : (B_grid.card : ℝ) = (K_bins : ℝ) ^ 2 := by
      dsimp only [B_grid]; rw [Finset.card_product, Finset.card_range]; push_cast; ring
    rw [hc]
    calc (K_bins : ℝ) ^ 2 ≤ (4 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
      _ = 16 * L ^ 2 := by ring
  rw [hpart, Nat.cast_sum]
  calc (∑ q ∈ B_grid, ((W_box.filter (fun ω => bin2 ω = q)).card : ℝ))
      ≤ ∑ _q ∈ B_grid, (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - η₀ / 2)) := Finset.sum_le_sum hbin_le
    _ = (B_grid.card : ℝ) * (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - η₀ / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * L ^ 2) * (786432 * L ^ 5 * (X : ℝ) ^ (β₂ - η₀ / 2)) :=
        mul_le_mul_of_nonneg_right hgrid_card (by positivity)
    _ = 12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2) := by ring


/-! ### Exact Smoothed Vaughan Dyadic Box Partition and Optimal Linear `α < θ ≤ 1` Sparse Resonance -/

private lemma sum_conv_mul_window_eq_double
    {X : ℕ} (hX1 : 1 ≤ X) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ)
    (hw_lo : ∀ n : ℕ, n ≤ X → w n = 0) (hw_hi : ∀ n : ℕ, 3 * X ≤ n → w n = 0) :
    (∑ n ∈ Finset.Icc X (3 * X), (((f * g) n : ℝ) : ℂ) * w n) =
      ∑ m₁ ∈ Finset.Icc 1 (3 * X), ∑ m₂ ∈ Finset.Icc 1 (3 * X),
        ((f m₁ * g m₂ : ℝ) : ℂ) * w (m₁ * m₂) := by
  classical
  have hl :
      (∑ n ∈ Finset.Icc X (3 * X), (((f * g) n : ℝ) : ℂ) * w n) =
        ∑ x ∈ ((Finset.Icc X (3 * X)).sigma fun n => n.divisorsAntidiagonal).filter
            (fun x => X < x.1 ∧ x.1 < 3 * X),
          ((f x.2.1 * g x.2.2 : ℝ) : ℂ) * w x.1 := by
    simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_sigma]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    rw [Finset.mem_filter] at hnot
    obtain ⟨hx_icc, _⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx_icc
    by_cases hgt : X < x.1
    · have h3 : 3 * X ≤ x.1 := by omega
      rw [hw_hi x.1 h3, mul_zero]
    · rw [hw_lo x.1 (by omega), mul_zero]
  have hr :
      (∑ m₁ ∈ Finset.Icc 1 (3 * X), ∑ m₂ ∈ Finset.Icc 1 (3 * X),
        ((f m₁ * g m₂ : ℝ) : ℂ) * w (m₁ * m₂)) =
      ∑ p ∈ (Finset.Icc 1 (3 * X) ×ˢ Finset.Icc 1 (3 * X)).filter
          (fun p => X < p.1 * p.2 ∧ p.1 * p.2 < 3 * X),
        ((f p.1 * g p.2 : ℝ) : ℂ) * w (p.1 * p.2) := by
    rw [← Finset.sum_product]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    rw [Finset.mem_filter] at hnot
    by_cases hgt : X < p.1 * p.2
    · rw [hw_hi (p.1 * p.2) (by omega), mul_zero]
    · rw [hw_lo (p.1 * p.2) (by omega), mul_zero]
  rw [hl, hr]
  refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 * p.2, p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, ⟨a, b⟩⟩ hx
    obtain ⟨hsig, hgt, hlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hanti⟩ := Finset.mem_sigma.mp hsig
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp hanti).1
    have ha1 : 1 ≤ a := by
      rcases eq_or_ne a 0 with rfl | hne
      · exfalso; simp at hprod; omega
      · omega
    have hb1 : 1 ≤ b := by
      rcases eq_or_ne b 0 with rfl | hne
      · exfalso; simp at hprod; omega
      · omega
    have ha_hi : a ≤ 3 * X := le_trans (Nat.le_mul_of_pos_right a hb1) (by omega)
    have hb_hi : b ≤ 3 * X := le_trans (Nat.le_mul_of_pos_left b ha1) (by omega)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha_hi⟩, Finset.mem_Icc.mpr ⟨hb1, hb_hi⟩⟩,
        by omega, by omega⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨hprod_mem, hgt, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩⟩, hgt, hlt⟩
  · rintro ⟨n, ⟨a, b⟩⟩ hx
    obtain ⟨hsig, _⟩ := Finset.mem_filter.mp hx
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hsig).2).1
    exact Sigma.ext hprod (heq_of_eq rfl)
  · rintro ⟨a, b⟩ _; rfl
  · rintro ⟨n, ⟨a, b⟩⟩ hx
    obtain ⟨hsig, _⟩ := Finset.mem_filter.mp hx
    have hprod : a * b = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hsig).2).1
    dsimp only; rw [hprod]

private lemma sum_Icc_eq_dyadic_blocks
    {M : ℕ} (hM1 : 1 ≤ M) (g : ℕ → ℂ) (hg_hi : ∀ n : ℕ, M < n → g n = 0) :
    (∑ n ∈ Finset.Icc 1 M, g n) =
      ∑ j ∈ Finset.Icc 0 (Nat.log 2 M), ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), g n := by
  classical
  set J := Nat.log 2 M
  have hdisj :
      Set.PairwiseDisjoint (Finset.Icc 0 J : Set ℕ) (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Ico.mp hn1
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Ico.mp hn2
    have heq1 : Nat.log 2 n = j₁ :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by positivity⟩)).mpr ⟨h1_lo, by rw [pow_succ']; exact h1_hi⟩
    have heq2 : Nat.log 2 n = j₂ :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by positivity⟩)).mpr ⟨h2_lo, by rw [pow_succ']; exact h2_hi⟩
    exact hne (heq1.symm.trans heq2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn_bi hnot => ?_)
  · obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right hnM⟩, ?_⟩
    refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
    have hlt := Nat.lt_pow_succ_log_self one_lt_two n
    rwa [pow_succ'] at hlt
  · rw [Finset.mem_Icc] at hnot
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn_bi
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 zero_lt_two
    have h2 : 2 ^ j ≤ n := (Finset.mem_Ico.mp hj).1
    exact hg_hi n (by omega)

private lemma card_Icc_zero_log2_threeX_le {X : ℕ} (hX16 : 16 ≤ X) :
    ((Finset.Icc 0 (Nat.log 2 (3 * X))).card : ℝ) ≤ 3 * Real.log (4 * (X : ℝ)) := by
  have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
  have hL_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := two_le_log_four_mul_sm hX16
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by
    have h4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hl := Real.log_lt_log (Real.exp_pos 1) h4
    rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hl
    norm_num at hl; exact hl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set J := Nat.log 2 (3 * X)
  have hpow : (2 : ℝ) ^ J ≤ 4 * (X : ℝ) := by
    have hnat : 2 ^ J ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
    have hr : ((2 ^ J : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith
  have hJ_le : (J : ℝ) * Real.log 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hl := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hl
  rw [Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  nlinarith only [hJ_le, h2log2, hlog2_pos, hL_ge2]

private lemma smoothedDyadic_vaughan_box_decomp
    {X V : ℕ} (hX16 : 16 ≤ X) (_hV1 : 1 ≤ V) (hVX : V < X) (B_max : ℕ) (s : ℂ) :
    let J := Nat.log 2 (3 * X)
    let w_n : ℕ → ℂ := fun n =>
      ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)
    let f_II : ℕ → ℝ := fun a =>
      ((ArithmeticFunction.vonMangoldt -
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) a)
    let g_II : ℕ → ℝ := fun b =>
      (((1 : ArithmeticFunction ℝ) -
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) b)
    let I_II : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (V < ·)
    let I_V : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ V)
    let Act₂ : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter fun p =>
        V < 2 * 2 ^ p.1 ∧ V < 2 * 2 ^ p.2 ∧
          X < 4 * 2 ^ p.1 * 2 ^ p.2 ∧ 2 ^ p.1 * 2 ^ p.2 < 3 * X
    let Small₃ : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter fun p =>
        2 ^ p.1 ≤ V ∧ 2 ^ p.2 ≤ V ∧ 4 * 2 ^ p.1 * 2 ^ p.2 ≤ B_max
    let Act₃ : Finset ((ℕ × ℕ) × ℕ) :=
      ((Finset.Icc 0 J ×ˢ Finset.Icc 0 J) ×ˢ Finset.Icc 0 J).filter fun q =>
        2 ^ q.1.1 ≤ V ∧ 2 ^ q.1.2 ≤ V ∧ B_max < 4 * 2 ^ q.1.1 * 2 ^ q.1.2 ∧
          X < 8 * 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 ∧
          2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 < 3 * X
    smoothedDyadicVonMangoldtMode s X =
      (∑ n ∈ Finset.Icc X (3 * X),
        (((ArithmeticFunction.log *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
          w_n n) +
      (∑ p ∈ Act₂, ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
        ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂)) -
      (if V = 1 then 0
       else
        (∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
          ((ArithmeticFunction.vonMangoldt a *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
            w_n (a * d * m)) +
        (∑ q ∈ Act₃, ∑ a ∈ I_V q.1.1, ∑ d ∈ I_V q.1.2,
          ∑ m ∈ Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d *
                (1 : ℝ) : ℝ) : ℂ) *
              w_n (a * d * m))) := by
  classical
  intro J w_n f_II g_II I_II I_V Act₂ Small₃ Act₃
  have hX1 : 1 ≤ X := by omega
  have h3X1 : 1 ≤ 3 * X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hw_lo : ∀ n : ℕ, n ≤ X → w_n n = 0 := fun n hn => by
    dsimp only [w_n]
    rw [hle1 ((n : ℝ) / (X : ℝ)) ((div_le_one hX_pos).mpr (Nat.cast_le.mpr hn)),
      Complex.ofReal_zero, zero_mul]
  have hw_hi : ∀ n : ℕ, 3 * X ≤ n → w_n n = 0 := fun n hn => by
    dsimp only [w_n]
    have h3 : (3 : ℝ) ≤ (n : ℝ) / (X : ℝ) := (le_div_iff₀ hX_pos).mpr (by exact_mod_cast hn)
    rw [hge3 _ h3, Complex.ofReal_zero, zero_mul]
  -- Start from `sum_vonMangoldt_block_decomp` on `Ico X (3 * X + 1) = Icc X (3 * X)`:
  have hicc_ico : Finset.Icc X (3 * X) = Finset.Ico X (3 * X + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hvaugh :
      smoothedDyadicVonMangoldtMode s X =
        -(∑ n ∈ Finset.Icc X (3 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
              w_n n) +
        (∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
              w_n n) +
        (∑ n ∈ Finset.Icc X (3 * X),
            ((((ArithmeticFunction.vonMangoldt -
                  _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) *
                ((1 : ArithmeticFunction ℝ) -
                  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V)) n : ℝ) : ℂ) *
              w_n n) := by
    unfold smoothedDyadicVonMangoldtMode
    have hc : ∀ n ∈ Finset.Icc X (3 * X),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * w_n n := fun _ _ => by
      dsimp only [w_n]; ring
    rw [Finset.sum_congr rfl hc, hicc_ico]
    exact _root_.RHTower.Sieve.sum_vonMangoldt_block_decomp (U := V) (V := V) hVX w_n
  -- 1. Decompose the Type-II double convolution into `Act₂`:
  have htypeII_eq :
      (∑ n ∈ Finset.Icc X (3 * X),
          ((((ArithmeticFunction.vonMangoldt -
                _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V) *
              ((1 : ArithmeticFunction ℝ) -
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V)) n : ℝ) : ℂ) *
            w_n n) =
        ∑ p ∈ Act₂, ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
          ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂) := by
    rw [sum_conv_mul_window_eq_double hX1 _ _ w_n hw_lo hw_hi]
    change (∑ m₁ ∈ Finset.Icc 1 (3 * X), ∑ m₂ ∈ Finset.Icc 1 (3 * X),
        ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂)) = _
    have houter :
        (∑ m₁ ∈ Finset.Icc 1 (3 * X), ∑ m₂ ∈ Finset.Icc 1 (3 * X),
          ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂)) =
        ∑ j ∈ Finset.Icc 0 J, ∑ k ∈ Finset.Icc 0 J,
          ∑ m₁ ∈ I_II j, ∑ m₂ ∈ I_II k, ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂) := by
      rw [sum_Icc_eq_dyadic_blocks h3X1
        (fun m₁ => ∑ m₂ ∈ Finset.Icc 1 (3 * X), ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂))
        (fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ => by
          have hm₂1 : 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
          rw [hw_hi (m₁ * m₂) (le_trans (by omega : 3 * X ≤ m₁) (Nat.le_mul_of_pos_right m₁ hm₂1)),
            mul_zero])]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinner : ∀ m₁ ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
          (∑ m₂ ∈ Finset.Icc 1 (3 * X), ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂)) =
            ∑ k ∈ Finset.Icc 0 J, ∑ m₂ ∈ I_II k,
              ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂) := by
        intro m₁ hm₁
        have hm₁1 : 1 ≤ m₁ := le_trans (Nat.one_le_pow j 2 zero_lt_two) (Finset.mem_Ico.mp hm₁).1
        rw [sum_Icc_eq_dyadic_blocks h3X1
          (fun m₂ => ((f_II m₁ * g_II m₂ : ℝ) : ℂ) * w_n (m₁ * m₂))
          (fun m₂ hm₂ => by
            rw [hw_hi (m₁ * m₂) (le_trans (by omega : 3 * X ≤ m₂) (Nat.le_mul_of_pos_left m₂ hm₁1)),
              mul_zero])]
        refine Finset.sum_congr rfl fun k _ => ?_
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m₂ hm₂ hnot => ?_
        rw [Finset.mem_filter] at hnot
        have hm₂1 : 1 ≤ m₂ := le_trans (Nat.one_le_pow k 2 zero_lt_two) (Finset.mem_Ico.mp hm₂).1
        have hm₂V : m₂ ≤ V := not_lt.mp fun h => hnot ⟨hm₂, h⟩
        dsimp only [g_II]
        rw [_root_.RHTower.Sieve.one_sub_zeta_mul_truncAF_moebius_apply_eq_zero hm₂1 hm₂V,
          mul_zero, Complex.ofReal_zero, zero_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m₁ hm₁ hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hm₁V : m₁ ≤ V := not_lt.mp fun h => hnot ⟨hm₁, h⟩
      dsimp only [f_II]
      rw [_root_.RHTower.Sieve.vonMangoldt_sub_truncAF_eq_zero hm₁V]
      simp
    rw [houter, ← Finset.sum_product]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    rw [Finset.mem_filter] at hnot
    refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
    obtain ⟨hm₁_ico, hm₁_V⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hm₂_ico, hm₂_V⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨hm₁_lo, hm₁_hi⟩ := Finset.mem_Ico.mp hm₁_ico
    obtain ⟨hm₂_lo, hm₂_hi⟩ := Finset.mem_Ico.mp hm₂_ico
    have hV1' : V < 2 * 2 ^ p.1 := lt_trans hm₁_V hm₁_hi
    have hV2' : V < 2 * 2 ^ p.2 := lt_trans hm₂_V hm₂_hi
    by_cases hlo_p : X < 4 * 2 ^ p.1 * 2 ^ p.2
    · have hhi_p : 3 * X ≤ 2 ^ p.1 * 2 ^ p.2 := by
        by_contra hlt_p
        exact hnot ⟨hp, hV1', hV2', hlo_p, not_le.mp hlt_p⟩
      rw [hw_hi (m₁ * m₂) (le_trans hhi_p (Nat.mul_le_mul hm₁_lo hm₂_lo)), mul_zero]
    · have hprod_lt : m₁ * m₂ < 4 * 2 ^ p.1 * 2 ^ p.2 := by
        calc m₁ * m₂ < (2 * 2 ^ p.1) * (2 * 2 ^ p.2) := Nat.mul_lt_mul'' hm₁_hi hm₂_hi
          _ = 4 * 2 ^ p.1 * 2 ^ p.2 := by ring
      rw [hw_lo (m₁ * m₂) (by omega), mul_zero]
  -- 2. Decompose the 3-factor smooth-`ζ` convolution:
  have hthree_eq :
      (∑ n ∈ Finset.Icc X (3 * X),
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V) n : ℝ) : ℂ) *
            w_n n) =
      (if V = 1 then 0
       else
        (∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
          ((ArithmeticFunction.vonMangoldt a *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
            w_n (a * d * m)) +
        (∑ q ∈ Act₃, ∑ a ∈ I_V q.1.1, ∑ d ∈ I_V q.1.2,
          ∑ m ∈ Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d *
                (1 : ℝ) : ℝ) : ℂ) *
              w_n (a * d * m))) := by
    by_cases hV_eq1 : V = 1
    · rw [if_pos hV_eq1, hV_eq1, truncAF_vonMangoldt_one_eq_zero, mul_zero, zero_mul]
      simp
    · rw [if_neg hV_eq1]
      let H_V : ArithmeticFunction ℝ :=
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V
      have hassoc :
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V *
              _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V =
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * H_V := mul_assoc _ _ _
      simp_rw [hassoc]
      rw [sum_conv_mul_window_eq_double hX1 _ _ w_n hw_lo hw_hi]
      -- Unroll `H_V b` for fixed `m ∈ Icc 1 (3 * X)` via `sum_conv_mul_window_eq_double`? Wait:
      -- `sum_conv_mul_window_eq_double` is over `Icc X (3 * X)`, whereas here `b ∈ Icc 1 (3 * X)`!
      -- Unroll `H_V b` on `b ∈ Icc 1 (3 * X)` directly:
      have htriple :
          (∑ m ∈ Finset.Icc 1 (3 * X), ∑ b ∈ Finset.Icc 1 (3 * X),
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m * H_V b) : ℝ) : ℂ) * w_n (m * b)) =
          ∑ a ∈ Finset.Icc 1 (3 * X), ∑ d ∈ Finset.Icc 1 (3 * X), ∑ m ∈ Finset.Icc 1 (3 * X),
            ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m) := by
        have hper_m : ∀ m ∈ Finset.Icc 1 (3 * X),
            (∑ b ∈ Finset.Icc 1 (3 * X),
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m * H_V b) : ℝ) : ℂ) * w_n (m * b)) =
            ∑ a ∈ Finset.Icc 1 (3 * X), ∑ d ∈ Finset.Icc 1 (3 * X),
              ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                w_n (a * d * m) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) = 1 := by
            simp [ArithmeticFunction.zeta_apply]; omega
          simp_rw [hzeta, one_mul]
          dsimp only [H_V]
          simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
          rw [Finset.sum_sigma, ← Finset.sum_product]
          have hr_filt :
              (∑ p ∈ Finset.Icc 1 (3 * X) ×ˢ Finset.Icc 1 (3 * X),
                ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V p.1 *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V p.2 : ℝ) : ℂ) *
                  w_n (p.1 * p.2 * m)) =
              ∑ p ∈ (Finset.Icc 1 (3 * X) ×ˢ Finset.Icc 1 (3 * X)).filter (fun p => p.1 * p.2 ≤ 3 * X),
                ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V p.1 *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V p.2 : ℝ) : ℂ) *
                  w_n (p.1 * p.2 * m) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
            rw [Finset.mem_filter] at hnot
            have hgt : 3 * X < p.1 * p.2 := not_le.mp fun h => hnot ⟨hp, h⟩
            rw [hw_hi (p.1 * p.2 * m) (le_trans hgt.le (Nat.le_mul_of_pos_right _ hm1)), mul_zero]
          rw [hr_filt]
          refine Finset.sum_nbij' (fun x => x.2) (fun p => ⟨p.1 * p.2, p⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨b, ⟨a, d⟩⟩ hx
            obtain ⟨hb_icc, hanti⟩ := Finset.mem_sigma.mp hx
            obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb_icc
            have hprod : a * d = b := (Nat.mem_divisorsAntidiagonal.mp hanti).1
            have ha1 : 1 ≤ a := by
              rcases eq_or_ne a 0 with rfl | _
              · exfalso; simp at hprod; omega
              · omega
            have hd1 : 1 ≤ d := by
              rcases eq_or_ne d 0 with rfl | _
              · exfalso; simp at hprod; omega
              · omega
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨ha1, le_trans (Nat.le_mul_of_pos_right a hd1) (by omega)⟩,
                 Finset.mem_Icc.mpr ⟨hd1, le_trans (Nat.le_mul_of_pos_left d ha1) (by omega)⟩⟩,
               by omega⟩
          · rintro ⟨a, d⟩ hp
            obtain ⟨hprod_mem, had_hi⟩ := Finset.mem_filter.mp hp
            obtain ⟨ha_icc, hd_icc⟩ := Finset.mem_product.mp hprod_mem
            have had1 : 1 ≤ a * d := Nat.mul_pos (Finset.mem_Icc.mp ha_icc).1 (Finset.mem_Icc.mp hd_icc).1
            exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨had1, had_hi⟩,
              Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩⟩
          · rintro ⟨b, ⟨a, d⟩⟩ hx
            have hprod : a * d = b := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
            exact Sigma.ext hprod (heq_of_eq rfl)
          · rintro ⟨a, d⟩ _; rfl
          · rintro ⟨b, ⟨a, d⟩⟩ hx
            have hprod : a * d = b := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
            dsimp only; rw [hprod, Nat.mul_comm m b]
        rw [Finset.sum_congr rfl hper_m, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [htriple]
      -- Dyadically decompose `a` and `d` into `I_V j × I_V k`:
      have had_dyad :
          (∑ a ∈ Finset.Icc 1 (3 * X), ∑ d ∈ Finset.Icc 1 (3 * X), ∑ m ∈ Finset.Icc 1 (3 * X),
            ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m)) =
          ∑ p ∈ (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter (fun p => 2 ^ p.1 ≤ V ∧ 2 ^ p.2 ≤ V),
            ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                w_n (a * d * m) := by
        rw [sum_Icc_eq_dyadic_blocks h3X1
          (fun a => ∑ d ∈ Finset.Icc 1 (3 * X), ∑ m ∈ Finset.Icc 1 (3 * X),
            ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m))
          (fun a ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            rw [_root_.RHTower.Sieve.truncAF_apply_of_gt (by omega : V < a), zero_mul,
              Complex.ofReal_zero, zero_mul])]
        have hper_j : ∀ j ∈ Finset.Icc 0 J,
            (∑ a ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), ∑ d ∈ Finset.Icc 1 (3 * X), ∑ m ∈ Finset.Icc 1 (3 * X),
              ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                w_n (a * d * m)) =
            ∑ k ∈ Finset.Icc 0 J, ∑ a ∈ I_V j, ∑ d ∈ I_V k, ∑ m ∈ Finset.Icc 1 (3 * X),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                w_n (a * d * m) := by
          intro j _
          have hper_a : ∀ a ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
              (∑ d ∈ Finset.Icc 1 (3 * X), ∑ m ∈ Finset.Icc 1 (3 * X),
                ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                  w_n (a * d * m)) =
              ∑ k ∈ Finset.Icc 0 J, ∑ d ∈ I_V k, ∑ m ∈ Finset.Icc 1 (3 * X),
                ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                  w_n (a * d * m) := by
            intro a _
            rw [sum_Icc_eq_dyadic_blocks h3X1
              (fun d => ∑ m ∈ Finset.Icc 1 (3 * X),
                ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                  w_n (a * d * m))
              (fun d hd => Finset.sum_eq_zero fun _ _ => by
                rw [_root_.RHTower.Sieve.truncAF_apply_of_gt (by omega : V < d), mul_zero,
                  Complex.ofReal_zero, zero_mul])]
            refine Finset.sum_congr rfl fun k _ => ?_
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
            rw [Finset.mem_filter] at hnot
            have hd_gt : V < d := not_le.mp fun h => hnot ⟨hd, h⟩
            exact Finset.sum_eq_zero fun _ _ => by
              rw [_root_.RHTower.Sieve.truncAF_apply_of_gt hd_gt, mul_zero, Complex.ofReal_zero, zero_mul]
          rw [Finset.sum_congr rfl hper_a, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          trans (∑ a ∈ I_V j, ∑ d ∈ I_V k, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((_root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m))
          · symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
            rw [Finset.mem_filter] at hnot
            have ha_gt : V < a := not_le.mp fun h => hnot ⟨ha, h⟩
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              rw [_root_.RHTower.Sieve.truncAF_apply_of_gt ha_gt, zero_mul, Complex.ofReal_zero, zero_mul]
          · refine Finset.sum_congr rfl fun a ha => ?_
            have haV : a ≤ V := (Finset.mem_filter.mp ha).2
            simp_rw [_root_.RHTower.Sieve.truncAF_apply ArithmeticFunction.vonMangoldt V a, if_pos haV]
        rw [Finset.sum_congr rfl hper_j, ← Finset.sum_product]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        rw [Finset.mem_filter] at hnot
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun d hd => ?_
        have ha1 : 2 ^ p.1 ≤ V := le_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
          (Finset.mem_filter.mp ha).2
        have hd1 : 2 ^ p.2 ≤ V := le_trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
          (Finset.mem_filter.mp hd).2
        exact absurd ⟨hp, ha1, hd1⟩ hnot
      rw [had_dyad]
      -- Split `(2^j ≤ V ∧ 2^k ≤ V)` at `4 * 2^j * 2^k ≤ B_max`:
      let All_V := (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter (fun p => 2 ^ p.1 ≤ V ∧ 2 ^ p.2 ≤ V)
      let Large_p := All_V.filter (fun p => B_max < 4 * 2 ^ p.1 * 2 ^ p.2)
      have hSmall_eq : Small₃ = All_V.filter (fun p => 4 * 2 ^ p.1 * 2 ^ p.2 ≤ B_max) := by
        dsimp only [Small₃, All_V]; ext p
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
          fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      have hsplit_B :
          (∑ p ∈ All_V, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m)) =
          (∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m)) +
          (∑ p ∈ Large_p, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m)) := by
        rw [hSmall_eq]
        dsimp only [Large_p]
        have hnot_eq : All_V.filter (fun p => B_max < 4 * 2 ^ p.1 * 2 ^ p.2) =
            All_V.filter (fun p => ¬(4 * 2 ^ p.1 * 2 ^ p.2 ≤ B_max)) := by
          refine Finset.filter_congr fun _ _ => ⟨fun h => not_le.mpr h, fun h => not_le.mp h⟩
        rw [hnot_eq, Finset.sum_filter_add_sum_filter_not]
      rw [hsplit_B]
      congr 1
      -- Expand `m ∈ Icc 1 (3 * X)` on `Large_p` into `Act₃`:
      have hlarge_m : ∀ p ∈ Large_p,
          (∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
              w_n (a * d * m)) =
          ∑ l ∈ Finset.Icc 0 J, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2,
            ∑ m ∈ Finset.Ico (2 ^ l) (2 * 2 ^ l),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d *
                  (1 : ℝ) : ℝ) : ℂ) * w_n (a * d * m) := by
        intro p _
        have hper_ad : ∀ a ∈ I_V p.1, ∀ d ∈ I_V p.2,
            (∑ m ∈ Finset.Icc 1 (3 * X),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
                w_n (a * d * m)) =
            ∑ l ∈ Finset.Icc 0 J, ∑ m ∈ Finset.Ico (2 ^ l) (2 * 2 ^ l),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V d *
                  (1 : ℝ) : ℝ) : ℂ) * w_n (a * d * m) := by
          intro a ha d hd
          have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow p.1 2 zero_lt_two)
            (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
          have hd1 : 1 ≤ d := le_trans (Nat.one_le_pow p.2 2 zero_lt_two)
            (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
          have had1 : 1 ≤ a * d := Nat.mul_pos ha1 hd1
          simp only [mul_one]
          exact sum_Icc_eq_dyadic_blocks h3X1 _ fun m hm => by
            rw [hw_hi (a * d * m) (le_trans (by omega : 3 * X ≤ m) (Nat.le_mul_of_pos_left m had1)),
              mul_zero]
        rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hper_ad a ha),
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hlarge_m, ← Finset.sum_product]
      -- Match `Large_p ×ˢ Icc 0 J` with `Act₃` by vanishing of `w_n` outside `(X, 3 * X)`:
      have hsub_act3 : Act₃ ⊆ Large_p ×ˢ Finset.Icc 0 J := by
        intro q hq
        obtain ⟨hprod_q, h1, h2, h3, _, _⟩ := Finset.mem_filter.mp hq
        obtain ⟨hp_q, hl_q⟩ := Finset.mem_product.mp hprod_q
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_q, h1, h2⟩, h3⟩, hl_q⟩
      symm
      refine Finset.sum_subset hsub_act3 fun q hq hnot => ?_
      obtain ⟨hp_large, hl_icc⟩ := Finset.mem_product.mp hq
      obtain ⟨hp_all, hB_lt⟩ := Finset.mem_filter.mp hp_large
      obtain ⟨hp_icc, h1V, h2V⟩ := Finset.mem_filter.mp hp_all
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun d hd =>
        Finset.sum_eq_zero fun m hm => ?_
      obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
      obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hm
      by_cases hlo_q : X < 8 * 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2
      · have hhi_q : 3 * X ≤ 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 := by
          by_contra hlt_q
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hp_icc, hl_icc⟩, h1V, h2V, hB_lt, hlo_q, not_le.mp hlt_q⟩)
        rw [hw_hi (a * d * m)
          (le_trans hhi_q (Nat.mul_le_mul (Nat.mul_le_mul ha_lo hd_lo) hm_lo)), mul_zero]
      · have hprod_lt : a * d * m < 8 * 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 := by
          calc a * d * m < ((2 * 2 ^ q.1.1) * (2 * 2 ^ q.1.2)) * (2 * 2 ^ q.2) :=
                Nat.mul_lt_mul'' (Nat.mul_lt_mul'' ha_hi hd_hi) hm_hi
            _ = 8 * 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 := by ring
        rw [hw_lo (a * d * m) (by omega), mul_zero]
  rw [hvaugh, htypeII_eq, hthree_eq]
  ring

private lemma tendsto_zero_smoothedLargeValues_shell
    {σ α β₁ β₂ K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hαβ₁ : α < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hwidth : β₂ - β₁ ≤ simplexDominanceGap α β₂ / 16)
    (hK : 0 < K)
    (S_sh : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S_sh X, ∀ y ∈ S_sh X, x ≠ y → 1 ≤ |x - y|)
    (hshell : ∀ X : ℕ, ∀ ω ∈ S_sh X, (X : ℝ) ^ β₁ < |ω| ∧ |ω| ≤ (X : ℝ) ^ β₂)
    (hbig : ∀ X : ℕ, 16 ≤ X → ∀ ω ∈ S_sh X,
      K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S_sh X).card : ℝ) / (X : ℝ) ^ β₁) atTop (nhds 0) := by
  classical
  have hαβ₂ : α < β₂ := lt_of_lt_of_le hαβ₁ hβ₁₂
  set η₀ : ℝ := simplexDominanceGap α β₂
  have hη₀_pos : 0 < η₀ := (simplexDominanceGap_pos hα_half hαβ₂).1
  set ε₁ : ℝ := η₀ / 16
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  obtain ⟨C_S, hCS_pos, hsm_bd⟩ := norm_smoothedDyadicSmoothMode_le_div_omega hσ0 hσ1
  set c_box2 : ℝ := K / 36
  set c_box3 : ℝ := K / 108
  obtain ⟨X₀_2, _, hcard2⟩ := card_smoothedBox2_largeValues_le
    hσ0 hσ1 hα0 hα_half hαβ₂ hβ₂1 (by dsimp only [c_box2]; positivity : 0 < c_box2)
  obtain ⟨X₀_3, _, hcard3⟩ := card_smoothedBox3_largeValues_le
    hσ0 hσ1 hα0 hα_half hαβ₂ hβ₂1 (by dsimp only [c_box3]; positivity : 0 < c_box3)
  -- Squeeze `(S_sh X).card / X^{β₁}` by `C_top * (log(4 X))^{11} * X^{-(3 * η₀ / 8)} → 0`:
  set C_top : ℝ := 9 * 12582912 + 27 * 50331648
  have hlim_top :
      Tendsto (fun X : ℕ => C_top * ((Real.log (4 * (X : ℝ))) ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8))))
        atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_polylog_mul_rpow_neg_zero 11 (by positivity : 0 < 3 * η₀ / 8)).const_mul C_top
  refine squeeze_zero_norm' ?_ hlim_top
  -- Split on Case A (`1 - β₂ ≤ ε₁`, `V_X = 1`) vs Case B (`ε₁ < 1 - β₂`, `V_X = max 1 ⌊X^v⌋₊`, `B_X = max 1 ⌊X^b⌋₊`):
  by_cases htop_shell : 1 - β₂ ≤ ε₁
  · -- Case A (`1 - β₂ ≤ ε₁`): choose `V_X = 1` (`B_X = 0`, 3-factor term vanishes identically!).
    have hγ₁ : 0 < β₁ - α := sub_pos.mpr hαβ₁
    have hγ₂ : 0 < 1 - α := by linarith
    have hev_S : ∀ᶠ X : ℕ in atTop, C_S * (X : ℝ) ^ (-(β₁ - α)) ≤ K / 8 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 0 hγ₁).const_mul C_S
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 8))] with X hX
      simp only [pow_zero, one_mul] at hX; exact le_of_lt hX
    have hev_I1 : ∀ᶠ X : ℕ in atTop,
        2400 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(β₁ - α)) ≤ K / 8 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 2 hγ₁).const_mul 2400
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 8))] with X hX
      have heq : (2400 : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(β₁ - α))) =
          2400 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(β₁ - α)) := by ring
      exact le_of_lt (heq ▸ hX)
    have hev_I2 : ∀ᶠ X : ℕ in atTop,
        2400 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(1 - α)) ≤ K / 8 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 2 hγ₂).const_mul 2400
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 8))] with X hX
      have heq : (2400 : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(1 - α))) =
          2400 * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (-(1 - α)) := by ring
      exact le_of_lt (heq ▸ hX)
    filter_upwards [eventually_ge_atTop (max 16 X₀_2), hev_S, hev_I1, hev_I2] with
      X hX_ge hS_X hI1_X hI2_X
    have hX16 : 16 ≤ X := le_trans (le_max_left 16 X₀_2) hX_ge
    have hX02 : X₀_2 ≤ X := le_trans (le_max_right 16 X₀_2) hX_ge
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    set L : ℝ := Real.log (4 * (X : ℝ))
    have hL_ge2 : 2 ≤ L := two_le_log_four_mul_sm hX16
    rw [Real.norm_of_nonneg (by positivity)]
    set J := Nat.log 2 (3 * X)
    let f_II : ℕ → ℝ := fun a =>
      ((ArithmeticFunction.vonMangoldt - _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt 1) a)
    let g_II : ℕ → ℝ := fun b =>
      (((1 : ArithmeticFunction ℝ) -
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) 1) b)
    let I_II : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (1 < ·)
    let Act₂ : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter fun p =>
        1 < 2 * 2 ^ p.1 ∧ 1 < 2 * 2 ^ p.2 ∧ X < 4 * 2 ^ p.1 * 2 ^ p.2 ∧ 2 ^ p.1 * 2 ^ p.2 < 3 * X
    let box2_val : (ℕ × ℕ) → ℝ → ℂ := fun p ω =>
      ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
        ((f_II m₁ * g_II m₂ : ℝ) : ℂ) *
          ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((m₁ * m₂ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
    have hcard_Act₂ : (Act₂.card : ℝ) ≤ 9 * L ^ 2 := by
      have hc : (Act₂.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) ^ 2 := by
        have h1 : Act₂.card ≤ (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product] at h1
        have hr : (Act₂.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) := by
          exact_mod_cast h1
        linarith [show ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) =
          ((Finset.Icc 0 J).card : ℝ) ^ 2 by ring]
      refine hc.trans ?_
      calc ((Finset.Icc 0 J).card : ℝ) ^ 2 ≤ (3 * L) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (card_Icc_zero_log2_threeX_le hX16) 2
        _ = 9 * L ^ 2 := by ring
    -- Every `ω ∈ S_sh X` forces some `p ∈ Act₂` to have `‖box2_val p ω‖ ≥ c_box2 * X^{1 - 2σ - α} / L^2`:
    have hcov_Act₂ : S_sh X ⊆ Act₂.biUnion (fun p =>
        (S_sh X).filter (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)) := by
      intro ω hω
      obtain ⟨hω_lo, hω_hi⟩ := hshell X ω hω
      have hω_pos : 0 < |ω| := lt_trans (Real.rpow_pos_of_pos hX_pos _) hω_lo
      have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
      set s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      have hdec := smoothedDyadic_vaughan_box_decomp hX16 (le_rfl : 1 ≤ 1) (by omega : 1 < X) 0 s
      rw [if_pos rfl, sub_zero] at hdec
      -- `3 * |ω| * 1 ≤ 3 * X ≤ 4 * π * X`:
      have hnyq1 : 3 * |ω| * ((1 : ℕ) : ℝ) ≤ 4 * Real.pi * (X : ℝ) := by
        have h1 : |ω| ≤ (X : ℝ) :=
          hω_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX_ge1 hβ₂1).trans_eq (Real.rpow_one _))
        have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
        push_cast; nlinarith only [h1, hpi3, hX_pos]
      have hb_I := norm_smoothedLogMoebius_le hσ0 hσ1 hX16 (le_rfl : 1 ≤ 1) (by omega) hω_ne hnyq1
      have hb_S := hsm_bd (by omega : 1 ≤ X) hω_ne
      have hS_small : ‖smoothedDyadicSmoothMode s X‖ ≤ (K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have h1 : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤ (X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          have hdiv : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤ (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ β₁ :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX_pos _) hω_lo.le
          refine hdiv.trans_eq ?_
          rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
        calc ‖smoothedDyadicSmoothMode s X‖
            ≤ C_S * ((X : ℝ) ^ (1 - 2 * σ) / |ω|) := by rw [mul_div_assoc] at hb_S; exact hb_S
          _ ≤ C_S * ((X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul_of_nonneg_left h1 hCS_pos.le
          _ = (C_S * (X : ℝ) ^ (-(β₁ - α))) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ (K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hS_X (by positivity)
      have hI_small :
          ‖∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) 1) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have h1 : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤ (X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          have hdiv : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤ (X : ℝ) ^ (1 - 2 * σ) / (X : ℝ) ^ β₁ :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX_pos _) hω_lo.le
          refine hdiv.trans_eq ?_
          rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
        have h2 : ((1 : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)) =
            (X : ℝ) ^ (-(1 - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
          push_cast; rw [one_mul, ← Real.rpow_add hX_pos]; congr 1; ring
        refine hb_I.trans ?_
        calc 2400 * L ^ 2 * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + ((1 : ℕ) : ℝ) * (X : ℝ) ^ (-(2 * σ)))
            ≤ 2400 * L ^ 2 *
                ((X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) +
                  (X : ℝ) ^ (-(1 - α)) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul_of_nonneg_left (by rw [h2]; linarith only [h1]) (by positivity)
          _ = (2400 * L ^ 2 * (X : ℝ) ^ (-(β₁ - α)) + 2400 * L ^ 2 * (X : ℝ) ^ (-(1 - α))) *
                (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ (K / 8 + K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right (add_le_add hI1_X hI2_X) (by positivity)
          _ = (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
      -- Consequently `‖∑ p ∈ Act₂, box2_val p ω‖ ≥ (K / 2) * X^{1 - 2σ - α}`:
      by_contra hnone
      have hall_lt : ∀ p ∈ Act₂, ‖box2_val p ω‖ < c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 := by
        intro p hp
        by_contra hge
        exact hnone (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hω, not_lt.mp hge⟩⟩)
      have hsum_le :
          ‖∑ p ∈ Act₂, box2_val p ω‖ ≤ (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        calc ‖∑ p ∈ Act₂, box2_val p ω‖
            ≤ ∑ p ∈ Act₂, ‖box2_val p ω‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ Act₂, (c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) :=
              Finset.sum_le_sum fun p hp => (hall_lt p hp).le
          _ = (Act₂.card : ℝ) * (c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 * L ^ 2) * ((K / 36) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_Act₂ (by dsimp only [c_box2]; positivity)
          _ = (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
              have hL_ne : L ^ 2 ≠ 0 := by positivity
              rw [show (9 * L ^ 2) * ((K / 36) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) =
                ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) * (L ^ 2 / L ^ 2) by ring,
                div_self hL_ne, mul_one]
      have htypeII_half : (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖∑ p ∈ Act₂, box2_val p ω‖ := by
        have hbig_ω := hbig X hX16 ω hω
        have hsub_eq :
            smoothedDyadicVonMangoldtMode s X - smoothedDyadicSmoothMode s X =
              (∑ n ∈ Finset.Icc X (3 * X),
                (((ArithmeticFunction.log *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) 1) n : ℝ) : ℂ) *
                  ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
              (∑ p ∈ Act₂, box2_val p ω) - smoothedDyadicSmoothMode s X := by
          rw [hdec]; congr 1; congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · exact Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub_eq] at hbig_ω
        have ht1 := norm_sub_le
          ((∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) 1) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
            (∑ p ∈ Act₂, box2_val p ω))
          (smoothedDyadicSmoothMode s X)
        have ht2 := norm_add_le
          (∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) 1) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s))
          (∑ p ∈ Act₂, box2_val p ω)
        have hlin : K * (X : ℝ) ^ (1 - 2 * σ - α) -
            (K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) -
            (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) =
            (5 * K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
        have hhalf_le : (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
            (5 * K / 8) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
        linarith only [hbig_ω, ht1, ht2, hS_small, hI_small, hlin, hhalf_le]
      have hpos_X : 0 < (X : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_pos_of_pos hX_pos _
      have hgt : (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) < (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) :=
        mul_lt_mul_of_pos_right (by linarith) hpos_X
      linarith only [htypeII_half, hsum_le, hgt]
    -- Apply `card_smoothedBox2_largeValues_le` to every `p ∈ Act₂`:
    have hper_box2 : ∀ p ∈ Act₂,
        (((S_sh X).filter (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ) ≤
        12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
      intro p hp
      obtain ⟨hp_icc, _, _, hlo_p, hhi_p⟩ := Finset.mem_filter.mp hp
      obtain ⟨hj_icc, hk_icc⟩ := Finset.mem_product.mp hp_icc
      have hM₁1 : 1 ≤ 2 ^ p.1 := Nat.one_le_pow p.1 2 zero_lt_two
      have hM₂1 : 1 ≤ 2 ^ p.2 := Nat.one_le_pow p.2 2 zero_lt_two
      have hM₁3X : 2 ^ p.1 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hj_icc).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hM₂3X : 2 ^ p.2 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hk_icc).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hmin_le : min (1 / 2 : ℝ) (1 - β₂) - η₀ / 8 ≤ 0 := by
        have hm : min (1 / 2 : ℝ) (1 - β₂) ≤ 1 - β₂ := min_le_right _ _
        dsimp only [ε₁] at htop_shell; linarith
      have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by have : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16; linarith)
      have hν₁_ge : min (1 / 2 : ℝ) (1 - β₂) - η₀ / 8 ≤ Real.log ((2 ^ p.1 : ℕ) : ℝ) / Real.log (X : ℝ) :=
        hmin_le.trans (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₁1)) hlogX_pos.le)
      have hν₂_ge : min (1 / 2 : ℝ) (1 - β₂) - η₀ / 8 ≤ Real.log ((2 ^ p.2 : ℕ) : ℝ) / Real.log (X : ℝ) :=
        hmin_le.trans (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM₂1)) hlogX_pos.le)
      have hI₁_sub : I_II p.1 ⊆ Finset.Ico (2 ^ p.1) (2 * 2 ^ p.1) := Finset.filter_subset _ _
      have hI₂_sub : I_II p.2 ⊆ Finset.Ico (2 ^ p.2) (2 * 2 ^ p.2) := Finset.filter_subset _ _
      obtain ⟨_, ⟨hf₁_l1, hf₁_l2⟩, _, _, _⟩ :=
        factor_moments_on_dyadic_box (V := 1) hX16 hM₁1 hM₁3X hI₁_sub
      obtain ⟨_, _, _, _, ⟨hf₂_l1, hf₂_l2⟩⟩ :=
        factor_moments_on_dyadic_box (V := 1) hX16 hM₂1 hM₂3X hI₂_sub
      exact hcard2 hX02 hM₁1 hM₂1 hM₁3X hM₂3X hlo_p hhi_p hν₁_ge hν₂_ge hI₁_sub hI₂_sub
        hf₁_l1 hf₂_l1 hf₁_l2 hf₂_l2 _
        (fun x hx y hy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
        (fun ω hω => (hshell X ω (Finset.mem_filter.mp hω).1).2)
        (fun ω hω => (Finset.mem_filter.mp hω).2)
    have hcard_sh :
        ((S_sh X).card : ℝ) ≤ 9 * 12582912 * L ^ 9 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
      have hnat := (Finset.card_le_card hcov_Act₂).trans Finset.card_biUnion_le
      have hr : ((S_sh X).card : ℝ) ≤
          ∑ p ∈ Act₂, (((S_sh X).filter
            (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ) := by
        exact_mod_cast hnat
      calc ((S_sh X).card : ℝ)
          ≤ ∑ _p ∈ Act₂, (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) :=
            hr.trans (Finset.sum_le_sum hper_box2)
        _ = (Act₂.card : ℝ) * (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * L ^ 2) * (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) :=
            mul_le_mul_of_nonneg_right hcard_Act₂ (by positivity)
        _ = 9 * 12582912 * L ^ 9 * (X : ℝ) ^ (β₂ - η₀ / 2) := by ring
    calc ((S_sh X).card : ℝ) / (X : ℝ) ^ β₁
        ≤ (9 * 12582912 * L ^ 9 * (X : ℝ) ^ (β₂ - η₀ / 2)) / (X : ℝ) ^ β₁ :=
          div_le_div_of_nonneg_right hcard_sh (by positivity)
      _ = 9 * 12582912 * L ^ 9 * (X : ℝ) ^ ((β₂ - β₁) - η₀ / 2) := by
          rw [mul_div_assoc, ← Real.rpow_sub hX_pos]; congr 2; ring
      _ ≤ C_top * (L ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8))) := by
          have hexp : (X : ℝ) ^ ((β₂ - β₁) - η₀ / 2) ≤ (X : ℝ) ^ (-(3 * η₀ / 8)) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [η₀] at hwidth ⊢; linarith)
          have hL_pow : L ^ 9 ≤ L ^ 11 := by
            have : 0 ≤ L ^ 9 := by positivity
            nlinarith only [hL_ge2, this]
          have hC_le : (9 * 12582912 : ℝ) ≤ C_top := by dsimp only [C_top]; linarith
          calc 9 * 12582912 * L ^ 9 * (X : ℝ) ^ ((β₂ - β₁) - η₀ / 2)
              ≤ C_top * L ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8)) :=
                mul_le_mul (mul_le_mul hC_le hL_pow (by positivity) (by dsimp only [C_top]; positivity))
                  hexp (by positivity) (by dsimp only [C_top]; positivity)
            _ = C_top * (L ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8))) := by ring
  · -- Case B (`ε₁ < 1 - β₂`): set `v = min(1 / 2, 1 - β₂) - ε₁ > 0` and `b = 1 - β₂ - ε₁ > 0`.
    have h1β_gt : ε₁ < 1 - β₂ := not_le.mp htop_shell
    set v : ℝ := min (1 / 2) (1 - β₂) - ε₁
    set b : ℝ := 1 - β₂ - ε₁
    have hv_pos : 0 < v := by
      have hm : ε₁ < min (1 / 2) (1 - β₂) := lt_min (by
        have : η₀ ≤ 1 / 3 := by
          dsimp only [η₀, simplexDominanceGap]
          have h1 := min_le_left (1 - 2 * α) (min (1 / 2 + β₂ - 2 * α) (2 * (β₂ - α)))
          linarith
        dsimp only [ε₁]; linarith) h1β_gt
      dsimp only [v]; linarith
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hv_le_b : v ≤ b := by
      dsimp only [v, b]; linarith [min_le_right (1 / 2 : ℝ) (1 - β₂)]
    have hv_lt_half : v < 1 / 2 := by
      dsimp only [v]; linarith [min_le_left (1 / 2 : ℝ) (1 - β₂)]
    have hγ₁ : 0 < β₁ - α := sub_pos.mpr hαβ₁
    have hγ_b : 0 < β₂ + ε₁ - α := by linarith
    -- Asymptotic thresholds for Case B:
    have hev_nyq : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (-ε₁) ≤ 1 / 2 := by
      filter_upwards [(tendsto_polylog_mul_rpow_neg_zero 0 hε₁_pos).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX
      simp only [pow_zero, one_mul] at hX; exact le_of_lt hX
    have hev_vb_ge2 : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (-v) ≤ 1 / 2 := by
      filter_upwards [(tendsto_polylog_mul_rpow_neg_zero 0 hv_pos).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with X hX
      simp only [pow_zero, one_mul] at hX; exact le_of_lt hX
    have hev_log8 : ∀ᶠ X : ℕ in atTop, (8 : ℝ) * (X : ℝ) ^ (-ε₁) ≤ 1 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 0 hε₁_pos).const_mul 8
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds zero_lt_one)] with X hX
      simp only [pow_zero, one_mul] at hX; exact le_of_lt hX
    have hev_S : ∀ᶠ X : ℕ in atTop, C_S * (X : ℝ) ^ (-(β₁ - α)) ≤ K / 12 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 0 hγ₁).const_mul C_S
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 12))] with X hX
      simp only [pow_zero, one_mul] at hX; exact le_of_lt hX
    have hev_K1 : ∀ᶠ X : ℕ in atTop,
        5100 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₁ - α)) ≤ K / 12 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 3 hγ₁).const_mul 5100
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 12))] with X hX
      have heq : (5100 : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₁ - α))) =
          5100 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₁ - α)) := by ring
      exact le_of_lt (heq ▸ hX)
    have hev_K2 : ∀ᶠ X : ℕ in atTop,
        5100 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₂ + ε₁ - α)) ≤ K / 12 := by
      have h1 := (tendsto_polylog_mul_rpow_neg_zero 3 hγ_b).const_mul 5100
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (Iio_mem_nhds (by positivity : 0 < K / 12))] with X hX
      have heq : (5100 : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₂ + ε₁ - α))) =
          5100 * (Real.log (4 * (X : ℝ))) ^ 3 * (X : ℝ) ^ (-(β₂ + ε₁ - α)) := by ring
      exact le_of_lt (heq ▸ hX)
    filter_upwards [eventually_ge_atTop (max 16 (max X₀_2 X₀_3)),
      hev_nyq, hev_vb_ge2, hev_log8, hev_S, hev_K1, hev_K2] with
      X hX_ge hnyq_X hvb_X hlog8_X hS_X hK1_X hK2_X
    have hX16 : 16 ≤ X := le_trans (le_max_left 16 _) hX_ge
    have hX02 : X₀_2 ≤ X := le_trans (le_max_left X₀_2 X₀_3) (le_trans (le_max_right 16 _) hX_ge)
    have hX03 : X₀_3 ≤ X := le_trans (le_max_right X₀_2 X₀_3) (le_trans (le_max_right 16 _) hX_ge)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by have : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16; linarith)
    set L : ℝ := Real.log (4 * (X : ℝ))
    have hL_ge2 : 2 ≤ L := two_le_log_four_mul_sm hX16
    rw [Real.norm_of_nonneg (by positivity)]
    set V_X : ℕ := max 1 ⌊(X : ℝ) ^ v⌋₊
    set B_X : ℕ := max 1 ⌊(X : ℝ) ^ b⌋₊
    have hXv_ge2 : 2 ≤ (X : ℝ) ^ v := by
      have hm := mul_le_mul_of_nonneg_right hvb_X (Real.rpow_nonneg hX_pos.le v)
      rw [← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero] at hm
      linarith
    have hXb_ge2 : 2 ≤ (X : ℝ) ^ b :=
      hXv_ge2.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 hv_le_b)
    have hVX_eq_fl : V_X = ⌊(X : ℝ) ^ v⌋₊ := max_eq_right (Nat.le_floor (by linarith))
    have hBX_eq_fl : B_X = ⌊(X : ℝ) ^ b⌋₊ := max_eq_right (Nat.le_floor (by linarith))
    have hVX1 : 1 ≤ V_X := le_max_left 1 _
    have hVX_le_r : (V_X : ℝ) ≤ (X : ℝ) ^ v := by rw [hVX_eq_fl]; exact Nat.floor_le (by positivity)
    have hBX_le_r : (B_X : ℝ) ≤ (X : ℝ) ^ b := by rw [hBX_eq_fl]; exact Nat.floor_le (by positivity)
    have hVX_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ v ≤ (V_X : ℝ) := by
      have hlt : (X : ℝ) ^ v < (V_X : ℝ) + 1 := by rw [hVX_eq_fl]; exact Nat.lt_floor_add_one _
      linarith
    have hBX_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ b ≤ (B_X : ℝ) := by
      have hlt : (X : ℝ) ^ b < (B_X : ℝ) + 1 := by rw [hBX_eq_fl]; exact Nat.lt_floor_add_one _
      linarith
    have hBX_lt_X : B_X < X := by
      have hXb_le_half : (X : ℝ) ^ b ≤ (1 / 2 : ℝ) * (X : ℝ) := by
        have h1 : b ≤ 1 - ε₁ := by dsimp only [b]; linarith [lt_trans hα0 hαβ₂]
        calc (X : ℝ) ^ b ≤ (X : ℝ) ^ (1 - ε₁) := Real.rpow_le_rpow_of_exponent_le hX_ge1 h1
          _ = (X : ℝ) ^ (-ε₁) * (X : ℝ) := by
              rw [show 1 - ε₁ = -ε₁ + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
          _ ≤ (1 / 2 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hnyq_X hX_pos.le
      have hr : (B_X : ℝ) < (X : ℝ) := by linarith
      exact_mod_cast hr
    have hVX_lt_X : V_X < X :=
      lt_of_le_of_lt (by
        rw [hVX_eq_fl, hBX_eq_fl]
        exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 hv_le_b)) hBX_lt_X
    have hlog8_eps : Real.log 8 / Real.log (X : ℝ) ≤ ε₁ := by
      have h8_le : (8 : ℝ) ≤ (X : ℝ) ^ ε₁ := by
        have hm := mul_le_mul_of_nonneg_right hlog8_X (Real.rpow_nonneg hX_pos.le ε₁)
        rw [mul_assoc, ← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hm
        exact hm
      have hl := Real.log_le_log (by norm_num) h8_le
      rw [Real.log_rpow hX_pos] at hl
      exact (div_le_iff₀ hlogX_pos).mpr (by linarith)
    set J := Nat.log 2 (3 * X)
    let f_II : ℕ → ℝ := fun a =>
      ((ArithmeticFunction.vonMangoldt - _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt V_X) a)
    let g_II : ℕ → ℝ := fun d =>
      (((1 : ArithmeticFunction ℝ) -
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) d)
    let I_II : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (V_X < ·)
    let I_V : ℕ → Finset ℕ := fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ V_X)
    let Act₂ : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter fun p =>
        V_X < 2 * 2 ^ p.1 ∧ V_X < 2 * 2 ^ p.2 ∧ X < 4 * 2 ^ p.1 * 2 ^ p.2 ∧ 2 ^ p.1 * 2 ^ p.2 < 3 * X
    let Small₃ : Finset (ℕ × ℕ) :=
      (Finset.Icc 0 J ×ˢ Finset.Icc 0 J).filter fun p =>
        2 ^ p.1 ≤ V_X ∧ 2 ^ p.2 ≤ V_X ∧ 4 * 2 ^ p.1 * 2 ^ p.2 ≤ B_X
    let Act₃ : Finset ((ℕ × ℕ) × ℕ) :=
      ((Finset.Icc 0 J ×ˢ Finset.Icc 0 J) ×ˢ Finset.Icc 0 J).filter fun q =>
        2 ^ q.1.1 ≤ V_X ∧ 2 ^ q.1.2 ≤ V_X ∧ B_X < 4 * 2 ^ q.1.1 * 2 ^ q.1.2 ∧
          X < 8 * 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 ∧ 2 ^ q.1.1 * 2 ^ q.1.2 * 2 ^ q.2 < 3 * X
    let box2_val : (ℕ × ℕ) → ℝ → ℂ := fun p ω =>
      ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
        ((f_II m₁ * g_II m₂ : ℝ) : ℂ) *
          ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((m₁ * m₂ : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
    let box3_val : ((ℕ × ℕ) × ℕ) → ℝ → ℂ := fun q ω =>
      ∑ a ∈ I_V q.1.1, ∑ d ∈ I_V q.1.2, ∑ m ∈ Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2),
        ((ArithmeticFunction.vonMangoldt a *
            _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d *
            (1 : ℝ) : ℝ) : ℂ) *
          ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          ((a * d * m : ℕ) : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I))
    have hcard_J : ((Finset.Icc 0 J).card : ℝ) ≤ 3 * L := card_Icc_zero_log2_threeX_le hX16
    have hcard_Act₂ : (Act₂.card : ℝ) ≤ 9 * L ^ 2 := by
      have h1 : (Act₂.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) ^ 2 := by
        have hc := Finset.card_le_card (Finset.filter_subset _ _ : Act₂ ⊆ Finset.Icc 0 J ×ˢ Finset.Icc 0 J)
        rw [Finset.card_product] at hc
        have hr : (Act₂.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) := by exact_mod_cast hc
        linarith [show ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) = ((Finset.Icc 0 J).card : ℝ) ^ 2 by ring]
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_J 2).trans_eq (by ring))
    have hcard_Small₃ : (Small₃.card : ℝ) ≤ 9 * L ^ 2 := by
      have h1 : (Small₃.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) ^ 2 := by
        have hc := Finset.card_le_card (Finset.filter_subset _ _ : Small₃ ⊆ Finset.Icc 0 J ×ˢ Finset.Icc 0 J)
        rw [Finset.card_product] at hc
        have hr : (Small₃.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) := by exact_mod_cast hc
        linarith [show ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) = ((Finset.Icc 0 J).card : ℝ) ^ 2 by ring]
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_J 2).trans_eq (by ring))
    have hcard_Act₃ : (Act₃.card : ℝ) ≤ 27 * L ^ 3 := by
      have h1 : (Act₃.card : ℝ) ≤ ((Finset.Icc 0 J).card : ℝ) ^ 3 := by
        have hc := Finset.card_le_card (Finset.filter_subset _ _ :
          Act₃ ⊆ (Finset.Icc 0 J ×ˢ Finset.Icc 0 J) ×ˢ Finset.Icc 0 J)
        rw [Finset.card_product, Finset.card_product] at hc
        have hr : (Act₃.card : ℝ) ≤
            ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) := by
          exact_mod_cast hc
        linarith [show ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) * ((Finset.Icc 0 J).card : ℝ) =
          ((Finset.Icc 0 J).card : ℝ) ^ 3 by ring]
      exact h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_J 3).trans_eq (by ring))
    -- Every `ω ∈ S_sh X` forces either an `Act₂` box `≥ c_box2 * X^{1 - 2σ - α} / L^2`
    -- or an `Act₃` box `≥ c_box3 * X^{1 - 2σ - α} / L^3`:
    let W_union : Finset ℝ :=
      (Act₂.biUnion fun p =>
        (S_sh X).filter (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)) ∪
      (Act₃.biUnion fun q =>
        (S_sh X).filter (fun ω => c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖))
    have hcov_all : S_sh X ⊆ W_union := by
      intro ω hω
      obtain ⟨hω_lo, hω_hi⟩ := hshell X ω hω
      have hω_pos : 0 < |ω| := lt_trans (Real.rpow_pos_of_pos hX_pos _) hω_lo
      have hω_ne : ω ≠ 0 := abs_pos.mp hω_pos
      set s : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
      have hdec := smoothedDyadic_vaughan_box_decomp hX16 hVX1 hVX_lt_X B_X s
      -- Nyquist for `B_X` (and `V_X ≤ B_X`): `3 * |ω| * B_X ≤ 3 * X^{β₂ + b} = 3 * X^{1 - ε₁} ≤ (3/2) * X ≤ 4π * X`:
      have hnyq_B : 3 * |ω| * (B_X : ℝ) ≤ 4 * Real.pi * (X : ℝ) := by
        have h1 : |ω| * (B_X : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) := by
          calc |ω| * (B_X : ℝ) ≤ (X : ℝ) ^ β₂ * (X : ℝ) ^ b :=
                mul_le_mul hω_hi hBX_le_r (Nat.cast_nonneg _) (by positivity)
            _ = (X : ℝ) ^ (-ε₁) * (X : ℝ) := by
                rw [← Real.rpow_add hX_pos, show β₂ + b = -ε₁ + 1 by dsimp only [b]; ring,
                  Real.rpow_add hX_pos, Real.rpow_one]
            _ ≤ (1 / 2 : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hnyq_X hX_pos.le
        have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
        nlinarith only [h1, hpi3, hX_pos]
      have hVX_le_BX : (V_X : ℝ) ≤ (B_X : ℝ) := by
        have hnat : V_X ≤ B_X := by
          rw [hVX_eq_fl, hBX_eq_fl]
          exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1 hv_le_b)
        exact_mod_cast hnat
      have hnyq_V : 3 * |ω| * (V_X : ℝ) ≤ 4 * Real.pi * (X : ℝ) :=
        (mul_le_mul_of_nonneg_left hVX_le_BX (by positivity)).trans hnyq_B
      -- Bound `S_sm`, `logMoebius`, and `Small₃`:
      have hdiv_ω : (X : ℝ) ^ (1 - 2 * σ) / |ω| ≤ (X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hX_pos _) hω_lo.le).trans_eq ?_
        rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
      have hB_pow : (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)) ≤
          (X : ℝ) ^ (-(β₂ + ε₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        calc (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))
            ≤ (X : ℝ) ^ b * (X : ℝ) ^ (-(2 * σ)) :=
              mul_le_mul_of_nonneg_right hBX_le_r (by positivity)
          _ = (X : ℝ) ^ (-(β₂ + ε₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; dsimp only [b]; ring
      have hS_small : ‖smoothedDyadicSmoothMode s X‖ ≤ (K / 12) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have hb := hsm_bd (by omega : 1 ≤ X) hω_ne
        rw [mul_div_assoc] at hb
        calc ‖smoothedDyadicSmoothMode s X‖
            ≤ C_S * ((X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              hb.trans (mul_le_mul_of_nonneg_left hdiv_ω hCS_pos.le)
          _ = (C_S * (X : ℝ) ^ (-(β₁ - α))) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ (K / 12) * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hS_X (by positivity)
      have hI_plus_Small_le :
          ‖∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ +
          ‖if V_X = 1 then (0 : ℂ)
           else ∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
              (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((a * d * m : ℕ) : ℂ) ^ (-s))‖ ≤
          (K / 6) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have hbI := norm_smoothedLogMoebius_le hσ0 hσ1 hX16 hVX1 hVX_lt_X.le hω_ne hnyq_V
        have hbI' :
            ‖∑ n ∈ Finset.Icc X (3 * X),
              (((ArithmeticFunction.log *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
                ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
            2400 * L ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
          refine hbI.trans ?_
          have hL23 : L ^ 2 ≤ L ^ 3 := by
            have : 0 ≤ L ^ 2 := by positivity
            nlinarith only [hL_ge2, this]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hL23 (by norm_num))
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hVX_le_BX (by positivity)))
            (by positivity) (by positivity)
        have hbSmall :
            ‖if V_X = 1 then (0 : ℂ)
             else ∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
              ((ArithmeticFunction.vonMangoldt a *
                  _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                  ((a * d * m : ℕ) : ℂ) ^ (-s))‖ ≤
            2700 * L ^ 3 * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
          by_cases hV1_eq : V_X = 1
          · rw [if_pos hV1_eq, norm_zero]; positivity
          · rw [if_neg hV1_eq]
            have hper_p : ∀ p ∈ Small₃,
                ‖∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
                  ((ArithmeticFunction.vonMangoldt a *
                      _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                    (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                      ((a * d * m : ℕ) : ℂ) ^ (-s))‖ ≤
                300 * L * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
              intro p hp
              obtain ⟨_, _, _, h4p_B⟩ := Finset.mem_filter.mp hp
              have hrew :
                  (∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
                    ((ArithmeticFunction.vonMangoldt a *
                        _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                      (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                        ((a * d * m : ℕ) : ℂ) ^ (-s))) =
                  ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
                    ((ArithmeticFunction.vonMangoldt a *
                        _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                      ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                      ((a * d * m : ℕ) : ℂ) ^ (-s) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
              rw [hrew]
              exact norm_smoothedSmallBox3_le hσ0 hσ1 hX16
                (Nat.one_le_pow p.1 2 zero_lt_two) (Nat.one_le_pow p.2 2 zero_lt_two)
                h4p_B hBX_lt_X.le (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                hω_ne hnyq_B
            calc ‖∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
                    ((ArithmeticFunction.vonMangoldt a *
                        _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                      (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                        ((a * d * m : ℕ) : ℂ) ^ (-s))‖
                ≤ ∑ p ∈ Small₃,
                    (300 * L * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)))) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum hper_p)
              _ = (Small₃.card : ℝ) *
                    (300 * L * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (9 * L ^ 2) *
                    (300 * L * ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ)))) :=
                  mul_le_mul_of_nonneg_right hcard_Small₃ (by positivity)
              _ = 2700 * L ^ 3 *
                    ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by ring
        calc ‖∑ n ∈ Finset.Icc X (3 * X),
                (((ArithmeticFunction.log *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
                  ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ +
              ‖if V_X = 1 then (0 : ℂ)
               else ∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
                ((ArithmeticFunction.vonMangoldt a *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
                  (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                    ((a * d * m : ℕ) : ℂ) ^ (-s))‖
            ≤ 5100 * L ^ 3 *
                ((X : ℝ) ^ (1 - 2 * σ) / |ω| + (B_X : ℝ) * (X : ℝ) ^ (-(2 * σ))) := by
              linarith only [hbI', hbSmall]
          _ ≤ 5100 * L ^ 3 *
                ((X : ℝ) ^ (-(β₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α) +
                  (X : ℝ) ^ (-(β₂ + ε₁ - α)) * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul_of_nonneg_left (add_le_add hdiv_ω hB_pow) (by positivity)
          _ = (5100 * L ^ 3 * (X : ℝ) ^ (-(β₁ - α)) +
                5100 * L ^ 3 * (X : ℝ) ^ (-(β₂ + ε₁ - α))) *
                (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ (K / 12 + K / 12) * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right (add_le_add hK1_X hK2_X) (by positivity)
          _ = (K / 6) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
      -- Hence `‖∑_{p ∈ Act₂} box2_val p ω‖ + ‖if V_X = 1 then 0 else ∑_{q ∈ Act₃} box3_val q ω‖ ≥ (3 K / 4) X^{1 - 2σ - α}`:
      have hact_big :
          (3 * K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
            ‖∑ p ∈ Act₂, box2_val p ω‖ +
              ‖if V_X = 1 then (0 : ℂ) else ∑ q ∈ Act₃, box3_val q ω‖ := by
        have hbig_ω := hbig X hX16 ω hω
        let S_I : ℂ :=
          ∑ n ∈ Finset.Icc X (3 * X),
            (((ArithmeticFunction.log *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s)
        let S_sm3 : ℂ :=
          if V_X = 1 then (0 : ℂ)
          else ∑ p ∈ Small₃, ∑ a ∈ I_V p.1, ∑ d ∈ I_V p.2, ∑ m ∈ Finset.Icc 1 (3 * X),
            ((ArithmeticFunction.vonMangoldt a *
                _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d : ℝ) : ℂ) *
              (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                ((a * d * m : ℕ) : ℂ) ^ (-s))
        let S_act3 : ℂ :=
          if V_X = 1 then (0 : ℂ) else ∑ q ∈ Act₃, box3_val q ω
        have hsub_eq :
            smoothedDyadicVonMangoldtMode s X - smoothedDyadicSmoothMode s X =
              ((S_I - S_sm3) + ((∑ p ∈ Act₂, box2_val p ω) - S_act3)) -
                smoothedDyadicSmoothMode s X := by
          rw [hdec]
          dsimp only [S_I, S_sm3, S_act3, box2_val, box3_val]
          have h1 :
              (∑ n ∈ Finset.Icc X (3 * X),
                (((ArithmeticFunction.log *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
                  (((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s))) =
              ∑ n ∈ Finset.Icc X (3 * X),
                (((ArithmeticFunction.log *
                    _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X) n : ℝ) : ℂ) *
                  ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ (-s) :=
            Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
          have h2 :
              (∑ p ∈ Act₂, ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
                ((f_II m₁ * g_II m₂ : ℝ) : ℂ) *
                  (((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                    ((m₁ * m₂ : ℕ) : ℂ) ^ (-s))) =
              ∑ p ∈ Act₂, ∑ m₁ ∈ I_II p.1, ∑ m₂ ∈ I_II p.2,
                ((f_II m₁ * g_II m₂ : ℝ) : ℂ) *
                  ((smoothDyadicWindow (((m₁ * m₂ : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                  ((m₁ * m₂ : ℕ) : ℂ) ^ (-s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
          have h3 :
              (∑ q ∈ Act₃, ∑ a ∈ I_V q.1.1, ∑ d ∈ I_V q.1.2,
                ∑ m ∈ Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2),
                  ((ArithmeticFunction.vonMangoldt a *
                      _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d *
                      (1 : ℝ) : ℝ) : ℂ) *
                    (((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                      ((a * d * m : ℕ) : ℂ) ^ (-s))) =
              ∑ q ∈ Act₃, ∑ a ∈ I_V q.1.1, ∑ d ∈ I_V q.1.2,
                ∑ m ∈ Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2),
                  ((ArithmeticFunction.vonMangoldt a *
                      _root_.RHTower.Sieve.truncAF (ArithmeticFunction.moebius : ArithmeticFunction ℝ) V_X d *
                      (1 : ℝ) : ℝ) : ℂ) *
                    ((smoothDyadicWindow (((a * d * m : ℕ) : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
                    ((a * d * m : ℕ) : ℂ) ^ (-s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
          rw [h1, h2, h3]
          by_cases hV1_eq : V_X = 1
          · simp only [if_pos hV1_eq]; ring
          · simp only [if_neg hV1_eq]; ring
        rw [hsub_eq] at hbig_ω
        have ht1 := norm_sub_le
          ((S_I - S_sm3) + ((∑ p ∈ Act₂, box2_val p ω) - S_act3))
          (smoothedDyadicSmoothMode s X)
        have ht2 := norm_add_le (S_I - S_sm3) ((∑ p ∈ Act₂, box2_val p ω) - S_act3)
        have ht3 := norm_sub_le S_I S_sm3
        have ht4 := norm_sub_le (∑ p ∈ Act₂, box2_val p ω) S_act3
        have hlin : K * (X : ℝ) ^ (1 - 2 * σ - α) -
            (K / 12) * (X : ℝ) ^ (1 - 2 * σ - α) -
            (K / 6) * (X : ℝ) ^ (1 - 2 * σ - α) =
            (3 * K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
        change ‖S_I‖ + ‖S_sm3‖ ≤ (K / 6) * (X : ℝ) ^ (1 - 2 * σ - α) at hI_plus_Small_le
        change (3 * K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖∑ p ∈ Act₂, box2_val p ω‖ + ‖S_act3‖
        linarith only [hbig_ω, ht1, ht2, ht3, ht4, hS_small, hI_plus_Small_le, hlin]
      by_contra hnone
      rw [Finset.mem_union, not_or] at hnone
      have hall2 : ∀ p ∈ Act₂, ‖box2_val p ω‖ < c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 := by
        intro p hp; by_contra hge
        exact hnone.1 (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hω, not_lt.mp hge⟩⟩)
      have hall3 : ∀ q ∈ Act₃, ‖box3_val q ω‖ < c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 := by
        intro q hq; by_contra hge
        exact hnone.2 (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hω, not_lt.mp hge⟩⟩)
      have hsum2_le : ‖∑ p ∈ Act₂, box2_val p ω‖ ≤ (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        calc ‖∑ p ∈ Act₂, box2_val p ω‖
            ≤ ∑ p ∈ Act₂, ‖box2_val p ω‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ Act₂, (c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) :=
              Finset.sum_le_sum fun p hp => (hall2 p hp).le
          _ = (Act₂.card : ℝ) * (c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 * L ^ 2) * ((K / 36) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_Act₂ (by dsimp only [c_box2]; positivity)
          _ = (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
              have hL_ne : L ^ 2 ≠ 0 := by positivity
              rw [show (9 * L ^ 2) * ((K / 36) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2) =
                ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) * (L ^ 2 / L ^ 2) by ring,
                div_self hL_ne, mul_one]
      have hsum3_le :
          ‖if V_X = 1 then (0 : ℂ) else ∑ q ∈ Act₃, box3_val q ω‖ ≤
            (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        by_cases hV1_eq : V_X = 1
        · rw [if_pos hV1_eq, norm_zero]; positivity
        · rw [if_neg hV1_eq]
          calc ‖∑ q ∈ Act₃, box3_val q ω‖
              ≤ ∑ q ∈ Act₃, ‖box3_val q ω‖ := norm_sum_le _ _
            _ ≤ ∑ _q ∈ Act₃, (c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3) :=
                Finset.sum_le_sum fun q hq => (hall3 q hq).le
            _ = (Act₃.card : ℝ) * (c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (27 * L ^ 3) * ((K / 108) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3) :=
                mul_le_mul_of_nonneg_right hcard_Act₃ (by dsimp only [c_box3]; positivity)
            _ = (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
                have hL_ne : L ^ 3 ≠ 0 := by positivity
                rw [show (27 * L ^ 3) * ((K / 108) * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3) =
                  ((K / 4) * (X : ℝ) ^ (1 - 2 * σ - α)) * (L ^ 3 / L ^ 3) by ring,
                  div_self hL_ne, mul_one]
      have hpos_X : 0 < (X : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_pos_of_pos hX_pos _
      have hgt : (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) + (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) <
          (3 * K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
        rw [show (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) + (K / 4) * (X : ℝ) ^ (1 - 2 * σ - α) =
          (K / 2) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
        exact mul_lt_mul_of_pos_right (by linarith) hpos_X
      linarith only [hact_big, hsum2_le, hsum3_le, hgt]
    -- Bound each `Act₂` slice via `hcard2` and each `Act₃` slice via `hcard3`:
    have hper_box2 : ∀ p ∈ Act₂,
        (((S_sh X).filter (fun ω =>
          c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ) ≤
        12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
      intro p hp
      obtain ⟨hp_prod, hV_p1, hV_p2, hlo_p, hhi_p⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1_J, hp2_J⟩ := Finset.mem_product.mp hp_prod
      have hM₁1 : 1 ≤ 2 ^ p.1 := Nat.one_le_pow p.1 2 zero_lt_two
      have hM₂1 : 1 ≤ 2 ^ p.2 := Nat.one_le_pow p.2 2 zero_lt_two
      have hM₁3X : 2 ^ p.1 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hp1_J).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hM₂3X : 2 ^ p.2 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hp2_J).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hν_lower : ∀ M : ℕ, 1 ≤ M → V_X < 2 * M →
          min (1 / 2) (1 - β₂) - η₀ / 8 ≤ Real.log (M : ℝ) / Real.log (X : ℝ) := by
        intro M hM1 hVM
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
        have hVX_2M : (V_X : ℝ) ≤ 2 * (M : ℝ) := by
          have : V_X ≤ 2 * M := hVM.le
          exact_mod_cast this
        have hXv_8M : (X : ℝ) ^ v ≤ 8 * (M : ℝ) := by linarith only [hVX_ge_half, hVX_2M, hM_pos]
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos v) hXv_8M
        rw [Real.log_rpow hX_pos, Real.log_mul (by norm_num) hM_pos.ne'] at hl
        have hdiv : v ≤ Real.log 8 / Real.log (X : ℝ) + Real.log (M : ℝ) / Real.log (X : ℝ) := by
          rw [← add_div, le_div_iff₀ hlogX_pos]; linarith only [hl]
        have hv_def : v - ε₁ = min (1 / 2) (1 - β₂) - η₀ / 8 := by dsimp only [v, ε₁]; ring
        linarith only [hdiv, hlog8_eps, hv_def]
      obtain ⟨_, hII1, _, _, _⟩ :=
        factor_moments_on_dyadic_box (V := V_X) hX16 hM₁1 hM₁3X
          (Finset.filter_subset _ _ : I_II p.1 ⊆ Finset.Ico (2 ^ p.1) (2 * 2 ^ p.1))
      obtain ⟨_, _, _, _, hg2⟩ :=
        factor_moments_on_dyadic_box (V := V_X) hX16 hM₂1 hM₂3X
          (Finset.filter_subset _ _ : I_II p.2 ⊆ Finset.Ico (2 ^ p.2) (2 * 2 ^ p.2))
      exact hcard2 hX02 hM₁1 hM₂1 hM₁3X hM₂3X hlo_p hhi_p
        (hν_lower (2 ^ p.1) hM₁1 hV_p1) (hν_lower (2 ^ p.2) hM₂1 hV_p2)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        hII1.1 hg2.1 hII1.2 hg2.2 _
        (fun x hx y hy hxy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
        (fun ω hω_f => (hshell X ω (Finset.mem_filter.mp hω_f).1).2)
        (fun ω hω_f => (Finset.mem_filter.mp hω_f).2)
    have hper_box3 : ∀ q ∈ Act₃,
        (((S_sh X).filter (fun ω =>
          c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖)).card : ℝ) ≤
        50331648 * L ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4) := by
      intro q hq
      obtain ⟨hq_prod, hq1_V, hq2_V, hB_lt, hlo_q, hhi_q⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp_prod, hq3_J⟩ := Finset.mem_product.mp hq_prod
      obtain ⟨hq1_J, hq2_J⟩ := Finset.mem_product.mp hp_prod
      have hM₁1 : 1 ≤ 2 ^ q.1.1 := Nat.one_le_pow q.1.1 2 zero_lt_two
      have hM₂1 : 1 ≤ 2 ^ q.1.2 := Nat.one_le_pow q.1.2 2 zero_lt_two
      have hM₃1 : 1 ≤ 2 ^ q.2 := Nat.one_le_pow q.2 2 zero_lt_two
      have hM₁3X : 2 ^ q.1.1 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hq1_J).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hM₂3X : 2 ^ q.1.2 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hq2_J).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hM₃3X : 2 ^ q.2 ≤ 3 * X :=
        le_trans (Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hq3_J).2)
          (Nat.pow_log_le_self 2 (by omega))
      have hν_upper : ∀ M : ℕ, 1 ≤ M → M ≤ V_X →
          Real.log (M : ℝ) / Real.log (X : ℝ) ≤ 1 / 2 := by
        intro M hM1 hMV
        have hM_le : (M : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
          le_trans (Nat.cast_le.mpr hMV)
            (hVX_le_r.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 hv_lt_half.le))
        have hl := Real.log_le_log (Nat.cast_pos.mpr hM1) hM_le
        rw [Real.log_rpow hX_pos] at hl
        exact (div_le_iff₀ hlogX_pos).mpr (by linarith only [hl])
      have h12_ge :
          1 - β₂ - η₀ / 8 ≤
            Real.log ((2 ^ q.1.1 : ℕ) : ℝ) / Real.log (X : ℝ) +
              Real.log ((2 ^ q.1.2 : ℕ) : ℝ) / Real.log (X : ℝ) := by
        have hM₁_pos : (0 : ℝ) < ((2 ^ q.1.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hM₁1
        have hM₂_pos : (0 : ℝ) < ((2 ^ q.1.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hM₂1
        have hB_4 : (B_X : ℝ) ≤ 4 * (((2 ^ q.1.1 : ℕ) : ℝ) * ((2 ^ q.1.2 : ℕ) : ℝ)) := by
          have : B_X ≤ 4 * 2 ^ q.1.1 * 2 ^ q.1.2 := hB_lt.le
          have hr : (B_X : ℝ) ≤ ((4 * 2 ^ q.1.1 * 2 ^ q.1.2 : ℕ) : ℝ) := Nat.cast_le.mpr this
          push_cast at hr ⊢; linarith only [hr]
        have hXb_8 : (X : ℝ) ^ b ≤ 8 * (((2 ^ q.1.1 : ℕ) : ℝ) * ((2 ^ q.1.2 : ℕ) : ℝ)) := by
          linarith only [hBX_ge_half, hB_4]
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos b) hXb_8
        rw [Real.log_rpow hX_pos, Real.log_mul (by norm_num) (mul_pos hM₁_pos hM₂_pos).ne',
          Real.log_mul hM₁_pos.ne' hM₂_pos.ne'] at hl
        have hdiv : b ≤ Real.log 8 / Real.log (X : ℝ) +
            (Real.log ((2 ^ q.1.1 : ℕ) : ℝ) / Real.log (X : ℝ) +
              Real.log ((2 ^ q.1.2 : ℕ) : ℝ) / Real.log (X : ℝ)) := by
          rw [← add_div, ← add_div, le_div_iff₀ hlogX_pos]; linarith only [hl]
        have hb_def : b - ε₁ = 1 - β₂ - η₀ / 8 := by dsimp only [b, ε₁]; ring
        linarith only [hdiv, hlog8_eps, hb_def]
      obtain ⟨hvm1, _, _, _, _⟩ :=
        factor_moments_on_dyadic_box (V := V_X) hX16 hM₁1 hM₁3X
          (Finset.filter_subset _ _ : I_V q.1.1 ⊆ Finset.Ico (2 ^ q.1.1) (2 * 2 ^ q.1.1))
      obtain ⟨_, _, hmu2, _, _⟩ :=
        factor_moments_on_dyadic_box (V := V_X) hX16 hM₂1 hM₂3X
          (Finset.filter_subset _ _ : I_V q.1.2 ⊆ Finset.Ico (2 ^ q.1.2) (2 * 2 ^ q.1.2))
      obtain ⟨_, _, _, hone3, _⟩ :=
        factor_moments_on_dyadic_box (V := V_X) hX16 hM₃1 hM₃3X
          (Finset.Subset.refl (Finset.Ico (2 ^ q.2) (2 * 2 ^ q.2)))
      exact hcard3 hX03 hM₁1 hM₂1 hM₃1 hM₁3X hM₂3X hM₃3X hlo_q hhi_q
        (hν_upper (2 ^ q.1.1) hM₁1 hq1_V) (hν_upper (2 ^ q.1.2) hM₂1 hq2_V) h12_ge
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.Subset.refl _)
        hvm1.1 hmu2.1 hone3.1 hvm1.2 hmu2.2 hone3.2 _
        (fun x hx y hy hxy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
        (fun ω hω_f => (hshell X ω (Finset.mem_filter.mp hω_f).1).2)
        (fun ω hω_f => (Finset.mem_filter.mp hω_f).2)
    have hcard_S :
        ((S_sh X).card : ℝ) ≤ C_top * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
      have hc_un : (S_sh X).card ≤
          (Act₂.biUnion fun p =>
            (S_sh X).filter (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card +
          (Act₃.biUnion fun q =>
            (S_sh X).filter (fun ω => c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖)).card :=
        le_trans (Finset.card_le_card hcov_all) (Finset.card_union_le _ _)
      have hc2_nat := Finset.card_biUnion_le (s := Act₂)
        (t := fun p => (S_sh X).filter (fun ω => c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖))
      have hc3_nat := Finset.card_biUnion_le (s := Act₃)
        (t := fun q => (S_sh X).filter (fun ω => c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖))
      have hc_real : ((S_sh X).card : ℝ) ≤
          (∑ p ∈ Act₂, (((S_sh X).filter (fun ω =>
              c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ)) +
          (∑ q ∈ Act₃, (((S_sh X).filter (fun ω =>
              c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖)).card : ℝ)) := by
        exact_mod_cast le_trans hc_un (Nat.add_le_add hc2_nat hc3_nat)
      have hsum2_card :
          (∑ p ∈ Act₂, (((S_sh X).filter (fun ω =>
              c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ)) ≤
            (9 * 12582912) * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
        have hL9_11 : L ^ 9 ≤ L ^ 11 := pow_le_pow_right₀ (by linarith only [hL_ge2]) (by omega)
        calc (∑ p ∈ Act₂, (((S_sh X).filter (fun ω =>
                c_box2 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 2 ≤ ‖box2_val p ω‖)).card : ℝ))
            ≤ ∑ _p ∈ Act₂, (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) :=
              Finset.sum_le_sum hper_box2
          _ = (Act₂.card : ℝ) * (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 * L ^ 2) * (12582912 * L ^ 7 * (X : ℝ) ^ (β₂ - η₀ / 2)) :=
              mul_le_mul_of_nonneg_right hcard_Act₂ (by positivity)
          _ = (9 * 12582912) * L ^ 9 * (X : ℝ) ^ (β₂ - η₀ / 2) := by ring
          _ ≤ (9 * 12582912) * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL9_11 (by norm_num)) (by positivity)
      have hsum3_card :
          (∑ q ∈ Act₃, (((S_sh X).filter (fun ω =>
              c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖)).card : ℝ)) ≤
            (27 * 50331648) * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2) := by
        have hexp_3 : (X : ℝ) ^ (β₂ - 3 * η₀ / 4) ≤ (X : ℝ) ^ (β₂ - η₀ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hη₀_pos])
        calc (∑ q ∈ Act₃, (((S_sh X).filter (fun ω =>
                c_box3 * (X : ℝ) ^ (1 - 2 * σ - α) / L ^ 3 ≤ ‖box3_val q ω‖)).card : ℝ))
            ≤ ∑ _q ∈ Act₃, (50331648 * L ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) :=
              Finset.sum_le_sum hper_box3
          _ = (Act₃.card : ℝ) * (50331648 * L ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (27 * L ^ 3) * (50331648 * L ^ 8 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4)) :=
              mul_le_mul_of_nonneg_right hcard_Act₃ (by positivity)
          _ = (27 * 50331648) * L ^ 11 * (X : ℝ) ^ (β₂ - 3 * η₀ / 4) := by ring
          _ ≤ (27 * 50331648) * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2) :=
              mul_le_mul_of_nonneg_left hexp_3 (by positivity)
      dsimp only [C_top]
      linarith only [hc_real, hsum2_card, hsum3_card]
    have hexp_sh : (X : ℝ) ^ ((β₂ - β₁) - η₀ / 2) ≤ (X : ℝ) ^ (-(3 * η₀ / 8)) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith only [hwidth, hη₀_pos])
    calc ((S_sh X).card : ℝ) / (X : ℝ) ^ β₁
        ≤ (C_top * L ^ 11 * (X : ℝ) ^ (β₂ - η₀ / 2)) / (X : ℝ) ^ β₁ :=
          div_le_div_of_nonneg_right hcard_S (by positivity)
      _ = C_top * L ^ 11 * ((X : ℝ) ^ (β₂ - η₀ / 2) / (X : ℝ) ^ β₁) := by ring
      _ = C_top * L ^ 11 * (X : ℝ) ^ ((β₂ - β₁) - η₀ / 2) := by
          rw [← Real.rpow_sub hX_pos]; congr 2; ring
      _ ≤ C_top * L ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8)) :=
          mul_le_mul_of_nonneg_left hexp_sh (by dsimp only [C_top]; positivity)
      _ = C_top * (L ^ 11 * (X : ℝ) ^ (-(3 * η₀ / 8))) := by ring

private lemma card_oneSeparated_bounded_le
    {B : ℝ} (hB : 0 ≤ B) (F : Finset ℝ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x - y|)
    (hbd : ∀ x ∈ F, |x| ≤ B) :
    (F.card : ℝ) ≤ 2 * B + 2 := by
  classical
  have hinj : Set.InjOn (fun x : ℝ => ⌊x⌋) (F : Set ℝ) := by
    intro x hx y hy hfl
    by_contra hxy
    have h1 : 1 ≤ |x - y| := hsep x hx y hy hxy
    have hx_lo : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hx_hi : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hy_lo : (⌊x⌋ : ℝ) ≤ y := by rw [hfl]; exact Int.floor_le y
    have hy_hi : y < (⌊x⌋ : ℝ) + 1 := by rw [hfl]; exact Int.lt_floor_add_one y
    rw [abs_le] at *
    have : |x - y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have himg : F.image (fun x : ℝ => ⌊x⌋) ⊆ Finset.Icc ⌊-B⌋ ⌊B⌋ := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hbd x hx)
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono hlo, Int.floor_mono hhi⟩
  have hcard_nat : F.card ≤ (Finset.Icc ⌊-B⌋ ⌊B⌋).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  rw [Int.card_Icc] at hcard_nat
  have hle_nn : ⌊-B⌋ ≤ ⌊B⌋ + 1 :=
    le_trans (Int.floor_mono (by linarith : -B ≤ B)) (by omega)
  have hint_nn : 0 ≤ ⌊B⌋ + 1 - ⌊-B⌋ := by omega
  have hcast : (((⌊B⌋ + 1 - ⌊-B⌋).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌊-B⌋ : ℤ) : ℝ) := by
    have : ((⌊B⌋ + 1 - ⌊-B⌋).toNat : ℤ) = ⌊B⌋ + 1 - ⌊-B⌋ := Int.toNat_of_nonneg hint_nn
    exact_mod_cast this
  have hr : (F.card : ℝ) ≤ ((⌊B⌋ + 1 - ⌊-B⌋ : ℤ) : ℝ) := by
    rw [← hcast]; exact_mod_cast hcard_nat
  have hfl_B : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
  have hfl_negB : -B - 1 < (⌊-B⌋ : ℝ) := Int.sub_one_lt_floor (-B)
  push_cast at hr
  linarith only [hr, hfl_B, hfl_negB]

/-- **Optimal linear `α < θ ≤ 1` unconditional `ζ`-free sparse resonance across the entire critical
strip `0 < σ < 1 / 2` and all `0 < α < 1 / 2`:**
for every `0 < σ < 1 / 2`, every `0 < α < 1 / 2`, every `α < θ ≤ 1`, and every `K > 0`, every
sequence of `1`-separated finite sets `S(X) ⊆ [-X^θ, X^θ]` satisfying
`K X^{1 - 2σ - α} ≤ ‖smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X‖`
(`∀ X ≥ 16`, `∀ ω ∈ S(X)`) obeys `|S(X)| / X^θ → 0` unconditionally (breaking the sharp-cutoff
`2α - 1 / 3` threshold down to the optimal linear horizon `α < θ ≤ 1` across `1 / 3 < α < 1 / 2`
as well as `0 < α ≤ 1 / 3`). -/
theorem tendsto_zero_smoothedDyadic_largeValues_optimal_linear
    {σ α θ K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hαθ : α < θ) (hθ1 : θ ≤ 1)
    (hK : 0 < K)
    (S : ℕ → Finset ℝ)
    (hsep : ∀ X : ℕ, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hbd : ∀ X : ℕ, ∀ ω ∈ S X, |ω| ≤ (X : ℝ) ^ θ)
    (hbig : ∀ X : ℕ, 16 ≤ X → ∀ ω ∈ S X,
      K * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (nhds 0) := by
  classical
  set β₀ : ℝ := (α + θ) / 2
  have hαβ₀ : α < β₀ := by dsimp only [β₀]; linarith
  have hβ₀θ : β₀ < θ := by dsimp only [β₀]; linarith
  set η_min : ℝ := simplexDominanceGap α β₀
  have hη_min_pos : 0 < η_min := (simplexDominanceGap_pos hα_half hαβ₀).1
  set R : ℕ := ⌈16 * (θ - β₀) / η_min⌉₊ + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp only [R]; positivity
  let β_pt : ℕ → ℝ := fun r => β₀ + ((r : ℝ) / (R : ℝ)) * (θ - β₀)
  let W₀ : ℕ → Finset ℝ := fun X => (S X).filter (fun ω => |ω| ≤ (X : ℝ) ^ β₀)
  let S_sh : ℕ → ℕ → Finset ℝ := fun r X =>
    (S X).filter (fun ω => (X : ℝ) ^ (β_pt r) < |ω| ∧ |ω| ≤ (X : ℝ) ^ (β_pt (r + 1)))
  -- 1. Low-ordinate cap `|ω| ≤ X^{β₀}` has `|W₀(X)| / X^θ → 0`:
  have hlim_W₀ : Tendsto (fun X : ℕ => ((W₀ X).card : ℝ) / (X : ℝ) ^ θ) atTop (nhds 0) := by
    have h4 : Tendsto (fun X : ℕ => (4 : ℝ) * ((Real.log (4 * (X : ℝ))) ^ 0 * (X : ℝ) ^ (-(θ - β₀))))
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_polylog_mul_rpow_neg_zero 0 (sub_pos.mpr hβ₀θ)).const_mul 4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [pow_zero, one_mul]
    have hcard0 : ((W₀ X).card : ℝ) ≤ 2 * (X : ℝ) ^ β₀ + 2 :=
      card_oneSeparated_bounded_le (by positivity) (W₀ X)
        (fun x hx y hy hxy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
        (fun ω hω => (Finset.mem_filter.mp hω).2)
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ β₀ := Real.one_le_rpow hX_ge1 (by linarith)
    calc ((W₀ X).card : ℝ) / (X : ℝ) ^ θ
        ≤ (4 * (X : ℝ) ^ β₀) / (X : ℝ) ^ θ :=
          div_le_div_of_nonneg_right (by linarith only [hcard0, h1_le]) (by positivity)
      _ = 4 * ((X : ℝ) ^ β₀ / (X : ℝ) ^ θ) := by ring
      _ = 4 * (X : ℝ) ^ (-(θ - β₀)) := by
          rw [← Real.rpow_sub hX_pos]; congr 2; ring
  -- 2. Each shell `r < R` has `|S_sh r X| / X^θ → 0`:
  have hlim_sh : ∀ r ∈ Finset.range R,
      Tendsto (fun X : ℕ => ((S_sh r X).card : ℝ) / (X : ℝ) ^ θ) atTop (nhds 0) := by
    intro r hr
    have hr_lt : r < R := Finset.mem_range.mp hr
    have hr_le : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_lt.le
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_lt
    have hβr_ge : β₀ ≤ β_pt r := by
      dsimp only [β_pt]
      exact le_add_of_nonneg_right (by positivity)
    have hα_βr : α < β_pt r := lt_of_lt_of_le hαβ₀ hβr_ge
    have hβ_mono : β_pt r ≤ β_pt (r + 1) := by
      dsimp only [β_pt]
      have : (r : ℝ) / (R : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (R : ℝ) := by
        rw [div_le_div_iff_of_pos_right hR_pos]; push_cast; linarith
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this (by linarith))
    have hβr1_le_θ : β_pt (r + 1) ≤ θ := by
      dsimp only [β_pt]
      have : ((r + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hr1_le
      calc β₀ + (((r + 1 : ℕ) : ℝ) / (R : ℝ)) * (θ - β₀)
          ≤ β₀ + 1 * (θ - β₀) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right this (by linarith))
        _ = θ := by ring
    have hβr1_le1 : β_pt (r + 1) ≤ 1 := le_trans hβr1_le_θ hθ1
    have hgap_mono : η_min ≤ simplexDominanceGap α (β_pt (r + 1)) := by
      have hβ0_r1 : β₀ ≤ β_pt (r + 1) := le_trans hβr_ge hβ_mono
      dsimp only [η_min, simplexDominanceGap]
      refine mul_le_mul_of_nonneg_left (le_min (min_le_left _ _) (le_min ?_ ?_)) (by norm_num)
      · have h := le_trans (min_le_right (1 - 2 * α) _) (min_le_left (1 / 2 + β₀ - 2 * α) _)
        linarith
      · have h := le_trans (min_le_right (1 - 2 * α) _) (min_le_right (1 / 2 + β₀ - 2 * α) _)
        linarith
    have hwidth_r : β_pt (r + 1) - β_pt r ≤ simplexDominanceGap α (β_pt (r + 1)) / 16 := by
      have hdiff : β_pt (r + 1) - β_pt r = (θ - β₀) / (R : ℝ) := by
        dsimp only [β_pt]; push_cast; ring
      have hR_ge : 16 * (θ - β₀) / η_min ≤ (R : ℝ) := by
        have hc : 16 * (θ - β₀) / η_min ≤ (⌈16 * (θ - β₀) / η_min⌉₊ : ℝ) := Nat.le_ceil _
        dsimp only [R]; push_cast; linarith
      have h1 : (θ - β₀) / (R : ℝ) ≤ η_min / 16 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num)]
        have hm := (div_le_iff₀ hη_min_pos).mp hR_ge
        linarith
      rw [hdiff]
      exact h1.trans (by linarith only [hgap_mono])
    have hsh_lim := tendsto_zero_smoothedLargeValues_shell hσ0 hσ1 hα0 hα_half
      hα_βr hβ_mono hβr1_le1 hwidth_r hK (S_sh r)
      (fun X x hx y hy hxy => hsep X x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
      (fun X ω hω => (Finset.mem_filter.mp hω).2)
      (fun X hX16 ω hω => hbig X hX16 ω (Finset.mem_filter.mp hω).1)
    refine squeeze_zero_norm' ?_ hsh_lim
    filter_upwards [eventually_ge_atTop 2] with X hX2
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (le_trans hβ_mono hβr1_le_θ))
  -- 3. Cover `S X` by `W₀ X` and `⋃_{r < R} S_sh r X` for every `X ≥ 2`:
  have hsum_lim :
      Tendsto (fun X : ℕ =>
        ((W₀ X).card : ℝ) / (X : ℝ) ^ θ +
          ∑ r ∈ Finset.range R, ((S_sh r X).card : ℝ) / (X : ℝ) ^ θ)
        atTop (nhds 0) := by
    have hs : Tendsto (fun X : ℕ => ∑ r ∈ Finset.range R, ((S_sh r X).card : ℝ) / (X : ℝ) ^ θ)
        atTop (nhds 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum (Finset.range R) hlim_sh
    simpa only [add_zero] using hlim_W₀.add hs
  refine squeeze_zero_norm' ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 2] with X hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  rw [Real.norm_of_nonneg (by positivity)]
  have hcov_S : S X ⊆ W₀ X ∪ (Finset.range R).biUnion (fun r => S_sh r X) := by
    intro ω hω
    by_cases hlo : |ω| ≤ (X : ℝ) ^ β₀
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hlo⟩)
    · refine Finset.mem_union_right _ ?_
      have hgt : (X : ℝ) ^ β₀ < |ω| := not_le.mp hlo
      have hω_pos : 0 < |ω| := lt_trans (Real.rpow_pos_of_pos hX_pos β₀) hgt
      have hhi : |ω| ≤ (X : ℝ) ^ θ := hbd X ω hω
      set γ : ℝ := Real.log |ω| / Real.log (X : ℝ)
      have hγ_gt : β₀ < γ := by
        have hl := Real.log_lt_log (Real.rpow_pos_of_pos hX_pos β₀) hgt
        rw [Real.log_rpow hX_pos] at hl
        exact (lt_div_iff₀ hlogX_pos).mpr hl
      have hγ_le : γ ≤ θ := by
        have hl := Real.log_le_log hω_pos hhi
        rw [Real.log_rpow hX_pos] at hl
        exact (div_le_iff₀ hlogX_pos).mpr hl
      -- Choose `r := min (R - 1) ⌊(γ - β₀) / ((θ - β₀) / R)⌋₊`? Wait: if `γ = β_pt k` (`1 ≤ k ≤ R`),
      -- `(X : ℝ) ^ (β_pt (k - 1)) < |ω| ≤ (X : ℝ) ^ (β_pt k)`, i.e. ceiling `⌈R * (γ - β₀) / (θ - β₀)⌉₊ - 1`!
      set u : ℝ := (R : ℝ) * (γ - β₀) / (θ - β₀)
      have hu_pos : 0 < u := by
        dsimp only [u]
        exact div_pos (mul_pos hR_pos (sub_pos.mpr hγ_gt)) (sub_pos.mpr hβ₀θ)
      have hu_le_R : u ≤ (R : ℝ) := by
        dsimp only [u]
        rw [div_le_iff₀ (sub_pos.mpr hβ₀θ)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hγ_le]) hR_pos.le
      set k : ℕ := ⌈u⌉₊
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
      have hk_le_R : k ≤ R := Nat.ceil_le.mpr hu_le_R
      set r : ℕ := k - 1
      have hr_lt : r < R := by omega
      have hr1_eq : r + 1 = k := by omega
      have hu_gt_r : (r : ℝ) < u := by
        by_contra hle
        have hceil_le : k ≤ r := Nat.ceil_le.mpr (not_lt.mp hle)
        omega
      have hu_le_r1 : u ≤ ((r + 1 : ℕ) : ℝ) := by
        rw [hr1_eq]; exact Nat.le_ceil u
      have hβr_lt : β_pt r < γ := by
        dsimp only [β_pt]
        have h1 : ((r : ℝ) / (R : ℝ)) * (θ - β₀) < γ - β₀ := by
          have hm := (lt_div_iff₀ (sub_pos.mpr hβ₀θ)).mp hu_gt_r
          rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
          linarith only [hm]
        linarith only [h1]
      have hγ_le_βr1 : γ ≤ β_pt (r + 1) := by
        dsimp only [β_pt]
        have h1 : γ - β₀ ≤ (((r + 1 : ℕ) : ℝ) / (R : ℝ)) * (θ - β₀) := by
          have hm := (div_le_iff₀ (sub_pos.mpr hβ₀θ)).mp hu_le_r1
          rw [div_mul_eq_mul_div, le_div_iff₀ hR_pos]
          linarith only [hm]
        linarith only [h1]
      have hX_γ : (X : ℝ) ^ γ = |ω| := by
        dsimp only [γ]
        rw [Real.rpow_def_of_pos hX_pos, mul_div_cancel₀ _ hlogX_pos.ne', Real.exp_log hω_pos]
      have hω_gt_r : (X : ℝ) ^ (β_pt r) < |ω| := by
        rw [← hX_γ]; exact Real.rpow_lt_rpow_of_exponent_lt hX_gt1 hβr_lt
      have hω_le_r1 : |ω| ≤ (X : ℝ) ^ (β_pt (r + 1)) := by
        rw [← hX_γ]; exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le hγ_le_βr1
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt,
        Finset.mem_filter.mpr ⟨hω, hω_gt_r, hω_le_r1⟩⟩
  have hc_nat : (S X).card ≤ (W₀ X).card + ∑ r ∈ Finset.range R, (S_sh r X).card :=
    le_trans (Finset.card_le_card hcov_S)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hc_r : ((S X).card : ℝ) ≤ ((W₀ X).card : ℝ) + ∑ r ∈ Finset.range R, ((S_sh r X).card : ℝ) := by
    exact_mod_cast hc_nat
  calc ((S X).card : ℝ) / (X : ℝ) ^ θ
      ≤ (((W₀ X).card : ℝ) + ∑ r ∈ Finset.range R, ((S_sh r X).card : ℝ)) / (X : ℝ) ^ θ :=
        div_le_div_of_nonneg_right hc_r (by positivity)
    _ = ((W₀ X).card : ℝ) / (X : ℝ) ^ θ +
          ∑ r ∈ Finset.range R, ((S_sh r X).card : ℝ) / (X : ℝ) ^ θ := by
        rw [add_div, Finset.sum_div]

#print axioms smoothDyadicWindow_properties_and_totalVariation
#print axioms norm_sum_mul_smoothDyadicWindow_le_two_mul_prefix
#print axioms smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode
#print axioms exists_bound_smoothDyadicMellinSymbol_strip
#print axioms smoothDyadicWindow_eq_mellin_integral
#print axioms twoFactor_highTypeII_simplex_dominance
#print axioms threeFactor_largeBox_simplex_dominance
#print axioms tendsto_zero_smoothedDyadic_largeValues_optimal_linear

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan


