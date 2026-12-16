import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.AllStripBlindLatticeEliminationAndShiftFreeTypeIIRulers
import GaloisForLFunctions.RHTower.Sieve.GeneralAffineMeanSquare
import GaloisForLFunctions.RHTower.Sieve.PerronPrimeSumBound
import GaloisForLFunctions.RHTower.Sieve.DivisorSquareMoment

/-!
# Sharp `θ = 2α` Growing-Clock Bandwidth Phase Transition, Elimination of Super-Quarter Head Truncation, and All-Strip Polylogarithmic Growing-Window `IsRuler`s

This module establishes the complete growing-clock bandwidth phase diagram across the entire open
strip `0 < σ < 1 / 2` (`0 < Re s < 1`) for the shift-free two-octave jet-cleared dyadic Vaughan
Type-II mode `jetClearedDyadicTypeIIMode`, resolving the super-quarter head-truncation requirement
of `#cbh-growing-clock` (`VaughanEntanglementAndZetaFreeBandwidthPhaseDiagram`) and bridging
unconditional Montgomery–Vaughan Hilbert dispersion (`θ ≥ 2α`) to zero-free strip exclusion
(`0 ≤ θ < 2α` and growing polylogarithmic windows `T_X = (log(4 X))^A`):

1. **Pointwise and dyadic `L²` coefficient bounds for `jetClearedDyadicTypeIIMode`
   (`abs_jetClearedTypeIICoeff_le_divisor_mul_log`, `sum_dyadic_jetClearedTypeIICoeff_sq_le`)**:
   - For every `V ≥ 1`, `U : ℕ`, and `n ≥ 1`,
     `|((Λ - Λ_{≤ U}) * τ̂_V)(n)| ≤ (C_BV + 1) · d(n) · log n`.
   - Summing over `n ∈ [X, 2 X)` (`X ≥ 2`, `σ > 0`) via `RHTower.Sieve.sum_card_divisors_sq_le`
     bounds the plain and `n`-weighted dyadic Type-II Dirichlet masses by
     `16 (C_BV + 1)² X^{1 - 4σ} (log(4 X))⁵` and `32 (C_BV + 1)² X^{2 - 4σ} (log(4 X))⁵`.

2. **Unconditional (`ζ`-free) affine Montgomery–Vaughan mean-square inequality and elimination of
   super-quarter head truncation (`jetClearedDyadicTypeIIMode_growingClock_meanSquare_le`,
   `zetaFree_jetClearedTypeII_critical_boundary_polylog`,
   `zetaFree_jetClearedTypeII_rms_tendsto_zero_of_two_mul_alpha_lt`)**:
   - Across **all** `σ > 0`, `k₀ ∈ ℤ \ {0}`, `U : ℕ`, `V ≥ 1`, `X ≥ 2`, and `T ≥ 1`,
     `jetClearedGrowingClockMeanSq σ k₀ U V X T ≤ C_MV (log(4 X))⁵ (X^{2 - 4σ} / T + X^{1 - 4σ})`.
   - Because `[X, 2 X)` isolates a single dyadic shell with both `s = 1` pole-jet moments cleared,
     `-4σ` cancels identically between the diagonal mass `X^{1 - 4σ}` and the target scale
     `X^{2(1 - 2σ - α)} = X^{2 - 4σ - 2α}`: across **all** `0 < σ < 1 / 2` (including
     `1 / 4 < σ < 1 / 2` with **zero** head truncation) and **all** `0 ≤ α < 1 / 2`, normalized
     RMS on `[-X^θ, X^θ]` converges to `0` unconditionally (`ζ`-free) for every `θ > 2α` and has
     mean square `O((log(4 X))⁵)` at the critical boundary `θ = 2α`.

3. **Sub-critical power-bandwidth `0 ≤ θ < 2α` zero-free strip forcing across all `0 < σ < 1 / 2`
   (`zeroReSup_le_of_subcritical_growingClock_typeII`,
   `zeroReSup_le_of_proportional_subcritical_growingClock_typeII`)**:
   - Conversely, across **all** `0 < σ < 1 / 2`, `k₀ ∈ ℤ \ {0}`, `0 < α < 1 / 2`, and
     `0 ≤ θ < 2α`, `O(X^{2(1 - 2σ - α)})` decay of `jetClearedGrowingClockMeanSq` on `[-X^θ, X^θ]`
     along any `u > 0, v > 0` with `u + v < 1 - (α - θ / 2)` (including `u = v = (1 - α) / 3`)
     forces `zeroReSup ≤ 1 - (α - θ / 2) < 1`.

4. **All-strip polylogarithmically growing clock-window `IsRuler` (`T_X = (log(4 X))^A → ∞`)
   (`isRuler_polylogGrowingClockL2TypeIIReading`,
   `polylogGrowingClockL2TypeIIReading_sub_69993_seed`,
   `polylogGrowingClockL2TypeIIReading_zero_iff_riemannHypothesis`)**:
   - For **every** growth exponent `A ≥ 0`, **every** `0 < σ < 1 / 2`, and **every** `k₀ ∈ ℤ \ {0}`,
     shift-free growing-window mean-square decay on `[-(log(4 X))^A, (log(4 X))^A]` is an exact
     `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`, unconditionally satisfied at `β = 29993 / 80000`
     and unconditionally equivalent to `RiemannHypothesis` at `β = 0`.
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

/-! ### Part 1: Growing-Clock Mean Square, RMS, and Unconditional Dyadic Type-II Coefficient Bounds -/

/-- Arithmetic coefficient `((Λ - Λ_{≤ U}) * τ̂_V)(n)` of `jetClearedDyadicTypeIIMode U V s X`. -/
def jetClearedTypeIICoeff (U V n : ℕ) : ℝ :=
  (((ArithmeticFunction.vonMangoldt -
      _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
    jetClearedDualFactor V) n)

/-- Symmetric growing-clock mean square `(1 / (2 T)) ∫_{-T}^T ‖jetClearedDyadicTypeIIMode U V (2σ - i k₀ t) X‖² dt`. -/
def jetClearedGrowingClockMeanSq (σ : ℝ) (k₀ : ℤ) (U V X : ℕ) (T : ℝ) : ℝ :=
  (1 / (2 * T)) *
    ∫ t in (-T)..T,
      ‖jetClearedDyadicTypeIIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2

/-- Symmetric growing-clock root-mean-square `√(jetClearedGrowingClockMeanSq σ k₀ U V X T)`. -/
def jetClearedGrowingClockRMS (σ : ℝ) (k₀ : ℤ) (U V X : ℕ) (T : ℝ) : ℝ :=
  Real.sqrt (jetClearedGrowingClockMeanSq σ k₀ U V X T)

/-- Shift-free polylogarithmically growing clock-window (`T_X = (log(4 X))^A`) pure Type-II width
reading across `0 < α < 1 / 2 - β` along `U_X = max 1 ⌊X^{(1 - α) / 3}⌋₊`. -/
def PolylogGrowingClockL2TypeIIReading (σ A : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((Real.log (4 * (X : ℝ))) ^ A) ≤
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))

lemma invSum_two_mul_le_two_mul_log_four_mul {X : ℕ} (hX2 : 2 ≤ X) :
    _root_.RHTower.Sieve.invSum (2 * X) ≤ 2 * Real.log (4 * (X : ℝ)) := by
  set N : ℕ := 2 * X
  have hN4 : 4 ≤ N := by dsimp only [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  -- First show `invSum N ≤ 1 + Real.log N` by induction on `N ≥ 1` via `1 + x ≤ exp x`.
  have hinv_le : _root_.RHTower.Sieve.invSum N ≤ 1 + Real.log (N : ℝ) := by
    have hind : ∀ K : ℕ, 1 ≤ K → _root_.RHTower.Sieve.invSum K ≤ 1 + Real.log (K : ℝ) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        unfold _root_.RHTower.Sieve.invSum
        simp
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have heq_inv : _root_.RHTower.Sieve.invSum (m + 1) =
            (1 : ℝ) / ((m + 1 : ℕ) : ℝ) + _root_.RHTower.Sieve.invSum m := by
          unfold _root_.RHTower.Sieve.invSum
          rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hexp := Real.add_one_le_exp (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
          have hrat : -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hm1_pos.ne']; try ring
          rw [hrat] at hexp
          have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
          rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
          linarith
        rw [heq_inv]
        linarith [ih, hstep]
    exact hind N hN1
  -- Since `X ≥ 2`, `1 ≤ log(4 X)` and `log(2 X) ≤ log(4 X)`, so `1 + log(2 X) ≤ 2 log(4 X)`.
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlog2X_le : Real.log (N : ℝ) ≤ Real.log (4 * (X : ℝ)) := by
    refine Real.log_le_log (Nat.cast_pos.mpr hN1) ?_
    dsimp only [N]; push_cast; linarith
  linarith

/-- **Pointwise divisor-times-log bound on `jetClearedTypeIICoeff` (`V ≥ 1`, `n ≥ 1`):**
there exists `C_BV ≥ 1` (independent of `U, V, n`) such that
`|jetClearedTypeIICoeff U V n| ≤ (C_BV + 1) · d(n) · log n`. -/
theorem abs_jetClearedTypeIICoeff_le_divisor_mul_log :
    ∃ C_BV : ℝ, 1 ≤ C_BV ∧ ∀ (U : ℕ) {V : ℕ}, 1 ≤ V → ∀ {n : ℕ}, 1 ≤ n →
      |jetClearedTypeIICoeff U V n| ≤ (C_BV + 1) * (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C_BV, hCBV1, hprops⟩ := jetClearedDualFactor_properties
  refine ⟨C_BV, hCBV1, fun U {V} hV {n} hn1 => ?_⟩
  obtain ⟨_, _, hdual_div, _⟩ := hprops hV
  unfold jetClearedTypeIICoeff
  rw [ArithmeticFunction.mul_apply]
  have hvm_sub : ∀ r : ℕ,
      |((ArithmeticFunction.vonMangoldt -
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) r : ℝ)| ≤
        (ArithmeticFunction.vonMangoldt r : ℝ) := by
    intro r
    rw [af_sub_apply, _root_.RHTower.Sieve.truncAF_apply]
    split_ifs
    · rw [sub_self, abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    · rw [sub_zero, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hterm : ∀ p ∈ n.divisorsAntidiagonal,
      |((ArithmeticFunction.vonMangoldt -
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) p.1 : ℝ) *
        jetClearedDualFactor V p.2| ≤
      ((C_BV + 1) * (n.divisors.card : ℝ)) * (ArithmeticFunction.vonMangoldt p.1 : ℝ) := by
    intro p hp
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp2_pos : 1 ≤ p.2 := by
      rcases eq_or_ne p.2 0 with h0 | hne
      · exfalso; rw [h0, mul_zero] at hprod; omega
      · exact Nat.pos_of_ne_zero hne
    have hp2_dvd : p.2 ∣ n := ⟨p.1, by rw [mul_comm, hprod]⟩
    have hcard_le : (p.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hp2_dvd, by omega⟩
    rw [abs_mul]
    calc |((ArithmeticFunction.vonMangoldt -
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) p.1 : ℝ)| *
          |jetClearedDualFactor V p.2|
        ≤ (ArithmeticFunction.vonMangoldt p.1 : ℝ) * ((C_BV + 1) * (p.2.divisors.card : ℝ)) :=
          mul_le_mul (hvm_sub p.1) (hdual_div hp2_pos) (abs_nonneg _)
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (ArithmeticFunction.vonMangoldt p.1 : ℝ) * ((C_BV + 1) * (n.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcard_le (by linarith))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ((C_BV + 1) * (n.divisors.card : ℝ)) * (ArithmeticFunction.vonMangoldt p.1 : ℝ) :=
          mul_comm _ _
  have hsum_vm : (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.vonMangoldt p.1 : ℝ)) =
      Real.log (n : ℝ) := by
    have hv := congrFun (congrArg DFunLike.coe
      (ArithmeticFunction.vonMangoldt_mul_zeta :
        (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log)) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply] at hv
    rw [← hv]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprod : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp2_ne : p.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
    simp [ArithmeticFunction.zeta_apply, hp2_ne]
  calc |∑ p ∈ n.divisorsAntidiagonal,
          ((ArithmeticFunction.vonMangoldt -
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) p.1 : ℝ) *
            jetClearedDualFactor V p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal,
          ((C_BV + 1) * (n.divisors.card : ℝ)) * (ArithmeticFunction.vonMangoldt p.1 : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (C_BV + 1) * (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
        rw [← Finset.mul_sum, hsum_vm]

/-- **Unconditional (`ζ`-free) dyadic `L²` and `n`-weighted `L²` bounds for `jetClearedTypeIICoeff`
(`V ≥ 1`, `X ≥ 2`, `σ > 0`):**
both `∑_{X ≤ n < 2 X} |c_{U, V}(n)|² n^{-4σ}` and `∑_{X ≤ n < 2 X} n |c_{U, V}(n)|² n^{-4σ}` are
unconditionally bounded by `O(X^{1 - 4σ} (log(4 X))⁵)` and `O(X^{2 - 4σ} (log(4 X))⁵)`. -/
theorem sum_dyadic_jetClearedTypeIICoeff_sq_le :
    ∃ C_sq : ℝ, 0 < C_sq ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ (U : ℕ) {V X : ℕ}, 1 ≤ V → 2 ≤ X →
        (∑ n ∈ Finset.Ico X (2 * X),
          (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) ≤
            C_sq * (X : ℝ) ^ (1 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5 ∧
        (∑ n ∈ Finset.Ico X (2 * X),
          (n : ℝ) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)))) ≤
            2 * C_sq * (X : ℝ) ^ (2 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5 := by
  obtain ⟨C_BV, hCBV1, hpt⟩ := abs_jetClearedTypeIICoeff_le_divisor_mul_log
  set C_sq : ℝ := 16 * (C_BV + 1) ^ 2
  refine ⟨C_sq, by dsimp only [C_sq]; positivity, fun {σ} hσ0 U {V X} hV1 hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX2_r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
  have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX2_r])
  -- First bound `∑_{X ≤ n < 2 X} |c_{U, V}(n)|² ≤ C_sq * X * (log(4 X))⁵`.
  have hraw_sq :
      (∑ n ∈ Finset.Ico X (2 * X), (jetClearedTypeIICoeff U V n) ^ 2) ≤
        C_sq * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 5 := by
    have hterm_n : ∀ n ∈ Finset.Ico X (2 * X),
        (jetClearedTypeIICoeff U V n) ^ 2 ≤
          ((C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2) * ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
      intro n hn
      obtain ⟨hnX, hn2X⟩ := Finset.mem_Ico.mp hn
      have hn1 : 1 ≤ n := by omega
      have hlog_n : Real.log (n : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hn1) (by
          have : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X.le
          linarith)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
      have hb := (hpt U hV1 hn1).trans
        (mul_le_mul_of_nonneg_left hlog_n (by positivity))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have hsub_icc : Finset.Ico X (2 * X) ⊆ Finset.Icc 1 (2 * X) := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega,
        (Finset.mem_Ico.mp hn).2.le⟩
    have hdiv_sum : (∑ n ∈ Finset.Ico X (2 * X), ((n.divisors.card : ℕ) : ℝ) ^ 2) ≤
        16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 := by
      calc (∑ n ∈ Finset.Ico X (2 * X), ((n.divisors.card : ℕ) : ℝ) ^ 2)
          ≤ ∑ n ∈ Finset.Icc 1 (2 * X), ((n.divisors.card : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => sq_nonneg _
        _ ≤ ((2 * X : ℕ) : ℝ) * (_root_.RHTower.Sieve.invSum (2 * X)) ^ 3 :=
            _root_.RHTower.Sieve.sum_card_divisors_sq_le (2 * X)
        _ ≤ (2 * (X : ℝ)) * (2 * Real.log (4 * (X : ℝ))) ^ 3 := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (_root_.RHTower.Sieve.invSum_nonneg _)
                (invSum_two_mul_le_two_mul_log_four_mul hX2) 3)
              (by positivity)
        _ = 16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 := by ring
    calc (∑ n ∈ Finset.Ico X (2 * X), (jetClearedTypeIICoeff U V n) ^ 2)
        ≤ ((C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2) *
            ∑ n ∈ Finset.Ico X (2 * X), ((n.divisors.card : ℕ) : ℝ) ^ 2 :=
          (Finset.sum_le_sum hterm_n).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_BV + 1) ^ 2 * (Real.log (4 * (X : ℝ))) ^ 2) *
            (16 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left hdiv_sum (by positivity)
      _ = C_sq * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 5 := by dsimp only [C_sq]; ring
  have h1 :
      (∑ n ∈ Finset.Ico X (2 * X),
        (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) ≤
      C_sq * (X : ℝ) ^ (1 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5 := by
    have hpt_rpow : ∀ n ∈ Finset.Ico X (2 * X),
        (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)) ≤
          (jetClearedTypeIICoeff U V n) ^ 2 * (X : ℝ) ^ (-(4 * σ)) := fun n hn =>
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hX_pos (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1)
          (by linarith))
        (sq_nonneg _)
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (-(4 * σ)) = (X : ℝ) ^ (1 - 4 * σ) := by
      rw [show (1 : ℝ) - 4 * σ = 1 + -(4 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
    calc (∑ n ∈ Finset.Ico X (2 * X),
            (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)))
        ≤ (∑ n ∈ Finset.Ico X (2 * X), (jetClearedTypeIICoeff U V n) ^ 2) *
            (X : ℝ) ^ (-(4 * σ)) :=
          (Finset.sum_le_sum hpt_rpow).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ (C_sq * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 5) * (X : ℝ) ^ (-(4 * σ)) :=
          mul_le_mul_of_nonneg_right hraw_sq (Real.rpow_nonneg hX_pos.le _)
      _ = C_sq * ((X : ℝ) * (X : ℝ) ^ (-(4 * σ))) * (Real.log (4 * (X : ℝ))) ^ 5 := by ring
      _ = C_sq * (X : ℝ) ^ (1 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5 := by rw [hX_comb]
  refine ⟨h1, ?_⟩
  have hpt_n : ∀ n ∈ Finset.Ico X (2 * X),
      (n : ℝ) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) ≤
        (2 * (X : ℝ)) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) := by
    intro n hn
    have hn_le : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
    exact mul_le_mul_of_nonneg_right hn_le
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hX2_comb : (X : ℝ) * (X : ℝ) ^ (1 - 4 * σ) = (X : ℝ) ^ (2 - 4 * σ) := by
    rw [show (2 : ℝ) - 4 * σ = 1 + (1 - 4 * σ) by ring, Real.rpow_add hX_pos, Real.rpow_one]
  calc (∑ n ∈ Finset.Ico X (2 * X),
          (n : ℝ) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))))
      ≤ (2 * (X : ℝ)) * ∑ n ∈ Finset.Ico X (2 * X),
          ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) :=
        (Finset.sum_le_sum hpt_n).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (X : ℝ)) * (C_sq * (X : ℝ) ^ (1 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * C_sq * ((X : ℝ) * (X : ℝ) ^ (1 - 4 * σ)) * (Real.log (4 * (X : ℝ))) ^ 5 := by ring
    _ = 2 * C_sq * (X : ℝ) ^ (2 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5 := by rw [hX2_comb]

/-! ### Part 2: Unconditional Affine Mean-Square Inequality and Super-Critical `θ ≥ 2α` Dispersion -/

private lemma intervalIntegral_symm_comp_mul_nonzero
    {g : ℝ → ℝ} (hg : Continuous g) {c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    (∫ t in (-T)..T, g (c * t)) =
      |c|⁻¹ * ∫ y in Set.Icc (-(|c| * T)) (|c| * T), g y := by
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc
  have hpre : (fun v : ℝ => c * v) ⁻¹' Set.Icc (-(|c| * T)) (|c| * T) = Set.Icc (-T) T := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Icc]
    rw [← abs_le, ← abs_le, abs_mul]
    exact ⟨fun h => le_of_mul_le_mul_left h hc_abs_pos,
      fun h => mul_le_mul_of_nonneg_left h hc_abs_pos.le⟩
  have hφ : Measurable (fun v : ℝ => c * v) := measurable_const_mul c
  have hmap : Measure.map (fun v : ℝ => c * v)
      (volume.restrict ((fun v : ℝ => c * v) ⁻¹' Set.Icc (-(|c| * T)) (|c| * T))) =
      (Measure.map (fun v : ℝ => c * v) volume).restrict (Set.Icc (-(|c| * T)) (|c| * T)) :=
    (Measure.restrict_map hφ measurableSet_Icc).symm
  have hvol : Measure.map (fun v : ℝ => c * v) volume = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc
  have hint_eq : (∫ y : ℝ, g y ∂(Measure.map (fun v : ℝ => c * v)
      (volume.restrict ((fun v : ℝ => c * v) ⁻¹' Set.Icc (-(|c| * T)) (|c| * T))))) =
      ∫ v in (fun v : ℝ => c * v) ⁻¹' Set.Icc (-(|c| * T)) (|c| * T), g (c * v) :=
    integral_map hφ.aemeasurable hg.aestronglyMeasurable
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← hpre, ← hint_eq, hmap, hvol,
    Measure.restrict_smul, integral_smul_measure, abs_inv,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc_abs_pos.le), smul_eq_mul]

/-- **Unconditional (`ζ`-free) affine Montgomery–Vaughan mean-square bound for
`jetClearedDyadicTypeIIMode` (`σ > 0`, `k₀ ≠ 0`, `V ≥ 1`, `X ≥ 2`, `T ≥ 1`):**
`jetClearedGrowingClockMeanSq σ k₀ U V X T ≤ C_MV · (log(4 X))⁵ · (X^{2 - 4σ} / T + X^{1 - 4σ})`. -/
theorem jetClearedDyadicTypeIIMode_growingClock_meanSquare_le :
    ∃ C_MV : ℝ, 0 < C_MV ∧
      ∀ {σ : ℝ}, 0 < σ → ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ (U : ℕ) {V X : ℕ}, 1 ≤ V → 2 ≤ X →
        ∀ {T : ℝ}, 1 ≤ T →
          jetClearedGrowingClockMeanSq σ k₀ U V X T ≤
            C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
              ((X : ℝ) ^ (2 - 4 * σ) / T + (X : ℝ) ^ (1 - 4 * σ)) := by
  obtain ⟨C_sq, hCsq_pos, hCsq⟩ := sum_dyadic_jetClearedTypeIICoeff_sq_le
  set C_MV : ℝ := 5 * Real.pi * Real.exp 1 * C_sq
  refine ⟨C_MV, by dsimp only [C_MV]; positivity,
    fun {σ} hσ0 {k₀} hk₀ U {V X} hV1 hX2 {T} hT1 => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hk0_ge1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk₀
  have hc_ne : -((k₀ : ℝ)) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk₀)
  set s_set : Finset ℕ := Finset.Ico X (2 * X)
  have hs0 : (0 : ℕ) ∉ s_set := by simp [s_set]
  let a_seq : ℕ → ℂ := fun n => if n ∈ s_set then (jetClearedTypeIICoeff U V n : ℂ) else 0
  have hsupp : ∀ n : ℕ, a_seq n ≠ 0 → n ∈ s_set := by
    intro n hn; dsimp only [a_seq] at hn
    by_contra hnot; rw [if_neg hnot] at hn; exact hn rfl
  -- Identify `jetClearedDyadicTypeIIMode` with `LSeries a_seq ((2 * σ : ℂ) + (-(k₀ : ℝ) * t : ℂ) * I)`.
  have hmode_eq_L : ∀ t : ℝ,
      jetClearedDyadicTypeIIMode U V
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X =
      LSeries a_seq (((2 * σ : ℝ) : ℂ) + (((-(k₀ : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have hw_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        (((2 * σ : ℝ) : ℂ) + (((-(k₀ : ℝ)) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hw_eq, ← _root_.RHTower.Sieve.sum_mul_cpow_neg_eq_LSeries hs0 hsupp]
    unfold jetClearedDyadicTypeIIMode
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [a_seq, jetClearedTypeIICoeff]; rw [if_pos hn]
  have hL_cont : Continuous (fun y : ℝ =>
      ‖LSeries a_seq (((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I)‖ ^ 2) := by
    have hfn : (fun y : ℝ => ‖LSeries a_seq (((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I)‖ ^ 2) =
        fun y : ℝ => ‖∑ n ∈ s_set, a_seq n *
          (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I))‖ ^ 2 := by
      ext y
      rw [← _root_.RHTower.Sieve.sum_mul_cpow_neg_eq_LSeries hs0 hsupp]
    rw [hfn]
    refine (continuous_finsetSum _ fun n hn => ?_).norm.pow 2
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine continuous_const.mul ?_
    have hcp : (fun y : ℝ => (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I))) =
        fun y : ℝ => Complex.exp (Complex.log (n : ℂ) *
          (-(((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I))) := by
      ext y; exact Complex.cpow_def_of_ne_zero hnc_ne _
    rw [hcp]
    exact Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).neg))
  -- Rescale `y = -(k₀ : ℝ) * t` on `[-T, T]`.
  have hrescale :
      (∫ t in (-T)..T,
        ‖jetClearedDyadicTypeIIMode U V
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) =
      |(k₀ : ℝ)|⁻¹ *
        ∫ y in Set.Icc (-(|(k₀ : ℝ)| * T)) (|(k₀ : ℝ)| * T),
          ‖LSeries a_seq (((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I)‖ ^ 2 := by
    simp_rw [hmode_eq_L]
    have h1 := intervalIntegral_symm_comp_mul_nonzero hL_cont hc_ne hT_pos.le
    rwa [abs_neg] at h1
  have hT'_ge1 : 1 ≤ |(k₀ : ℝ)| * T := by nlinarith
  have haff := _root_.RHTower.Sieve.integral_Icc_normSq_LSeries_le_general_affine
    hs0 hsupp (2 * σ) hT'_ge1
  -- Evaluate `generalMeanSquareConst` and `generalMeanSquareRate` via `sum_dyadic_jetClearedTypeIICoeff_sq_le`.
  obtain ⟨hrate_bd, hconst_bd⟩ := hCsq hσ0 U hV1 hX2
  have hterm_norm : ∀ n ∈ s_set,
      ‖a_seq n * ((((n : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ)‖ ^ 2 =
        (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hn).1; omega)
    dsimp only [a_seq]
    rw [if_pos hn, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), mul_pow, sq_abs,
      ← Real.rpow_natCast ((n : ℝ) ^ (-(2 * σ))) 2, ← Real.rpow_mul hn_pos.le,
      show -(2 * σ) * (2 : ℕ) = -(4 * σ) by push_cast; ring]
  have hconst_le :
      _root_.RHTower.Sieve.generalMeanSquareConst a_seq s_set (2 * σ) ≤
        2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 - 4 * σ) := by
    unfold _root_.RHTower.Sieve.generalMeanSquareConst
    have hc : (∑ n ∈ s_set, (n : ℝ) * ‖a_seq n * ((((n : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ)‖ ^ 2) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (n : ℝ) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))) :=
      Finset.sum_congr rfl fun n hn => by rw [hterm_norm n hn]
    rw [hc]
    calc 5 * Real.pi * Real.exp 1 *
          (∑ n ∈ Finset.Ico X (2 * X),
            (n : ℝ) * ((jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ))))
        ≤ 5 * Real.pi * Real.exp 1 *
            (2 * C_sq * (X : ℝ) ^ (2 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5) :=
          mul_le_mul_of_nonneg_left hconst_bd (by positivity)
      _ = 2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 - 4 * σ) := by
          dsimp only [C_MV]; ring
  have hrate_le :
      _root_.RHTower.Sieve.generalMeanSquareRate a_seq s_set (2 * σ) ≤
        2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
    unfold _root_.RHTower.Sieve.generalMeanSquareRate
    have hc : (∑ n ∈ s_set, ‖a_seq n * ((((n : ℝ) ^ (-(2 * σ)) : ℝ)) : ℂ)‖ ^ 2) =
        ∑ n ∈ Finset.Ico X (2 * X),
          (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)) :=
      Finset.sum_congr rfl fun n hn => hterm_norm n hn
    rw [hc]
    have hexp_ge : (1 : ℝ) ≤ 4 * Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hlog_nn : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 5 :=
      pow_nonneg (Real.log_nonneg (by have : (2 : ℝ) ≤ X := Nat.cast_le.mpr hX2; linarith)) 5
    have hrpow_nn : 0 ≤ (X : ℝ) ^ (1 - 4 * σ) := Real.rpow_nonneg (by positivity) _
    calc (5 * Real.pi / 2) *
          (∑ n ∈ Finset.Ico X (2 * X),
            (jetClearedTypeIICoeff U V n) ^ 2 * (n : ℝ) ^ (-(4 * σ)))
        ≤ (5 * Real.pi / 2) * (C_sq * (X : ℝ) ^ (1 - 4 * σ) * (Real.log (4 * (X : ℝ))) ^ 5) :=
          mul_le_mul_of_nonneg_left hrate_bd (by positivity)
      _ ≤ 2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
          dsimp only [C_MV]
          have hfac : 0 ≤ Real.pi * C_sq * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
            positivity
          nlinarith
  -- Combine `hrescale`, `haff`, `hconst_le`, `hrate_le`, and `|(k₀ : ℝ)|⁻¹ ≤ 1`.
  unfold jetClearedGrowingClockMeanSq
  rw [hrescale]
  have hk0_pos : 0 < |(k₀ : ℝ)| := lt_of_lt_of_le zero_lt_one hk0_ge1
  have hk0_inv_le1 : |(k₀ : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk0_ge1
  calc (1 / (2 * T)) *
        (|(k₀ : ℝ)|⁻¹ *
          ∫ y in Set.Icc (-(|(k₀ : ℝ)| * T)) (|(k₀ : ℝ)| * T),
            ‖LSeries a_seq (((2 * σ : ℝ) : ℂ) + (y : ℝ) * Complex.I)‖ ^ 2)
      ≤ (1 / (2 * T)) *
          (|(k₀ : ℝ)|⁻¹ *
            ((2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 - 4 * σ)) +
              (2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ)) *
                (|(k₀ : ℝ)| * T))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        exact haff.trans (add_le_add hconst_le (mul_le_mul_of_nonneg_right hrate_le (by positivity)))
    _ = |(k₀ : ℝ)|⁻¹ *
          (C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * ((X : ℝ) ^ (2 - 4 * σ) / T)) +
        C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
        field_simp [hT_pos.ne', hk0_pos.ne']
    _ ≤ 1 * (C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * ((X : ℝ) ^ (2 - 4 * σ) / T)) +
        C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (1 - 4 * σ) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hk0_inv_le1 ?_) le_rfl
        have : 0 ≤ Real.log (4 * (X : ℝ)) :=
          Real.log_nonneg (by have : (2 : ℝ) ≤ X := Nat.cast_le.mpr hX2; linarith)
        positivity
    _ = C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
          ((X : ℝ) ^ (2 - 4 * σ) / T + (X : ℝ) ^ (1 - 4 * σ)) := by ring

/-- **Unconditional (`ζ`-free) critical-boundary `θ = 2α` polylogarithmic bound (`0 < σ`, `0 ≤ α ≤ 1 / 2`):**
at `T_X = X^{2α}`, `jetClearedGrowingClockMeanSq` is unconditionally `O((log(4 X))⁵ X^{2(1 - 2σ - α)})`
across **all** `σ > 0` (including `1 / 4 < σ < 1 / 2`) with **zero** head truncation. -/
theorem zetaFree_jetClearedTypeII_critical_boundary_polylog :
    ∃ C_crit : ℝ, 0 < C_crit ∧
      ∀ {σ α : ℝ}, 0 < σ → 0 ≤ α → α ≤ 1 / 2 →
        ∀ {k₀ : ℤ}, k₀ ≠ 0 → ∀ (U V : ℕ → ℕ) {X : ℕ}, 1 ≤ V X → 2 ≤ X →
          jetClearedGrowingClockMeanSq σ k₀ (U X) (V X) X ((X : ℝ) ^ (2 * α)) ≤
            C_crit * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
  obtain ⟨C_MV, hCMV_pos, hCMV⟩ := jetClearedDyadicTypeIIMode_growingClock_meanSquare_le
  refine ⟨2 * C_MV, by positivity,
    fun {σ α} hσ0 hα0 hα_half {k₀} hk₀ U V {X} hV1 hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hT_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (2 * α) := Real.one_le_rpow hX_ge1 (by linarith)
  have hb := hCMV hσ0 hk₀ (U X) hV1 hX2 hT_ge1
  have hdiv_eq : (X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ (2 * α) = (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
    rw [← Real.rpow_sub hX_pos]; congr 1; ring
  have hdiag_le : (X : ℝ) ^ (1 - 4 * σ) ≤ (X : ℝ) ^ (2 * (1 - 2 * σ - α)) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hlog_nn : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 5 :=
    pow_nonneg (Real.log_nonneg (by linarith)) 5
  calc jetClearedGrowingClockMeanSq σ k₀ (U X) (V X) X ((X : ℝ) ^ (2 * α))
      ≤ C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
          ((X : ℝ) ^ (2 * (1 - 2 * σ - α)) + (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
        rw [hdiv_eq] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiag_le) (by positivity))
    _ = 2 * C_MV * (Real.log (4 * (X : ℝ))) ^ 5 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by ring

/-- **Unconditional (`ζ`-free) super-critical `θ > 2α` RMS decay across ALL `σ > 0` (`0 ≤ α < 1 / 2`):**
directly contrasting `zetaFree_headTruncated_rms_power_tendsto_zero_iff` (where `1 / 4 < σ < 1 / 2`
required removing `[1, N^η]` with `η > criticalHeadExponent σ α`), `jetClearedDyadicTypeIIMode` on
`[X, 2 X)` has `(X : ℝ) ^ (-(1 - 2 * σ - α)) * jetClearedGrowingClockRMS σ k₀ (U X) (V X) X (X^θ) → 0`
unconditionally for **every** `σ > 0`, `0 ≤ α < 1 / 2`, `θ > 2α`, `k₀ ≠ 0`, and **any** cutoff
sequences `U, V : ℕ → ℕ` with `1 ≤ V X` eventually. -/
theorem zetaFree_jetClearedTypeII_rms_tendsto_zero_of_two_mul_alpha_lt
    {σ α θ : ℝ} (hσ0 : 0 < σ) (hα0 : 0 ≤ α) (hα_half : α < 1 / 2) (hθ : 2 * α < θ)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (U V : ℕ → ℕ) (hV : ∀ᶠ X : ℕ in atTop, 1 ≤ V X) :
    Tendsto (fun X : ℕ =>
      (X : ℝ) ^ (-(1 - 2 * σ - α)) *
        jetClearedGrowingClockRMS σ k₀ (U X) (V X) X ((X : ℝ) ^ θ)) atTop (𝓝 0) := by
  obtain ⟨C_MV, hCMV_pos, hCMV⟩ := jetClearedDyadicTypeIIMode_growingClock_meanSquare_le
  -- Prove the squared quantity tends to `0`, then take `Real.sqrt`.
  have hlog5_rpow_zero : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ 5 / (X : ℝ) ^ δ) atTop (𝓝 0) := by
    intro δ hδ
    have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < δ / 5)).tendsto_div_nhds_zero.comp
      h4).pow 5).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by decide : 5 ≠ 0), mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / 5)) 5,
      ← Real.rpow_mul (by positivity), show δ / 5 * (5 : ℕ) = δ by push_cast; ring,
      Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
  have hmaj1 := (hlog5_rpow_zero (sub_pos.mpr hθ)).const_mul C_MV
  have hmaj2 := (hlog5_rpow_zero (by linarith : 0 < 1 - 2 * α)).const_mul C_MV
  have hmaj := hmaj1.add hmaj2
  rw [mul_zero, add_zero] at hmaj
  have hsq_zero : Tendsto (fun X : ℕ =>
      (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
        jetClearedGrowingClockMeanSq σ k₀ (U X) (V X) X ((X : ℝ) ^ θ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop 2] with X hX2
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_pos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hX_pos θ
      unfold jetClearedGrowingClockMeanSq
      exact mul_nonneg (Real.rpow_nonneg hX_pos.le _)
        (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))
    · filter_upwards [eventually_ge_atTop 2, hV] with X hX2 hVX1
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hT_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_ge1 (by linarith)
      have hb := mul_le_mul_of_nonneg_left (hCMV hσ0 hk₀ (U X) hVX1 hX2 hT_ge1)
        (Real.rpow_nonneg hX_pos.le (-(2 * (1 - 2 * σ - α))))
      refine hb.trans (le_of_eq ?_)
      have he1 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ θ) =
          1 / (X : ℝ) ^ (θ - 2 * α) := by
        rw [← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos, one_div, ← Real.rpow_neg hX_pos.le]
        congr 1; ring
      have he2 : (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ) =
          1 / (X : ℝ) ^ (1 - 2 * α) := by
        rw [← Real.rpow_add hX_pos, one_div, ← Real.rpow_neg hX_pos.le]
        congr 1; ring
      calc (X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) *
            (C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
              ((X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ θ + (X : ℝ) ^ (1 - 4 * σ)))
          = C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * ((X : ℝ) ^ (2 - 4 * σ) / (X : ℝ) ^ θ)) +
            C_MV * (Real.log (4 * (X : ℝ))) ^ 5 *
              ((X : ℝ) ^ (-(2 * (1 - 2 * σ - α))) * (X : ℝ) ^ (1 - 4 * σ)) := by ring
        _ = C_MV * ((Real.log (4 * (X : ℝ))) ^ 5 / (X : ℝ) ^ (θ - 2 * α)) +
            C_MV * ((Real.log (4 * (X : ℝ))) ^ 5 / (X : ℝ) ^ (1 - 2 * α)) := by
            rw [he1, he2]; ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  dsimp only [Function.comp_apply, jetClearedGrowingClockRMS]
  rw [Real.sqrt_mul (Real.rpow_nonneg hX_pos.le _),
    show -(2 * (1 - 2 * σ - α)) = (-(1 - 2 * σ - α)) * 2 by ring,
    Real.rpow_mul hX_pos.le, Real.rpow_two,
    Real.sqrt_sq (Real.rpow_nonneg hX_pos.le _)]

/-! ### Part 3: Sub-Critical Bandwidth `0 ≤ θ < 2α` Zero-Free Strip Forcing Across All `0 < σ < 1 / 2` -/

/-- General fixed-window `[-1, 1]` Mellin–Landau zero-free strip forcing from `L²([-1, 1])` decay of
`jetClearedDyadicTypeIIMode` at arbitrary cutoff exponents `u > 0, v > 0` with `u + v < 1 - α_eff`. -/
lemma zeroReSup_le_of_unitWindow_L2_typeII
    {σ α_eff u v K₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hα0 : 0 < α_eff) (hα_half : α_eff < 1 / 2)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - α_eff)
    (hK₂ : 0 < K₂)
    (hL2 : ∀ X : ℕ, 2 ≤ X →
      (∫ t in (-1 : ℝ)..1,
        ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊)
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) ≤
        K₂ * (X : ℝ) ^ (2 * (1 - 2 * σ - α_eff))) :
    _root_.RHTower.zeroReSup ≤ 1 - α_eff := by
  by_contra hgt
  replace hgt : 1 - α_eff < _root_.RHTower.zeroReSup := not_le.mp hgt
  obtain ⟨ρ, hρ_gt, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup (b := 1 - α_eff) (by linarith) hgt
  -- Convert `L²([-1, 1])` Type-II bound to `L¹([-1, 1])` by AM-GM at `ε = X^{1 - 2σ - α_eff}`.
  have hL1_II : ∀ X : ℕ, 2 ≤ X →
      (∫ t in (-1 : ℝ)..1,
        ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊)
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖) ≤
        (K₂ / 2 + 1) * (X : ℝ) ^ (1 - 2 * σ - α_eff) := by
    intro X hX2
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
    set ε : ℝ := (X : ℝ) ^ (1 - 2 * σ - α_eff)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hX_pos _
    let f_n (t : ℝ) : ℝ :=
      ‖jetClearedDyadicTypeIIMode U_X V_X
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖
    have hf_cont : Continuous f_n := by
      dsimp only [f_n]
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact (continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
        (continuous_const.mul continuous_id).neg).2.2.norm
    have ham_gm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, f_n t ≤ (1 / (2 * ε)) * (f_n t ^ 2) + ε / 2 := by
      intro t _
      have hnn : 0 ≤ (f_n t - ε) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (1 / (2 * ε)) * (f_n t ^ 2) + ε / 2 - f_n t = (f_n t - ε) ^ 2 / (2 * ε) := by
        field_simp [hε_pos.ne']; try ring
      linarith
    have hint_sq : IntervalIntegrable
        (fun t : ℝ => (1 / (2 * ε)) * (f_n t ^ 2)) volume (-1) 1 :=
      (((hf_cont.pow 2).const_mul (1 / (2 * ε)))).intervalIntegrable (-1) 1
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hf_cont.intervalIntegrable (-1) 1)
      (hint_sq.add (intervalIntegrable_const (c := ε / 2)))
      ham_gm
    rw [intervalIntegral.integral_add hint_sq (intervalIntegrable_const (c := ε / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show (1 : ℝ) - (-1) = 2 by norm_num] at hm
    have hb2 : (∫ t in (-1 : ℝ)..1, f_n t ^ 2) ≤ K₂ * ε ^ 2 := by
      have h := hL2 X hX2
      have hpow2 : (X : ℝ) ^ (2 * (1 - 2 * σ - α_eff)) = ε ^ 2 := by
        dsimp only [ε]; rw [mul_comm 2 (1 - 2 * σ - α_eff), Real.rpow_mul hX_pos.le, Real.rpow_two]
      rwa [hpow2] at h
    have h1 : (1 / (2 * ε)) * (∫ t in (-1 : ℝ)..1, f_n t ^ 2) ≤ (K₂ / 2) * ε := by
      calc (1 / (2 * ε)) * (∫ t in (-1 : ℝ)..1, f_n t ^ 2)
          ≤ (1 / (2 * ε)) * (K₂ * ε ^ 2) := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = (K₂ / 2) * ε := by field_simp [hε_pos.ne']; try ring
    linarith [hm, h1, show (K₂ / 2) * ε + 2 * (ε / 2) = (K₂ / 2 + 1) * ε by ring]
  -- Combine with `unconditional_jetClearedModeTypeI_power_bound` on `[-1, 1]`.
  obtain ⟨K_I, hKI_pos, hKI⟩ :=
    unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hv0 hα0 hα_half huv
  let ω_fn : ℝ → ℝ := fun τ => -((k₀ : ℝ) * τ)
  have hω_cont : Continuous ω_fn := (continuous_const.mul continuous_id).neg
  set Ω : ℝ := |(k₀ : ℝ)|
  have hΩ_nn : 0 ≤ Ω := abs_nonneg _
  have hΩ_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, |ω_fn τ| ≤ Ω := by
    intro τ hτ
    dsimp only [ω_fn, Ω]; rw [abs_neg, abs_mul]
    have hτ_le1 : |τ| ≤ 1 := abs_le.mpr hτ
    exact (mul_le_mul_of_nonneg_left hτ_le1 (abs_nonneg _)).trans_eq (mul_one _)
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
  let pad_vm (k : ℕ) : ℝ :=
    ((∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ)) +
      2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) *
    (k : ℝ) ^ (2 * σ + α_eff - 1)
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := fun k => by
    dsimp only [pad_vm]
    have h1 : 0 ≤ ∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ 2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (by linarith)
    exact mul_nonneg (add_nonneg h1 h2) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_d : ℝ := (K₂ / 2 + 1) + 2 * K_I * (1 + Ω) + 2 * (∑ k ∈ Finset.range X₁, pad_vm k) + 1
  have hKd_pos : 0 < K_d := by
    dsimp only [K_d]
    have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    positivity
  have hdyad_L1 : ∀ X : ℕ, 2 ≤ X →
      (∫ τ in (-1 : ℝ)..1, ‖ratioVonMangoldtMode 2 (s_fn τ) X - ratioSmoothMode 2 (s_fn τ) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α_eff) := by
    intro X hX2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hrw_eq : (fun τ : ℝ => ‖ratioVonMangoldtMode 2 (s_fn τ) X - ratioSmoothMode 2 (s_fn τ) X‖) =
        fun τ : ℝ => ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X -
          CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ := by
      ext τ; rw [(ratioModes_two_eq (s_fn τ) X).1, (ratioModes_two_eq (s_fn τ) X).2]
    rw [hrw_eq]
    have hcont_vm : Continuous (fun τ : ℝ =>
        ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖) :=
      ((continuous_jetClearedMode_pieces (U := 1) (V := 1) hX1 σ hω_cont).1.sub
        (continuous_dyadicSmoothMode_line hσ1 hω_cont hX1)).norm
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
      have hcont_II : Continuous (fun τ : ℝ => ‖jetClearedDyadicTypeIIMode U_X V_X (s_fn τ) X‖) :=
        (continuous_jetClearedMode_pieces hX1 σ hω_cont).2.2.norm
      have hpt_tau : ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            (K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α_eff) +
              ‖jetClearedDyadicTypeIIMode U_X V_X (s_fn τ) X‖ := by
        intro τ hτ
        have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt V_X (s_fn τ)
        have heq : CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X =
            (jetClearedDyadicTypeIMode U_X V_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X) +
              jetClearedDyadicTypeIIMode U_X V_X (s_fn τ) X := by rw [hdecomp]; ring
        rw [heq]
        have htri := norm_add_le
          (jetClearedDyadicTypeIMode U_X V_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X)
          (jetClearedDyadicTypeIIMode U_X V_X (s_fn τ) X)
        have hw_le : 1 + |ω_fn τ| ≤ 1 + Ω := by linarith only [hΩ_bd τ hτ]
        have hbI : ‖jetClearedDyadicTypeIMode U_X V_X (s_fn τ) X -
            CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            (K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α_eff) :=
          (hKI (ω_fn τ) X hX2).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_le hKI_pos.le)
              (Real.rpow_nonneg hX_pos.le _))
        linarith only [htri, hbI]
      let c_I0 : ℝ := (K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α_eff)
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
        (hcont_vm.intervalIntegrable (-1) 1)
        ((intervalIntegrable_const (c := c_I0)).add (hcont_II.intervalIntegrable (-1) 1)) hpt_tau
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := c_I0))
          (hcont_II.intervalIntegrable (-1) 1),
        intervalIntegral.integral_const, smul_eq_mul,
        show (1 : ℝ) - (-1) = 2 by norm_num] at hm
      have hsfn_rw : ∀ τ : ℝ, s_fn τ =
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
        intro τ; dsimp only [s_fn, ω_fn]; push_cast; ring
      have hbII : (∫ τ in (-1 : ℝ)..1, ‖jetClearedDyadicTypeIIMode U_X V_X (s_fn τ) X‖) ≤
          (K₂ / 2 + 1) * (X : ℝ) ^ (1 - 2 * σ - α_eff) := by
        have hL1_II_X :
            (∫ τ in (-1 : ℝ)..1,
              ‖jetClearedDyadicTypeIIMode U_X V_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * τ : ℝ) : ℂ) * Complex.I) X‖) ≤
            (K₂ / 2 + 1) * (X : ℝ) ^ (1 - 2 * σ - α_eff) := hL1_II X hX2
        simp_rw [hsfn_rw]; exact hL1_II_X
      have hextra : 0 ≤ (2 * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) *
          (X : ℝ) ^ (1 - 2 * σ - α_eff) :=
        mul_nonneg (by
          have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
          positivity) (Real.rpow_nonneg hX_pos.le _)
      dsimp only [K_d]
      linarith [hm, hbII, hextra,
        show 2 * ((K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α_eff)) +
            (K₂ / 2 + 1) * (X : ℝ) ^ (1 - 2 * σ - α_eff) +
            (2 * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α_eff) =
          ((K₂ / 2 + 1) + 2 * K_I * (1 + Ω) + 2 * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) *
            (X : ℝ) ^ (1 - 2 * σ - α_eff) by ring]
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
      have hpt_le : ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α_eff) := by
        intro τ _
        have hs_re : (s_fn τ).re = 2 * σ := by simp [s_fn]
        have h1s_ne : 1 - s_fn τ ≠ 0 := by
          intro h0; have := congrArg Complex.re h0
          rw [Complex.sub_re, Complex.one_re, hs_re, Complex.zero_re] at this
          linarith only [this, hσ1]
        have hvm_raw : ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X‖ ≤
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
        have hsm_raw : ‖CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by
          have hcont_v : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ (-(s_fn τ)))
              volume (X : ℝ) (2 * (X : ℝ)) :=
            (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun v hv =>
              Or.inl (by simp; linarith [hX_pos, hv.1])).intervalIntegrable_of_Icc (by linarith)
          have hd_v : ∀ v ∈ Set.uIcc (X : ℝ) (2 * (X : ℝ)),
              HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s_fn τ) / (1 - s_fn τ))
                ((v : ℂ) ^ (-(s_fn τ))) v := by
            intro v hv; rw [Set.uIcc_of_le (by linarith)] at hv
            have hv0 : 0 < v := lt_of_lt_of_le hX_pos hv.1
            have hout : HasDerivAt (fun z : ℂ => z ^ (1 - s_fn τ))
                ((1 - s_fn τ) * (v : ℂ) ^ ((1 - s_fn τ) - 1) * 1) (v : ℂ) :=
              (hasDerivAt_id (v : ℂ)).cpow_const (Or.inl (by simpa using hv0))
            have hcomp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s_fn τ))
                ((1 - s_fn τ) * (v : ℂ) ^ ((1 - s_fn τ) - 1)) v := by
              change HasDerivAt ((fun z : ℂ => z ^ (1 - s_fn τ)) ∘ Complex.ofReal) _ v
              exact (hout.comp v (hasDerivAt_id v).ofReal_comp).congr_deriv (by push_cast; ring)
            exact (hcomp.div_const (1 - s_fn τ)).congr_deriv
              (by rw [show (1 : ℂ) - s_fn τ - 1 = -(s_fn τ) by ring, mul_div_cancel_left₀ _ h1s_ne])
          have hint_eq : (∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-(s_fn τ))) =
              CriticalBorn.dyadicSmoothMode (s_fn τ) X := by
            have h2X_cpow : ((2 * (X : ℝ) : ℝ) : ℂ) ^ (1 - s_fn τ) =
                (2 : ℂ) ^ (1 - s_fn τ) * (X : ℂ) ^ (1 - s_fn τ) := by
              have h2c : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num
              have hXc : ((X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
              have h2Xc : ((2 * (X : ℝ) : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (by positivity)
              rw [Complex.cpow_def_of_ne_zero h2Xc,
                show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
                show (X : ℂ) = ((X : ℝ) : ℂ) from (Complex.ofReal_natCast X).symm,
                Complex.cpow_def_of_ne_zero h2c, Complex.cpow_def_of_ne_zero hXc,
                ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log zero_le_two,
                ← Complex.ofReal_log hX_pos.le, Real.log_mul two_ne_zero hX_pos.ne',
                Complex.ofReal_add, ← Complex.exp_add]
              congr 1; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hcont_v, h2X_cpow]
            simp only [Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
            field_simp [h1s_ne]; try ring
          rw [← hint_eq]
          have hm := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (X : ℝ)) (b := 2 * (X : ℝ)) (f := fun v : ℝ => (v : ℂ) ^ (-(s_fn τ)))
            (C := (X : ℝ) ^ (-(2 * σ))) fun v hv => by
              rw [Set.uIoc_of_le (by linarith)] at hv
              have hv0 : 0 < v := lt_of_lt_of_le hX_pos hv.1.le
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.neg_re, hs_re]
              exact Real.rpow_le_rpow_of_nonpos hX_pos hv.1.le (by linarith)
          rw [abs_of_nonneg (by linarith), show 2 * (X : ℝ) - (X : ℝ) = (X : ℝ) by ring] at hm
          have hpow_id : (X : ℝ) ^ (-(2 * σ)) * (X : ℝ) = (X : ℝ) ^ (1 - 2 * σ) := by
            rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add hX_pos, Real.rpow_one]
          rw [hpow_id] at hm
          calc ‖∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-(s_fn τ))‖
              ≤ (X : ℝ) ^ (1 - 2 * σ) * 1 := by linarith
            _ ≤ (X : ℝ) ^ (1 - 2 * σ) * (2 / (1 - 2 * σ)) :=
                mul_le_mul_of_nonneg_left ((one_le_div (by linarith)).mpr (by linarith))
                  (Real.rpow_nonneg hX_pos.le _)
            _ = 2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) := by ring
        have htri := norm_sub_le
          (CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X)
          (CriticalBorn.dyadicSmoothMode (s_fn τ) X)
        have hscale :
            ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) +
              2 * (X : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) =
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α_eff) := by
          dsimp only [pad_vm]
          rw [mul_assoc, ← Real.rpow_add hX_pos,
            show (2 * σ + α_eff - 1) + (1 - 2 * σ - α_eff) = 0 by ring, Real.rpow_zero, mul_one]
        linarith
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
        (hcont_vm.intervalIntegrable (-1) 1) intervalIntegrable_const hpt_le
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (1 : ℝ) - (-1) = 2 by norm_num, ← mul_assoc] at hm
      have hK_ge : 2 * pad_vm X ≤ K_d := by
        dsimp only [K_d]
        have : 0 ≤ (K₂ / 2 + 1) + 2 * K_I * (1 + Ω) := by positivity
        nlinarith
      exact hm.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  -- Apply `weightedRatioSymbol_eq_zero_of_zeta_eq_zero` on `[-1, 1]` with `φ_star`.
  let φ_star : ℝ → ℂ := fun τ => star (ratioMellinSymbol 2 (ρ - s_fn τ))
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω_cont).mul continuous_const)
  have hΦ2_cont : Continuous (ratioMellinSymbol 2) :=
    (differentiable_ratioMellinSymbol (by omega : 2 ≤ 2)).1.continuous
  have hφ_cont : Continuous φ_star :=
    continuous_star.comp (hΦ2_cont.comp (continuous_const.sub hs_cont))
  have hw0 := weightedRatioSymbol_eq_zero_of_zeta_eq_zero (by omega : 2 ≤ 2) hσ0 hσ1
    (by norm_num : (-1 : ℝ) < 1) hΩ_nn hω_cont hΩ_bd hφ_cont hα0 hα_half hKd_pos hdyad_L1
    hρ_gt hζ
  have hint_normSq :
      (∫ τ in (-1 : ℝ)..1, ‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2) = 0 := by
    have hre0 := congrArg Complex.re hw0
    rw [Complex.zero_re] at hre0
    unfold weightedRatioSymbol at hre0
    change (∫ τ in (-1 : ℝ)..1, φ_star τ * ratioMellinSymbol 2 (ρ - s_fn τ)).re = 0 at hre0
    have hpt_re : (fun τ : ℝ => φ_star τ * ratioMellinSymbol 2 (ρ - s_fn τ)) =
        fun τ : ℝ => ((‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2 : ℝ) : ℂ) := by
      ext τ
      dsimp only [φ_star]
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hpt_re] at hre0
    rwa [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre0
  have hall_zero := eq_zero_on_Icc_of_lt_of_integral_eq_zero (by norm_num : (-1 : ℝ) < 1)
    ((hΦ2_cont.comp (continuous_const.sub hs_cont)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hint_normSq
  -- Compare `τ₁ = 0 ∈ [-1, 1]` and `τ₂ = min 1 (π / (|k₀| * log 2)) ∈ (0, 1] ⊆ [-1, 1]`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk0_abs_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set δ_t : ℝ := min 1 (Real.pi / (|(k₀ : ℝ)| * Real.log 2))
  have hδ_pos : 0 < δ_t := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ_t ≤ 1 := min_le_left _ _
  have h0_0 : ratioMellinSymbol 2 (ρ - s_fn 0) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero 0 ⟨by norm_num, by norm_num⟩))
  have h0_δ : ratioMellinSymbol 2 (ρ - s_fn δ_t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero δ_t ⟨by linarith, hδ_le1⟩))
  obtain ⟨m₁, _, hm₁⟩ := (ratioMellinSymbol_eq_zero_iff (by omega : 2 ≤ 2)).mp h0_0
  obtain ⟨m₂, _, hm₂⟩ := (ratioMellinSymbol_eq_zero_iff (by omega : 2 ≤ 2)).mp h0_δ
  have hdiff_s : s_fn δ_t - s_fn 0 = (ρ - s_fn 0) - (ρ - s_fn δ_t) := by ring
  have him_diff := congrArg Complex.im hdiff_s
  rw [hm₁, hm₂] at him_diff
  simp only [s_fn, ω_fn, Nat.cast_ofNat, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
    add_zero, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, zero_add] at him_diff
  have hrel : -((k₀ : ℝ) * δ_t) = 2 * Real.pi * ((m₁ - m₂ : ℤ) : ℝ) / Real.log 2 := by
    push_cast; field_simp [hlog2_pos.ne'] at him_diff ⊢; linarith
  have habs_rel := congrArg abs hrel
  rw [abs_neg, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos, abs_of_pos hδ_pos] at habs_rel
  have hprod_pos : 0 < |(k₀ : ℝ)| * δ_t := mul_pos hk0_abs_pos hδ_pos
  have hprod_le : |(k₀ : ℝ)| * δ_t ≤ Real.pi / Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (Real.pi / (|(k₀ : ℝ)| * Real.log 2)))
      hk0_abs_pos.le
    have heq : |(k₀ : ℝ)| * (Real.pi / (|(k₀ : ℝ)| * Real.log 2)) = Real.pi / Real.log 2 := by
      field_simp [hk0_abs_pos.ne', hlog2_pos.ne']
    rwa [heq] at h1
  rcases eq_or_ne (m₁ - m₂) 0 with hzero | hnz
  · rw [hzero, Int.cast_zero, abs_zero, mul_zero, zero_div] at habs_rel
    linarith only [hprod_pos, habs_rel]
  · have hm_ge1 : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnz
    have hrhs_ge : 2 * Real.pi / Real.log 2 ≤ 2 * Real.pi * |((m₁ - m₂ : ℤ) : ℝ)| / Real.log 2 := by
      rw [div_le_div_iff_of_pos_right hlog2_pos]; nlinarith [Real.pi_pos, hm_ge1]
    have hpi_lt : Real.pi / Real.log 2 < 2 * Real.pi / Real.log 2 := by
      rw [div_lt_div_iff_of_pos_right hlog2_pos]; linarith [Real.pi_pos]
    linarith

/-- **Sub-critical power-bandwidth `0 ≤ θ < 2α` zero-free strip forcing across ALL `0 < σ < 1 / 2`:**
while `θ > 2α` decays unconditionally without `ζ`-input (`zetaFree_jetClearedTypeII_rms_tendsto_zero_of_two_mul_alpha_lt`),
for **every** `0 ≤ θ < 2α`, `0 < α < 1 / 2`, `0 < σ < 1 / 2`, `k₀ ≠ 0`, and `u > 0, v > 0` with
`u + v < 1 - (α - θ / 2)` (including `u = v = (1 - α) / 3`), growing-window mean-square decay
`jetClearedGrowingClockMeanSq σ k₀ U_X V_X X (X^θ) ≤ K X^{2(1 - 2σ - α)}` across `X ≥ 2` forces
`zeroReSup ≤ 1 - (α - θ / 2) < 1`. -/
theorem zeroReSup_le_of_subcritical_growingClock_typeII
    {σ α θ u v K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (_hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθ_lt : θ < 2 * α)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v < 1 - (α - θ / 2))
    (hK : 0 < K)
    (hgrow : ∀ X : ℕ, 2 ≤ X →
      jetClearedGrowingClockMeanSq σ k₀
        (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X ((X : ℝ) ^ θ) ≤
        K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) :
    _root_.RHTower.zeroReSup ≤ 1 - (α - θ / 2) := by
  set α_eff : ℝ := α - θ / 2
  have hα_eff0 : 0 < α_eff := by dsimp only [α_eff]; linarith
  have hα_eff_half : α_eff < 1 / 2 := by dsimp only [α_eff]; linarith
  refine zeroReSup_le_of_unitWindow_L2_typeII hσ0 hσ1 hk₀ hα_eff0 hα_eff_half hu0 hv0 huv
    (show 0 < 2 * K by positivity) fun X hX2 => ?_
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  set T_X : ℝ := (X : ℝ) ^ θ
  have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hX_ge1 hθ0
  have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
  let g_sq (t : ℝ) : ℝ :=
    ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊)
      (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
  have hg_cont : Continuous g_sq := by
    dsimp only [g_sq]
    have hfun : ∀ t : ℝ,
        (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
      intro t; push_cast; ring
    simp_rw [hfun]
    exact ((continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
      (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
  -- Monotonicity of nonnegative interval integral from `[-1, 1]` to `[-T_X, T_X]` (`1 ≤ T_X`).
  have hsub_int : (∫ t in (-1 : ℝ)..1, g_sq t) ≤ ∫ t in (-T_X)..T_X, g_sq t := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (-T_X) (-1)) (hg_cont.intervalIntegrable (-1) 1)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable (-T_X) 1) (hg_cont.intervalIntegrable 1 T_X)
    have hnn_l : 0 ≤ ∫ t in (-T_X)..(-1), g_sq t :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hnn_r : 0 ≤ ∫ t in (1 : ℝ)..T_X, g_sq t :=
      intervalIntegral.integral_nonneg hT_ge1 fun _ _ => sq_nonneg _
    linarith
  have hg_X := hgrow X hX2
  unfold jetClearedGrowingClockMeanSq at hg_X
  have hfull_le : (∫ t in (-T_X)..T_X, g_sq t) ≤ (2 * T_X) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by
    have hm := mul_le_mul_of_nonneg_left hg_X (by positivity : 0 ≤ 2 * T_X)
    have hcancel : (2 * T_X) * ((1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t) =
        ∫ t in (-T_X)..T_X, g_sq t := by
      field_simp [hT_pos.ne']
    rwa [hcancel] at hm
  calc (∫ t in (-1 : ℝ)..1, g_sq t)
      ≤ (2 * T_X) * (K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := hsub_int.trans hfull_le
    _ = 2 * K * ((X : ℝ) ^ θ * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) := by dsimp only [T_X]; ring
    _ = 2 * K * (X : ℝ) ^ (2 * (1 - 2 * σ - α_eff)) := by
        rw [← Real.rpow_add hX_pos]; congr 2; dsimp only [α_eff]; ring

/-- **Proportional sub-critical bandwidth consequence (`θ = 2 c α`, `0 ≤ c < 1`):**
if at a fixed sub-critical proportion `0 ≤ c < 1` (`θ = 2 c α < 2α`), growing-window mean-square
decay holds across all `0 < α < 1 / 2` along `U_X = max 1 ⌊X^{(1 - α) / 3}⌋₊`, then
`zeroReSup ≤ (1 + c) / 2 < 1` (and at `c = 0`, `RiemannHypothesis` holds). -/
theorem zeroReSup_le_of_proportional_subcritical_growingClock_typeII
    {σ c : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c < 1) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    (hall : ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
        let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
        jetClearedGrowingClockMeanSq σ k₀ U_X U_X X ((X : ℝ) ^ (2 * c * α)) ≤
          K * (X : ℝ) ^ (2 * (1 - 2 * σ - α))) :
    _root_.RHTower.zeroReSup ≤ (1 + c) / 2 := by
  by_contra hgt
  replace hgt : (1 + c) / 2 < _root_.RHTower.zeroReSup := not_le.mp hgt
  have hsup_le1 := _root_.RHTower.zeroReSup_le_one
  -- Pick `α ∈ (0, 1 / 2)` close enough to `1 / 2` that `1 - (1 - c) * α < zeroReSup`.
  set δ : ℝ := (_root_.RHTower.zeroReSup - (1 + c) / 2) / (2 * (1 - c))
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  set α : ℝ := 1 / 2 - min δ (1 / 4)
  have hα0 : 0 < α := by
    have : min δ (1 / 4) ≤ 1 / 4 := min_le_right _ _
    dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := by
    have : 0 < min δ (1 / 4) := lt_min hδ_pos (by norm_num)
    dsimp only [α]; linarith
  obtain ⟨K, hK_pos, hK⟩ := hall α hα0 hα_half
  set u : ℝ := (1 - α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hθ0 : 0 ≤ 2 * c * α := by positivity
  have hθ_lt : 2 * c * α < 2 * α := by nlinarith
  have huv : u + u < 1 - (α - (2 * c * α) / 2) := by
    dsimp only [u]; nlinarith
  have hle := zeroReSup_le_of_subcritical_growingClock_typeII hσ0 hσ1 hk₀ hα0 hα_half
    hθ0 hθ_lt hu0 hu0 huv hK_pos hK
  have h1c_le : (1 - c) * min δ (1 / 4) ≤ (_root_.RHTower.zeroReSup - (1 + c) / 2) / 2 := by
    have hm : min δ (1 / 4) ≤ δ := min_le_left _ _
    calc (1 - c) * min δ (1 / 4) ≤ (1 - c) * δ := mul_le_mul_of_nonneg_left hm (by linarith)
      _ = (_root_.RHTower.zeroReSup - (1 + c) / 2) / 2 := by
          dsimp only [δ]; field_simp [(show (1 - c) ≠ 0 by linarith)]; try ring
  have htarget_lt : 1 - (α - (2 * c * α) / 2) < _root_.RHTower.zeroReSup := by
    have hid : 1 - (α - (2 * c * α) / 2) = (1 + c) / 2 + (1 - c) * min δ (1 / 4) := by
      dsimp only [α]; ring
    rw [hid]; linarith
  linarith

/-! ### Part 4: Exact All-Strip Polylogarithmic Growing-Window `IsRuler` (`T_X = (log(4 X))^A`) -/

lemma exists_polylog_div_rpow_bound (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 2 ≤ X →
      (Real.log (4 * (X : ℝ))) ^ A ≤ B * (X : ℝ) ^ δ := by
  -- Choose `m : ℕ` with `A ≤ m` (`m ≥ 1`), use `log(4 X) ≥ 1` so `(log(4 X))^A ≤ (log(4 X))^m`,
  -- and `(log(4 X))^m / X^δ → 0`.
  obtain ⟨m, hm⟩ := exists_nat_gt (max A 1)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right A 1) hm
    exact_mod_cast this.le
  have hA_le_m : A ≤ (m : ℝ) := (le_max_left A 1).trans hm.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hlim : Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ m / (X : ℝ) ^ δ) atTop (𝓝 0) := by
    have h1 := (((isLittleO_log_rpow_atTop (div_pos hδ hm_pos)).tendsto_div_nhds_zero.comp
      h4).pow m).const_mul ((4 : ℝ) ^ δ)
    rw [zero_pow (by omega : m ≠ 0), mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (δ / (m : ℝ))) m,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hm_pos.ne',
      Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iic_mem_nhds zero_lt_one))
  let head_b (k : ℕ) : ℝ := (Real.log (4 * (k : ℝ))) ^ A
  set B : ℝ := 1 + ∑ k ∈ Finset.range X₀, |head_b k|
  refine ⟨B, by
      dsimp only [B]
      have : 0 ≤ ∑ k ∈ Finset.range X₀, |head_b k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith,
    fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    have : 0 ≤ ∑ k ∈ Finset.range X₀, |head_b k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  by_cases hge : X₀ ≤ X
  · have hle1 : (Real.log (4 * (X : ℝ))) ^ m / (X : ℝ) ^ δ ≤ 1 := hX₀ X hge
    have hm_pow : (Real.log (4 * (X : ℝ))) ^ A ≤ (Real.log (4 * (X : ℝ))) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA_le_m
    have h1 : (Real.log (4 * (X : ℝ))) ^ m ≤ (X : ℝ) ^ δ :=
      (div_le_one (Real.rpow_pos_of_pos hX_pos δ)).mp hle1
    calc (Real.log (4 * (X : ℝ))) ^ A
        ≤ 1 * (X : ℝ) ^ δ := (hm_pow.trans h1).trans_eq (one_mul _).symm
      _ ≤ B * (X : ℝ) ^ δ := mul_le_mul_of_nonneg_right hB_ge1 (Real.rpow_nonneg hX_pos.le δ)
  · have hmem : X ∈ Finset.range X₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
    have hle_sum : head_b X ≤ ∑ k ∈ Finset.range X₀, |head_b k| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |head_b k|)
        (fun _ _ => abs_nonneg _) hmem)
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ.le
    calc (Real.log (4 * (X : ℝ))) ^ A = head_b X := rfl
      _ ≤ B * 1 := by dsimp only [B]; linarith
      _ ≤ B * (X : ℝ) ^ δ := mul_le_mul_of_nonneg_left hpow_ge1 (by linarith)

/-- **All-strip polylogarithmic growing-window pure Type-II `IsRuler` (`A ≥ 0`, `0 < σ < 1 / 2`, `k₀ ≠ 0`):**
for **every** growth exponent `A ≥ 0` (`T_X = (log(4 X))^A → ∞` for `A > 0`),
`PolylogGrowingClockL2TypeIIReading σ A k₀` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`. -/
theorem isRuler_polylogGrowingClockL2TypeIIReading
    {σ A : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (PolylogGrowingClockL2TypeIIReading σ A k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · -- Forward (`zeroReSup ≤ 1 / 2 + β ⇒ PolylogGrowingClockL2TypeIIReading σ A k₀ β`):
    intro hsup α hα0 hα_lt
    set δ : ℝ := min (((1 / 2 - β) - α) / 2) ((1 - α) / 6)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set α' : ℝ := α + δ
    have hα'0 : 0 < α' := by dsimp only [α']; linarith
    have hα'_lt : α' < 1 / 2 - β := by
      have : δ ≤ ((1 / 2 - β) - α) / 2 := min_le_left _ _
      dsimp only [α']; linarith
    have hα'_half : α' < 1 / 2 := by linarith
    set u : ℝ := (1 - α) / 3
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have huv' : u + u < 1 - α' := by
      have : δ ≤ (1 - α) / 6 := min_le_right _ _
      dsimp only [u, α']; linarith
    obtain ⟨K_I, hKI_pos, hKI⟩ :=
      unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hu0 hα'0 hα'_half huv'
    obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
      dyadicVonMangoldtMode_bound_of_zeroReSup_lt hσ0 hσ1 hα'0 hα'_half (by linarith)
    obtain ⟨B_log, hBlog_pos, hBlog⟩ := exists_polylog_div_rpow_bound A hδ_pos
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_II (k : ℕ) : ℝ :=
      let U_k := max 1 ⌊(k : ℝ) ^ u⌋₊
      (∑ n ∈ Finset.Ico k (2 * k), |jetClearedTypeIICoeff U_k U_k n|) *
        (k : ℝ) ^ (2 * σ + α - 1)
    have hpad_nn : ∀ k : ℕ, 0 ≤ pad_II k := fun k =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    set M_amp : ℝ := (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log +
      (∑ k ∈ Finset.range X₁, pad_II k) + 1
    refine ⟨M_amp ^ 2, by
        dsimp only [M_amp]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_II k := Finset.sum_nonneg fun k _ => hpad_nn k
        positivity,
      fun X hX2 => ?_⟩
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    set T_X : ℝ := (Real.log (4 * (X : ℝ))) ^ A
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
      have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
      have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hlog_ge1 hA0
    have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
    -- Pointwise bound on `[-T_X, T_X]`: `‖jetClearedDyadicTypeIIMode ...‖ ≤ M_amp * X^{1 - 2σ - α}`.
    have hpt_X : ∀ t ∈ Set.Icc (-T_X) T_X,
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
        M_amp * (X : ℝ) ^ (1 - 2 * σ - α) := by
      intro t ht_m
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
        set ω : ℝ := -((k₀ : ℝ) * t)
        have hs_eq : (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
          dsimp only [ω]; push_cast; ring
        rw [hs_eq]
        set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s
        have heq_II : jetClearedDyadicTypeIIMode U_X U_X s X =
            (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
              (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X) := by
          rw [hdecomp]; ring
        rw [heq_II]
        have htri := norm_sub_le
          (CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X)
          (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)
        have hb1 := hKvm ω X hX2
        have hb2 := hKI ω X hX2
        have hω_le : 1 + |ω| ≤ (1 + |(k₀ : ℝ)|) * T_X := by
          dsimp only [ω]; rw [abs_neg, abs_mul]
          have ht_abs : |t| ≤ T_X := abs_le.mpr ht_m
          have h1 : |(k₀ : ℝ)| * |t| ≤ |(k₀ : ℝ)| * T_X :=
            mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
          nlinarith [hT_ge1]
        have hTX_rpow : T_X * (X : ℝ) ^ (1 - 2 * σ - α') ≤ B_log * (X : ℝ) ^ (1 - 2 * σ - α) := by
          calc T_X * (X : ℝ) ^ (1 - 2 * σ - α')
              ≤ (B_log * (X : ℝ) ^ δ) * (X : ℝ) ^ (1 - 2 * σ - α') :=
                mul_le_mul_of_nonneg_right (hBlog X hX2) (Real.rpow_nonneg hX_pos.le _)
            _ = B_log * ((X : ℝ) ^ δ * (X : ℝ) ^ (1 - 2 * σ - α')) := by ring
            _ = B_log * (X : ℝ) ^ (1 - 2 * σ - α) := by
                rw [← Real.rpow_add hX_pos]; congr 2; dsimp only [α']; ring
        have hM_ge : (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log ≤ M_amp := by
          dsimp only [M_amp]; linarith
        calc ‖(CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X) -
                (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)‖
            ≤ (K_vm + K_I) * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') := by
              linarith [htri, hb1, hb2,
                show K_vm * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') +
                    K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') =
                  (K_vm + K_I) * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α') by ring]
          _ ≤ (K_vm + K_I) * ((1 + |(k₀ : ℝ)|) * T_X) * (X : ℝ) ^ (1 - 2 * σ - α') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hω_le (by positivity))
                (Real.rpow_nonneg hX_pos.le _)
          _ = ((K_vm + K_I) * (1 + |(k₀ : ℝ)|)) * (T_X * (X : ℝ) ^ (1 - 2 * σ - α')) := by ring
          _ ≤ ((K_vm + K_I) * (1 + |(k₀ : ℝ)|)) * (B_log * (X : ℝ) ^ (1 - 2 * σ - α)) :=
              mul_le_mul_of_nonneg_left hTX_rpow (by positivity)
          _ = ((K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log) * (X : ℝ) ^ (1 - 2 * σ - α) := by ring
          _ ≤ M_amp * (X : ℝ) ^ (1 - 2 * σ - α) :=
              mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hX_pos.le _)
      · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
        have hle_sum : pad_II X ≤ ∑ k ∈ Finset.range X₁, pad_II k :=
          Finset.single_le_sum (f := pad_II) (fun k _ => hpad_nn k) hmem
        have hraw :
            ‖jetClearedDyadicTypeIIMode U_X U_X
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ≤
            ∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n| := by
          unfold jetClearedDyadicTypeIIMode jetClearedTypeIICoeff
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1)]
          simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
          exact mul_le_of_le_one_right (abs_nonneg _)
            ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
              (by linarith)).trans_eq (Real.rpow_zero _))
        have hscale :
            (∑ n ∈ Finset.Ico X (2 * X), |jetClearedTypeIICoeff U_X U_X n|) =
              pad_II X * (X : ℝ) ^ (1 - 2 * σ - α) := by
          dsimp only [pad_II, U_X]
          rw [mul_assoc, ← Real.rpow_add hX_pos,
            show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
        have hM_ge : pad_II X ≤ M_amp := by
          dsimp only [M_amp]
          have : 0 ≤ (K_vm + K_I) * (1 + |(k₀ : ℝ)|) * B_log := by positivity
          linarith
        exact (hraw.trans_eq hscale).trans
          (mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hX_pos.le _))
    -- Square and average over `[-T_X, T_X]`.
    unfold jetClearedGrowingClockMeanSq
    have hcont_sq : Continuous (fun t : ℝ =>
        ‖jetClearedDyadicTypeIIMode U_X U_X
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2) := by
      have hfun : ∀ t : ℝ,
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
            (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        intro t; push_cast; ring
      simp_rw [hfun]
      exact ((continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
        (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T_X ≤ T_X)
      (hcont_sq.intervalIntegrable (-T_X) T_X) intervalIntegrable_const
      (fun t ht_m => pow_le_pow_left₀ (norm_nonneg _) (hpt_X t ht_m) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show T_X - (-T_X) = 2 * T_X by ring, mul_pow,
      ← Real.rpow_natCast ((X : ℝ) ^ (1 - 2 * σ - α)) 2,
      ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat, mul_comm (1 - 2 * σ - α) 2] at hm
    calc (1 / (2 * T_X)) * ∫ t in (-T_X)..T_X,
          ‖jetClearedDyadicTypeIIMode U_X U_X
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
        ≤ (1 / (2 * T_X)) * ((2 * T_X) * (M_amp ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = M_amp ^ 2 * (X : ℝ) ^ (2 * (1 - 2 * σ - α)) := by
          field_simp [hT_pos.ne']
  · -- Reverse (`PolylogGrowingClockL2TypeIIReading σ A k₀ β ⇒ zeroReSup ≤ 1 / 2 + β`):
    intro hread
    by_contra hgt
    replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
    have hsup_le1 := _root_.RHTower.zeroReSup_le_one
    set gap : ℝ := _root_.RHTower.zeroReSup - (1 / 2 + β)
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    set α_eff : ℝ := (1 - _root_.RHTower.zeroReSup) + gap / 3
    set α' : ℝ := (1 - _root_.RHTower.zeroReSup) + 2 * (gap / 3)
    have hα_eff0 : 0 < α_eff := by dsimp only [α_eff]; linarith
    have hα_eff_lt_α' : α_eff < α' := by dsimp only [α_eff, α']; linarith
    have hα'_lt : α' < 1 / 2 - β := by dsimp only [α', gap]; linarith
    have hα_eff_half : α_eff < 1 / 2 := by linarith
    have hα'_half : α' < 1 / 2 := by linarith
    obtain ⟨K', hK'_pos, hK'⟩ := hread α' (by linarith) hα'_lt
    obtain ⟨B_log, hBlog_pos, hBlog⟩ :=
      exists_polylog_div_rpow_bound A (show 0 < 2 * (α' - α_eff) by linarith)
    set u' : ℝ := (1 - α') / 3
    have hu'0 : 0 < u' := by dsimp only [u']; linarith
    have huv' : u' + u' < 1 - α_eff := by dsimp only [u']; linarith
    have hle_sup := zeroReSup_le_of_unitWindow_L2_typeII hσ0 hσ1 hk₀ hα_eff0 hα_eff_half
      hu'0 hu'0 huv' (show 0 < 2 * K' * B_log by positivity) fun X hX2 => by
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        set T_X : ℝ := (Real.log (4 * (X : ℝ))) ^ A
        have hlog_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
          have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
          have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
          have h := Real.log_le_log (Real.exp_pos 1) hexp
          rwa [Real.log_exp] at h
        have hT_ge1 : 1 ≤ T_X := Real.one_le_rpow hlog_ge1 hA0
        have hT_pos : 0 < T_X := lt_of_lt_of_le zero_lt_one hT_ge1
        let g_sq (t : ℝ) : ℝ :=
          ‖jetClearedDyadicTypeIIMode (max 1 ⌊(X : ℝ) ^ u'⌋₊) (max 1 ⌊(X : ℝ) ^ u'⌋₊)
            (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) X‖ ^ 2
        have hg_cont : Continuous g_sq := by
          dsimp only [g_sq]
          have hfun : ∀ t : ℝ,
              (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * t : ℝ) : ℂ) * Complex.I) =
                (((2 * σ : ℝ) : ℂ) + ((-((k₀ : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
            intro t; push_cast; ring
          simp_rw [hfun]
          exact ((continuous_jetClearedMode_pieces (by omega : 1 ≤ X) σ
            (continuous_const.mul continuous_id).neg).2.2.norm).pow 2
        have hsub_int : (∫ t in (-1 : ℝ)..1, g_sq t) ≤ ∫ t in (-T_X)..T_X, g_sq t := by
          have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable (-T_X) (-1)) (hg_cont.intervalIntegrable (-1) 1)
          have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable (-T_X) 1) (hg_cont.intervalIntegrable 1 T_X)
          have hnn_l : 0 ≤ ∫ t in (-T_X)..(-1), g_sq t :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
          have hnn_r : 0 ≤ ∫ t in (1 : ℝ)..T_X, g_sq t :=
            intervalIntegral.integral_nonneg hT_ge1 fun _ _ => sq_nonneg _
          linarith
        have hg_X := hK' X hX2
        unfold jetClearedGrowingClockMeanSq at hg_X
        have hfull_le : (∫ t in (-T_X)..T_X, g_sq t) ≤
            (2 * T_X) * (K' * (X : ℝ) ^ (2 * (1 - 2 * σ - α'))) := by
          have hm := mul_le_mul_of_nonneg_left hg_X (by positivity : 0 ≤ 2 * T_X)
          have hcancel : (2 * T_X) * ((1 / (2 * T_X)) * ∫ t in (-T_X)..T_X, g_sq t) =
              ∫ t in (-T_X)..T_X, g_sq t := by
            field_simp [hT_pos.ne']
          rwa [hcancel] at hm
        calc (∫ t in (-1 : ℝ)..1, g_sq t)
            ≤ (2 * T_X) * (K' * (X : ℝ) ^ (2 * (1 - 2 * σ - α'))) := hsub_int.trans hfull_le
          _ ≤ (2 * (B_log * (X : ℝ) ^ (2 * (α' - α_eff)))) *
                (K' * (X : ℝ) ^ (2 * (1 - 2 * σ - α'))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hBlog X hX2) zero_le_two)
                (by positivity)
          _ = 2 * K' * B_log *
                ((X : ℝ) ^ (2 * (α' - α_eff)) * (X : ℝ) ^ (2 * (1 - 2 * σ - α'))) := by ring
          _ = (2 * K' * B_log) * (X : ℝ) ^ (2 * (1 - 2 * σ - α_eff)) := by
              rw [← Real.rpow_add hX_pos]; congr 2; ring
    dsimp only [α_eff] at hle_sup
    linarith

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for `PolylogGrowingClockL2TypeIIReading`
across all `A ≥ 0`, `0 < σ < 1 / 2`, `k₀ ≠ 0`.** -/
theorem polylogGrowingClockL2TypeIIReading_sub_69993_seed
    {σ A : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    PolylogGrowingClockL2TypeIIReading σ A k₀ (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := zeroReSup_le_69993_div_80000
    linarith
  exact (isRuler_polylogGrowingClockL2TypeIIReading hσ0 hσ1 hA0 hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le

/-- **All-strip polylogarithmic growing-window `RiemannHypothesis` equivalence
(`A ≥ 0`, `0 < σ < 1 / 2`, `k₀ ≠ 0`):**
`PolylogGrowingClockL2TypeIIReading σ A k₀ 0 ↔ RiemannHypothesis`, even for unboundedly growing
clock windows `T_X = (log(4 X))^A → ∞` (`A > 0`). -/
theorem polylogGrowingClockL2TypeIIReading_zero_iff_riemannHypothesis
    {σ A : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (hA0 : 0 ≤ A)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    PolylogGrowingClockL2TypeIIReading σ A k₀ 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_polylogGrowingClockL2TypeIIReading hσ0 hσ1 hA0 hk₀ 0
      ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

#print axioms abs_jetClearedTypeIICoeff_le_divisor_mul_log
#print axioms sum_dyadic_jetClearedTypeIICoeff_sq_le
#print axioms jetClearedDyadicTypeIIMode_growingClock_meanSquare_le
#print axioms zetaFree_jetClearedTypeII_critical_boundary_polylog
#print axioms zetaFree_jetClearedTypeII_rms_tendsto_zero_of_two_mul_alpha_lt
#print axioms zeroReSup_le_of_subcritical_growingClock_typeII
#print axioms zeroReSup_le_of_proportional_subcritical_growingClock_typeII
#print axioms isRuler_polylogGrowingClockL2TypeIIReading
#print axioms polylogGrowingClockL2TypeIIReading_sub_69993_seed
#print axioms polylogGrowingClockL2TypeIIReading_zero_iff_riemannHypothesis

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
end
