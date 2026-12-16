import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BertrandPoleObstructionAndBarbanVehovConvergence
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.VaughanEntanglementAndZetaFreeBandwidthPhaseDiagram
import GaloisForLFunctions.RHTower.ChebyshevErrorExponentLaw

/-!
# Two-Octave Jet-Cleared Barban–Vehov Möbius Weights, Elimination of the `α = 1 / 3` Vaughan Entanglement Barrier, and the Pure Type-II `IsRuler`

This module resolves the mathematical mechanism behind `#vaughan-dyadic-decoupling`
(`vaughan_decoupled_decay_impossible_above_one_third` and
`rh_vaughan_dyadic_typeII_unbounded_above_one_third` in
`VaughanEntanglementAndZetaFreeBandwidthPhaseDiagram`) and eliminates the `α = 1 / 3` decoupling
barrier by clearing the full two-term `s = 1` pole jet of the truncated Möbius factor:

1. **Two-octave jet-cleared Barban–Vehov Möbius weight `jetClearedMoebius V`
   (`jetClearedOctaveSeparation`, `jetClearedMoebius_doubleJet_annihilation`,
   `exists_jetClearedMoebius_uniform_bound`, `jetClearedDualFactor_properties`)**:
   - Balancing constant harmonic weights across the separated octaves `(V, 4V]` and `(8V, 32V]`
     (whose harmonic-mean logarithms stay separated by `≥ log 2` for every `V ≥ 1`) produces an
     arithmetic function `jetClearedMoebius V` supported on `[1, 32 V]` that agrees identically with
     `μ(d)` on `1 ≤ d ≤ V`, annihilates `(1 - ζ * jetClearedMoebius V) m = 0` on `1 ≤ m ≤ V`, and
     satisfies **both** `∑_{1 ≤ d ≤ 32 V} μ̂_V(d) / d = 0` and
     `-∑_{1 ≤ d ≤ 32 V} μ̂_V(d) (log d) / d = 1` identically at every `V ≥ 1`, with a `V`-uniform
     supremum bound `|jetClearedMoebius V d| ≤ C_BV`, divisor bound
     `|(1 - ζ * jetClearedMoebius V) m| ≤ (C_BV + 1) d(m)`, and bounded summatory drift
     `|∑_{1 ≤ m ≤ Y} (1 - ζ * jetClearedMoebius V) m| ≤ 32 C_BV V + 1`.

2. **Exact dyadic block decomposition and unconditional Type-I main-term recovery
   (`dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII`, `abs_jetClearedVaughanTypeI_sub_X_le`)**:
   - On `[X, 2 X)` (`U < X`), `∑_{X ≤ n < 2 X} Λ(n)` splits identically into
     `jetClearedVaughanTypeI U V X + jetClearedVaughanTypeII U V X`, where `jetClearedVaughanTypeII`
     is strictly bilinear (`a > U`, `b > V`).
   - Because both `s = 1` pole-jet defects vanish identically, `|jetClearedVaughanTypeI U V X - X|`
     collapses unconditionally for all `32 U V ≤ X` (`U, V ≥ 1`) to `O(U V log(4 X))` with **zero**
     `moebiusHarmonicSum V` or log-derivative residual.

3. **Elimination of the `α = 1 / 3` decoupling wall and the pure Type-II `IsRuler`
   (`rh_jetClearedVaughanTypeII_decoupled_all_alpha`, `isRuler_balancedJetClearedTypeIIReading`,
   `balancedJetClearedTypeIIReading_sub_69993_seed`,
   `balancedJetClearedTypeIIReading_zero_iff_riemannHypothesis`)**:
   - Across **all** `0 < α < 1 / 2` — specifically throughout `1 / 3 < α < 1 / 2` where sharp
     `vaughanDyadicTypeII` has unbounded normalized excursions under `RiemannHypothesis` — and all
     `u > 0, v > 0` with `u + v < 1 - α`, `|jetClearedVaughanTypeI U_X V_X X - X| = O(X^{1 - α})`
     holds unconditionally, while `RiemannHypothesis` makes **both** the dyadic von Mangoldt deficit
     and `jetClearedVaughanTypeII U_X V_X X` simultaneously `O(X^{1 - α})`.
   - Along the balanced schedule `u = v = (1 - α) / 3`, pure Type-II power decay
     `|jetClearedVaughanTypeII U_X V_X X| = O_α(X^{1 - α})` across `0 < α < 1 / 2 - β` is an exact
     `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`, unconditionally satisfied at
     `β = 29993 / 80000` and unconditionally equivalent to `RiemannHypothesis` at `β = 0`.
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

theorem zeroReSup_le_69993_div_80000 : _root_.RHTower.zeroReSup ≤ 69993 / 80000 := by
  refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
  by_contra hgt
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
    (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)

@[simp] theorem af_sub_apply {R : Type*} [AddGroup R] (f g : ArithmeticFunction R) (n : ℕ) :
    (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

/-! ### Part 1: Two-Octave Jet-Cleared Barban–Vehov Möbius Weight `jetClearedMoebius` -/

/-- Harmonic mass `∑_{V < d ≤ 4 V} 1 / d` of the lower octave `(V, 4 V]`. -/
def lowerOctaveHarmonic (V : ℕ) : ℝ :=
  harmonicTailWindow V

/-- Harmonic mass `∑_{8 V < d ≤ 32 V} 1 / d` of the separated upper octave `(8 V, 32 V]`. -/
def upperOctaveHarmonic (V : ℕ) : ℝ :=
  harmonicTailWindow (8 * V)

/-- Harmonic-mean logarithm on `(V, 4 V]`. -/
def lowerOctaveMeanLog (V : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc (V + 1) (4 * V), Real.log (d : ℝ) / (d : ℝ)) / lowerOctaveHarmonic V

/-- Harmonic-mean logarithm on `(8 V, 32 V]`. -/
def upperOctaveMeanLog (V : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), Real.log (d : ℝ) / (d : ℝ)) / upperOctaveHarmonic V

/-- Truncated Möbius log-derivative partial sum `-∑_{1 ≤ d ≤ V} μ(d) (log d) / d`. -/
def moebiusLogHarmonicPartial (V : ℕ) : ℝ :=
  -(∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ))

/-- Upper-octave jet-clearing coefficient `c₂(V)`. -/
def jetClearedCoeffUpper (V : ℕ) : ℝ :=
  (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * lowerOctaveMeanLog V - 1) /
    (upperOctaveMeanLog V - lowerOctaveMeanLog V)

/-- Lower-octave jet-clearing coefficient `c₁(V) = -M₀(V) - c₂(V)`. -/
def jetClearedCoeffLower (V : ℕ) : ℝ :=
  -harmonicMoebiusPartial V - jetClearedCoeffUpper V

/-- **Two-octave jet-cleared Barban–Vehov Möbius weight `μ̂_V`:**
agrees with `μ(d)` on `1 ≤ d ≤ V`, takes constant harmonic-normalized values on `(V, 4 V]` and
`(8 V, 32 V]`, and vanishes on `(4 V, 8 V]` and `(32 V, ∞)`. -/
def jetClearedMoebius (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d =>
    if d = 0 then 0
    else if d ≤ V then (ArithmeticFunction.moebius d : ℝ)
    else if d ≤ 4 * V then jetClearedCoeffLower V / lowerOctaveHarmonic V
    else if 8 * V < d ∧ d ≤ 32 * V then jetClearedCoeffUpper V / upperOctaveHarmonic V
    else 0,
   if_pos rfl⟩

/-- Associated Type-II sieve factor `τ̂_V = δ_1 - ζ * μ̂_V`. -/
def jetClearedDualFactor (V : ℕ) : ArithmeticFunction ℝ :=
  1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V

/-- **Non-singular octave separation (`V ≥ 1`):**
`1 ≤ lowerOctaveHarmonic V`, `1 ≤ upperOctaveHarmonic V`,
`Real.log V ≤ lowerOctaveMeanLog V ≤ Real.log (4 * V)`, and
`Real.log 2 ≤ upperOctaveMeanLog V - lowerOctaveMeanLog V`. -/
theorem jetClearedOctaveSeparation {V : ℕ} (hV : 1 ≤ V) :
    1 ≤ lowerOctaveHarmonic V ∧
    1 ≤ upperOctaveHarmonic V ∧
    Real.log (V : ℝ) ≤ lowerOctaveMeanLog V ∧
    lowerOctaveMeanLog V ≤ Real.log (4 * (V : ℝ)) ∧
    Real.log 2 ≤ upperOctaveMeanLog V - lowerOctaveMeanLog V := by
  have hH1 : 1 ≤ lowerOctaveHarmonic V := one_le_harmonicTailWindow hV
  have hH2 : 1 ≤ upperOctaveHarmonic V := by
    unfold upperOctaveHarmonic
    exact one_le_harmonicTailWindow (by omega)
  have hH1_pos : 0 < lowerOctaveHarmonic V := by linarith
  have hH2_pos : 0 < upperOctaveHarmonic V := by linarith
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hL1_lo : Real.log (V : ℝ) ≤ lowerOctaveMeanLog V := by
    unfold lowerOctaveMeanLog
    rw [le_div_iff₀ hH1_pos]
    unfold lowerOctaveHarmonic harmonicTailWindow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_lo : V + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hV_pos (by exact_mod_cast (show V ≤ d by omega))) hd_pos.le
  have hL1_hi : lowerOctaveMeanLog V ≤ Real.log (4 * (V : ℝ)) := by
    unfold lowerOctaveMeanLog
    rw [div_le_iff₀ hH1_pos]
    unfold lowerOctaveHarmonic harmonicTailWindow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hd_pos (by exact_mod_cast hd_hi)) hd_pos.le
  have hL2_lo : Real.log (8 * (V : ℝ)) ≤ upperOctaveMeanLog V := by
    unfold upperOctaveMeanLog
    rw [le_div_iff₀ hH2_pos]
    unfold upperOctaveHarmonic harmonicTailWindow
    have h32 : 4 * (8 * V) = 32 * V := by omega
    rw [h32, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_lo : 8 * V + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by exact_mod_cast (show 8 * V ≤ d by omega))) hd_pos.le
  have hlog8 : Real.log (8 * (V : ℝ)) = Real.log 2 + Real.log (4 * (V : ℝ)) := by
    rw [show (8 : ℝ) * (V : ℝ) = 2 * (4 * (V : ℝ)) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  exact ⟨hH1, hH2, hL1_lo, hL1_hi, by linarith⟩

private lemma jetClearedMoebius_apply_cases (V d : ℕ) :
    (1 ≤ d → d ≤ V → jetClearedMoebius V d = (ArithmeticFunction.moebius d : ℝ)) ∧
    (V < d → d ≤ 4 * V → jetClearedMoebius V d = jetClearedCoeffLower V / lowerOctaveHarmonic V) ∧
    (4 * V < d → d ≤ 8 * V → jetClearedMoebius V d = 0) ∧
    (8 * V < d → d ≤ 32 * V → jetClearedMoebius V d = jetClearedCoeffUpper V / upperOctaveHarmonic V) ∧
    (32 * V < d → jetClearedMoebius V d = 0) := by
  refine ⟨fun hd1 hdV => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun hgt => ?_⟩
  · change (if d = 0 then _ else _) = _
    rw [if_neg (by omega), if_pos hdV]
  · change (if d = 0 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_pos h2]
  · change (if d = 0 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · change (if d = 0 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  · change (if d = 0 then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **Exact double-jet annihilation of `jetClearedMoebius V` (`V ≥ 1`):**
`∑_{1 ≤ d ≤ 32 V} μ̂_V(d) / d = 0` and `-∑_{1 ≤ d ≤ 32 V} μ̂_V(d) (log d) / d = 1` identically. -/
theorem jetClearedMoebius_doubleJet_annihilation {V : ℕ} (hV : 1 ≤ V) :
    (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d / (d : ℝ)) = 0 ∧
    -(∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
  obtain ⟨hH1, hH2, _, _, hgap⟩ := jetClearedOctaveSeparation hV
  have hH1_ne : lowerOctaveHarmonic V ≠ 0 := by linarith
  have hH2_ne : upperOctaveHarmonic V ≠ 0 := by linarith
  have hgap_ne : upperOctaveMeanLog V - lowerOctaveMeanLog V ≠ 0 := by
    have := Real.log_pos one_lt_two; linarith
  have hsplit_set : ∀ φ : ℕ → ℝ,
      (∑ d ∈ Finset.Icc 1 (32 * V), φ d) =
        (∑ d ∈ Finset.Icc 1 V, φ d) +
          (∑ d ∈ Finset.Icc (V + 1) (4 * V), φ d) +
          (∑ d ∈ Finset.Icc (4 * V + 1) (8 * V), φ d) +
          (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), φ d) := by
    intro φ
    have hu1 : Finset.Icc 1 V ∪ Finset.Icc (V + 1) (4 * V) = Finset.Icc 1 (4 * V) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hu2 : Finset.Icc 1 (4 * V) ∪ Finset.Icc (4 * V + 1) (8 * V) = Finset.Icc 1 (8 * V) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hu3 : Finset.Icc 1 (8 * V) ∪ Finset.Icc (8 * V + 1) (32 * V) = Finset.Icc 1 (32 * V) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hd1 : Disjoint (Finset.Icc 1 V) (Finset.Icc (V + 1) (4 * V)) := by
      rw [Finset.disjoint_left]; intro d a b; rw [Finset.mem_Icc] at a b; omega
    have hd2 : Disjoint (Finset.Icc 1 (4 * V)) (Finset.Icc (4 * V + 1) (8 * V)) := by
      rw [Finset.disjoint_left]; intro d a b; rw [Finset.mem_Icc] at a b; omega
    have hd3 : Disjoint (Finset.Icc 1 (8 * V)) (Finset.Icc (8 * V + 1) (32 * V)) := by
      rw [Finset.disjoint_left]; intro d a b; rw [Finset.mem_Icc] at a b; omega
    rw [← hu3, Finset.sum_union hd3, ← hu2, Finset.sum_union hd2, ← hu1, Finset.sum_union hd1]
  constructor
  · rw [hsplit_set]
    have hs1 : (∑ d ∈ Finset.Icc 1 V, jetClearedMoebius V d / (d : ℝ)) = harmonicMoebiusPartial V := by
      unfold harmonicMoebiusPartial
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rw [(jetClearedMoebius_apply_cases V d).1 h1 h2]
    have hs2 : (∑ d ∈ Finset.Icc (V + 1) (4 * V), jetClearedMoebius V d / (d : ℝ)) =
        jetClearedCoeffLower V := by
      have hcongr : (∑ d ∈ Finset.Icc (V + 1) (4 * V), jetClearedMoebius V d / (d : ℝ)) =
          (jetClearedCoeffLower V / lowerOctaveHarmonic V) *
            ∑ d ∈ Finset.Icc (V + 1) (4 * V), 1 / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        rw [(jetClearedMoebius_apply_cases V d).2.1 (by omega) h2, mul_one_div]
      rw [hcongr]
      change (jetClearedCoeffLower V / lowerOctaveHarmonic V) * lowerOctaveHarmonic V = _
      exact div_mul_cancel₀ _ hH1_ne
    have hs3 : (∑ d ∈ Finset.Icc (4 * V + 1) (8 * V), jetClearedMoebius V d / (d : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rw [(jetClearedMoebius_apply_cases V d).2.2.1 (by omega) h2, zero_div]
    have hs4 : (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), jetClearedMoebius V d / (d : ℝ)) =
        jetClearedCoeffUpper V := by
      have hcongr : (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), jetClearedMoebius V d / (d : ℝ)) =
          (jetClearedCoeffUpper V / upperOctaveHarmonic V) *
            ∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), 1 / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        rw [(jetClearedMoebius_apply_cases V d).2.2.2.1 (by omega) h2, mul_one_div]
      rw [hcongr]
      have h32 : 4 * (8 * V) = 32 * V := by omega
      have heq_H2 : (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), 1 / (d : ℝ)) = upperOctaveHarmonic V := by
        unfold upperOctaveHarmonic harmonicTailWindow
        rw [h32]
      rw [heq_H2, div_mul_cancel₀ _ hH2_ne]
    rw [hs1, hs2, hs3, hs4]
    unfold jetClearedCoeffLower
    ring
  · rw [hsplit_set]
    have hs1 : (∑ d ∈ Finset.Icc 1 V, jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) =
        -moebiusLogHarmonicPartial V := by
      unfold moebiusLogHarmonicPartial
      rw [neg_neg]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rw [(jetClearedMoebius_apply_cases V d).1 h1 h2]
    have hs2 : (∑ d ∈ Finset.Icc (V + 1) (4 * V), jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) =
        jetClearedCoeffLower V * lowerOctaveMeanLog V := by
      have hcongr :
          (∑ d ∈ Finset.Icc (V + 1) (4 * V), jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) =
            (jetClearedCoeffLower V / lowerOctaveHarmonic V) *
              ∑ d ∈ Finset.Icc (V + 1) (4 * V), Real.log (d : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        rw [(jetClearedMoebius_apply_cases V d).2.1 (by omega) h2, mul_div_assoc]
      rw [hcongr]
      unfold lowerOctaveMeanLog
      field_simp [hH1_ne]
    have hs3 : (∑ d ∈ Finset.Icc (4 * V + 1) (8 * V),
        jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rw [(jetClearedMoebius_apply_cases V d).2.2.1 (by omega) h2, zero_mul, zero_div]
    have hs4 : (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V),
        jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) =
        jetClearedCoeffUpper V * upperOctaveMeanLog V := by
      have hcongr :
          (∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) =
            (jetClearedCoeffUpper V / upperOctaveHarmonic V) *
              ∑ d ∈ Finset.Icc (8 * V + 1) (32 * V), Real.log (d : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        rw [(jetClearedMoebius_apply_cases V d).2.2.2.1 (by omega) h2, mul_div_assoc]
      rw [hcongr]
      unfold upperOctaveMeanLog
      field_simp [hH2_ne]
    rw [hs1, hs2, hs3, hs4]
    unfold jetClearedCoeffLower jetClearedCoeffUpper
    field_simp [hgap_ne]; try ring

/-! ### Part 2: Elementary Stirling–Chebyshev Uniform Bound on `jetClearedMoebius` and `jetClearedDualFactor` -/

private lemma sum_log_Icc_bounds {Q : ℕ} (hQ : 1 ≤ Q) :
    0 ≤ (∑ q ∈ Finset.Icc 1 Q, Real.log (q : ℝ)) -
        ((Q : ℝ) * Real.log (Q : ℝ) - (Q : ℝ) + 1) ∧
      (∑ q ∈ Finset.Icc 1 Q, Real.log (q : ℝ)) -
        ((Q : ℝ) * Real.log (Q : ℝ) - (Q : ℝ) + 1) ≤ Real.log (Q : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hQ
  induction m with
  | zero =>
    simp
  | succ k ih =>
    set N : ℕ := 1 + k
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
    have hsum_succ :
        (∑ q ∈ Finset.Icc 1 (N + 1), Real.log (q : ℝ)) =
          (∑ q ∈ Finset.Icc 1 N, Real.log (q : ℝ)) + Real.log ((N + 1 : ℕ) : ℝ) := by
      have hu : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp [Finset.mem_Icc]), add_comm]
    -- Compare `(N + 1) log(N + 1) - (N + 1) - (N log N - N)` with `[log N, log(N + 1)]`.
    have hderiv : ∀ u ∈ Set.uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log u) u := by
      intro u hu
      rw [Set.uIcc_of_le (by exact_mod_cast (Nat.le_succ N))] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hN_pos hu.1
      have hd := ((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0.ne')).sub (hasDerivAt_id' u)
      exact hd.congr_deriv (by rw [one_mul, mul_inv_cancel₀ hu0.ne', add_sub_cancel_right])
    have hcont : ContinuousOn Real.log (Set.uIcc (N : ℝ) ((N + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (Nat.le_succ N))]
      exact Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hN_pos hu.1)
    have hInt : IntervalIntegrable Real.log volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
      hcont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt
    have hint_hi :
        (∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ), Real.log u) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      have h1 := intervalIntegral.integral_mono_on (by exact_mod_cast (Nat.le_succ N))
        hInt intervalIntegrable_const fun u hu =>
          Real.log_le_log (lt_of_lt_of_le hN_pos hu.1) hu.2
      rw [intervalIntegral.integral_const,
        show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, one_smul] at h1
      exact h1
    have hint_lo :
        Real.log (N : ℝ) ≤ ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ), Real.log u := by
      have h1 := intervalIntegral.integral_mono_on (by exact_mod_cast (Nat.le_succ N))
        intervalIntegrable_const hInt fun u hu =>
          Real.log_le_log hN_pos hu.1
      rw [intervalIntegral.integral_const,
        show ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 by push_cast; ring, one_smul] at h1
      exact h1
    rw [hftc] at hint_hi hint_lo
    change 0 ≤ (∑ q ∈ Finset.Icc 1 (N + 1), Real.log (q : ℝ)) -
        (((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) + 1) ∧
      (∑ q ∈ Finset.Icc 1 (N + 1), Real.log (q : ℝ)) -
        (((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) + 1) ≤
        Real.log ((N + 1 : ℕ) : ℝ)
    rw [hsum_succ]
    exact ⟨by linarith, by linarith⟩

private lemma real_mul_log_sub_self_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ (b * Real.log b - b) - (a * Real.log a - a) ∧
      (b * Real.log b - b) - (a * Real.log a - a) ≤ (b - a) * Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log u) u := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu
    have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
    exact (((hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0.ne')).sub (hasDerivAt_id' u)).congr_deriv
      (by rw [one_mul, mul_inv_cancel₀ hu0.ne', add_sub_cancel_right])
  have hcont : ContinuousOn Real.log (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le ha0 hu.1)
  have hInt : IntervalIntegrable Real.log volume a b := hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt
  have hlo := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    hInt fun u hu => Real.log_nonneg (ha.trans hu.1)
  have hhi := intervalIntegral.integral_mono_on hab hInt
    intervalIntegrable_const fun u hu => Real.log_le_log (lt_of_lt_of_le ha0 hu.1) hu.2
  rw [intervalIntegral.integral_const, smul_zero, hftc] at hlo
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hhi
  exact ⟨hlo, hhi⟩

private lemma exists_selbergLogMoebius_bound :
    ∃ C_sel : ℝ, 0 < C_sel ∧ ∀ V : ℕ, 1 ≤ V →
      |moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ)| ≤ C_sel := by
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ :=
    _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow (b := 1)
      (lt_of_le_of_lt zeroReSup_le_69993_div_80000 (by norm_num))
  refine ⟨C_psi + 5, by linarith, fun V hV => ?_⟩
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV
  -- Express `Chebyshev.psi V = ∑_{1 ≤ n ≤ V} Λ(n) = ∑_{1 ≤ d ≤ V} μ(d) ∑_{1 ≤ q ≤ V / d} log q`.
  have hvm_eq : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log := by
    have hmz : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
      rw [← ArithmeticFunction.coe_coe, ← ArithmeticFunction.intCoe_mul,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.intCoe_one]
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta,
      mul_comm (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ),
      ← mul_assoc, hmz, one_mul]
  have hpsi_conv :
      Chebyshev.psi (V : ℝ) =
        ∑ d ∈ Finset.Icc 1 V,
          (ArithmeticFunction.moebius d : ℝ) * ∑ q ∈ Finset.Icc 1 (V / d), Real.log (q : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    have hioc : Finset.Ioc 0 V = Finset.Icc 1 V := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hioc]
    have hlhs :
        (∑ n ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt n) =
          ∑ r ∈ (Finset.Icc 1 V).sigma (fun n => n.divisors),
            (ArithmeticFunction.moebius r.2 : ℝ) * Real.log ((r.1 / r.2 : ℕ) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hv := congrFun (congrArg DFunLike.coe hvm_eq) n
      change ArithmeticFunction.vonMangoldt n =
        ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n at hv
      rw [hv, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun d q => ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) * ArithmeticFunction.log q)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only
      rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    rw [hlhs]
    symm
    have hrhs :
        (∑ d ∈ Finset.Icc 1 V,
            (ArithmeticFunction.moebius d : ℝ) * ∑ q ∈ Finset.Icc 1 (V / d), Real.log (q : ℝ)) =
          ∑ p ∈ (Finset.Icc 1 V).sigma (fun d => Finset.Icc 1 (V / d)),
            (ArithmeticFunction.moebius p.1 : ℝ) * Real.log (p.2 : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [hrhs]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun r => ⟨r.2, r.1 / r.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, q⟩ hp
      obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hq1, hqV⟩ := Finset.mem_Icc.mp hq
      have hdq_le : d * q ≤ V := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqV
      have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdq_pos, hdq_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_zero_of_lt hdq_pos⟩⟩
    · rintro ⟨n, d⟩ hr
      obtain ⟨hn, hd_div⟩ := Finset.mem_sigma.mp hr
      obtain ⟨hn1, hnV⟩ := Finset.mem_Icc.mp hn
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hn1 hd_dvd).trans hnV⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd1, Nat.div_le_div_right hnV⟩⟩
    · rintro ⟨d, q⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hd1))
    · rintro ⟨n, d⟩ hr
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hr).2).1
      exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
    · rintro ⟨d, q⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      dsimp; rw [Nat.mul_div_right q hd1]
  -- Approximate each `∑_{1 ≤ q ≤ V / d} log q` by `(V / d) log(V / d) - (V / d)`.
  let rem (d : ℕ) : ℝ :=
    (∑ q ∈ Finset.Icc 1 (V / d), Real.log (q : ℝ)) -
      (((V : ℝ) / (d : ℝ)) * Real.log ((V : ℝ) / (d : ℝ)) - (V : ℝ) / (d : ℝ))
  have hrem_le : ∀ d ∈ Finset.Icc 1 V, |rem d| ≤ Real.log ((V : ℝ) / (d : ℝ)) + 1 := by
    intro d hd
    obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hQd1 : 1 ≤ V / d := Nat.div_pos hdV hd1
    have hQd_ge1 : (1 : ℝ) ≤ ((V / d : ℕ) : ℝ) := Nat.one_le_cast.mpr hQd1
    have hQd_le : ((V / d : ℕ) : ℝ) ≤ (V : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self V d)
    have hQd_diff : (V : ℝ) / (d : ℝ) - ((V / d : ℕ) : ℝ) ≤ 1 := by
      have hdiv := Nat.div_add_mod V d
      have hmod : V % d < d := Nat.mod_lt V hd1
      have hlt : V ≤ (V / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
      have hle_r : (V : ℝ) ≤ (((V / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
      linarith [(div_le_iff₀ hd_pos).mpr hle_r]
    obtain ⟨h1_lo, h1_hi⟩ := sum_log_Icc_bounds hQd1
    obtain ⟨h2_lo, h2_hi⟩ := real_mul_log_sub_self_step hQd_ge1 hQd_le
    have hlog_nn : 0 ≤ Real.log ((V : ℝ) / (d : ℝ)) := Real.log_nonneg (hQd_ge1.trans hQd_le)
    have hlog_mono : Real.log ((V / d : ℕ) : ℝ) ≤ Real.log ((V : ℝ) / (d : ℝ)) :=
      Real.log_le_log (by positivity) hQd_le
    have hprod_hi :
        ((V : ℝ) / (d : ℝ) - ((V / d : ℕ) : ℝ)) * Real.log ((V : ℝ) / (d : ℝ)) ≤
          Real.log ((V : ℝ) / (d : ℝ)) := by
      nlinarith
    rw [abs_le]
    dsimp only [rem]
    exact ⟨by linarith, by linarith⟩
  have hsum_log_div : (∑ d ∈ Finset.Icc 1 V, Real.log ((V : ℝ) / (d : ℝ))) ≤ (V : ℝ) := by
    have hrew : (∑ d ∈ Finset.Icc 1 V, Real.log ((V : ℝ) / (d : ℝ))) =
        (V : ℝ) * Real.log (V : ℝ) - ∑ d ∈ Finset.Icc 1 V, Real.log (d : ℝ) := by
      have hc : ∀ d ∈ Finset.Icc 1 V,
          Real.log ((V : ℝ) / (d : ℝ)) = Real.log (V : ℝ) - Real.log (d : ℝ) := by
        intro d hd
        exact Real.log_div hV_pos.ne' (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega))
      rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    obtain ⟨hlo_V, _⟩ := sum_log_Icc_bounds hV
    linarith
  have hmain_id :
      (∑ d ∈ Finset.Icc 1 V,
          (ArithmeticFunction.moebius d : ℝ) *
            (((V : ℝ) / (d : ℝ)) * Real.log ((V : ℝ) / (d : ℝ)) - (V : ℝ) / (d : ℝ))) =
        (V : ℝ) * (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ) -
          harmonicMoebiusPartial V) := by
    unfold moebiusLogHarmonicPartial harmonicMoebiusPartial
    have hc : ∀ d ∈ Finset.Icc 1 V,
        (ArithmeticFunction.moebius d : ℝ) *
            (((V : ℝ) / (d : ℝ)) * Real.log ((V : ℝ) / (d : ℝ)) - (V : ℝ) / (d : ℝ)) =
          (V : ℝ) * (-((ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) +
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * Real.log (V : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) := by
      intro d hd
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      rw [Real.log_div hV_pos.ne' hd_ne]
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib]
  have hpsi_split :
      Chebyshev.psi (V : ℝ) =
        (V : ℝ) * (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ) -
          harmonicMoebiusPartial V) +
        ∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * rem d := by
    rw [hpsi_conv, ← hmain_id, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [rem]; ring
  have hrem_sum_le :
      |∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * rem d| ≤ 2 * (V : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 V, |(ArithmeticFunction.moebius d : ℝ) * rem d|)
        ≤ ∑ d ∈ Finset.Icc 1 V, (Real.log ((V : ℝ) / (d : ℝ)) + 1) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          have hm1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hr := hrem_le d hd
          have hnn : 0 ≤ Real.log ((V : ℝ) / (d : ℝ)) + 1 := by
            have := abs_nonneg (rem d); linarith
          calc |(ArithmeticFunction.moebius d : ℝ)| * |rem d|
              ≤ 1 * (Real.log ((V : ℝ) / (d : ℝ)) + 1) :=
                mul_le_mul hm1 hr (abs_nonneg _) zero_le_one
            _ = Real.log ((V : ℝ) / (d : ℝ)) + 1 := one_mul _
      _ = (∑ d ∈ Finset.Icc 1 V, Real.log ((V : ℝ) / (d : ℝ))) + (V : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, mul_one]
      _ ≤ 2 * (V : ℝ) := by linarith
  have hpsi_abs : |Chebyshev.psi (V : ℝ)| ≤ (C_psi + 1) * (V : ℝ) := by
    have hb := hC_psi (V : ℝ) hV_ge1
    rw [Real.rpow_one] at hb
    have htri := abs_sub_abs_le_abs_sub (Chebyshev.psi (V : ℝ)) (V : ℝ)
    rw [abs_of_pos hV_pos] at htri
    linarith
  have hM0_le : |harmonicMoebiusPartial V| ≤ 1 := abs_harmonicMoebiusPartial_le_one V
  have hprod_le :
      (V : ℝ) * |moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ)| ≤
        (C_psi + 5) * (V : ℝ) := by
    have h1 :
        (V : ℝ) * (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ)) =
          Chebyshev.psi (V : ℝ) -
            (∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * rem d) +
            (V : ℝ) * harmonicMoebiusPartial V := by
      linarith [hpsi_split]
    have habs := congrArg abs h1
    rw [abs_mul, abs_of_pos hV_pos] at habs
    have ht1 := abs_add_le
      (Chebyshev.psi (V : ℝ) - ∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * rem d)
      ((V : ℝ) * harmonicMoebiusPartial V)
    have ht2 := abs_sub
      (Chebyshev.psi (V : ℝ))
      (∑ d ∈ Finset.Icc 1 V, (ArithmeticFunction.moebius d : ℝ) * rem d)
    rw [abs_mul, abs_of_pos hV_pos] at ht1
    have hVM0 : (V : ℝ) * |harmonicMoebiusPartial V| ≤ (V : ℝ) :=
      (mul_le_mul_of_nonneg_left hM0_le hV_pos.le).trans_eq (mul_one _)
    linarith [habs, ht1, ht2, hpsi_abs, hrem_sum_le, hVM0]
  exact le_of_mul_le_mul_left (by linarith) hV_pos

/-- **Uniform `V`-independent supremum bound on `jetClearedMoebius V d`:**
there exists `C_BV ≥ 1` such that `|jetClearedMoebius V d| ≤ C_BV` for every `V ≥ 1` and `d : ℕ`. -/
theorem exists_jetClearedMoebius_uniform_bound :
    ∃ C_BV : ℝ, 1 ≤ C_BV ∧ ∀ V : ℕ, 1 ≤ V → ∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV := by
  obtain ⟨C_sel, hC_sel0, hC_sel⟩ := exists_selbergLogMoebius_bound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set B₂ : ℝ := (C_sel + Real.log 4 + 1) / Real.log 2
  set C_BV : ℝ := 1 + B₂
  have hB2_nn0 : 0 ≤ B₂ := by
    dsimp only [B₂]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
  refine ⟨C_BV, by dsimp only [C_BV]; linarith,
    fun V hV d => ?_⟩
  obtain ⟨hH1, hH2, hL1_lo, hL1_hi, hgap⟩ := jetClearedOctaveSeparation hV
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have hL1_diff : |lowerOctaveMeanLog V - Real.log (V : ℝ)| ≤ Real.log 4 := by
    rw [Real.log_mul (by norm_num) hV_pos.ne'] at hL1_hi
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hnum_le :
      |moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * lowerOctaveMeanLog V - 1| ≤
        C_sel + Real.log 4 + 1 := by
    have hsplit :
        moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * lowerOctaveMeanLog V - 1 =
          (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ)) +
            harmonicMoebiusPartial V * (lowerOctaveMeanLog V - Real.log (V : ℝ)) - 1 := by ring
    rw [hsplit]
    have ht1 := abs_sub
      ((moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ)) +
        harmonicMoebiusPartial V * (lowerOctaveMeanLog V - Real.log (V : ℝ))) (1 : ℝ)
    have ht2 := abs_add_le
      (moebiusLogHarmonicPartial V + harmonicMoebiusPartial V * Real.log (V : ℝ))
      (harmonicMoebiusPartial V * (lowerOctaveMeanLog V - Real.log (V : ℝ)))
    rw [abs_one] at ht1
    rw [abs_mul] at ht2
    have hprod :
        |harmonicMoebiusPartial V| * |lowerOctaveMeanLog V - Real.log (V : ℝ)| ≤ Real.log 4 := by
      calc |harmonicMoebiusPartial V| * |lowerOctaveMeanLog V - Real.log (V : ℝ)|
          ≤ 1 * Real.log 4 :=
            mul_le_mul (abs_harmonicMoebiusPartial_le_one V) hL1_diff (abs_nonneg _) zero_le_one
        _ = Real.log 4 := one_mul _
    linarith [hC_sel V hV, ht1, ht2, hprod]
  have hc2_le : |jetClearedCoeffUpper V| ≤ B₂ := by
    unfold jetClearedCoeffUpper
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hlog2_pos hgap)]
    exact (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le hlog2_pos hgap).le).trans
      (div_le_div_of_nonneg_left (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity)
        hlog2_pos hgap)
  have hc1_le : |jetClearedCoeffLower V| ≤ C_BV := by
    unfold jetClearedCoeffLower
    have ht := abs_sub (-harmonicMoebiusPartial V) (jetClearedCoeffUpper V)
    rw [abs_neg] at ht
    dsimp only [C_BV]
    linarith [ht, abs_harmonicMoebiusPartial_le_one V, hc2_le]
  change |if d = 0 then _ else _| ≤ C_BV
  split_ifs with h0 hdV hd4V hd32V
  · rw [abs_zero]; dsimp only [C_BV, B₂]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
  · have hm1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hB2_nn : 0 ≤ B₂ := by
      dsimp only [B₂]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
    dsimp only [C_BV]; linarith
  · rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hH1)]
    exact (div_le_self (abs_nonneg _) hH1).trans hc1_le
  · rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hH2)]
    have h1 : |jetClearedCoeffUpper V| / upperOctaveHarmonic V ≤ B₂ :=
      (div_le_self (abs_nonneg _) hH2).trans hc2_le
    dsimp only [C_BV]; linarith
  · rw [abs_zero]; dsimp only [C_BV, B₂]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity

/-- **Structural properties of `jetClearedDualFactor V = δ_1 - ζ * μ̂_V`:**
1. sub-horizon annihilation `τ̂_V(m) = 0` on `1 ≤ m ≤ V`;
2. divisor majorant `|τ̂_V(m)| ≤ (C_BV + 1) d(m)` (`m ≥ 1`);
3. zero-linear-drift summatory bound `|∑_{1 ≤ m ≤ Y} τ̂_V(m)| ≤ 32 C_BV V + 1` for all `Y : ℕ`. -/
theorem jetClearedDualFactor_properties :
    ∃ C_BV : ℝ, 1 ≤ C_BV ∧ ∀ {V : ℕ}, 1 ≤ V →
      (∀ d : ℕ, |jetClearedMoebius V d| ≤ C_BV) ∧
      (∀ {m : ℕ}, 1 ≤ m → m ≤ V → jetClearedDualFactor V m = 0) ∧
      (∀ {m : ℕ}, 1 ≤ m → |jetClearedDualFactor V m| ≤ (C_BV + 1) * (m.divisors.card : ℝ)) ∧
      (∀ Y : ℕ, |∑ m ∈ Finset.Icc 1 Y, jetClearedDualFactor V m| ≤ 32 * C_BV * (V : ℝ) + 1) := by
  obtain ⟨C_BV, hC1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  refine ⟨C_BV, hC1, fun {V} hV => ⟨hC_BV V hV, fun {m} hm1 hmV => ?_, fun {m} hm1 => ?_, fun Y => ?_⟩⟩
  · unfold jetClearedDualFactor
    rw [af_sub_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.coe_zeta_mul_apply]
    have hcongr : (∑ d ∈ m.divisors, jetClearedMoebius V d) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact (jetClearedMoebius_apply_cases V d).1
        (Nat.pos_of_dvd_of_pos hd_dvd hm1) ((Nat.le_of_dvd hm1 hd_dvd).trans hmV)
    rw [hcongr]
    have hmoeb : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        if m = 1 then 1 else 0 := by
      have h : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
          ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
      rw [h, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
      split_ifs <;> simp
    rw [hmoeb, sub_self]
  · unfold jetClearedDualFactor
    rw [af_sub_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.coe_zeta_mul_apply]
    have h1_le : |(if m = 1 then (1 : ℝ) else 0)| ≤ (m.divisors.card : ℝ) := by
      have hcard1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩⟩
      split_ifs <;> simp [hcard1]
    have hsum_le : |∑ d ∈ m.divisors, jetClearedMoebius V d| ≤ C_BV * (m.divisors.card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ d ∈ m.divisors, |jetClearedMoebius V d|)
          ≤ ∑ _d ∈ m.divisors, C_BV := Finset.sum_le_sum fun d _ => hC_BV V hV d
        _ = C_BV * (m.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have ht := abs_sub (if m = 1 then (1 : ℝ) else 0) (∑ d ∈ m.divisors, jetClearedMoebius V d)
    linarith
  · rcases eq_or_ne Y 0 with rfl | hY0
    · simp; positivity
    · have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY0
      have hsum_eq :
          (∑ m ∈ Finset.Icc 1 Y, jetClearedDualFactor V m) =
            1 - ∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * ((Y / d : ℕ) : ℝ) := by
        unfold jetClearedDualFactor
        simp_rw [af_sub_apply, ArithmeticFunction.one_apply,
          ArithmeticFunction.coe_zeta_mul_apply]
        rw [Finset.sum_sub_distrib]
        have h1_sum : (∑ m ∈ Finset.Icc 1 Y, if m = 1 then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro m _ hm; exact if_neg hm
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hY1⟩) hnot
        rw [h1_sum]
        congr 1
        have hbij :
            (∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ m.divisors, jetClearedMoebius V d) =
              ∑ d ∈ Finset.Icc 1 Y, jetClearedMoebius V d * ((Y / d : ℕ) : ℝ) := by
          rw [Finset.sum_sigma']
          symm
          have hrhs :
              (∑ d ∈ Finset.Icc 1 Y, jetClearedMoebius V d * ((Y / d : ℕ) : ℝ)) =
                ∑ p ∈ (Finset.Icc 1 Y).sigma (fun d => Finset.Icc 1 (Y / d)),
                  jetClearedMoebius V p.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun d _ => ?_
            dsimp only
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
          rw [hrhs]
          refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun r => ⟨r.2, r.1 / r.2⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨d, q⟩ hp
            obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hp
            obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
            obtain ⟨hq1, hqY⟩ := Finset.mem_Icc.mp hq
            have hdq_le : d * q ≤ Y := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqY
            exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1, hdq_le⟩,
              Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_zero_of_lt (Nat.mul_pos hd1 hq1)⟩⟩
          · rintro ⟨m, d⟩ hr
            obtain ⟨hm, hd_div⟩ := Finset.mem_sigma.mp hr
            obtain ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hm
            have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_div).1
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hm1
            exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hm1 hd_dvd).trans hmY⟩,
              Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd1, Nat.div_le_div_right hmY⟩⟩
          · rintro ⟨d, q⟩ hp
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
            exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hd1))
          · rintro ⟨m, d⟩ hr
            have hd_dvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hr).2).1
            exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
          · rintro ⟨_, _⟩ _; rfl
        rw [hbij]
        by_cases hY32 : Y ≤ 32 * V
        · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hY32) fun d hd hnot => ?_
          rw [Finset.mem_Icc] at hd hnot
          rw [Nat.div_eq_of_lt (by omega : Y < d), Nat.cast_zero, mul_zero]
        · symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun d hd hnot => ?_
          rw [Finset.mem_Icc] at hd hnot
          rw [(jetClearedMoebius_apply_cases V d).2.2.2.2 (by omega), zero_mul]
      -- Use `∑_{1 ≤ d ≤ 32 V} μ̂_V(d) / d = 0` to replace `-⌊Y / d⌋` with `Y / d - ⌊Y / d⌋ ∈ [0, 1]`.
      have hzero_harm := (jetClearedMoebius_doubleJet_annihilation hV).1
      have hrewrite :
          1 - (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * ((Y / d : ℕ) : ℝ)) =
            1 + ∑ d ∈ Finset.Icc 1 (32 * V),
              jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ)) := by
        have hY_harm :
            (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ))) = 0 := by
          have hc : ∀ d ∈ Finset.Icc 1 (32 * V),
              jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ)) =
                (Y : ℝ) * (jetClearedMoebius V d / (d : ℝ)) := fun d _ => by ring
          rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hzero_harm, mul_zero]
        have hsub :
            (∑ d ∈ Finset.Icc 1 (32 * V),
                jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ))) =
              (∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ))) -
                ∑ d ∈ Finset.Icc 1 (32 * V), jetClearedMoebius V d * ((Y / d : ℕ) : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun d _ => by ring
        linarith
      rw [hsum_eq, hrewrite]
      have ht := abs_add_le (1 : ℝ)
        (∑ d ∈ Finset.Icc 1 (32 * V),
          jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ)))
      rw [abs_one] at ht
      have hfrac_sum :
          |∑ d ∈ Finset.Icc 1 (32 * V),
              jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ))| ≤
            32 * C_BV * (V : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ d ∈ Finset.Icc 1 (32 * V),
                |jetClearedMoebius V d * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ))|)
            ≤ ∑ _d ∈ Finset.Icc 1 (32 * V), C_BV := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
              have hlo : 0 ≤ (Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ) :=
                sub_nonneg.mpr Nat.cast_div_le
              have hhi : (Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ) ≤ 1 := by
                have hdiv := Nat.div_add_mod Y d
                have hmod : Y % d < d := Nat.mod_lt Y hd1
                have hlt : Y ≤ (Y / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
                have hle_r : (Y : ℝ) ≤ (((Y / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
                linarith [(div_le_iff₀ hd_pos).mpr hle_r]
              rw [abs_mul, abs_of_nonneg hlo]
              calc |jetClearedMoebius V d| * ((Y : ℝ) / (d : ℝ) - ((Y / d : ℕ) : ℝ))
                  ≤ C_BV * 1 := mul_le_mul (hC_BV V hV d) hhi hlo (by linarith)
                _ = C_BV := mul_one _
          _ = 32 * C_BV * (V : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul,
                Nat.cast_ofNat]
              ring
      linarith

/-! ### Part 3: Exact Dyadic Vaughan Block Decomposition and Unconditional Type-I Accuracy -/

/-- Jet-cleared dyadic Vaughan Type-I sum on `[X, 2 X)`:
`-∑_{X ≤ n < 2 X} (ζ * Λ_{≤ U} * μ̂_V)(n) + ∑_{X ≤ n < 2 X} (log * μ̂_V)(n)`. -/
def jetClearedVaughanTypeI (U V X : ℕ) : ℝ :=
  -(∑ n ∈ Finset.Ico X (2 * X),
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
          jetClearedMoebius V) n)) +
    ∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.log * jetClearedMoebius V) n)

/-- Jet-cleared dyadic Vaughan Type-II bilinear sum on `[X, 2 X)`:
`∑_{X ≤ n < 2 X} ((Λ - Λ_{≤ U}) * (δ_1 - ζ * μ̂_V))(n)`. -/
def jetClearedVaughanTypeII (U V X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico X (2 * X),
    (((ArithmeticFunction.vonMangoldt -
        _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
      jetClearedDualFactor V) n)

/-- **Exact dyadic block decomposition (`U < X`):**
on `[X, 2 X)`, `∑_{X ≤ n < 2 X} Λ(n) = jetClearedVaughanTypeI U V X + jetClearedVaughanTypeII U V X`. -/
theorem dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII
    {U X : ℕ} (hUX : U < X) (V : ℕ) :
    (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) =
      jetClearedVaughanTypeI U V X + jetClearedVaughanTypeII U V X := by
  unfold jetClearedVaughanTypeI jetClearedVaughanTypeII jetClearedDualFactor
  have hpt : ∀ n ∈ Finset.Ico X (2 * X),
      (ArithmeticFunction.vonMangoldt n : ℝ) =
        -(((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n) +
          ((ArithmeticFunction.log * jetClearedMoebius V) n) +
          (((ArithmeticFunction.vonMangoldt -
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U) *
            (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius V)) n) := by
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
    rw [halg, ArithmeticFunction.add_apply, af_sub_apply,
      af_sub_apply, htrunc0]
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

private lemma fiber_count_Ico_approx {X b : ℕ} (hb1 : 1 ≤ b) (hbX : b ≤ X) :
    |(((Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1)).card : ℕ) : ℝ) -
        (X : ℝ) / (b : ℝ)| ≤ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  set M₁ := (X - 1) / b + 1
  set M₂ := (2 * X - 1) / b + 1
  have hM12 : M₁ ≤ M₂ := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  rw [Nat.card_Ico, Nat.cast_sub hM12]
  have hlo1 : (X : ℝ) / (b : ℝ) ≤ (M₁ : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have hdiv := Nat.div_add_mod (X - 1) b
    have hmod : (X - 1) % b < b := Nat.mod_lt (X - 1) hb1
    have hlt : X ≤ M₁ * b := by
      dsimp only [M₁]; rw [add_mul, one_mul, mul_comm]; omega
    exact_mod_cast hlt
  have hhi1 : (M₁ : ℝ) ≤ (X : ℝ) / (b : ℝ) + 1 := by
    have hle : ((X - 1) / b) * b ≤ X := (Nat.div_mul_le_self (X - 1) b).trans (by omega)
    have hr : (((X - 1) / b : ℕ) : ℝ) ≤ (X : ℝ) / (b : ℝ) :=
      (le_div_iff₀ hb_pos).mpr (by exact_mod_cast hle)
    dsimp only [M₁]; push_cast; linarith
  have hlo2 : (2 * (X : ℝ)) / (b : ℝ) ≤ (M₂ : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have hdiv := Nat.div_add_mod (2 * X - 1) b
    have hmod : (2 * X - 1) % b < b := Nat.mod_lt (2 * X - 1) hb1
    have hlt : 2 * X ≤ M₂ * b := by
      dsimp only [M₂]; rw [add_mul, one_mul, mul_comm ((2 * X - 1) / b) b]; omega
    exact_mod_cast hlt
  have hhi2 : (M₂ : ℝ) ≤ (2 * (X : ℝ)) / (b : ℝ) + 1 := by
    have hle : ((2 * X - 1) / b) * b ≤ 2 * X := (Nat.div_mul_le_self (2 * X - 1) b).trans (by omega)
    have hr : (((2 * X - 1) / b : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / (b : ℝ) :=
      (le_div_iff₀ hb_pos).mpr (by exact_mod_cast hle)
    dsimp only [M₂]; push_cast; linarith
  have hdiff_div : (2 * (X : ℝ)) / (b : ℝ) - (X : ℝ) / (b : ℝ) = (X : ℝ) / (b : ℝ) := by ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma fiber_log_Ico_approx {X d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) :
    |(∑ q ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1), Real.log (q : ℝ)) -
        ((2 * (X : ℝ) * Real.log (2 * (X : ℝ)) - (X : ℝ) * Real.log (X : ℝ) - (X : ℝ)) / (d : ℝ) -
          (Real.log (d : ℝ) / (d : ℝ)) * (X : ℝ))| ≤
      6 * Real.log (4 * (X : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hX1 : 1 ≤ X := hd1.trans hdX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  set M₁ := (X - 1) / d + 1
  set M₂ := (2 * X - 1) / d + 1
  set Q₁ := (X - 1) / d
  set Q₂ := (2 * X - 1) / d
  have hQ12 : Q₁ ≤ Q₂ := Nat.div_le_div_right (by omega)
  have hico_eq :
      (∑ q ∈ Finset.Ico M₁ M₂, Real.log (q : ℝ)) =
        (∑ q ∈ Finset.Icc 1 Q₂, Real.log (q : ℝ)) -
          ∑ q ∈ Finset.Icc 1 Q₁, Real.log (q : ℝ) := by
    have hu : Finset.Icc 1 Q₁ ∪ Finset.Ico (Q₁ + 1) (Q₂ + 1) = Finset.Icc 1 Q₂ := by
      ext q; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      have : 0 ≤ Q₁ := Nat.zero_le Q₁
      omega
    have hdisj : Disjoint (Finset.Icc 1 Q₁) (Finset.Ico (Q₁ + 1) (Q₂ + 1)) := by
      rw [Finset.disjoint_left]; intro q a b; rw [Finset.mem_Icc] at a; rw [Finset.mem_Ico] at b; omega
    have hadd := Finset.sum_union hdisj (f := fun q : ℕ => Real.log (q : ℝ))
    rw [hu] at hadd
    dsimp only [M₁, M₂, Q₁, Q₂]
    linarith
  -- Approximate `∑_{1 ≤ q ≤ Q} log q` by `a * log a - a` for `(Q, a) = (Q₂, 2X/d)` and `(Q₁, X/d)`.
  have happrox : ∀ (Y : ℕ), X ≤ Y → Y ≤ 2 * X →
      let Q := (Y - 1) / d
      let a : ℝ := (Y : ℝ) / (d : ℝ)
      |(∑ q ∈ Finset.Icc 1 Q, Real.log (q : ℝ)) - (a * Real.log a - a)| ≤
        3 * Real.log (4 * (X : ℝ)) := by
    intro Y hXY hY2X Q a
    have ha_ge1 : 1 ≤ a := (one_le_div hd_pos).mpr (by exact_mod_cast (hdX.trans hXY))
    have ha_le4X : a ≤ 4 * (X : ℝ) := by
      dsimp only [a]
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
      have h1 : (Y : ℝ) / (d : ℝ) ≤ (Y : ℝ) := div_le_self (Nat.cast_nonneg Y) hd_ge1
      have h2 : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY2X
      linarith
    have hloga_le : Real.log a ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log (by positivity) ha_le4X
    have hloga_nn : 0 ≤ Real.log a := Real.log_nonneg ha_ge1
    rcases eq_or_ne Q 0 with hQ0 | hQ_ne
    · have ha_le2 : a ≤ 2 := by
        have hlt : Y - 1 < d := (Nat.div_eq_zero_iff.mp hQ0).resolve_left (by omega)
        have hY_le : (Y : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : Y ≤ 2 * d)
        dsimp only [a]
        exact (div_le_iff₀ hd_pos).mpr (by linarith)
      rw [hQ0, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, zero_sub, abs_neg]
      obtain ⟨h0_lo, h0_hi⟩ := real_mul_log_sub_self_step le_rfl ha_ge1
      rw [Real.log_one, mul_zero, zero_sub] at h0_lo h0_hi
      have hval_lo : -1 ≤ a * Real.log a - a := by linarith
      have hval_hi : a * Real.log a - a ≤ Real.log (4 * (X : ℝ)) := by
        have : (a - 1) * Real.log a ≤ 1 * Real.log (4 * (X : ℝ)) :=
          mul_le_mul (by linarith) hloga_le hloga_nn zero_le_one
        linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero hQ_ne
      have hQr_ge1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ1
      have hQr_le_a : (Q : ℝ) ≤ a := by
        dsimp only [a, Q]
        refine (le_div_iff₀ hd_pos).mpr ?_
        have hle : ((Y - 1) / d) * d ≤ Y := (Nat.div_mul_le_self (Y - 1) d).trans (by omega)
        exact_mod_cast hle
      have ha_sub_Q : a - (Q : ℝ) ≤ 1 := by
        dsimp only [a, Q]
        have hdiv := Nat.div_add_mod (Y - 1) d
        have hmod : (Y - 1) % d < d := Nat.mod_lt (Y - 1) hd1
        have hlt : Y ≤ ((Y - 1) / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
        have hle_r : (Y : ℝ) ≤ ((((Y - 1) / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
        linarith [(div_le_iff₀ hd_pos).mpr hle_r]
      obtain ⟨h1_lo, h1_hi⟩ := sum_log_Icc_bounds hQ1
      obtain ⟨h2_lo, h2_hi⟩ := real_mul_log_sub_self_step hQr_ge1 hQr_le_a
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log a :=
        Real.log_le_log (by positivity) hQr_le_a
      have hprod_hi : (a - (Q : ℝ)) * Real.log a ≤ Real.log a := by nlinarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hb1 := happrox X le_rfl (by omega)
  have hb2 := happrox (2 * X) (by omega) le_rfl
  dsimp only at hb1 hb2
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb2
  have hmain_alg :
      (((2 * (X : ℝ)) / (d : ℝ)) * Real.log ((2 * (X : ℝ)) / (d : ℝ)) - (2 * (X : ℝ)) / (d : ℝ)) -
        (((X : ℝ) / (d : ℝ)) * Real.log ((X : ℝ) / (d : ℝ)) - (X : ℝ) / (d : ℝ)) =
      (2 * (X : ℝ) * Real.log (2 * (X : ℝ)) - (X : ℝ) * Real.log (X : ℝ) - (X : ℝ)) / (d : ℝ) -
        (Real.log (d : ℝ) / (d : ℝ)) * (X : ℝ) := by
    rw [Real.log_div (by positivity) hd_pos.ne', Real.log_div hX_pos.ne' hd_pos.ne']
    ring
  rw [hico_eq, ← hmain_alg]
  have htri := abs_sub
    ((∑ q ∈ Finset.Icc 1 Q₂, Real.log (q : ℝ)) -
      (((2 * (X : ℝ)) / (d : ℝ)) * Real.log ((2 * (X : ℝ)) / (d : ℝ)) - (2 * (X : ℝ)) / (d : ℝ)))
    ((∑ q ∈ Finset.Icc 1 Q₁, Real.log (q : ℝ)) -
      (((X : ℝ) / (d : ℝ)) * Real.log ((X : ℝ) / (d : ℝ)) - (X : ℝ) / (d : ℝ)))
  have hrew :
      ((∑ q ∈ Finset.Icc 1 Q₂, Real.log (q : ℝ)) - ∑ q ∈ Finset.Icc 1 Q₁, Real.log (q : ℝ)) -
        ((((2 * (X : ℝ)) / (d : ℝ)) * Real.log ((2 * (X : ℝ)) / (d : ℝ)) - (2 * (X : ℝ)) / (d : ℝ)) -
          (((X : ℝ) / (d : ℝ)) * Real.log ((X : ℝ) / (d : ℝ)) - (X : ℝ) / (d : ℝ))) =
      ((∑ q ∈ Finset.Icc 1 Q₂, Real.log (q : ℝ)) -
          (((2 * (X : ℝ)) / (d : ℝ)) * Real.log ((2 * (X : ℝ)) / (d : ℝ)) - (2 * (X : ℝ)) / (d : ℝ))) -
        ((∑ q ∈ Finset.Icc 1 Q₁, Real.log (q : ℝ)) -
          (((X : ℝ) / (d : ℝ)) * Real.log ((X : ℝ) / (d : ℝ)) - (X : ℝ) / (d : ℝ))) := by ring
  rw [hrew]
  linarith

private lemma sum_conv_mul_Ico_real_eq {A B L : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hBL : B - 1 ≤ L)
    (f g w : ℕ → ℝ) :
    (∑ n ∈ Finset.Ico A B, (∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2) * w n) =
      ∑ b ∈ Finset.Icc 1 L,
        g b * ∑ a ∈ Finset.Ico ((A - 1) / b + 1) ((B - 1) / b + 1), f a * w (a * b) := by
  have hc := congrArg Complex.re
    (_root_.RHTower.Sieve.sum_conv_mul_Ico_eq hA hB hBL
      (fun n => (f n : ℂ)) (fun n => (g n : ℂ)) (fun n => (w n : ℂ)))
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re] using hc

/-- **Unconditional Type-I main-term recovery (`1 ≤ U`, `1 ≤ V`, `32 U V ≤ X`):**
because both `s = 1` pole-jet defects of `jetClearedMoebius V` vanish identically,
`|jetClearedVaughanTypeI U V X - X| ≤ C_I · U · V · log(4 X)` with **zero** `moebiusHarmonicSum V`
or log-derivative residual. -/
theorem abs_jetClearedVaughanTypeI_sub_X_le :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ {U V X : ℕ}, 1 ≤ U → 1 ≤ V → 32 * U * V ≤ X →
      |jetClearedVaughanTypeI U V X - (X : ℝ)| ≤
        C_I * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
  obtain ⟨C_BV, hC1, hC_BV⟩ := exists_jetClearedMoebius_uniform_bound
  refine ⟨260 * C_BV, by positivity, fun {U V X} hU1 hV1 hUVX => ?_⟩
  have hX1 : 1 ≤ X := by nlinarith
  have h2X1 : 1 ≤ 2 * X := by omega
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 * (X : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  obtain ⟨hH_zero, hL_one⟩ := jetClearedMoebius_doubleJet_annihilation hV1
  -- Part A: First Type-I sum `(ζ * Λ_{≤ U} * μ̂_V)` has main term `X · L₀ · 0 = 0`!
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
        have hm : p.1 * p.2 ≤ 32 * U * V := by nlinarith
        omega
      · rw [(jetClearedMoebius_apply_cases V p.2).2.2.2.2 (by omega), mul_zero]
    · rw [if_neg hp1, zero_mul]
  have hG_prod_id : ∀ φ : ℕ → ℝ,
      (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * φ b) =
        ∑ r ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (32 * V),
          (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d * φ (r * d) := by
    intro φ
    trans (∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 (32 * V),
        (ArithmeticFunction.vonMangoldt p.1 : ℝ) * jetClearedMoebius V p.2 * φ (p.1 * p.2))
    · dsimp only [G]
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
          rw [(jetClearedMoebius_apply_cases V x.2.2).2.2.2.2 h2, mul_zero, zero_mul]
        · rw [if_neg h1, zero_mul, zero_mul]
      change (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal), f_sig x) = _
      rw [hfilt]
      symm
      refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p⟩) (fun x => x.2) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨r, d⟩ hp
        obtain ⟨hr, hd⟩ := Finset.mem_product.mp hp
        obtain ⟨hr1, hrU⟩ := Finset.mem_Icc.mp hr
        obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
        have hrd : r * d ≤ 32 * U * V := by nlinarith
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hd1, hrd⟩,
            Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_zero_of_lt (Nat.mul_pos hr1 hd1)⟩⟩, hrU, hdV⟩
      · rintro ⟨b, ⟨r, d⟩⟩ hx
        obtain ⟨hsig, hrU, hdV⟩ := Finset.mem_filter.mp hx
        obtain ⟨hb, hanti⟩ := Finset.mem_sigma.mp hsig
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hprod : r * d = b := (Nat.mem_divisorsAntidiagonal.mp hanti).1
        have hr1 : 1 ≤ r := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hprod; omega
        have hd1 : 1 ≤ d := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hprod; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrU⟩, Finset.mem_Icc.mpr ⟨hd1, hdV⟩⟩
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨b, ⟨r, d⟩⟩ hx
        have hprod : r * d = b :=
          (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).1
        dsimp at hprod ⊢; subst hprod; rfl
      · rintro ⟨r, d⟩ hp
        have hrU : r ≤ U := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).2
        dsimp only [f_sig]
        rw [_root_.RHTower.Sieve.truncAF_apply, if_pos hrU]
    · rw [Finset.sum_product]
  have hG_div_zero : (∑ b ∈ Finset.Icc 1 (32 * U * V), G b * ((X : ℝ) / (b : ℝ))) = 0 := by
    rw [hG_prod_id (fun b => (X : ℝ) / (b : ℝ))]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hc : ∀ d ∈ Finset.Icc 1 (32 * V),
        (ArithmeticFunction.vonMangoldt r : ℝ) * jetClearedMoebius V d *
            ((X : ℝ) / ((r * d : ℕ) : ℝ)) =
          ((ArithmeticFunction.vonMangoldt r : ℝ) * (X : ℝ) / (r : ℝ)) *
            (jetClearedMoebius V d / (d : ℝ)) := fun d _ => by
      push_cast; ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hH_zero, mul_zero]
  have hG_l1 : (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|) ≤
      32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    let B_af : ArithmeticFunction ℝ :=
      ⟨fun d => if d = 0 then 0 else if d ≤ 32 * V then C_BV else 0, if_pos rfl⟩
    have hB_apply : ∀ d : ℕ, B_af d = if d = 0 then 0 else if d ≤ 32 * V then C_BV else 0 :=
      fun _ => rfl
    let G_pos : ArithmeticFunction ℝ :=
      _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * B_af
    have hG_le_pos : ∀ b ∈ Finset.Icc 1 (32 * U * V), |G b| ≤ G_pos b := by
      intro b _
      dsimp only [G, G_pos]
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      have hvm_nn : 0 ≤ _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U p.1 := by
        rw [_root_.RHTower.Sieve.truncAF_apply]
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      rw [abs_of_nonneg hvm_nn]
      refine mul_le_mul_of_nonneg_left ?_ hvm_nn
      rw [hB_apply]
      split_ifs with hp20 hp2V
      · rw [hp20]; simp
      · exact hC_BV V hV1 p.2
      · rw [(jetClearedMoebius_apply_cases V p.2).2.2.2.2 (by omega), abs_zero]
    -- Sum `G_pos b` over `1 ≤ b ≤ 32 U V` via product of `(1..U) × (1..32V)`!
    calc (∑ b ∈ Finset.Icc 1 (32 * U * V), |G b|)
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V), G_pos b := Finset.sum_le_sum hG_le_pos
      _ ≤ (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ)) *
            (32 * C_BV * (V : ℝ)) := by
          -- Every `b ∈ Icc 1 (32 U V)` has `G_pos b` summed over pairs `(r, d)` in `Icc 1 U × Icc 1 (32 V)`
          have hexp_pos :
              (∑ b ∈ Finset.Icc 1 (32 * U * V), G_pos b) ≤
                ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 (32 * V),
                  (ArithmeticFunction.vonMangoldt p.1 : ℝ) * C_BV := by
            dsimp only [G_pos]
            simp_rw [ArithmeticFunction.mul_apply, hB_apply]
            rw [Finset.sum_sigma']
            let S_sig := ((Finset.Icc 1 (32 * U * V)).sigma fun b => b.divisorsAntidiagonal).filter
              fun x => x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V
            have h1 :
                (∑ x ∈ (Finset.Icc 1 (32 * U * V)).sigma (fun b => b.divisorsAntidiagonal),
                    _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1 *
                      (if x.2.2 = 0 then (0 : ℝ) else if x.2.2 ≤ 32 * V then C_BV else 0)) =
                  ∑ x ∈ S_sig, (ArithmeticFunction.vonMangoldt x.2.1 : ℝ) * C_BV := by
              trans (∑ x ∈ S_sig,
                  _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U x.2.1 *
                    (if x.2.2 = 0 then (0 : ℝ) else if x.2.2 ≤ 32 * V then C_BV else 0))
              · symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
                rw [Finset.mem_filter] at hnot
                have h_or : ¬(x.2.1 ≤ U ∧ x.2.2 ≤ 32 * V) := fun hc => hnot ⟨hx, hc⟩
                rw [_root_.RHTower.Sieve.truncAF_apply]
                by_cases h1' : x.2.1 ≤ U
                · have h2' : ¬ x.2.2 ≤ 32 * V := fun hc => h_or ⟨h1', hc⟩
                  simp [h2']
                · simp [h1']
              · refine Finset.sum_congr rfl fun x hx => ?_
                obtain ⟨hsig, h1', h2'⟩ := Finset.mem_filter.mp hx
                obtain ⟨hb, hanti⟩ := Finset.mem_sigma.mp hsig
                have hb1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hb).1
                have hprod : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hanti).1
                have hp2_ne0 : x.2.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
                rw [_root_.RHTower.Sieve.truncAF_apply, if_pos h1', if_neg hp2_ne0, if_pos h2']
            rw [h1]
            refine le_of_eq ?_
            symm
            refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p⟩) (fun x => x.2) ?_ ?_ ?_ ?_ ?_
            · rintro ⟨r, d⟩ hp
              obtain ⟨hr, hd⟩ := Finset.mem_product.mp hp
              obtain ⟨hr1, hrU⟩ := Finset.mem_Icc.mp hr
              obtain ⟨hd1, hdV⟩ := Finset.mem_Icc.mp hd
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr1 hd1, by nlinarith⟩,
                  Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_zero_of_lt (Nat.mul_pos hr1 hd1)⟩⟩, hrU, hdV⟩
            · rintro ⟨b, ⟨r, d⟩⟩ hx
              obtain ⟨hsig, hrU, hdV⟩ := Finset.mem_filter.mp hx
              obtain ⟨hb, hanti⟩ := Finset.mem_sigma.mp hsig
              have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
              have hprod : r * d = b := (Nat.mem_divisorsAntidiagonal.mp hanti).1
              have hr1 : 1 ≤ r := by
                by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hprod; omega
              have hd1 : 1 ≤ d := by
                by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hprod; omega
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrU⟩, Finset.mem_Icc.mpr ⟨hd1, hdV⟩⟩
            · rintro ⟨_, _⟩ _; rfl
            · rintro ⟨b, ⟨r, d⟩⟩ hx
              have hprod : r * d = b :=
                (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).1
              dsimp at hprod ⊢; subst hprod; rfl
            · rintro ⟨_, _⟩ _; rfl
          refine hexp_pos.trans (le_of_eq ?_)
          rw [Finset.sum_product]
          have hc : ∀ r ∈ Finset.Icc 1 U,
              (∑ _d ∈ Finset.Icc 1 (32 * V), (ArithmeticFunction.vonMangoldt r : ℝ) * C_BV) =
                (ArithmeticFunction.vonMangoldt r : ℝ) * (32 * C_BV * (V : ℝ)) := fun r _ => by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul,
              Nat.cast_ofNat]
            ring
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
      _ ≤ ((U : ℝ) * Real.log (4 * (X : ℝ))) * (32 * C_BV * (V : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (∑ r ∈ Finset.Icc 1 U, (ArithmeticFunction.vonMangoldt r : ℝ))
              ≤ ∑ _r ∈ Finset.Icc 1 U, Real.log (4 * (X : ℝ)) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hrU : r ≤ U := (Finset.mem_Icc.mp hr).2
                have hrX : (r : ℝ) ≤ 4 * (X : ℝ) := by
                  have : r ≤ X := hrU.trans (by nlinarith)
                  have hr' : (r : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr this
                  linarith
                exact ArithmeticFunction.vonMangoldt_le_log.trans
                  (by by_cases hr0 : r = 0
                      · subst hr0; simp; linarith
                      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)) hrX)
            _ = (U : ℝ) * Real.log (4 * (X : ℝ)) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = 32 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by push_cast; ring
  have hterm1_bd :
      |∑ n ∈ Finset.Ico X (2 * X),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
              jetClearedMoebius V) n)| ≤
        64 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    have hconv :
        (∑ n ∈ Finset.Ico X (2 * X),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n)) =
          ∑ b ∈ Finset.Icc 1 (32 * U * V),
            G b * (((Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1)).card : ℕ) : ℝ) := by
      have h1 :
          (∑ n ∈ Finset.Ico X (2 * X), (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G) n)) =
            ∑ n ∈ Finset.Ico X (2 * X),
              (∑ p ∈ n.divisorsAntidiagonal,
                ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) p.1) * G p.2) * (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ArithmeticFunction.mul_apply, mul_one]
      rw [h1, sum_conv_mul_Ico_real_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
        (fun a => ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) a : ℝ))
        (fun b => G b) (fun _ => (1 : ℝ))]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 32 * U * V ≤ 2 * X))]
      · refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        have hones : ∀ m ∈ Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1),
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) m : ℝ) * (1 : ℝ) = 1 := by
          intro m hm
          have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) (Finset.mem_Ico.mp hm).1
          simp [ArithmeticFunction.zeta_apply]; omega
        rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro b hb hnot
        rw [Finset.mem_Icc] at hb hnot
        rw [hG_supp b (by omega), zero_mul]
    have hmul_assoc :
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U * jetClearedMoebius V =
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * G := mul_assoc _ _ _
    rw [hmul_assoc, hconv, ← sub_zero (∑ b ∈ Finset.Icc 1 (32 * U * V), _), ← hG_div_zero,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ b ∈ Finset.Icc 1 (32 * U * V),
            |G b * (((Finset.Ico ((X - 1) / b + 1) ((2 * X - 1) / b + 1)).card : ℕ) : ℝ) -
              G b * ((X : ℝ) / (b : ℝ))|)
        ≤ ∑ b ∈ Finset.Icc 1 (32 * U * V), 2 * |G b| := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨hb1, hb_hi⟩ := Finset.mem_Icc.mp hb
          rw [← mul_sub, abs_mul, mul_comm 2 |G b|]
          exact mul_le_mul_of_nonneg_left (fiber_count_Ico_approx hb1 (hb_hi.trans hUVX)) (abs_nonneg _)
      _ = 2 * ∑ b ∈ Finset.Icc 1 (32 * U * V), |G b| := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by linarith
  -- Part B: Second Type-I sum `(log * μ̂_V)` equals `X` up to `192 C_BV V log(4 X)`!
  have hterm2_bd :
      |(∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.log * jetClearedMoebius V) n)) - (X : ℝ)| ≤
        192 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
    have hconv2 :
        (∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.log * jetClearedMoebius V) n)) =
          ∑ d ∈ Finset.Icc 1 (32 * V),
            jetClearedMoebius V d *
              ∑ q ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1), Real.log (q : ℝ) := by
      have h1 :
          (∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.log * jetClearedMoebius V) n)) =
            ∑ n ∈ Finset.Ico X (2 * X),
              (∑ p ∈ n.divisorsAntidiagonal,
                ArithmeticFunction.log p.1 * jetClearedMoebius V p.2) * (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ArithmeticFunction.mul_apply, mul_one]
      rw [h1, sum_conv_mul_Ico_real_eq hX1 h2X1 (by omega : 2 * X - 1 ≤ 2 * X)
        (fun q => (ArithmeticFunction.log q : ℝ))
        (fun d => jetClearedMoebius V d) (fun _ => (1 : ℝ))]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by nlinarith : 32 * V ≤ 2 * X))]
      · refine Finset.sum_congr rfl fun d _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [ArithmeticFunction.log_apply, mul_one]
      · intro d hd hnot
        rw [Finset.mem_Icc] at hd hnot
        rw [(jetClearedMoebius_apply_cases V d).2.2.2.2 (by omega), zero_mul]
    set I_log : ℝ := 2 * (X : ℝ) * Real.log (2 * (X : ℝ)) - (X : ℝ) * Real.log (X : ℝ) - (X : ℝ)
    have hmain2_eq :
        (∑ d ∈ Finset.Icc 1 (32 * V),
            jetClearedMoebius V d * (I_log / (d : ℝ) - (Real.log (d : ℝ) / (d : ℝ)) * (X : ℝ))) =
          (X : ℝ) := by
      have hc : ∀ d ∈ Finset.Icc 1 (32 * V),
          jetClearedMoebius V d * (I_log / (d : ℝ) - (Real.log (d : ℝ) / (d : ℝ)) * (X : ℝ)) =
            I_log * (jetClearedMoebius V d / (d : ℝ)) -
              (X : ℝ) * (jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) := fun d _ => by ring
      rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hH_zero, mul_zero, zero_sub, ← mul_neg, hL_one, mul_one]
    conv_lhs => rw [hconv2, ← hmain2_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 (32 * V),
            |jetClearedMoebius V d *
                (∑ q ∈ Finset.Ico ((X - 1) / d + 1) ((2 * X - 1) / d + 1), Real.log (q : ℝ)) -
              jetClearedMoebius V d * (I_log / (d : ℝ) - (Real.log (d : ℝ) / (d : ℝ)) * (X : ℝ))|)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * V), C_BV * (6 * Real.log (4 * (X : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hC_BV V hV1 d)
            (fiber_log_Ico_approx hd1 (by nlinarith : d ≤ X))
            (abs_nonneg _) (by linarith)
      _ = 192 * C_BV * (V : ℝ) * Real.log (4 * (X : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul,
            Nat.cast_ofNat]
          ring
      _ ≤ 192 * C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
          have hUV : (V : ℝ) ≤ ((U * V : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_mul_of_pos_left V hU1
          have hfac_nn : 0 ≤ 192 * C_BV * Real.log (4 * (X : ℝ)) := by positivity
          nlinarith
  unfold jetClearedVaughanTypeI
  have htri := abs_add_le
    (-(∑ n ∈ Finset.Ico X (2 * X),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            _root_.RHTower.Sieve.truncAF ArithmeticFunction.vonMangoldt U *
            jetClearedMoebius V) n)))
    ((∑ n ∈ Finset.Ico X (2 * X), ((ArithmeticFunction.log * jetClearedMoebius V) n)) - (X : ℝ))
  rw [abs_neg, ← add_sub_assoc] at htri
  have hfac_uv_nn : 0 ≤ C_BV * ((U * V : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by positivity
  linarith

/-! ### Part 4: Breaking the `α = 1 / 3` Decoupling Wall and the Pure Type-II `IsRuler` -/

/-- Balanced small-exponent jet-cleared Type-II width reading (`u = v = (1 - α) / 3 > 0`):
for every `0 < α < 1 / 2 - β`, `|jetClearedVaughanTypeII U_X V_X X| = O_α(X^{1 - α})` across all
`X ≥ 2`. -/
def BalancedJetClearedTypeIIReading (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      |jetClearedVaughanTypeII U_X V_X X| ≤ K * (X : ℝ) ^ (1 - α)

private lemma unconditional_jetClearedTypeI_power_bound
    {u v α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (_ : 0 < α) (_hα_hi : α < 1 / 2)
    (huv : u + v < 1 - α) :
    ∃ K_I : ℝ, 0 < K_I ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |jetClearedVaughanTypeI U_X V_X X - (X : ℝ)| ≤ K_I * (X : ℝ) ^ (1 - α) := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := abs_jetClearedVaughanTypeI_sub_X_le
  set δ : ℝ := (1 - α) - (u + v)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  -- Eventually `32 U_X V_X ≤ X` and `C_I * U_X * V_X * log(4 X) ≤ X^{1 - α}`.
  have hlim :
      Tendsto (fun X : ℕ =>
        (128 * C_I) * (Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hlog := ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero.comp h4).const_mul
      ((128 * C_I) * (4 : ℝ) ^ δ)
    rw [mul_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) δ).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos δ).ne']
  have hev_small : ∀ᶠ X : ℕ in atTop,
      2 ≤ X ∧
      (1 : ℝ) ≤ (X : ℝ) ^ u ∧
      (1 : ℝ) ≤ (X : ℝ) ^ v ∧
      (32 : ℝ) * (X : ℝ) ^ (u + v) ≤ (X : ℝ) ∧
      (128 * C_I) * (Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ) ≤ 1 := by
    have htop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hu_top : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
      (tendsto_rpow_atTop hu0).comp htop
    have hv_top : Tendsto (fun X : ℕ => (X : ℝ) ^ v) atTop atTop :=
      (tendsto_rpow_atTop hv0).comp htop
    have hgap1 : 0 < 1 - (u + v) := by linarith
    have h32_top : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - (u + v))) atTop atTop :=
      (tendsto_rpow_atTop hgap1).comp htop
    filter_upwards [eventually_ge_atTop 2,
      hu_top.eventually_ge_atTop 1,
      hv_top.eventually_ge_atTop 1,
      h32_top.eventually_ge_atTop 32,
      hlim.eventually (Iic_mem_nhds zero_lt_one)] with X hX2 hXu hXv hX32 hsmall
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h32_le : (32 : ℝ) * (X : ℝ) ^ (u + v) ≤ (X : ℝ) := by
      calc (32 : ℝ) * (X : ℝ) ^ (u + v)
          ≤ (X : ℝ) ^ (1 - (u + v)) * (X : ℝ) ^ (u + v) :=
            mul_le_mul_of_nonneg_right hX32 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
        _ = (X : ℝ) := Real.rpow_one _
    exact ⟨hX2, hXu, hXv, h32_le, hsmall⟩
  rw [Filter.eventually_atTop] at hev_small
  obtain ⟨X₀, hX₀⟩ := hev_small
  let head_val (X : ℕ) : ℝ :=
    |jetClearedVaughanTypeI (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X - (X : ℝ)|
  set K_I : ℝ := 1 + ∑ k ∈ Finset.range X₀, head_val k
  refine ⟨K_I, by
      dsimp only [K_I]
      have : 0 ≤ ∑ k ∈ Finset.range X₀, head_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith,
    fun X hX2 => ?_⟩
  dsimp only
  set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
  set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hge : X₀ ≤ X
  · obtain ⟨_, hXu1, hXv1, h32_le, hsmall⟩ := hX₀ X hge
    have hU_le : (U_X : ℝ) ≤ (X : ℝ) ^ u := by
      dsimp only [U_X]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hXu1 (Nat.floor_le (by positivity))
    have hV_le : (V_X : ℝ) ≤ (X : ℝ) ^ v := by
      dsimp only [V_X]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le hXv1 (Nat.floor_le (by positivity))
    have hUV_le : ((U_X * V_X : ℕ) : ℝ) ≤ (X : ℝ) ^ (u + v) := by
      rw [Nat.cast_mul, Real.rpow_add hX_pos]
      exact mul_le_mul hU_le hV_le (Nat.cast_nonneg _) (by positivity)
    have h32UV : 32 * U_X * V_X ≤ X := by
      have hr : (((32 * U_X * V_X : ℕ) : ℝ)) ≤ (X : ℝ) := by
        calc (((32 * U_X * V_X : ℕ) : ℝ))
            = (32 : ℝ) * ((U_X * V_X : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (32 : ℝ) * (X : ℝ) ^ (u + v) := mul_le_mul_of_nonneg_left hUV_le (by norm_num)
          _ ≤ (X : ℝ) := h32_le
      exact Nat.cast_le.mp hr
    have hb := hCI (le_max_left 1 _) (le_max_left 1 _) h32UV
    have hmain_le1 :
        C_I * ((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) ≤ (X : ℝ) ^ (1 - α) := by
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ)) :=
        Real.log_nonneg (by linarith)
      have h1 :
          C_I * ((U_X * V_X : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) ≤
            C_I * (X : ℝ) ^ (u + v) * Real.log (4 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV_le hCI_pos.le) hlog_nn
      have h2 :
          C_I * (X : ℝ) ^ (u + v) * Real.log (4 * (X : ℝ)) =
            (C_I * (Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ)) * (X : ℝ) ^ (1 - α) := by
        have hsplit : (X : ℝ) ^ (1 - α) = (X : ℝ) ^ (u + v) * (X : ℝ) ^ δ := by
          rw [← Real.rpow_add hX_pos]; congr 2; dsimp only [δ]; ring
        rw [hsplit]
        field_simp [(Real.rpow_pos_of_pos hX_pos δ).ne']
      have h3 : C_I * (Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ) ≤ 1 := by
        have : 0 ≤ Real.log (4 * (X : ℝ)) / (X : ℝ) ^ δ := by positivity
        nlinarith [hsmall]
      exact h1.trans (h2.le.trans ((mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)).trans_eq (one_mul _)))
    have hK_ge1 : (1 : ℝ) ≤ K_I := by
      dsimp only [K_I]
      have : 0 ≤ ∑ k ∈ Finset.range X₀, head_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    calc |jetClearedVaughanTypeI U_X V_X X - (X : ℝ)|
        ≤ (X : ℝ) ^ (1 - α) := hb.trans hmain_le1
      _ = 1 * (X : ℝ) ^ (1 - α) := (one_mul _).symm
      _ ≤ K_I * (X : ℝ) ^ (1 - α) :=
          mul_le_mul_of_nonneg_right hK_ge1 (Real.rpow_nonneg hX_pos.le _)
  · have hmem : X ∈ Finset.range X₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
    have hle_sum : head_val X ≤ ∑ k ∈ Finset.range X₀, head_val k :=
      Finset.single_le_sum (f := head_val) (fun _ _ => abs_nonneg _) hmem
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - α) :=
      Real.one_le_rpow hX_ge1 (by linarith)
    calc head_val X
        ≤ K_I := by dsimp only [K_I]; linarith
      _ = K_I * 1 := (mul_one _).symm
      _ ≤ K_I * (X : ℝ) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hpow_ge1 (by
            dsimp only [K_I]
            have : 0 ≤ ∑ k ∈ Finset.range X₀, head_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith)

private lemma dyadic_vonMangoldt_bound_of_zeroReSup_lt
    {α : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hsup : _root_.RHTower.zeroReSup < 1 - α) :
    ∃ K_vm : ℝ, 0 < K_vm ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)| ≤
        K_vm * (X : ℝ) ^ (1 - α) := by
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hsup
  refine ⟨4 * C_psi + 1, by positivity, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpsi_diff :
      (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) =
        Chebyshev.psi ((2 * X - 1 : ℕ) : ℝ) - Chebyshev.psi ((X - 1 : ℕ) : ℝ) := by
    rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast]
    have hu : Finset.Ioc 0 (X - 1) ∪ Finset.Ico X (2 * X) = Finset.Ioc 0 (2 * X - 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ioc 0 (X - 1)) (Finset.Ico X (2 * X)) := by
      rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ioc] at a; rw [Finset.mem_Ico] at b; omega
    have hsum := Finset.sum_union hdisj (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
    rw [hu] at hsum
    linarith
  have herr1 := hC_psi ((X - 1 : ℕ) : ℝ) (Nat.one_le_cast.mpr (by omega))
  have herr2 := hC_psi ((2 * X - 1 : ℕ) : ℝ) (Nat.one_le_cast.mpr (by omega))
  have hr1 : ((X - 1 : ℕ) : ℝ) ^ (1 - α) ≤ (X : ℝ) ^ (1 - α) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by linarith)
  have hr2 : ((2 * X - 1 : ℕ) : ℝ) ^ (1 - α) ≤ 2 * (X : ℝ) ^ (1 - α) := by
    calc ((2 * X - 1 : ℕ) : ℝ) ^ (1 - α)
        ≤ (2 * (X : ℝ)) ^ (1 - α) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show 2 * X - 1 ≤ 2 * X by omega))
            (by linarith)
      _ = (2 : ℝ) ^ (1 - α) * (X : ℝ) ^ (1 - α) := Real.mul_rpow zero_le_two hX_pos.le
      _ ≤ 2 * (X : ℝ) ^ (1 - α) :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
            (Real.rpow_nonneg hX_pos.le _)
  have hcast_diff : ((2 * X - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ) = (X : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hrew :
      (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ) =
        (Chebyshev.psi ((2 * X - 1 : ℕ) : ℝ) - ((2 * X - 1 : ℕ) : ℝ)) -
          (Chebyshev.psi ((X - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ)) := by
    linarith [hpsi_diff, hcast_diff]
  rw [hrew]
  have htri := abs_sub
    (Chebyshev.psi ((2 * X - 1 : ℕ) : ℝ) - ((2 * X - 1 : ℕ) : ℝ))
    (Chebyshev.psi ((X - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ))
  have hb1 : |Chebyshev.psi ((X - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ)| ≤ C_psi * (X : ℝ) ^ (1 - α) :=
    herr1.trans (mul_le_mul_of_nonneg_left hr1 hC_psi0)
  have hb2 : |Chebyshev.psi ((2 * X - 1 : ℕ) : ℝ) - ((2 * X - 1 : ℕ) : ℝ)| ≤
      2 * C_psi * (X : ℝ) ^ (1 - α) :=
    herr2.trans ((mul_le_mul_of_nonneg_left hr2 hC_psi0).trans_eq (by ring))
  have hpow_nn : 0 ≤ (X : ℝ) ^ (1 - α) := Real.rpow_nonneg hX_pos.le _
  nlinarith

/-- **Breaking `#vaughan-dyadic-decoupling` across all `0 < α < 1 / 2` (including `1 / 3 < α < 1 / 2`):**
for **every** `0 < α < 1 / 2` and **every** `u > 0, v > 0` with `u + v < 1 - α`:
1. `|jetClearedVaughanTypeI U_X V_X X - X| = O(X^{1 - α})` holds **unconditionally**;
2. under `RiemannHypothesis`, **both** `|∑_{X ≤ n < 2 X} Λ(n) - X| = O(X^{1 - α})` and
   `|jetClearedVaughanTypeII U_X V_X X| = O(X^{1 - α})` hold simultaneously across all `X ≥ 2`. -/
theorem rh_jetClearedVaughanTypeII_decoupled_all_alpha
    {u v α : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hα0 : 0 < α) (hα_hi : α < 1 / 2)
    (huv : u + v < 1 - α) :
    (∃ K_I : ℝ, 0 < K_I ∧ ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
      let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
      |jetClearedVaughanTypeI U_X V_X X - (X : ℝ)| ≤ K_I * (X : ℝ) ^ (1 - α)) ∧
    (RiemannHypothesis →
      ∃ K_II : ℝ, 0 < K_II ∧ ∀ X : ℕ, 2 ≤ X →
        let U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
        let V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
        |(∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)| ≤
          K_II * (X : ℝ) ^ (1 - α) ∧
        |jetClearedVaughanTypeII U_X V_X X| ≤ K_II * (X : ℝ) ^ (1 - α)) := by
  obtain ⟨K_I, hKI_pos, hKI⟩ := unconditional_jetClearedTypeI_power_bound hu0 hv0 hα0 hα_hi huv
  refine ⟨⟨K_I, hKI_pos, hKI⟩, fun hRH => ?_⟩
  have hΘ_half : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    have hw0 : zetaZeroWidth = 0 := riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH
    rw [GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
      (σ := 0) le_rfl).mp (by linarith)
    simpa using this
  obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
    dyadic_vonMangoldt_bound_of_zeroReSup_lt hα0 hα_hi (by linarith)
  -- Ensure `U_X < X` eventually (`u < 1 - α < 1`), and pad finitely many small `X`.
  have hu_lt1 : u < 1 := by linarith
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
  let pad_val (X : ℕ) : ℝ :=
    |jetClearedVaughanTypeII (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ v⌋₊) X|
  set K_II : ℝ := K_vm + K_I + ∑ k ∈ Finset.range X₁, pad_val k
  refine ⟨K_II, by
      dsimp only [K_II]
      have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith,
    fun X hX2 => ?_⟩
  dsimp only
  set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
  set V_X := max 1 ⌊(X : ℝ) ^ v⌋₊
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpad_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_val k :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hvm_X :
      |(∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)| ≤
        K_II * (X : ℝ) ^ (1 - α) :=
    (hKvm X hX2).trans (mul_le_mul_of_nonneg_right (by dsimp only [K_II]; linarith)
      (Real.rpow_nonneg hX_pos.le _))
  refine ⟨hvm_X, ?_⟩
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
      have h1_lt : 1 < X := by omega
      exact max_lt h1_lt (Nat.cast_lt.mp hfl_lt)
    have hdecomp := dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII hUX_lt V_X
    have hII_eq :
        jetClearedVaughanTypeII U_X V_X X =
          ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)) -
            (jetClearedVaughanTypeI U_X V_X X - (X : ℝ)) := by
      linarith [hdecomp]
    rw [hII_eq]
    have htri := abs_sub
      ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ))
      (jetClearedVaughanTypeI U_X V_X X - (X : ℝ))
    have hb1 := hKvm X hX2
    have hb2 := hKI X hX2
    dsimp only at hb2
    have hpad_pow : 0 ≤ (∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) :=
      mul_nonneg hpad_nn (Real.rpow_nonneg hX_pos.le _)
    dsimp only [K_II]
    linarith [htri, hb1, hb2, hpad_pow,
      show K_vm * (X : ℝ) ^ (1 - α) + K_I * (X : ℝ) ^ (1 - α) +
          (∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) =
        (K_vm + K_I + ∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) by ring]
  · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
    have hle_sum : pad_val X ≤ ∑ k ∈ Finset.range X₁, pad_val k :=
      Finset.single_le_sum (f := pad_val) (fun _ _ => abs_nonneg _) hmem
    have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - α) :=
      Real.one_le_rpow hX_ge1 (by linarith)
    calc pad_val X
        ≤ K_II := by dsimp only [K_II]; linarith
      _ = K_II * 1 := (mul_one _).symm
      _ ≤ K_II * (X : ℝ) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hpow_ge1 (by dsimp only [K_II]; linarith)

private lemma zeroReSup_le_of_dyadic_vonMangoldt_bound
    {α K_d : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2) (hKd : 0 < K_d)
    (hdyad : ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)| ≤
        K_d * (X : ℝ) ^ (1 - α)) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  -- Sum the binary halving tree `[1, N) = [1, N/2) ⊔ [N/2, 2(N/2)) ⊔ ({N-1} if N odd)`.
  set q_geo : ℝ := (2 : ℝ) ^ (-(1 - α))
  have hq_lt1 : q_geo < 1 := by
    dsimp only [q_geo]
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  have hq_pos : 0 < q_geo := by dsimp only [q_geo]; positivity
  have h1α_pos : 0 < 1 - α := by linarith
  -- Note `log N ≤ N^{1 - α} / (1 - α)` since `log u ≤ u^p / p` for `p = 1 - α > 0`.
  have hlog_le_pow : ∀ N : ℕ, 1 ≤ N →
      Real.log (N : ℝ) ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
    intro N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hexp := Real.add_one_le_exp ((1 - α) * Real.log (N : ℝ))
    rw [mul_comm (1 - α), ← Real.rpow_def_of_pos hN_pos] at hexp
    rw [one_div_mul_eq_div, le_div_iff₀ h1α_pos]
    linarith
  set A_step : ℝ := K_d + 1 / (1 - α) + 2
  -- Prove by strong induction on `N ≥ 1` that `|(∑_{1 ≤ n < N} Λ(n)) - (N - 1)| ≤ (A_step / (1 - q_geo) + 2) * N^{1 - α}`.
  set B_ind : ℝ := A_step / (1 - q_geo) + 2
  have hprefix : ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((N : ℝ) - 1)| ≤
        B_ind * (N : ℝ) ^ (1 - α) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN1
      by_cases hN4 : N < 4
      · -- `N ∈ {1, 2, 3}`: direct small bound `≤ 2 ≤ B_ind * N^{1 - α}`!
        have hB_ge2 : (2 : ℝ) ≤ B_ind := by
          dsimp only [B_ind, A_step]
          have : 0 ≤ (K_d + 1 / (1 - α) + 2) / (1 - q_geo) :=
            div_nonneg (by positivity) (by linarith)
          linarith
        have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
          Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by linarith)
        have hsmall :
            |(∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((N : ℝ) - 1)| ≤ 2 := by
          have hcases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
          rcases hcases with rfl | rfl | rfl
          · simp
          · have hico : Finset.Ico 1 2 = {1} := by decide
            rw [hico, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one]
            norm_num
          · have hico : Finset.Ico 1 3 = {1, 2} := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
            rw [hico, Finset.sum_pair (by decide), ArithmeticFunction.vonMangoldt_apply_one,
              ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
            have hlog2 : Real.log 2 ≤ 1 := by
              have := Real.log_two_lt_d9; linarith
            have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
            rw [abs_le]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        calc |(∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((N : ℝ) - 1)|
            ≤ 2 * 1 := by linarith
          _ ≤ B_ind * (N : ℝ) ^ (1 - α) :=
              mul_le_mul hB_ge2 hpow_ge1 zero_le_one (by linarith)
      · have hN_ge4 : 4 ≤ N := not_lt.mp hN4
        set M : ℕ := N / 2
        have hM2 : 2 ≤ M := by dsimp only [M]; omega
        have hM_lt : M < N := Nat.div_lt_self (by omega) one_lt_two
        have hih := ih M hM_lt (by omega)
        have hdy_M := hdyad M hM2
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        have hM_le_half : (M : ℝ) ≤ (N : ℝ) / 2 :=
          (le_div_iff₀ two_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N 2)
        have hM_pow : (M : ℝ) ^ (1 - α) ≤ q_geo * (N : ℝ) ^ (1 - α) := by
          calc (M : ℝ) ^ (1 - α)
              ≤ ((N : ℝ) / 2) ^ (1 - α) :=
                Real.rpow_le_rpow hM_pos.le hM_le_half (by linarith)
            _ = (N : ℝ) ^ (1 - α) * ((2 : ℝ) ^ (1 - α))⁻¹ := by
                rw [Real.div_rpow hN_pos.le zero_le_two, div_eq_mul_inv]
            _ = q_geo * (N : ℝ) ^ (1 - α) := by
                dsimp only [q_geo]; rw [Real.rpow_neg zero_le_two, mul_comm]
        -- Split `Ico 1 N = Ico 1 M ∪ Ico M (2 M) ∪ Ico (2 M) N` (where `2 M ∈ {N - 1, N}`).
        have hu1 : Finset.Ico 1 M ∪ Finset.Ico M (2 * M) = Finset.Ico 1 (2 * M) := by
          ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd1 : Disjoint (Finset.Ico 1 M) (Finset.Ico M (2 * M)) := by
          rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ico] at a b; omega
        have hu2 : Finset.Ico 1 (2 * M) ∪ Finset.Ico (2 * M) N = Finset.Ico 1 N := by
          ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hd2 : Disjoint (Finset.Ico 1 (2 * M)) (Finset.Ico (2 * M) N) := by
          rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ico] at a b; omega
        have hsum_split :
            (∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) =
              (∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) +
                (∑ n ∈ Finset.Ico M (2 * M), (ArithmeticFunction.vonMangoldt n : ℝ)) +
                (∑ n ∈ Finset.Ico (2 * M) N, (ArithmeticFunction.vonMangoldt n : ℝ)) := by
          rw [← hu2, Finset.sum_union hd2, ← hu1, Finset.sum_union hd1]
        have hrem_tail :
            |(∑ n ∈ Finset.Ico (2 * M) N, (ArithmeticFunction.vonMangoldt n : ℝ)) -
                ((N : ℝ) - 2 * (M : ℝ))| ≤
              (1 / (1 - α) + 1) * (N : ℝ) ^ (1 - α) := by
          have h2M_cases : 2 * M = N ∨ 2 * M + 1 = N := by dsimp only [M]; omega
          rcases h2M_cases with h_ev | h_od
          · rw [h_ev, Finset.Ico_self, Finset.sum_empty]
            have : (N : ℝ) - 2 * (M : ℝ) = 0 := by
              have hr : (2 : ℝ) * (M : ℝ) = (N : ℝ) := by exact_mod_cast h_ev
              linarith
            rw [this, sub_zero, abs_zero]
            positivity
          · have hico_single : Finset.Ico (2 * M) N = {2 * M} := by
              ext n; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
            have hdiff1 : (N : ℝ) - 2 * (M : ℝ) = 1 := by
              have hr : (2 : ℝ) * (M : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h_od
              linarith
            rw [hico_single, Finset.sum_singleton, hdiff1]
            have hvm_le : (ArithmeticFunction.vonMangoldt (2 * M) : ℝ) ≤
                (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := by
              calc (ArithmeticFunction.vonMangoldt (2 * M) : ℝ)
                  ≤ Real.log ((2 * M : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
                _ ≤ Real.log (N : ℝ) :=
                    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
                _ ≤ (1 / (1 - α)) * (N : ℝ) ^ (1 - α) := hlog_le_pow N hN1
            have hvm_nn : 0 ≤ (ArithmeticFunction.vonMangoldt (2 * M) : ℝ) :=
              ArithmeticFunction.vonMangoldt_nonneg
            have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - α) :=
              Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by linarith)
            rw [abs_le]
            exact ⟨by nlinarith, by nlinarith⟩
        have halg_split :
            (∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((N : ℝ) - 1) =
              ((∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((M : ℝ) - 1)) +
                ((∑ n ∈ Finset.Ico M (2 * M), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ)) +
                ((∑ n ∈ Finset.Ico (2 * M) N, (ArithmeticFunction.vonMangoldt n : ℝ)) -
                  ((N : ℝ) - 2 * (M : ℝ))) := by
          linarith [hsum_split]
        rw [halg_split]
        have ht1 := abs_add_le
          (((∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((M : ℝ) - 1)) +
            ((∑ n ∈ Finset.Ico M (2 * M), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ)))
          ((∑ n ∈ Finset.Ico (2 * M) N, (ArithmeticFunction.vonMangoldt n : ℝ)) -
            ((N : ℝ) - 2 * (M : ℝ)))
        have ht2 := abs_add_le
          ((∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((M : ℝ) - 1))
          ((∑ n ∈ Finset.Ico M (2 * M), (ArithmeticFunction.vonMangoldt n : ℝ)) - (M : ℝ))
        have hBM :
            B_ind * (M : ℝ) ^ (1 - α) + K_d * (M : ℝ) ^ (1 - α) ≤
              (B_ind * q_geo + K_d) * (N : ℝ) ^ (1 - α) := by
          have h1 : B_ind * (M : ℝ) ^ (1 - α) ≤ B_ind * (q_geo * (N : ℝ) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left hM_pow (by
              dsimp only [B_ind, A_step]
              have : 0 ≤ (K_d + 1 / (1 - α) + 2) / (1 - q_geo) :=
                div_nonneg (by positivity) (by linarith)
              linarith)
          have h2 : K_d * (M : ℝ) ^ (1 - α) ≤ K_d * (N : ℝ) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hM_pos.le (Nat.cast_le.mpr hM_lt.le) (by linarith)) hKd.le
          linarith
        have hclose_B : B_ind * q_geo + K_d + (1 / (1 - α) + 1) ≤ B_ind := by
          have h1q_ne : 1 - q_geo ≠ 0 := by linarith
          have hid : (A_step / (1 - q_geo)) * q_geo + A_step = A_step / (1 - q_geo) := by
            field_simp [h1q_ne]; try ring
          dsimp only [B_ind, A_step] at hid ⊢
          nlinarith [hid, hq_lt1]
        calc _ ≤ B_ind * (M : ℝ) ^ (1 - α) + K_d * (M : ℝ) ^ (1 - α) +
                  (1 / (1 - α) + 1) * (N : ℝ) ^ (1 - α) := by linarith
          _ ≤ (B_ind * q_geo + K_d + (1 / (1 - α) + 1)) * (N : ℝ) ^ (1 - α) := by
              have : (B_ind * q_geo + K_d) * (N : ℝ) ^ (1 - α) +
                  (1 / (1 - α) + 1) * (N : ℝ) ^ (1 - α) =
                (B_ind * q_geo + K_d + (1 / (1 - α) + 1)) * (N : ℝ) ^ (1 - α) := by ring
              linarith
          _ ≤ B_ind * (N : ℝ) ^ (1 - α) :=
              mul_le_mul_of_nonneg_right hclose_B (Real.rpow_nonneg hN_pos.le _)
  -- Deduce `|Chebyshev.psi t - t| ≤ (2 * B_ind + 2) * t^{1 - α}` for all `t ≥ 2` and apply `re_le_half_add_of_chebyshevError_ge_rpow`.
  set C_psi : ℝ := 2 * B_ind + 2
  have hpsi_rpow : ∀ t : ℝ, 2 ≤ t → -(C_psi * t ^ (1 / 2 + (1 / 2 - α))) ≤
      _root_.RHTower.chebyshevError t := by
    intro t ht2
    set N : ℕ := ⌊t⌋₊ + 1
    have hN2 : 2 ≤ N := by
      have : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht2
      dsimp only [N]; omega
    have hpsi_eq : Chebyshev.psi t = ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) := by
      rw [Chebyshev.psi]
      have hset : Finset.Ioc 0 ⌊t⌋₊ = Finset.Ico 1 N := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; dsimp only [N]; omega
      rw [hset]
    have hpref := hprefix N (by omega)
    have hN_le_2t : (N : ℝ) ≤ 2 * t := by
      have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      dsimp only [N]; push_cast; linarith
    have hN_pow : (N : ℝ) ^ (1 - α) ≤ 2 * t ^ (1 - α) := by
      calc (N : ℝ) ^ (1 - α)
          ≤ (2 * t) ^ (1 - α) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_2t (by linarith)
        _ = (2 : ℝ) ^ (1 - α) * t ^ (1 - α) := Real.mul_rpow zero_le_two (by linarith)
        _ ≤ 2 * t ^ (1 - α) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg (by linarith) _)
    have ht_diff : |(N : ℝ) - 1 - t| ≤ 1 := by
      have hlo : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      have hhi : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [N]; push_cast
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have ht_pow_ge1 : (1 : ℝ) ≤ t ^ (1 - α) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hB_nn : 0 ≤ B_ind := by
      dsimp only [B_ind, A_step]
      have : 0 ≤ (K_d + 1 / (1 - α) + 2) / (1 - q_geo) :=
        div_nonneg (by positivity) (by linarith)
      linarith
    have habs_psi : |Chebyshev.psi t - t| ≤ C_psi * t ^ (1 - α) := by
      rw [hpsi_eq]
      have htri := abs_add_le
        ((∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) - ((N : ℝ) - 1))
        (((N : ℝ) - 1) - t)
      rw [sub_add_sub_cancel] at htri
      have h1 : B_ind * (N : ℝ) ^ (1 - α) ≤ 2 * B_ind * t ^ (1 - α) :=
        (mul_le_mul_of_nonneg_left hN_pow hB_nn).trans_eq (by ring)
      dsimp only [C_psi]
      nlinarith
    unfold _root_.RHTower.chebyshevError
    rw [show 1 / 2 + (1 / 2 - α) = 1 - α by ring]
    exact (abs_le.mp habs_psi).1
  haveI := _root_.RHTower.nonempty_xiZeroCopy
  rw [show 1 - α = 1 / 2 + (1 / 2 - α) by ring]
  exact _root_.RHTower.zeroReSup_le fun q =>
    _root_.RHTower.re_le_half_add_of_chebyshevError_ge_rpow
      (by dsimp only [C_psi, B_ind, A_step]
          have : 0 ≤ (K_d + 1 / (1 - α) + 2) / (1 - q_geo) :=
            div_nonneg (by positivity) (by linarith)
          linarith)
      (by linarith : 0 < 1 / 2 - α) (by linarith : 1 / 2 - α < 1 / 2)
      (by norm_num : (1 : ℝ) < 2) hpsi_rpow q

/-- **`BalancedJetClearedTypeIIReading` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`:**
pure Type-II power decay `|jetClearedVaughanTypeII U_X V_X X| = O_α(X^{1 - α})` along
`u = v = (1 - α) / 3` across `0 < α < 1 / 2 - β` measures the exact global zero width
`zetaZeroWidth`, with Type I paid unconditionally across all `0 < α < 1 / 2`. -/
theorem isRuler_balancedJetClearedTypeIIReading :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) BalancedJetClearedTypeIIReading := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · intro hsup α hα0 hα_lt
    set u : ℝ := (1 - α) / 3
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have huv : u + u < 1 - α := by dsimp only [u]; linarith
    have hα_half : α < 1 / 2 := by linarith
    obtain ⟨K_I, hKI_pos, hKI⟩ := unconditional_jetClearedTypeI_power_bound hu0 hu0 hα0 hα_half huv
    obtain ⟨K_vm, hKvm_pos, hKvm⟩ :=
      dyadic_vonMangoldt_bound_of_zeroReSup_lt hα0 hα_half (by linarith)
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let pad_val (X : ℕ) : ℝ :=
      |jetClearedVaughanTypeII (max 1 ⌊(X : ℝ) ^ u⌋₊) (max 1 ⌊(X : ℝ) ^ u⌋₊) X|
    set K : ℝ := K_vm + K_I + ∑ k ∈ Finset.range X₁, pad_val k
    refine ⟨K, by
        dsimp only [K]
        have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith,
      fun X hX2 => ?_⟩
    dsimp only
    set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpad_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_val k :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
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
      have hdecomp := dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII hUX_lt U_X
      have hII_eq :
          jetClearedVaughanTypeII U_X U_X X =
            ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)) -
              (jetClearedVaughanTypeI U_X U_X X - (X : ℝ)) := by
        linarith [hdecomp]
      rw [hII_eq]
      have htri := abs_sub
        ((∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ))
        (jetClearedVaughanTypeI U_X U_X X - (X : ℝ))
      have hb1 := hKvm X hX2
      have hb2 := hKI X hX2
      dsimp only at hb2
      have hpad_pow : 0 ≤ (∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) :=
        mul_nonneg hpad_nn (Real.rpow_nonneg hX_pos.le _)
      dsimp only [K]
      linarith [htri, hb1, hb2, hpad_pow,
        show K_vm * (X : ℝ) ^ (1 - α) + K_I * (X : ℝ) ^ (1 - α) +
            (∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) =
          (K_vm + K_I + ∑ k ∈ Finset.range X₁, pad_val k) * (X : ℝ) ^ (1 - α) by ring]
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_val X ≤ ∑ k ∈ Finset.range X₁, pad_val k :=
        Finset.single_le_sum (f := pad_val) (fun _ _ => abs_nonneg _) hmem
      have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - α) :=
        Real.one_le_rpow hX_ge1 (by linarith)
      calc pad_val X
          ≤ K := by dsimp only [K]; linarith
        _ = K * 1 := (mul_one _).symm
        _ ≤ K * (X : ℝ) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by dsimp only [K]; linarith)
  · intro hread
    by_contra hnot
    have hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hnot
    have hΘ1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
    set α : ℝ := ((1 / 2 - β) + max 0 (1 - _root_.RHTower.zeroReSup)) / 2
    have hα0 : 0 < α := by
      have : 0 ≤ max (0 : ℝ) (1 - _root_.RHTower.zeroReSup) := le_max_left _ _
      dsimp only [α]; linarith
    have hα_lt : α < 1 / 2 - β := by
      have hm : max (0 : ℝ) (1 - _root_.RHTower.zeroReSup) < 1 / 2 - β :=
        max_lt (by linarith) (by linarith)
      dsimp only [α]; linarith
    have h1α_lt_sup : 1 - α < _root_.RHTower.zeroReSup := by
      have hm : 1 - _root_.RHTower.zeroReSup ≤ max (0 : ℝ) (1 - _root_.RHTower.zeroReSup) :=
        le_max_right _ _
      dsimp only [α]; linarith
    have hα_half : α < 1 / 2 := by linarith
    set u : ℝ := (1 - α) / 3
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have huv : u + u < 1 - α := by dsimp only [u]; linarith
    obtain ⟨K_II, hKII_pos, hKII⟩ := hread α hα0 hα_lt
    obtain ⟨K_I, hKI_pos, hKI⟩ := unconditional_jetClearedTypeI_power_bound hu0 hu0 hα0 hα_half huv
    have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
      (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
    let vm_val (X : ℕ) : ℝ :=
      |(∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ)|
    set K_d : ℝ := K_I + K_II + ∑ k ∈ Finset.range X₁, vm_val k
    have hdyad : ∀ X : ℕ, 2 ≤ X → vm_val X ≤ K_d * (X : ℝ) ^ (1 - α) := by
      intro X hX2
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpad_nn : 0 ≤ ∑ k ∈ Finset.range X₁, vm_val k :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      by_cases hge : X₁ ≤ X
      · obtain ⟨_, hXu2⟩ := hX₁ X hge
        set U_X := max 1 ⌊(X : ℝ) ^ u⌋₊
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
        have hdecomp := dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII hUX_lt U_X
        have hvm_eq :
            (∑ n ∈ Finset.Ico X (2 * X), (ArithmeticFunction.vonMangoldt n : ℝ)) - (X : ℝ) =
              (jetClearedVaughanTypeI U_X U_X X - (X : ℝ)) + jetClearedVaughanTypeII U_X U_X X := by
          linarith [hdecomp]
        dsimp only [vm_val]
        rw [hvm_eq]
        have htri := abs_add_le
          (jetClearedVaughanTypeI U_X U_X X - (X : ℝ))
          (jetClearedVaughanTypeII U_X U_X X)
        have hb1 := hKI X hX2
        have hb2 := hKII X hX2
        dsimp only at hb1 hb2
        have hpad_pow : 0 ≤ (∑ k ∈ Finset.range X₁, vm_val k) * (X : ℝ) ^ (1 - α) :=
          mul_nonneg hpad_nn (Real.rpow_nonneg hX_pos.le _)
        dsimp only [K_d]
        linarith [htri, hb1, hb2, hpad_pow,
          show K_I * (X : ℝ) ^ (1 - α) + K_II * (X : ℝ) ^ (1 - α) +
              (∑ k ∈ Finset.range X₁, vm_val k) * (X : ℝ) ^ (1 - α) =
            (K_I + K_II + ∑ k ∈ Finset.range X₁, vm_val k) * (X : ℝ) ^ (1 - α) by ring]
      · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
        have hle_sum : vm_val X ≤ ∑ k ∈ Finset.range X₁, vm_val k :=
          Finset.single_le_sum (f := vm_val) (fun _ _ => abs_nonneg _) hmem
        have hpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - α) :=
          Real.one_le_rpow hX_ge1 (by linarith)
        calc vm_val X
            ≤ K_d := by dsimp only [K_d]; linarith
          _ = K_d * 1 := (mul_one _).symm
          _ ≤ K_d * (X : ℝ) ^ (1 - α) :=
              mul_le_mul_of_nonneg_left hpow_ge1 (by dsimp only [K_d]; linarith)
    have hsup_le := zeroReSup_le_of_dyadic_vonMangoldt_bound hα0 hα_half
      (by dsimp only [K_d]
          have : 0 ≤ ∑ k ∈ Finset.range X₁, vm_val k := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith) hdyad
    linarith

/-- **Unconditional Stage-3 seed for `BalancedJetClearedTypeIIReading` (`β = 29993 / 80000`,
i.e. `∀ 0 < α < 10007 / 80000`).** -/
theorem balancedJetClearedTypeIIReading_sub_69993_seed :
    BalancedJetClearedTypeIIReading (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := zeroReSup_le_69993_div_80000
    linarith
  exact (isRuler_balancedJetClearedTypeIIReading (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le

/-- **`BalancedJetClearedTypeIIReading` at `β = 0` (`∀ 0 < α < 1 / 2`) is unconditionally
equivalent to `RiemannHypothesis`.** -/
theorem balancedJetClearedTypeIIReading_zero_iff_riemannHypothesis :
    BalancedJetClearedTypeIIReading 0 ↔ RiemannHypothesis := by
  have hr := isRuler_balancedJetClearedTypeIIReading 0 ⟨le_rfl, by norm_num⟩
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
  exact ⟨fun h => le_antisymm (hr.mpr h) GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => hr.mp (by linarith)⟩

#print axioms jetClearedOctaveSeparation
#print axioms jetClearedMoebius_doubleJet_annihilation
#print axioms exists_jetClearedMoebius_uniform_bound
#print axioms jetClearedDualFactor_properties
#print axioms dyadicVonMangoldt_eq_jetClearedTypeI_add_typeII
#print axioms abs_jetClearedVaughanTypeI_sub_X_le
#print axioms rh_jetClearedVaughanTypeII_decoupled_all_alpha
#print axioms isRuler_balancedJetClearedTypeIIReading
#print axioms balancedJetClearedTypeIIReading_sub_69993_seed
#print axioms balancedJetClearedTypeIIReading_zero_iff_riemannHypothesis

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
