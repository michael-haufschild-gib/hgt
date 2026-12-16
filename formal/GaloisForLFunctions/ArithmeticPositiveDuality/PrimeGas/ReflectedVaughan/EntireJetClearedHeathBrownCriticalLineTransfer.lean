import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.PoleCancelledWeilExplicitFormulaAndOverLengthTuranClusterDensity
import GaloisForLFunctions.RHTower.LevinsonStripBound
import GaloisForLFunctions.RHTower.PMLogMobiusContinuation
import GaloisForLFunctions.HTGeometry.VerticalStripContourShift

/-!
# Entire Double-Jet-Cleared Heath–Brown Regularization, Exact Pole-Free Critical-Line Integral Formula, and Integer-Collar Critical-Line Criterion for `zeroReSup` and `RiemannHypothesis`

This module proves global entirety (`AnalyticAt ℂ` and `Differentiable ℂ` across all of `ℂ`) for the
double-jet-cleared mollifier defect `1 - ζ(z) F_Z(z)` and the principal-pole-subtracted all-order
Heath–Brown Dirichlet series `(-ζ'(z) F_Z(z)) ∑_{m < K} (1 - ζ(z) F_Z(z))^m - 1 / (z - 1)`, shifts
the Mellin–Perron representation of the pole-cancelled Prime-Gas observable
`smoothedDyadicVonMangoldtMode (2σ - iω) X - smoothedDyadicSmoothMode (2σ - iω) X`
to the critical line `Re z = 1 / 2` across **all** `σ, ω ∈ ℝ` and **all** `X, Z, K ≥ 1` with
`3 X < (Z + 1)^K`, and establishes the bidirectional critical-line integer-collar criterion linking
`zeroReSup`, `zetaZeroWidth`, and `RiemannHypothesis` to critical-line micro-collar bounds
`|t + m| ≤ X^δ` (`m ∈ ℤ`) on `F_Z(1 / 2 + i t)` and `1 - ζ(1 / 2 + i t) F_Z(1 / 2 + i t)`:

1. **Divided-difference (`dslope`) global entirety on `ℂ`
   (`analyticAt_entireJetClearedDefect_and_eq`,
   `analyticAt_entireJetHeathBrownReg_and_eq`)**:
   - Because `F_Z(1) = 0` and `deriv F_Z 1 = 1` (`Z ≥ 1`), `entireJetClearedDefect Z z = 1 - G(z) Q_{Z, 1}(z)`
     (`G = zetaResidueUnit`, `Q_{Z, 1} = dslope F_Z 1`) is entire on `ℂ`, vanishes at `z = 1`,
     equals `1 - ζ(z) F_Z(z)` for all `z ≠ 1`, and takes the exact value `1` at every zero `ζ(ρ) = 0`.
   - Furthermore, `entireJetHeathBrownReg Z K` (`Z ≥ 1`, `K ≥ 1`) is entire on `ℂ` and agrees with
     `(-ζ'(z) F_Z(z)) ∑_{m < K} (1 - ζ(z) F_Z(z))^m - 1 / (z - 1)` for all `z ≠ 1`.

2. **All-order rapid vertical decay on arbitrary real strips and exact pole-free critical-line
   integral formula (`exists_norm_smoothDyadicMellinSymbol_any_strip_le`,
   `smoothDyadicWindow_eq_mellin_integral_any_line`,
   `smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral`)**:
   - Boundary-free iterated Mellin integration by parts on `[1 / 2, 4]` bounds
     `‖smoothDyadicMellinSymbol (c + i η)‖ ≤ C / (1 + |η|)^m` uniformly on every compact interval
     `c ∈ [c₀, c₁] ⊆ ℝ` (including `c₀ ≤ 0`).
   - Whenever `X, Z, K ≥ 1` satisfy `3 X < (Z + 1)^K`, shifting `z = s_ω + w` from `Re z = 2` to
     `Re z = 1 / 2` across the unique simple pole `z = 1` (`w = 1 - s_ω`) of residue
     `X^{1 - s_ω} Φ₀(1 - s_ω) = smoothedDyadicSmoothMode s_ω X` yields
     `smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X = (1 / (2π)) ∫_{ℝ} H_{Z, K}(1 / 2 + i t) X^{1 / 2 - 2σ + i(t + ω)} Φ₀(1 / 2 - 2σ + i(t + ω)) dt`
     identically for every `σ, ω ∈ ℝ`.

3. **Critical-line micro-collar localization and bidirectional integer-collar criteria for
   `zeroReSup` and `RiemannHypothesis`
   (`exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le`,
   `zeroReSup_le_of_criticalLineCollar_jetClearedMoebius_bound`,
   `riemannHypothesis_of_criticalLineCollar_jetClearedMoebius_bound`,
   `frequently_criticalLineCollar_jetClearedMoebius_ge_of_lt_zeroReSup`,
   `zeroReSup_le_of_criticalLineCollar_higherHeathBrown_defect_bound`)**:
   - Rapid vertical decay of `Φ₀` truncates the critical-line integral to the micro-collar
     `|t + ω| ≤ X^δ` (`δ > 0`) up to a sub-critical remainder `O((1 + |ω|)^A X^{1 / 2 - 2σ - 1})`.
   - At `K = 1` (`Z = 3 X`), critical-line integer-collar bounds
     `sup_{|t + m| ≤ X^δ} ‖F_{3 X}(1 / 2 + i t)‖ = O_m(X^{θ₀})` (`m ∈ ℤ`, `0 ≤ θ₀ < 1 / 2`) force
     `zeroReSup ≤ 1 / 2 + θ₀` (and `θ₀ = 0` forces `zetaZeroWidth = 0 ∧ RiemannHypothesis`);
     conversely, `zeroReSup > 1 / 2 + θ₀` forces an integer `m₀ ∈ ℤ` on whose critical-line collar
     `|t + m₀| ≤ X^δ`, `sup ‖F_{3 X}(1 / 2 + i t)‖ ≥ X^{θ₀ - ε}` infinitely often.
   - At arbitrary order `K ≥ 2` (`Z = ⌈(3 X + 1)^{1 / K}⌉₊`), any critical-line collar defect saving
     `‖1 - ζ(1 / 2 + i t) F_Z(1 / 2 + i t)‖ ≪_m Z^{1 / 2 - η}` (`0 < η ≤ 1 / 2`) amplifies
     `(K - 1)`-fold to force `zeroReSup ≤ 1 - ((K - 1) / K) η`.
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

/-! ### Part 1: Divided-Difference (`dslope`) Global Entirety on `ℂ` -/

/-- First divided difference `Q_{Z, 1}(z) = dslope F_Z 1 z` of `jetClearedMoebiusDirichletPoly Z`
at `z = 1`. -/
def jetClearedMoebiusSlope1 (Z : ℕ) : ℂ → ℂ :=
  dslope (jetClearedMoebiusDirichletPoly Z) 1

/-- Second divided difference `Q_{Z, 2}(z) = dslope Q_{Z, 1} 1 z` of
`jetClearedMoebiusDirichletPoly Z` at `z = 1`. -/
def jetClearedMoebiusSlope2 (Z : ℕ) : ℂ → ℂ :=
  dslope (jetClearedMoebiusSlope1 Z) 1

/-- Globally entire continuation `D_Z^{ent}(z) = 1 - zetaResidueUnit(z) · Q_{Z, 1}(z)` of
`1 - ζ(z) F_Z(z)` across `z = 1`. -/
def entireJetClearedDefect (Z : ℕ) (z : ℂ) : ℂ :=
  1 - _root_.RHTower.zetaResidueUnit z * jetClearedMoebiusSlope1 Z z

/-- Divided difference `dslope (entireJetClearedDefect Z) 1` factoring out the `z = 1` zero of
`entireJetClearedDefect Z`. -/
def entireJetClearedDefectSlope (Z : ℕ) : ℂ → ℂ :=
  dslope (entireJetClearedDefect Z) 1

/-- Entire double-pole numerator `P_ζ(z) = G(z) - (z - 1) G'(z)` (`G = zetaResidueUnit`), equal to
`-(z - 1)^2 ζ'(z)` for all `z ≠ 1` and taking value `1` at `z = 1`. -/
def zetaDoublePoleNumerator (z : ℂ) : ℂ :=
  _root_.RHTower.zetaResidueUnit z - (z - 1) * deriv _root_.RHTower.zetaResidueUnit z

/-- Divided difference `R_ζ = dslope zetaDoublePoleNumerator 1` satisfying
`zetaDoublePoleNumerator z = 1 + (z - 1) R_ζ(z)`. -/
def zetaDoublePoleSlope : ℂ → ℂ :=
  dslope zetaDoublePoleNumerator 1

/-- Order-`K` double-jet-cleared Heath–Brown Dirichlet series
`H_{Z, K}(z) = (-ζ'(z) F_Z(z)) ∑_{m < K} (1 - ζ(z) F_Z(z))^m`. -/
def jetClearedHeathBrownSeries (Z K : ℕ) (z : ℂ) : ℂ :=
  (-deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z) *
    ∑ m ∈ Finset.range K, (jetClearedDefectDirichletSeries Z z) ^ m

/-- Globally entire continuation of `jetClearedHeathBrownSeries Z K z - 1 / (z - 1)` across all of
`ℂ` (`Z ≥ 1`, `K ≥ 1`). -/
def entireJetHeathBrownReg (Z K : ℕ) (z : ℂ) : ℂ :=
  zetaDoublePoleSlope z + jetClearedMoebiusSlope2 Z z +
    (z - 1) * zetaDoublePoleSlope z * jetClearedMoebiusSlope2 Z z +
    ∑ m ∈ Finset.Ico 1 K,
      zetaDoublePoleNumerator z * jetClearedMoebiusSlope1 Z z *
        entireJetClearedDefectSlope Z z * (entireJetClearedDefect Z z) ^ (m - 1)

private lemma sub_one_mul_dslope_eq (f : ℂ → ℂ) (z : ℂ) :
    (z - 1) * dslope f 1 z = f z - f 1 := by
  by_cases hz : z = 1
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field]
    field_simp [sub_ne_zero.mpr hz]

private lemma sub_mul_dslope_eq (f : ℂ → ℂ) (p z : ℂ) :
    (z - p) * dslope f p z = f z - f p := by
  by_cases hz : z = p
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field]
    field_simp [sub_ne_zero.mpr hz]

private lemma zetaResidueUnit_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    _root_.RHTower.zetaResidueUnit z = (z - 1) * riemannZeta z := by
  simp [_root_.RHTower.zetaResidueUnit, Function.update_of_ne hz]

private lemma analyticAt_zetaDoublePoleNumerator_all (z : ℂ) :
    AnalyticAt ℂ zetaDoublePoleNumerator z :=
  (_root_.RHTower.analyticAt_zetaResidueUnit z).sub
    ((analyticAt_id.sub analyticAt_const).mul
      (_root_.RHTower.analyticAt_zetaResidueUnit z).deriv)

private lemma zetaDoublePoleNumerator_one_and_ne :
    zetaDoublePoleNumerator 1 = 1 ∧
    ∀ {z : ℂ}, z ≠ 1 → zetaDoublePoleNumerator z = -(z - 1) ^ 2 * deriv riemannZeta z := by
  refine ⟨by simp [zetaDoublePoleNumerator, _root_.RHTower.zetaResidueUnit_one],
    fun {z} hz => ?_⟩
  unfold zetaDoublePoleNumerator
  rw [zetaResidueUnit_of_ne_one hz, _root_.RHTower.pm_deriv_zetaResidueUnit hz]
  ring

/-- **Theorem 1a (Global Entirety, `z = 1` Vanishing, and Exact `ζ`-Zero Evaluation of the
Double-Jet-Cleared Defect):**
for every integer `Z ≥ 1`, `entireJetClearedDefect Z` is analytic at every `z ∈ ℂ` (hence
`Differentiable ℂ`), vanishes at `z = 1`, agrees with `1 - ζ(z) F_Z(z)` for all `z ≠ 1`, and takes
the exact value `1` at every zero `ζ(ρ) = 0`. -/
theorem analyticAt_entireJetClearedDefect_and_eq {Z : ℕ} (hZ : 1 ≤ Z) :
    (∀ z : ℂ, AnalyticAt ℂ (entireJetClearedDefect Z) z) ∧
    Differentiable ℂ (entireJetClearedDefect Z) ∧
    entireJetClearedDefect Z 1 = 0 ∧
    (∀ {z : ℂ}, z ≠ 1 → entireJetClearedDefect Z z = jetClearedDefectDirichletSeries Z z) ∧
    (∀ {ρ : ℂ}, riemannZeta ρ = 0 → entireJetClearedDefect Z ρ = 1) := by
  obtain ⟨hF1, hdF1, _⟩ := jetClearedMoebiusDirichletPoly_one_and_derivs hZ
  have hQ1_ana : ∀ z : ℂ, AnalyticAt ℂ (jetClearedMoebiusSlope1 Z) z := fun z =>
    _root_.RHTower.analyticAt_dslope_of_analyticAt
      (analyticAt_jetClearedMoebiusDirichletPoly Z 1)
      (analyticAt_jetClearedMoebiusDirichletPoly Z z)
  have hD_ana : ∀ z : ℂ, AnalyticAt ℂ (entireJetClearedDefect Z) z := fun z =>
    analyticAt_const.sub ((_root_.RHTower.analyticAt_zetaResidueUnit z).mul (hQ1_ana z))
  have hD_diff : Differentiable ℂ (entireJetClearedDefect Z) := fun z =>
    (hD_ana z).differentiableAt
  have hQ1_one : jetClearedMoebiusSlope1 Z 1 = 1 := by
    unfold jetClearedMoebiusSlope1
    rw [dslope_same, hdF1]
  have hD1 : entireJetClearedDefect Z 1 = 0 := by
    unfold entireJetClearedDefect
    rw [_root_.RHTower.zetaResidueUnit_one, hQ1_one]
    ring
  have hD_eq : ∀ {z : ℂ}, z ≠ 1 →
      entireJetClearedDefect Z z = jetClearedDefectDirichletSeries Z z := by
    intro z hz
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hF_fac : (z - 1) * jetClearedMoebiusSlope1 Z z = jetClearedMoebiusDirichletPoly Z z := by
      unfold jetClearedMoebiusSlope1
      rw [sub_one_mul_dslope_eq, hF1, sub_zero]
    unfold entireJetClearedDefect jetClearedDefectDirichletSeries
    rw [zetaResidueUnit_of_ne_one hz,
      show (z - 1) * riemannZeta z * jetClearedMoebiusSlope1 Z z =
        riemannZeta z * ((z - 1) * jetClearedMoebiusSlope1 Z z) by ring,
      hF_fac]
  have hD_zero : ∀ {ρ : ℂ}, riemannZeta ρ = 0 → entireJetClearedDefect Z ρ = 1 := by
    intro ρ hζ
    have hρ1 : ρ ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hζ)
    rw [hD_eq hρ1]
    unfold jetClearedDefectDirichletSeries
    rw [hζ, zero_mul, sub_zero]
  exact ⟨hD_ana, hD_diff, hD1, hD_eq, hD_zero⟩

/-- **Theorem 1b (Global Entirety of the Principal-Pole-Subtracted All-Order Double-Jet-Cleared
Heath–Brown Series):**
for every `Z ≥ 1` and `K ≥ 1`, `entireJetHeathBrownReg Z K` is analytic at every `z ∈ ℂ` (hence
`Differentiable ℂ`) and equals `jetClearedHeathBrownSeries Z K z - 1 / (z - 1)` for all `z ≠ 1`. -/
theorem analyticAt_entireJetHeathBrownReg_and_eq {Z K : ℕ} (hZ : 1 ≤ Z) (hK : 1 ≤ K) :
    (∀ z : ℂ, AnalyticAt ℂ (entireJetHeathBrownReg Z K) z) ∧
    Differentiable ℂ (entireJetHeathBrownReg Z K) ∧
    (∀ {z : ℂ}, z ≠ 1 →
      entireJetHeathBrownReg Z K z = jetClearedHeathBrownSeries Z K z - 1 / (z - 1)) := by
  obtain ⟨hF1, hdF1, _⟩ := jetClearedMoebiusDirichletPoly_one_and_derivs hZ
  obtain ⟨hD_ana, _, hD1, hD_eq, _⟩ := analyticAt_entireJetClearedDefect_and_eq hZ
  obtain ⟨hP1, hP_ne⟩ := zetaDoublePoleNumerator_one_and_ne
  have hQ1_ana : ∀ z : ℂ, AnalyticAt ℂ (jetClearedMoebiusSlope1 Z) z := fun z =>
    _root_.RHTower.analyticAt_dslope_of_analyticAt
      (analyticAt_jetClearedMoebiusDirichletPoly Z 1)
      (analyticAt_jetClearedMoebiusDirichletPoly Z z)
  have hQ2_ana : ∀ z : ℂ, AnalyticAt ℂ (jetClearedMoebiusSlope2 Z) z := fun z =>
    _root_.RHTower.analyticAt_dslope_of_analyticAt (hQ1_ana 1) (hQ1_ana z)
  have hDs_ana : ∀ z : ℂ, AnalyticAt ℂ (entireJetClearedDefectSlope Z) z := fun z =>
    _root_.RHTower.analyticAt_dslope_of_analyticAt (hD_ana 1) (hD_ana z)
  have hR_ana : ∀ z : ℂ, AnalyticAt ℂ zetaDoublePoleSlope z := fun z =>
    _root_.RHTower.analyticAt_dslope_of_analyticAt
      (analyticAt_zetaDoublePoleNumerator_all 1)
      (analyticAt_zetaDoublePoleNumerator_all z)
  have hH_ana : ∀ z : ℂ, AnalyticAt ℂ (entireJetHeathBrownReg Z K) z := fun z => by
    unfold entireJetHeathBrownReg
    refine (((hR_ana z).add (hQ2_ana z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hR_ana z)).mul (hQ2_ana z))).add ?_
    exact Finset.analyticAt_fun_sum (Finset.Ico 1 K) fun m _ =>
      ((((analyticAt_zetaDoublePoleNumerator_all z).mul (hQ1_ana z)).mul (hDs_ana z)).mul
        ((hD_ana z).pow (m - 1)))
  have hH_diff : Differentiable ℂ (entireJetHeathBrownReg Z K) := fun z =>
    (hH_ana z).differentiableAt
  refine ⟨hH_ana, hH_diff, fun {z} hz => ?_⟩
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hQ1_one : jetClearedMoebiusSlope1 Z 1 = 1 := by
    unfold jetClearedMoebiusSlope1; rw [dslope_same, hdF1]
  have hF_fac : jetClearedMoebiusDirichletPoly Z z = (z - 1) * jetClearedMoebiusSlope1 Z z := by
    have h := sub_one_mul_dslope_eq (jetClearedMoebiusDirichletPoly Z) z
    unfold jetClearedMoebiusSlope1; rw [h, hF1, sub_zero]
  have hQ1_fac : jetClearedMoebiusSlope1 Z z = 1 + (z - 1) * jetClearedMoebiusSlope2 Z z := by
    have h := sub_one_mul_dslope_eq (jetClearedMoebiusSlope1 Z) z
    unfold jetClearedMoebiusSlope2
    rw [h, hQ1_one]; ring
  have hP_fac : -(z - 1) ^ 2 * deriv riemannZeta z = 1 + (z - 1) * zetaDoublePoleSlope z := by
    have h := sub_one_mul_dslope_eq zetaDoublePoleNumerator z
    unfold zetaDoublePoleSlope
    rw [h, hP_ne hz, hP1]; ring
  have hD_fac : entireJetClearedDefect Z z = (z - 1) * entireJetClearedDefectSlope Z z := by
    have h := sub_one_mul_dslope_eq (entireJetClearedDefect Z) z
    unfold entireJetClearedDefectSlope; rw [h, hD1, sub_zero]
  have hrange_split : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  unfold jetClearedHeathBrownSeries entireJetHeathBrownReg
  rw [hrange_split, Finset.sum_insert (by simp), pow_zero, mul_add, mul_one, Finset.mul_sum]
  have hm0 :
      (-deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z) - 1 / (z - 1) =
        zetaDoublePoleSlope z + jetClearedMoebiusSlope2 Z z +
          (z - 1) * zetaDoublePoleSlope z * jetClearedMoebiusSlope2 Z z := by
    rw [hF_fac, hQ1_fac]
    apply mul_left_cancel₀ hsub
    have h1 :
        (z - 1) * ((-deriv riemannZeta z * ((z - 1) * (1 + (z - 1) * jetClearedMoebiusSlope2 Z z))) -
            1 / (z - 1)) =
          (-(z - 1) ^ 2 * deriv riemannZeta z) * (1 + (z - 1) * jetClearedMoebiusSlope2 Z z) - 1 := by
      field_simp [hsub] <;> ring
    rw [h1, hP_fac]
    ring
  have hhigher :
      (∑ m ∈ Finset.Ico 1 K,
        (-deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z) *
          (jetClearedDefectDirichletSeries Z z) ^ m) =
      ∑ m ∈ Finset.Ico 1 K,
        zetaDoublePoleNumerator z * jetClearedMoebiusSlope1 Z z *
          entireJetClearedDefectSlope Z z * (entireJetClearedDefect Z z) ^ (m - 1) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hpow_m :
        (jetClearedDefectDirichletSeries Z z) ^ m =
          (z - 1) * entireJetClearedDefectSlope Z z * (entireJetClearedDefect Z z) ^ (m - 1) := by
      rw [← hD_eq hz, show m = (m - 1) + 1 by omega, pow_succ',
        show entireJetClearedDefect Z z * (entireJetClearedDefect Z z) ^ (m - 1) =
          ((z - 1) * entireJetClearedDefectSlope Z z) * (entireJetClearedDefect Z z) ^ (m - 1) by
            rw [← hD_fac]]
    rw [hpow_m, hF_fac, hP_ne hz]
    ring
  rw [hhigher]
  linear_combination hm0

/-! ### Part 2: All-Order Rapid Vertical Decay on Arbitrary Real Strips and Exact Pole-Free Critical-Line Integral Formula -/

private lemma iteratedDeriv_smoothDyadicWindow_eq_zero_outside (i : ℕ) :
    (∀ x : ℝ, x < 1 → iteratedDeriv i smoothDyadicWindow x = 0) ∧
    (∀ x : ℝ, 3 < x → iteratedDeriv i smoothDyadicWindow x = 0) := by
  obtain ⟨_, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have heq : smoothDyadicWindow =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using hle1 y (le_of_lt hy)
    rw [heq.iteratedDeriv_eq i, iteratedDeriv_const]
    split_ifs <;> rfl
  · have heq : smoothDyadicWindow =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hge3 y (le_of_lt hy)
    rw [heq.iteratedDeriv_eq i, iteratedDeriv_const]
    split_ifs <;> rfl

private lemma smoothDyadicMellinSymbol_eq_half_to_four (s : ℂ) :
    smoothDyadicMellinSymbol s =
      ∫ y in (1 / 2 : ℝ)..(4 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1) := by
  obtain ⟨hw_cd, hle1, hge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hcont : ContinuousOn
      (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1))
      (Set.Icc (1 / 2 : ℝ) 4) := by
    refine (Complex.continuous_ofReal.comp hw_cd.continuous).continuousOn.mul ?_
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
      Or.inl (by simp; linarith [hy.1])
  have hi_a : IntervalIntegrable
      (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) volume (1 / 2) 1 :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hi_b : IntervalIntegrable
      (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) volume 1 3 :=
    (hcont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num)
  have hi_c : IntervalIntegrable
      (fun y : ℝ => ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) volume 3 4 :=
    (hcont.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have hleft0 :
      (∫ y in (1 / 2 : ℝ)..(1 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) = 0 := by
    refine intervalIntegral.integral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    rw [hle1 y hy.2, Complex.ofReal_zero, zero_mul]
  have hright0 :
      (∫ y in (3 : ℝ)..(4 : ℝ), ((smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) = 0 := by
    refine intervalIntegral.integral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    rw [hge3 y hy.1, Complex.ofReal_zero, zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi_a.trans hi_b) hi_c,
    ← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b, hleft0, hright0,
    zero_add, add_zero]
  rfl

lemma smoothDyadicMellinSymbol_byParts_iterate_of_im_ne_zero
    {s : ℂ} (hs : s.im ≠ 0) (j : ℕ) :
    smoothDyadicMellinSymbol s =
      (-1 : ℂ) ^ j / (∏ i ∈ Finset.range j, (s + (i : ℂ))) *
        ∫ y in (1 / 2 : ℝ)..(4 : ℝ),
          ((iteratedDeriv j smoothDyadicWindow y : ℝ) : ℂ) * (y : ℂ) ^ (s + (j : ℂ) - 1) := by
  obtain ⟨hw_cd, _, _, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  rw [smoothDyadicMellinSymbol_eq_half_to_four s]
  induction j with
  | zero => simp
  | succ k ih =>
      have hsk_ne : s + (k : ℂ) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        exact hs him
      have hvan_k := iteratedDeriv_smoothDyadicWindow_eq_zero_outside k
      have hstep := GaloisForLFunctions.HTGeometry.intervalIntegral_byParts_of_vanishing
        (v := iteratedDeriv k smoothDyadicWindow)
        (a := (1 / 2 : ℝ)) (b := 4) (by norm_num) (by norm_num)
        ((GaloisForLFunctions.HTGeometry.contDiff_top_iteratedDeriv hw_cd k).of_le
          (WithTop.coe_le_coe.mpr le_top))
        (hvan_k.1 (1 / 2) (by norm_num))
        (hvan_k.2 4 (by norm_num))
        (s := s + (k : ℂ)) hsk_ne
      rw [ih, hstep]
      have hsucc : iteratedDeriv (k + 1) smoothDyadicWindow =
          deriv (iteratedDeriv k smoothDyadicWindow) := iteratedDeriv_succ
      have hprod : (∏ i ∈ Finset.range (k + 1), (s + (i : ℂ))) =
          (∏ i ∈ Finset.range k, (s + (i : ℂ))) * (s + (k : ℂ)) :=
        Finset.prod_range_succ _ _
      have hprod_k_ne : (∏ i ∈ Finset.range k, (s + (i : ℂ))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ h0 => ?_
        have him := congrArg Complex.im h0
        simp at him
        exact hs him
      rw [hprod, hsucc]
      have hpow : ∀ y : ℝ, (y : ℂ) ^ (s + (k : ℂ)) = (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ) - 1) := by
        intro y; congr 1; push_cast; ring
      rw [intervalIntegral.integral_congr (g := fun y : ℝ =>
        (((deriv (iteratedDeriv k smoothDyadicWindow) y : ℝ) : ℂ) *
          (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ) - 1)) / (s + (k : ℂ)))
        (fun y _ => by rw [hpow y]; ring)]
      rw [intervalIntegral.integral_div]
      field_simp [hprod_k_ne, hsk_ne] <;> ring

/-- **Theorem 2a (All-Order Rapid Vertical Decay of `smoothDyadicMellinSymbol` Across Arbitrary
Real Strips `[c₀, c₁] ⊆ ℝ`):**
for every `m : ℕ` and every `c₀ ≤ c₁` in `ℝ` (including `c₀ ≤ 0`), there exists `C > 0` such that
for all `c ∈ [c₀, c₁]` and all `η ∈ ℝ`,
`‖smoothDyadicMellinSymbol (c + i η)‖ ≤ C / (1 + |η|) ^ m`. -/
theorem exists_norm_smoothDyadicMellinSymbol_any_strip_le
    (m : ℕ) {c₀ c₁ : ℝ} (_hc : c₀ ≤ c₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ c ∈ Set.Icc c₀ c₁, ∀ η : ℝ,
      ‖smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        C / (1 + |η|) ^ m := by
  obtain ⟨hw_cd, _, _, hw_bds, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hcd_m : Continuous (iteratedDeriv m smoothDyadicWindow) :=
    (GaloisForLFunctions.HTGeometry.contDiff_top_iteratedDeriv hw_cd m).continuous
  obtain ⟨B_m, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := iteratedDeriv m smoothDyadicWindow) (s := Set.Icc (1 / 2 : ℝ) 4) hcd_m.continuousOn
  set M_pow0 : ℝ := max ((3 : ℝ) ^ (c₁ - 1)) 1
  set M_powm : ℝ := max ((4 : ℝ) ^ (c₁ + (m : ℝ) - 1)) ((1 / 2 : ℝ) ^ (c₀ + (m : ℝ) - 1))
  set C_all : ℝ :=
    (2 : ℝ) ^ m * (2 * M_pow0 + 4 * (|B_m| + 1) * M_powm + 1)
  have hM0_pos : 0 < M_pow0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMm_pos : 0 < M_powm :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  refine ⟨C_all, by dsimp only [C_all]; positivity, fun c hc η => ?_⟩
  have hden_pos : (0 : ℝ) < (1 + |η|) ^ m := by positivity
  rw [le_div_iff₀ hden_pos]
  rcases le_or_gt |η| 1 with hη_small | hη_large
  · -- Low frequency `|η| ≤ 1`: direct `[1, 3]` norm bound
    have hpow_le : (1 + |η|) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have hsym_le : ‖smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)‖ ≤ 2 * M_pow0 := by
      unfold smoothDyadicMellinSymbol
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 : ℝ)) (b := 3) (C := M_pow0)
        (f := fun y : ℝ =>
          ((smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((c : ℂ) + (η : ℂ) * Complex.I) - 1))
        fun y hy => by
          rw [Set.uIoc_of_le (by norm_num)] at hy
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1.le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_bds y).1,
            Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
          have hre : (((c : ℂ) + (η : ℂ) * Complex.I) - 1).re = c - 1 := by simp
          rw [hre]
          have hyp : y ^ (c - 1) ≤ M_pow0 := by
            rcases le_or_gt (c - 1) 0 with hneg | hpos
            · calc y ^ (c - 1) ≤ (1 : ℝ) ^ (c - 1) :=
                    Real.rpow_le_rpow_of_nonpos zero_lt_one hy.1.le hneg
                _ = 1 := Real.one_rpow _
                _ ≤ M_pow0 := le_max_right _ _
            · calc y ^ (c - 1) ≤ (3 : ℝ) ^ (c - 1) :=
                    Real.rpow_le_rpow hy_pos.le hy.2 hpos.le
                _ ≤ (3 : ℝ) ^ (c₁ - 1) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.2])
                _ ≤ M_pow0 := le_max_left _ _
          exact (mul_le_mul (hw_bds y).2 hyp (Real.rpow_nonneg hy_pos.le _) hM0_pos.le).trans_eq
            (one_mul _)
      rw [show (3 : ℝ) - 1 = 2 by norm_num, abs_of_nonneg (by norm_num)] at hm
      linarith
    calc ‖smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)‖ * (1 + |η|) ^ m
        ≤ (2 * M_pow0) * (2 : ℝ) ^ m :=
          mul_le_mul hsym_le hpow_le (by positivity) (by positivity)
      _ ≤ C_all := by
          dsimp only [C_all]
          have : 0 ≤ (2 : ℝ) ^ m * (4 * (|B_m| + 1) * M_powm + 1) := by positivity
          linarith
  · -- High frequency `|η| > 1`: `m`-fold integration by parts on `[1 / 2, 4]`
    have hη_ne : (((c : ℂ) + (η : ℂ) * Complex.I)).im ≠ 0 := by
      simp
      intro h0; rw [h0, abs_zero] at hη_large; linarith
    rw [smoothDyadicMellinSymbol_byParts_iterate_of_im_ne_zero hη_ne m,
      norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_prod]
    have hprod_ge :
        ((1 / 2 : ℝ) ^ m) * (1 + |η|) ^ m ≤
          ∏ i ∈ Finset.range m, ‖((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ)‖ := by
      have hconst : ((1 / 2 : ℝ) ^ m) * (1 + |η|) ^ m =
          ∏ _i ∈ Finset.range m, ((1 / 2 : ℝ) * (1 + |η|)) := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
      rw [hconst]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
      have him_le : |η| ≤ ‖((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ)‖ := by
        have h := Complex.abs_im_le_norm (((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ))
        simpa using h
      linarith
    have hprod_pos :
        0 < ∏ i ∈ Finset.range m, ‖((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) hprod_ge
    have hint_le :
        ‖∫ y in (1 / 2 : ℝ)..(4 : ℝ),
          ((iteratedDeriv m smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((c : ℂ) + (η : ℂ) * Complex.I) + (m : ℂ) - 1)‖ ≤
          4 * (|B_m| + 1) * M_powm := by
      have hm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 / 2 : ℝ)) (b := 4) (C := (|B_m| + 1) * M_powm)
        (f := fun y : ℝ =>
          ((iteratedDeriv m smoothDyadicWindow y : ℝ) : ℂ) *
            (y : ℂ) ^ (((c : ℂ) + (η : ℂ) * Complex.I) + (m : ℂ) - 1))
        fun y hy => by
          rw [Set.uIoc_of_le (by norm_num)] at hy
          have hy_icc : y ∈ Set.Icc (1 / 2 : ℝ) 4 := ⟨hy.1.le, hy.2⟩
          have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1.le
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
          have hre : (((c : ℂ) + (η : ℂ) * Complex.I) + (m : ℂ) - 1).re = c + (m : ℝ) - 1 := by
            simp
          rw [hre]
          have hBy : |iteratedDeriv m smoothDyadicWindow y| ≤ |B_m| + 1 := by
            have h := hBm y hy_icc
            rw [Real.norm_eq_abs] at h
            linarith [le_abs_self B_m]
          have hyp : y ^ (c + (m : ℝ) - 1) ≤ M_powm := by
            rcases le_or_gt (c + (m : ℝ) - 1) 0 with hneg | hpos
            · calc y ^ (c + (m : ℝ) - 1) ≤ (1 / 2 : ℝ) ^ (c + (m : ℝ) - 1) :=
                    Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1.le hneg
                _ ≤ (1 / 2 : ℝ) ^ (c₀ + (m : ℝ) - 1) := by
                    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
                      Real.inv_rpow zero_le_two, Real.inv_rpow zero_le_two]
                    exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _)
                      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hc.1]))
                _ ≤ M_powm := le_max_right _ _
            · calc y ^ (c + (m : ℝ) - 1) ≤ (4 : ℝ) ^ (c + (m : ℝ) - 1) :=
                    Real.rpow_le_rpow hy_pos.le hy.2 hpos.le
                _ ≤ (4 : ℝ) ^ (c₁ + (m : ℝ) - 1) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.2])
                _ ≤ M_powm := le_max_left _ _
          exact mul_le_mul hBy hyp (Real.rpow_nonneg hy_pos.le _) (by positivity)
      rw [show (4 : ℝ) - 1 / 2 = 7 / 2 by norm_num, abs_of_nonneg (by norm_num)] at hm
      have : (0 : ℝ) ≤ (|B_m| + 1) * M_powm := by positivity
      linarith
    have hinv_le :
        1 / (∏ i ∈ Finset.range m, ‖((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ)‖) ≤
          (2 : ℝ) ^ m / (1 + |η|) ^ m := by
      rw [div_le_div_iff₀ hprod_pos hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      have hid : (2 : ℝ) ^ m * (((1 / 2 : ℝ) ^ m) * (1 + |η|) ^ m) = 1 * (1 + |η|) ^ m := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      linarith only [hmul, hid]
    calc (1 / (∏ i ∈ Finset.range m, ‖((c : ℂ) + (η : ℂ) * Complex.I) + (i : ℂ)‖) *
            ‖∫ y in (1 / 2 : ℝ)..(4 : ℝ),
              ((iteratedDeriv m smoothDyadicWindow y : ℝ) : ℂ) *
                (y : ℂ) ^ (((c : ℂ) + (η : ℂ) * Complex.I) + (m : ℂ) - 1)‖) *
            (1 + |η|) ^ m
        ≤ (((2 : ℝ) ^ m / (1 + |η|) ^ m) * (4 * (|B_m| + 1) * M_powm)) * (1 + |η|) ^ m := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hinv_le hint_le (norm_nonneg _) (by positivity)) hden_pos.le
      _ = (2 : ℝ) ^ m * (4 * (|B_m| + 1) * M_powm) := by
          field_simp [hden_pos.ne']
      _ ≤ C_all := by
          dsimp only [C_all]
          have : 0 ≤ (2 : ℝ) ^ m * (2 * M_pow0 + 1) := by positivity
          linarith

/-- Vertical integrability of `η ↦ smoothDyadicMellinSymbol (c + i η)` on **every** line `c ∈ ℝ`. -/
lemma integrable_smoothDyadicMellinSymbol_any_line (c : ℝ) :
    Integrable (fun η : ℝ => smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_norm_smoothDyadicMellinSymbol_any_strip_le 2 (le_rfl : c ≤ c)
  have hcont : Continuous
      (fun η : ℝ => smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)) :=
    smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    hcont.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
  have h1 : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
    have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
    nlinarith only [this, abs_nonneg η]
  calc ‖smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I)‖
      ≤ C / (1 + |η|) ^ 2 := hbd c ⟨le_rfl, le_rfl⟩ η
    _ ≤ C / (1 + η ^ 2) := div_le_div_of_nonneg_left hC_pos.le (by positivity) h1
    _ = C * (1 + η ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **All-Abscissa Pointwise Mellin Inversion of `smoothDyadicWindow (n / X)` (`n, X ≥ 1`, `c ∈ ℝ`):**
for **every** `c ∈ ℝ` (positive, zero, or negative),
`smoothDyadicWindow (n / X) = (1 / (2π)) ∫_{ℝ} X^{c + i η} Φ₀(c + i η) n^{-(c + i η)} dη`. -/
theorem smoothDyadicWindow_eq_mellin_integral_any_line
    {n X : ℕ} (hn1 : 1 ≤ n) (hX1 : 1 ≤ X) (c : ℝ) :
    ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ η : ℝ,
          (X : ℂ) ^ ((c : ℂ) + (η : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol ((c : ℂ) + (η : ℂ) * Complex.I) *
            (n : ℂ) ^ (-((c : ℂ) + (η : ℂ) * Complex.I)) := by
  rw [smoothDyadicWindow_eq_mellin_integral hn1 hX1 (c := 1) zero_lt_one]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G : ℂ → ℂ := fun w =>
    (X : ℂ) ^ w * smoothDyadicMellinSymbol w * (n : ℂ) ^ (-w)
  have hG_diff : Differentiable ℂ G := fun w =>
    (((differentiable_id.const_cpow (Or.inl hXc_ne)) w).mul
      (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1 w)).mul
      ((differentiable_id.neg.const_cpow (Or.inl hnc_ne)) w)
  set a : ℝ := min c 1
  set b : ℝ := max c 1
  have hab : a ≤ b := le_trans (min_le_left c 1) (le_max_left c 1)
  obtain ⟨C, hC_pos, hbd⟩ := exists_norm_smoothDyadicMellinSymbol_any_strip_le 2 hab
  set M_Xn : ℝ := max ((X : ℝ) ^ b) ((X : ℝ) ^ a) * max ((n : ℝ) ^ (-a)) ((n : ℝ) ^ (-b))
  have hMXn_pos : 0 < M_Xn :=
    mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) (le_max_left _ _))
      (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (le_max_left _ _))
  have hG_bound : ∀ u ∈ Set.Icc a b, ∀ η : ℝ,
      ‖G ((u : ℂ) + (η : ℂ) * Complex.I)‖ ≤ (M_Xn * C) / (1 + |η|) ^ 2 := by
    intro u hu η
    dsimp only [G]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X, ← Complex.ofReal_natCast n,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre1 : ((u : ℂ) + (η : ℂ) * Complex.I).re = u := by simp
    have hre2 : (-((u : ℂ) + (η : ℂ) * Complex.I)).re = -u := by simp
    rw [hre1, hre2]
    have hXu : (X : ℝ) ^ u ≤ max ((X : ℝ) ^ b) ((X : ℝ) ^ a) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX1) hu.2).trans (le_max_left _ _)
    have hnu : (n : ℝ) ^ (-u) ≤ max ((n : ℝ) ^ (-a)) ((n : ℝ) ^ (-b)) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith [hu.1])).trans
        (le_max_left _ _)
    have hXn_u : (X : ℝ) ^ u * (n : ℝ) ^ (-u) ≤ M_Xn :=
      mul_le_mul hXu hnu (Real.rpow_nonneg hn_pos.le _) (by positivity)
    calc (X : ℝ) ^ u * ‖smoothDyadicMellinSymbol ((u : ℂ) + (η : ℂ) * Complex.I)‖ * (n : ℝ) ^ (-u)
        = ((X : ℝ) ^ u * (n : ℝ) ^ (-u)) *
            ‖smoothDyadicMellinSymbol ((u : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
      _ ≤ M_Xn * (C / (1 + |η|) ^ 2) :=
          mul_le_mul hXn_u (hbd u hu η) (norm_nonneg _) hMXn_pos.le
      _ = (M_Xn * C) / (1 + |η|) ^ 2 := (mul_div_assoc _ _ _).symm
  have hint_line : ∀ u ∈ Set.Icc a b,
      Integrable (fun η : ℝ => G ((u : ℂ) + (η : ℂ) * Complex.I)) := by
    intro u hu
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (M_Xn * C))
      (hG_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    have h1 : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
      have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      nlinarith only [this, abs_nonneg η]
    exact (hG_bound u hu η).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans_eq (div_eq_mul_inv _ _))
  have hhoriz : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      Tendsto (fun T : ℝ => ∫ u in a..b, G ((u : ℂ) + ((ε * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro ε hε
    have hM0 : Tendsto (fun T : ℝ => (M_Xn * C) * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (M_Xn * C)
    refine GaloisForLFunctions.HTGeometry.tendsto_intervalIntegral_of_tendsto_bound
      (G := G) (hgt := fun T => ε * T) ?_ hM0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT u hu
    rw [Set.uIoc_of_le hab] at hu
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have habs : |ε * T| = T := by
      rcases hε with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have h := hG_bound u ⟨hu.1.le, hu.2⟩ (ε * T)
    rw [habs] at h
    exact h.trans ((div_le_div_of_nonneg_left (by positivity) hT_pos (by nlinarith)).trans_eq
      (div_eq_mul_inv _ _))
  have hshift := GaloisForLFunctions.HTGeometry.integral_vertical_line_eq_of_horizontal_tendsto
    hab hG_diff.differentiableOn
    (hint_line a ⟨le_rfl, hab⟩) (hint_line b ⟨hab, le_rfl⟩)
    (by simpa only [neg_one_mul] using hhoriz (-1) (Or.inr rfl))
    (by simpa only [one_mul] using hhoriz 1 (Or.inl rfl))
  rcases le_total c 1 with hc1 | h1c
  · have ha : a = c := min_eq_left hc1
    have hb : b = 1 := max_eq_right hc1
    rw [ha, hb] at hshift
    exact hshift
  · have ha : a = 1 := min_eq_right h1c
    have hb : b = c := max_eq_left h1c
    rw [ha, hb] at hshift
    exact hshift.symm

private lemma af_sum_apply_ent {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  letI := Classical.decEq ι
  refine Finset.induction_on s (by simp) fun a t hat ih => ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat, ArithmeticFunction.add_apply, ih]

private lemma jetClearedMoebius_eq_zero_of_gt (Z d : ℕ) (hgt : 32 * Z < d) :
    jetClearedMoebius Z d = 0 := by
  unfold jetClearedMoebius
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> first | rfl | omega

/-- Order-`K` double-jet-cleared Heath–Brown arithmetic coefficient
`h_{Z, K}(n) = ∑_{m < K} (log * μ̂_Z * g_Z^m)(n)`. -/
def jetClearedHeathBrownCoeff (Z K : ℕ) : ArithmeticFunction ℝ :=
  ∑ m ∈ Finset.range K,
    ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m

/-- On `Re z > 1`, `LSeries (jetClearedHeathBrownCoeff Z K) z = jetClearedHeathBrownSeries Z K z`
with absolute Dirichlet-series convergence. -/
lemma lseries_jetClearedHeathBrownCoeff_eq
    {Z : ℕ} (hZ1 : 1 ≤ Z) (K : ℕ) {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n : ℕ => ((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ)) z ∧
    LSeries (fun n : ℕ => ((jetClearedHeathBrownCoeff Z K n : ℝ) : ℂ)) z =
      jetClearedHeathBrownSeries Z K z := by
  let toC : ArithmeticFunction ℝ → (ℕ → ℂ) := fun F n => ((F n : ℝ) : ℂ)
  have hconv_toC : ∀ (F₁ F₂ : ArithmeticFunction ℝ),
      toC (F₁ * F₂) = LSeries.convolution (toC F₁) (toC F₂) := by
    intro F₁ F₂; funext n
    rw [LSeries.convolution_def]
    dsimp only [toC]
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => Complex.ofReal_mul _ _
  -- 1. `log`: `LSeries (toC log) z = -deriv riemannZeta z`:
  have hab1 : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < z.re := by
    refine lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun y hy => ?_) ?_
    · exact LSeriesSummable_one_iff.mpr (by simpa using hy)
    · exact_mod_cast hz
  have hlog_eq : toC ArithmeticFunction.log = LSeries.logMul (1 : ℕ → ℂ) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [toC, LSeries.logMul]
    · simp [toC, LSeries.logMul, ArithmeticFunction.log_apply, hn0]
  have hlog_sum : LSeriesSummable (toC ArithmeticFunction.log) z := by
    rw [hlog_eq]; exact LSeriesSummable_logMul_of_lt_re hab1
  have hlog_val : LSeries (toC ArithmeticFunction.log) z = -deriv riemannZeta z := by
    have hev : LSeries (1 : ℕ → ℂ) =ᶠ[𝓝 z] riemannZeta := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz]
        with w hw using LSeries_one_eq_riemannZeta hw
    rw [hlog_eq, ← hev.deriv_eq, LSeries_deriv hab1, neg_neg]
  -- 2. `jetClearedMoebius Z`: `LSeries (toC (jetClearedMoebius Z)) z = jetClearedMoebiusDirichletPoly Z z`:
  obtain ⟨C_BV, _, hprops⟩ := jetClearedDualFactor_properties
  have hM_sum : LSeriesSummable (toC (jetClearedMoebius Z)) z := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := C_BV) (fun n _ => ?_) hz
    dsimp only [toC]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hprops hZ1).1 n
  have hM_val :
      LSeries (toC (jetClearedMoebius Z)) z = jetClearedMoebiusDirichletPoly Z z := by
    unfold LSeries jetClearedMoebiusDirichletPoly
    rw [tsum_eq_sum (s := Finset.Icc 1 (32 * Z))]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      simp [LSeries.term_def, hd0, toC, Complex.cpow_neg, div_eq_mul_inv]
    · intro d hd
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · have hgt : 32 * Z < d := by
          by_contra hle
          exact hd (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, not_lt.mp hle⟩)
        simp [LSeries.term_def, hd0, toC, jetClearedMoebius_eq_zero_of_gt Z d hgt]
  -- 3. `jetClearedDualFactor Z = 1 - ζ * jetClearedMoebius Z`:
  have hzeta_eq : toC (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      fun n : ℕ => if n = 0 then (0 : ℂ) else 1 := by
    funext n; rcases eq_or_ne n 0 with rfl | hn0 <;> simp [toC, hn0]
  have hzeta_sum : LSeriesSummable (toC (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) z := by
    refine (LSeriesSummable_one_iff.mpr hz).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp [LSeries.term_def, hn0, toC]
  have hzeta_val : LSeries (toC (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) z = riemannZeta z := by
    rw [← LSeries_one_eq_riemannZeta hz]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [LSeries.term_def, hn0, toC]
  have h1_sum : LSeriesSummable (toC (1 : ArithmeticFunction ℝ)) z := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hn1 : n ≠ 1 := by simpa using hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [LSeries.term_def, hn0, toC, ArithmeticFunction.one_apply, hn1]
  have h1_val : LSeries (toC (1 : ArithmeticFunction ℝ)) z = 1 := by
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [LSeries.term_def, toC]
    · intro n hn1
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [LSeries.term_def, hn0, toC, ArithmeticFunction.one_apply, hn1]
  have hE_def : toC (jetClearedDualFactor Z) =
      fun n => toC (1 : ArithmeticFunction ℝ) n -
        toC ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius Z) n := by
    funext n; dsimp only [toC, jetClearedDualFactor]; rw [af_sub_apply]; push_cast; rfl
  have hZM_sum : LSeriesSummable
      (toC ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * jetClearedMoebius Z)) z := by
    rw [hconv_toC]; exact hzeta_sum.convolution hM_sum
  have hE_sum : LSeriesSummable (toC (jetClearedDualFactor Z)) z := by
    rw [hE_def]; exact h1_sum.sub hZM_sum
  have hE_val : LSeries (toC (jetClearedDualFactor Z)) z = jetClearedDefectDirichletSeries Z z := by
    rw [hE_def, LSeries_sub h1_sum hZM_sum, h1_val, hconv_toC,
      LSeries_convolution' hzeta_sum hM_sum, hzeta_val, hM_val]
    rfl
  -- 4. Powers `(jetClearedDualFactor Z)^m` by induction on `m`, then sum over `m < K`:
  have hEm : ∀ m : ℕ,
      LSeriesSummable (toC ((jetClearedDualFactor Z) ^ m)) z ∧
      LSeries (toC ((jetClearedDualFactor Z) ^ m)) z = (jetClearedDefectDirichletSeries Z z) ^ m := by
    intro m
    induction m with
    | zero =>
        simpa only [pow_zero] using ⟨h1_sum, h1_val⟩
    | succ k ih =>
        rw [pow_succ', hconv_toC]
        refine ⟨hE_sum.convolution ih.1, ?_⟩
        rw [LSeries_convolution' hE_sum ih.1, hE_val, ih.2, pow_succ']
  have hterm : ∀ m : ℕ,
      LSeriesSummable
        (toC (ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m)) z ∧
      LSeries (toC (ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m)) z =
        (-deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z) *
          (jetClearedDefectDirichletSeries Z z) ^ m := by
    intro m
    have hLM_sum : LSeriesSummable (toC (ArithmeticFunction.log * jetClearedMoebius Z)) z := by
      rw [hconv_toC]; exact hlog_sum.convolution hM_sum
    have hLM_val :
        LSeries (toC (ArithmeticFunction.log * jetClearedMoebius Z)) z =
          -deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z := by
      rw [hconv_toC, LSeries_convolution' hlog_sum hM_sum, hlog_val, hM_val]
    rw [hconv_toC]
    exact ⟨hLM_sum.convolution (hEm m).1,
      by rw [LSeries_convolution' hLM_sum (hEm m).1, hLM_val, (hEm m).2]⟩
  -- Induction over `Finset.range K`:
  have hrange : ∀ k : ℕ,
      LSeriesSummable
        (toC (∑ m ∈ Finset.range k,
          ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m)) z ∧
      LSeries
        (toC (∑ m ∈ Finset.range k,
          ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m)) z =
        (-deriv riemannZeta z * jetClearedMoebiusDirichletPoly Z z) *
          ∑ m ∈ Finset.range k, (jetClearedDefectDirichletSeries Z z) ^ m := by
    intro k
    induction k with
    | zero =>
        have h0_eq : toC (0 : ArithmeticFunction ℝ) = (0 : ℕ → ℂ) := by funext n; simp [toC]
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, h0_eq]
        exact ⟨by unfold LSeriesSummable; simp, by unfold LSeries; simp⟩
    | succ r ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hadd_toC :
            toC ((∑ m ∈ Finset.range r,
                ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) +
              ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ r) =
            fun n =>
              toC (∑ m ∈ Finset.range r,
                ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ m) n +
              toC (ArithmeticFunction.log * jetClearedMoebius Z * (jetClearedDualFactor Z) ^ r) n := by
          funext n; dsimp only [toC]; rw [ArithmeticFunction.add_apply, Complex.ofReal_add]
        rw [hadd_toC]
        refine ⟨ih.1.add (hterm r).1, ?_⟩
        rw [LSeries_add ih.1 (hterm r).1, ih.2, (hterm r).2, mul_add]
  simpa only [jetClearedHeathBrownCoeff, jetClearedHeathBrownSeries] using hrange K

/-- Polynomial growth of `jetClearedHeathBrownSeries Z K` at heights `|Im z| ≥ 2` across the
strip `1 / 2 ≤ Re z ≤ 2`. -/
private lemma exists_norm_jetClearedHeathBrownSeries_strip_le {Z : ℕ} (hZ1 : 1 ≤ Z) (K : ℕ) :
    ∃ (C_H : ℝ) (A_H : ℕ), 0 < C_H ∧
      ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
        ‖jetClearedHeathBrownSeries Z K z‖ ≤ C_H * (2 + |z.im|) ^ A_H := by
  obtain ⟨C₁, N₁, hC₁0, hC₁⟩ := _root_.RHTower.exists_bound_norm_riemannZeta_strip 3
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ := _root_.RHTower.exists_bound_norm_deriv_riemannZeta_strip 3
  obtain ⟨C_BV, hC_BV1, hprops⟩ := jetClearedDualFactor_properties
  set M_F : ℝ := C_BV * ((32 * Z + 1 : ℕ) : ℝ)
  have hMF_pos : 0 < M_F := by dsimp only [M_F]; positivity
  have hF_le : ∀ z : ℂ, 1 / 2 ≤ z.re → ‖jetClearedMoebiusDirichletPoly Z z‖ ≤ M_F := by
    intro z hz
    unfold jetClearedMoebiusDirichletPoly
    refine (norm_sum_le _ _).trans ?_
    calc (∑ d ∈ Finset.Icc 1 (32 * Z),
            ‖((jetClearedMoebius Z d : ℝ) : ℂ) * (d : ℂ) ^ (-z)‖)
        ≤ ∑ _d ∈ Finset.Icc 1 (32 * Z), C_BV := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
            Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
          have hpow : (d : ℝ) ^ ((-z).re) ≤ 1 := by
            calc (d : ℝ) ^ ((-z).re) ≤ (d : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd1) (by simp; linarith)
              _ = 1 := Real.rpow_zero _
          exact (mul_le_mul ((hprops hZ1).1 d) hpow (Real.rpow_nonneg hd_pos.le _)
            (by positivity)).trans_eq (mul_one C_BV)
      _ = ((Finset.Icc 1 (32 * Z)).card : ℝ) * C_BV := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M_F := by
          rw [Nat.card_Icc]
          dsimp only [M_F]
          have hsub : ((32 * Z + 1 - 1 : ℕ) : ℝ) ≤ ((32 * Z + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le _ _)
          nlinarith only [hsub, hC_BV1]
  set A_H : ℕ := N₂ + K * N₁
  set C_base : ℝ := (C₂ + 1) * M_F * ((K : ℝ) + 1) * (1 + (C₁ + 1) * M_F) ^ K
  refine ⟨C_base * (2 : ℝ) ^ A_H + 1, A_H, by positivity, fun z hz_lo hz_hi him2 => ?_⟩
  have hz_abs : |z.re| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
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
    _ = C_base * (2 : ℝ) ^ N₂ * (2 + |z.im|) ^ A_H := by
        rw [← pow_add]
    _ ≤ (C_base * (2 : ℝ) ^ A_H + 1) * (2 + |z.im|) ^ A_H := by
        have hC_nn : 0 ≤ C_base := by dsimp only [C_base]; positivity
        have hpow_nn : 0 ≤ (2 + |z.im|) ^ A_H := by positivity
        nlinarith only [h2_le, hC_nn, hpow_nn]

/-- **Theorem 2b (Exact All-Order Pole-Free Critical-Line Integral Formula for Smoothed Dyadic
Prime-Gas Modes):**
for every `σ ∈ ℝ`, every `ω ∈ ℝ` (`s_ω = 2σ - iω`), and all integers `X, Z, K ≥ 1` satisfying
`3 * X < (Z + 1) ^ K`,
`smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X` equals the pure critical-line
Bochner integral
`(1 / (2π)) ∫ t : ℝ, jetClearedHeathBrownSeries Z K (1 / 2 + i t) * X^{1 / 2 - 2σ + i(t + ω)} * smoothDyadicMellinSymbol (1 / 2 - 2σ + i(t + ω))`. -/
theorem smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral
    (σ ω : ℝ) {X Z K : ℕ} (hX1 : 1 ≤ X) (hZ1 : 1 ≤ Z) (hK1 : 1 ≤ K)
    (hcov : 3 * X < (Z + 1) ^ K) :
    let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ,
          jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
            smoothDyadicMellinSymbol
              (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) := by
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c_L : ℝ := 1 / 2 - 2 * σ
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
  obtain ⟨hReg_ana, hReg_diff, hReg_eq⟩ := analyticAt_entireJetHeathBrownReg_and_eq hZ1 hK1
  -- 1. `f` agrees away from `p = 1 - s_ω` with `(entireJetHeathBrownReg + 1/(w - p)) * W_X`:
  have hf_decomp : ∀ {w : ℂ}, w ≠ p →
      f w = (entireJetHeathBrownReg Z K (s_ω + w) + 1 / (w - p)) * W_X w := by
    intro w hw
    have hsw1 : s_ω + w ≠ 1 := by
      intro h1; apply hw; dsimp only [p]; linear_combination h1
    have hsub_eq : (s_ω + w) - 1 = w - p := by dsimp only [p]; ring
    dsimp only [f]
    rw [← hsub_eq, ← eq_add_of_sub_eq (hReg_eq hsw1)]
  -- 2. Holomorphy on `Icc c_L c_R ×ℂ univ \ {p}` and simple-pole Big-O at `p` with residue `A`:
  set A : ℂ := smoothedDyadicSmoothMode s_ω X
  have hA_eq : A = W_X p := by
    dsimp only [A, W_X, p]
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
  have hpole : (f - fun w : ℂ => A / (w - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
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
  -- 3. Polynomial-times-rapid-decay majorant on `[c_L, c_R]` for horizontal & vertical edges:
  obtain ⟨C_H, A_H, hCH_pos, hCH_bd⟩ := exists_norm_jetClearedHeathBrownSeries_strip_le hZ1 K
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
    have hz_lo : 1 / 2 ≤ z.re := by rw [hz_re]; dsimp only [c_L] at hx; linarith [hx.1]
    have hz_hi : z.re ≤ 2 := by rw [hz_re]; dsimp only [c_R] at hx; linarith [hx.2]
    have hzim2 : 2 ≤ |z.im| := by
      rw [hz_im]
      have := abs_sub_abs_le_abs_sub y ω
      linarith
    have hgrow : (2 + |z.im|) ^ A_H ≤ (2 + |ω|) ^ A_H * (1 + |y|) ^ A_H := by
      rw [hz_im, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ A_H
      have h1 := abs_sub y ω
      nlinarith [abs_nonneg y, abs_nonneg ω]
    have hH := (hCH_bd z hz_lo hz_hi hzim2).trans
      (mul_le_mul_of_nonneg_left hgrow hCH_pos.le)
    have hW : ‖W_X ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        M_Xpow * (C_Φ / (1 + |y|) ^ (A_H + 2)) := by
      dsimp only [W_X]
      rw [norm_mul, ← Complex.ofReal_natCast X, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre_x : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
      rw [hre_x]
      exact mul_le_mul (hMX_le x hx) (hCΦ_bd x hx y) (norm_nonneg _) (by dsimp only [M_Xpow]; positivity)
    dsimp only [f]
    rw [norm_mul]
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
  -- Vertical edge integrability at `x = c_L` and `x = c_R` (both lines avoid `p = 1 - s_ω`):
  have hint_edge : ∀ x : ℝ, x ∈ Set.Icc c_L c_R → x ≠ p.re →
      Integrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    intro x hx hne_re
    have hne_p : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ p := by
      intro y heq
      apply hne_re
      have := congrArg Complex.re heq
      simpa using this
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
  -- 4. Identify `VerticalIntegral' f c_R = smoothedDyadicVonMangoldtMode s_ω X`:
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
      VerticalIntegral' f c_R = smoothedDyadicVonMangoldtMode s_ω X := by
    rw [hvi_norm c_R]
    -- On `Re(s_ω + c_R + i y) = 2 > 1`, expand `jetClearedHeathBrownSeries` via `LSeries`:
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
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hcont_F : Continuous (F_term n) := by
          dsimp only [F_term]
          refine continuous_const.mul (((Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)).mul
            (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp
              (by fun_prop))).mul
            (Continuous.const_cpow (by fun_prop) (Or.inl hnc_ne)))
        refine Integrable.mono'
          (hW_int.norm.const_mul (‖a_coeff n‖ * (X : ℝ) ^ c_R * (n : ℝ) ^ (-c_R)))
          hcont_F.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        dsimp only [F_term]
        rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast X, ← Complex.ofReal_natCast n,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hr1 : ((c_R : ℂ) + (y : ℂ) * Complex.I).re = c_R := by simp
        have hr2 : (-((c_R : ℂ) + (y : ℂ) * Complex.I)).re = -c_R := by simp
        rw [hr1, hr2]
        exact le_of_eq (by ring)
    set V_R : ℝ := ∫ y : ℝ, ‖smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)‖
    have hsum_int_norm : Summable (fun n : ℕ => ∫ y : ℝ, ‖F_term n y‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hsum_2.mul_right ((X : ℝ) ^ c_R * V_R))
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [F_term, a_coeff, if_pos rfl, zero_mul, norm_zero, integral_zero]
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (integral_nonneg fun _ => norm_nonneg _))
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have heq : ∀ y : ℝ,
            ‖F_term n y‖ =
              (‖a_coeff n‖ * (n : ℝ) ^ (-c_R) * ((X : ℝ) ^ c_R)) *
                ‖smoothDyadicMellinSymbol ((c_R : ℂ) + (y : ℂ) * Complex.I)‖ := by
          intro y; dsimp only [F_term]
          rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast X, ← Complex.ofReal_natCast n,
            Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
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
    rw [← integral_congr_ae (Eventually.of_forall hpt_f), ← hHS.tsum_eq,
      ← tsum_mul_left]
    unfold smoothedDyadicVonMangoldtMode
    rw [tsum_eq_sum (s := Finset.Icc X (3 * X))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := le_trans hX1 hn_lo
      have hn0 : n ≠ 0 := by omega
      dsimp only [F_term, a_coeff]
      rw [if_neg hn0, integral_const_mul, ← mul_assoc,
        mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc,
        ← smoothDyadicWindow_eq_mellin_integral_any_line hn1 hX1 c_R]
      have hcoeff_eq : jetClearedHeathBrownCoeff Z K n = ArithmeticFunction.vonMangoldt n := by
        unfold jetClearedHeathBrownCoeff
        rw [af_sum_apply_ent]
        exact ((vonMangoldt_eq_jetClearedHeathBrown_telescoping Z K).2 hZ1 n
          (lt_of_le_of_lt hn_hi hcov)).symm
      rw [hcoeff_eq]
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
  -- 5. Identify `VerticalIntegral' f c_L` with the critical-line `t = y - ω` integral:
  have hleft_eval :
      VerticalIntegral' f c_L =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ,
            jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              (X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
              smoothDyadicMellinSymbol
                (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) := by
    rw [hvi_norm c_L]
    congr 1
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ => f ((c_L : ℂ) + (y : ℂ) * Complex.I)) ω]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [f, W_X, c_L, s_ω]
    have h1 :
        (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) +
            (((1 / 2 - 2 * σ : ℝ) : ℂ) + (((t + ω : ℝ) : ℂ)) * Complex.I) =
          ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, mul_assoc]
  rw [hright_eval, hleft_eval] at hshift_pole
  dsimp only [A] at hshift_pole
  linear_combination hshift_pole


/-! ### Part 3: Critical-Line Micro-Collar Localization and Bidirectional Integer-Collar Criteria for `zeroReSup` and `RiemannHypothesis` -/

private lemma exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_le :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ {Z : ℕ}, 1 ≤ Z → ∀ t : ℝ,
        ‖jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_M * Real.sqrt (Z : ℝ) := by
  obtain ⟨C_BV, hC_BV1, hprops⟩ := jetClearedDualFactor_properties
  refine ⟨12 * C_BV, by positivity, fun {Z} hZ t => ?_⟩
  unfold jetClearedMoebiusDirichletPoly
  refine (norm_sum_le _ _).trans ?_
  calc (∑ d ∈ Finset.Icc 1 (32 * Z),
          ‖((jetClearedMoebius Z d : ℝ) : ℂ) *
            (d : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖)
      ≤ ∑ d ∈ Finset.Icc 1 (32 * Z), C_BV * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast d,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
        have hre : (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right ((hprops hZ).1 d) (Real.rpow_nonneg hd_pos.le _)
    _ = C_BV * ∑ d ∈ Finset.Icc 1 (32 * Z), (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_BV * (2 * Real.sqrt ((32 * Z : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (_root_.RHTower.sum_rpow_neg_half_le (32 * Z)) (by positivity)
    _ ≤ 12 * C_BV * Real.sqrt (Z : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
        have h32 : Real.sqrt 32 ≤ 6 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hZ_sq : 0 ≤ Real.sqrt (Z : ℝ) := Real.sqrt_nonneg _
        nlinarith only [h32, hZ_sq, hC_BV1]

private lemma continuous_zeta_and_deriv_criticalLine_and_bounds :
    Continuous (fun t : ℝ => riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    Continuous (fun t : ℝ => deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    ∃ (C_ζ C_dζ : ℝ) (N_dζ : ℕ), 0 < C_ζ ∧ 0 < C_dζ ∧ 1 ≤ N_dζ ∧
      (∀ t : ℝ,
        ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_ζ * (2 + |t|)) ∧
      (∀ t : ℝ,
        ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_dζ * (2 + |t|) ^ N_dζ) := by
  let z_t : ℝ → ℂ := fun t => ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hne1 : ∀ t : ℝ, z_t t ≠ 1 := fun t h => by
    have hre := congrArg Complex.re h
    simp [z_t] at hre
    norm_num at hre
  have hsub_ne : ∀ t : ℝ, z_t t - 1 ≠ 0 := fun t => sub_ne_zero.mpr (hne1 t)
  have hG_diff : Differentiable ℂ _root_.RHTower.zetaResidueUnit :=
    fun z => (_root_.RHTower.analyticAt_zetaResidueUnit z).differentiableAt
  have hP_diff : Differentiable ℂ zetaDoublePoleNumerator :=
    fun z => (analyticAt_zetaDoublePoleNumerator_all z).differentiableAt
  have hzt_cont : Continuous z_t := by dsimp only [z_t]; fun_prop
  have hζ_eq : (fun t : ℝ => riemannZeta (z_t t)) =
      fun t : ℝ => _root_.RHTower.zetaResidueUnit (z_t t) / (z_t t - 1) := by
    funext t
    rw [zetaResidueUnit_of_ne_one (hne1 t), mul_div_cancel_left₀ _ (hsub_ne t)]
  have hdζ_eq : (fun t : ℝ => deriv riemannZeta (z_t t)) =
      fun t : ℝ => -zetaDoublePoleNumerator (z_t t) / (z_t t - 1) ^ 2 := by
    funext t
    rw [zetaDoublePoleNumerator_one_and_ne.2 (hne1 t)]
    have h2 : (z_t t - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (hsub_ne t)
    field_simp [h2]
  have hζ_cont : Continuous (fun t : ℝ => riemannZeta (z_t t)) := by
    rw [hζ_eq]
    exact (hG_diff.continuous.comp hzt_cont).div (hzt_cont.sub continuous_const) hsub_ne
  have hdζ_cont : Continuous (fun t : ℝ => deriv riemannZeta (z_t t)) := by
    rw [hdζ_eq]
    exact ((hP_diff.continuous.comp hzt_cont).neg).div
      ((hzt_cont.sub continuous_const).pow 2) fun t => pow_ne_zero 2 (hsub_ne t)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hζ_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-2 : ℝ) 2) hdζ_cont.continuousOn
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ := _root_.RHTower.exists_bound_norm_deriv_riemannZeta_strip 1
  set N_dζ : ℕ := max N₂ 1
  set C_ζ : ℝ := |B₁| + 10 + 1
  set C_dζ : ℝ := |B₂| + (C₂ + 1) * (2 : ℝ) ^ N_dζ + 1
  refine ⟨hζ_cont, hdζ_cont, C_ζ, C_dζ, N_dζ, by positivity, by positivity, le_max_right _ _,
    fun t => ?_, fun t => ?_⟩
  · have hbase : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
    rcases le_or_gt |t| 2 with hlow | hhi
    · have hb := (hB₁ t (abs_le.mp hlow)).trans (le_abs_self B₁)
      have hB_nn : 0 ≤ |B₁| := abs_nonneg B₁
      dsimp only [C_ζ]
      nlinarith only [hb, hbase, hB_nn]
    · have hlin := _root_.RHTower.norm_riemannZeta_le_linear_of_re_ge_half
        (B := 1) (σ := 1 / 2) (t := t) le_rfl (by norm_num) (by linarith)
      have hsq4 : Real.sqrt ((1 : ℝ) + 3) = 2 := by
        rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4] at hlin
      have h10 : 5 * (2 : ℝ) * |t| ≤ 10 * (2 + |t|) := by linarith [abs_nonneg t]
      have hB_nn : 0 ≤ |B₁| := abs_nonneg B₁
      dsimp only [z_t, C_ζ] at hlin ⊢
      nlinarith only [hlin, h10, hbase, hB_nn]
  · have hbase : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
    have hpow1 : (1 : ℝ) ≤ (2 + |t|) ^ N_dζ := one_le_pow₀ hbase
    rcases le_or_gt |t| 2 with hlow | hhi
    · have hb := (hB₂ t (abs_le.mp hlow)).trans (le_abs_self B₂)
      have hB_nn : 0 ≤ |B₂| := abs_nonneg B₂
      have hC_rest : 0 ≤ ((C₂ + 1) * (2 : ℝ) ^ N_dζ + 1) * (2 + |t|) ^ N_dζ := by positivity
      dsimp only [C_dζ]
      nlinarith only [hb, hpow1, hB_nn, hC_rest]
    · have hre_zt : |(z_t t).re| ≤ 1 := by simp [z_t]; norm_num
      have him_zt : (z_t t).im = t := by simp [z_t]
      have hd := hC₂ (z_t t) hre_zt (by rw [him_zt]; exact hhi.le)
      rw [him_zt] at hd
      have h2t_le : 2 * |t| ≤ 2 * (2 + |t|) := by linarith
      have hd' :
          ‖deriv riemannZeta (z_t t)‖ ≤ (C₂ + 1) * (2 : ℝ) ^ N_dζ * (2 + |t|) ^ N_dζ := by
        calc ‖deriv riemannZeta (z_t t)‖
            ≤ C₂ * (2 * |t|) ^ N₂ := hd
          _ ≤ (C₂ + 1) * (2 * (2 + |t|)) ^ N₂ :=
              mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h2t_le N₂)
                (by positivity) (by positivity)
          _ ≤ (C₂ + 1) * (2 * (2 + |t|)) ^ N_dζ :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith) (le_max_left N₂ 1)) (by positivity)
          _ = (C₂ + 1) * (2 : ℝ) ^ N_dζ * (2 + |t|) ^ N_dζ := by rw [mul_pow]; ring
      have hB_nn : 0 ≤ (|B₂| + 1) * (2 + |t|) ^ N_dζ := by positivity
      dsimp only [C_dζ]
      linarith only [hd', hB_nn]

private lemma exists_norm_jetClearedHeathBrownSeries_criticalLine_uniform_Z_le
    {K : ℕ} (hK1 : 1 ≤ K) :
    ∃ (C_K : ℝ) (A_K : ℕ), 0 < C_K ∧ 1 ≤ A_K ∧
      ∀ {X Z : ℕ}, 1 ≤ X → 1 ≤ Z → Z ≤ 3 * X → ∀ t : ℝ,
        ‖jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_K * (2 + |t|) ^ A_K * (X : ℝ) ^ K := by
  obtain ⟨C_M, hCM_pos, hFM_bd⟩ := exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_le
  obtain ⟨_, _, C_ζ, C_dζ, N_dζ, hCζ_pos, hCdζ_pos, hNdζ1, hζ_bd, hdζ_bd⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  set A_K : ℕ := N_dζ + K
  set C_D : ℝ := 1 + 3 * C_ζ * C_M
  set C_K : ℝ := 3 * C_dζ * C_M * ((K : ℝ) + 1) * C_D ^ K + 1
  refine ⟨C_K, A_K, by dsimp only [C_K, C_D]; positivity, by omega,
    fun {X Z} hX1 hZ1 hZ_3X t => ?_⟩
  set z_t : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := Nat.one_le_cast.mpr hZ1
  have hbase_t : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hsqrtZ_le : Real.sqrt (Z : ℝ) ≤ 3 * (X : ℝ) := by
    have h1 : Real.sqrt (Z : ℝ) ≤ (Z : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg Z), Real.sqrt_nonneg (Z : ℝ), hZ_ge1]
    have h2 : (Z : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hZ_3X
    exact h1.trans h2
  have hF_le : ‖jetClearedMoebiusDirichletPoly Z z_t‖ ≤ 3 * C_M * (X : ℝ) := by
    calc ‖jetClearedMoebiusDirichletPoly Z z_t‖
        ≤ C_M * Real.sqrt (Z : ℝ) := hFM_bd hZ1 t
      _ ≤ C_M * (3 * (X : ℝ)) := mul_le_mul_of_nonneg_left hsqrtZ_le hCM_pos.le
      _ = 3 * C_M * (X : ℝ) := by ring
  have hD_le : ‖jetClearedDefectDirichletSeries Z z_t‖ ≤ C_D * (2 + |t|) * (X : ℝ) := by
    unfold jetClearedDefectDirichletSeries
    have htri := norm_sub_le (1 : ℂ) (riemannZeta z_t * jetClearedMoebiusDirichletPoly Z z_t)
    rw [norm_one, norm_mul] at htri
    have hmul :
        ‖riemannZeta z_t‖ * ‖jetClearedMoebiusDirichletPoly Z z_t‖ ≤
          3 * C_ζ * C_M * (2 + |t|) * (X : ℝ) := by
      calc ‖riemannZeta z_t‖ * ‖jetClearedMoebiusDirichletPoly Z z_t‖
          ≤ (C_ζ * (2 + |t|)) * (3 * C_M * (X : ℝ)) :=
            mul_le_mul (hζ_bd t) hF_le (norm_nonneg _) (by positivity)
        _ = 3 * C_ζ * C_M * (2 + |t|) * (X : ℝ) := by ring
    have h1_le : (1 : ℝ) ≤ (2 + |t|) * (X : ℝ) := one_le_mul_of_one_le_of_one_le hbase_t hX_ge1
    dsimp only [C_D]
    linarith
  have hsum_le :
      ‖∑ m ∈ Finset.range K, (jetClearedDefectDirichletSeries Z z_t) ^ m‖ ≤
        ((K : ℝ) + 1) * C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc (∑ m ∈ Finset.range K, ‖(jetClearedDefectDirichletSeries Z z_t) ^ m‖)
        ≤ ∑ _m ∈ Finset.range K, (C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_lt : m < K := Finset.mem_range.mp hm
          have hm_le1 : m ≤ K - 1 := by omega
          have hm_leK : m ≤ K := hm_lt.le
          rw [norm_pow]
          calc ‖jetClearedDefectDirichletSeries Z z_t‖ ^ m
              ≤ (C_D * (2 + |t|) * (X : ℝ)) ^ m :=
                pow_le_pow_left₀ (norm_nonneg _) hD_le m
            _ = C_D ^ m * (2 + |t|) ^ m * (X : ℝ) ^ m := by rw [mul_pow, mul_pow]
            _ ≤ C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1) := by
                have hCD1 : 1 ≤ C_D := by dsimp only [C_D]; linarith [mul_pos hCζ_pos hCM_pos]
                exact mul_le_mul
                  (mul_le_mul (pow_le_pow_right₀ hCD1 hm_leK) (pow_le_pow_right₀ hbase_t hm_leK)
                    (by positivity) (by positivity))
                  (pow_le_pow_right₀ hX_ge1 hm_le1)
                  (by positivity) (by positivity)
      _ = (K : ℝ) * (C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((K : ℝ) + 1) * C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1) := by
          have hnn : 0 ≤ C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1) := by
            dsimp only [C_D]; positivity
          nlinarith only [hnn]
  unfold jetClearedHeathBrownSeries
  rw [norm_mul, norm_mul, norm_neg]
  have hX_pow : (X : ℝ) * (X : ℝ) ^ (K - 1) = (X : ℝ) ^ K := by
    rw [← pow_succ', Nat.sub_add_cancel hK1]
  calc (‖deriv riemannZeta z_t‖ * ‖jetClearedMoebiusDirichletPoly Z z_t‖) *
          ‖∑ m ∈ Finset.range K, (jetClearedDefectDirichletSeries Z z_t) ^ m‖
      ≤ ((C_dζ * (2 + |t|) ^ N_dζ) * (3 * C_M * (X : ℝ))) *
          (((K : ℝ) + 1) * C_D ^ K * (2 + |t|) ^ K * (X : ℝ) ^ (K - 1)) :=
        mul_le_mul
          (mul_le_mul (hdζ_bd t) hF_le (norm_nonneg _) (by positivity))
          hsum_le (norm_nonneg _) (by dsimp only [C_D]; positivity)
    _ = (3 * C_dζ * C_M * ((K : ℝ) + 1) * C_D ^ K) *
          ((2 + |t|) ^ N_dζ * (2 + |t|) ^ K) * ((X : ℝ) * (X : ℝ) ^ (K - 1)) := by ring
    _ = (3 * C_dζ * C_M * ((K : ℝ) + 1) * C_D ^ K) *
          (2 + |t|) ^ A_K * (X : ℝ) ^ K := by rw [← pow_add, hX_pow]
    _ ≤ C_K * (2 + |t|) ^ A_K * (X : ℝ) ^ K := by
        dsimp only [C_K]
        have hnn : 0 ≤ (2 + |t|) ^ A_K * (X : ℝ) ^ K := by positivity
        nlinarith only [hnn]

/-- **Theorem 3a (Universal Critical-Line Micro-Collar Localization):**
for every `σ ∈ ℝ`, every `K ≥ 1`, and every collar exponent `δ > 0`, there exist `C_tail > 0` and
`A_K ≥ 1` such that for all integers `X ≥ 1`, `1 ≤ Z ≤ 3 X` satisfying `3 X < (Z + 1)^K` and all
`ω ∈ ℝ`, truncating the critical-line Heath–Brown integral to the micro-collar
`t ∈ [-ω - X^δ, -ω + X^δ]` incurs at most `C_tail * (2 + |ω|)^{A_K} * X^{1 / 2 - 2σ - 1}`. -/
theorem exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le
    (σ : ℝ) {K : ℕ} (hK1 : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C_tail : ℝ) (A_K : ℕ), 0 < C_tail ∧ 1 ≤ A_K ∧
      ∀ {X Z : ℕ}, 1 ≤ X → 1 ≤ Z → Z ≤ 3 * X → 3 * X < (Z + 1) ^ K → ∀ ω : ℝ,
        let s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
        ‖(smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in Set.Icc (-ω - (X : ℝ) ^ δ) (-ω + (X : ℝ) ^ δ),
              jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                (X : ℂ) ^ (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
                smoothDyadicMellinSymbol
                  (((1 / 2 - 2 * σ : ℝ) : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)‖ ≤
          C_tail * (2 + |ω|) ^ A_K * (X : ℝ) ^ (1 / 2 - 2 * σ - 1) := by
  obtain ⟨hζ_cont, hdζ_cont, _⟩ := continuous_zeta_and_deriv_criticalLine_and_bounds
  obtain ⟨C_K, A_K, hCK_pos, hAK1, hHB_bd⟩ :=
    exists_norm_jetClearedHeathBrownSeries_criticalLine_uniform_Z_le hK1
  set M_dec : ℕ := Nat.ceil (((K + 1 : ℕ) : ℝ) / δ) + 1
  have hM_δ : ((K + 1 : ℕ) : ℝ) ≤ (M_dec : ℝ) * δ := by
    have h1 : ((K + 1 : ℕ) : ℝ) / δ ≤ (M_dec : ℝ) := by
      dsimp only [M_dec]
      push_cast
      linarith [Nat.le_ceil (((K + 1 : ℕ) : ℝ) / δ)]
    exact (div_le_iff₀ hδ).mp h1
  set c_L : ℝ := 1 / 2 - 2 * σ
  obtain ⟨C_Φ, hCΦ_pos, hCΦ_bd⟩ :=
    exists_norm_smoothDyadicMellinSymbol_any_strip_le (A_K + M_dec + 2) (le_rfl : c_L ≤ c_L)
  set I_sq : ℝ := ∫ u : ℝ, (1 + u ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun _ => by positivity
  set C_tail : ℝ := (C_K * C_Φ * (I_sq + 1)) / (2 * Real.pi) + 1
  refine ⟨C_tail, A_K, by dsimp only [C_tail]; positivity, hAK1,
    fun {X Z} hX1 hZ1 hZ_3X hcov ω => ?_⟩
  intro s_ω
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℝ → ℂ := fun t =>
    jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ ((c_L : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol ((c_L : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    have hF_cont : Continuous (fun t : ℝ =>
        jetClearedMoebiusDirichletPoly Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      (fun z => (analyticAt_jetClearedMoebiusDirichletPoly Z z).differentiableAt).continuous.comp
        (by fun_prop)
    have hD_cont : Continuous (fun t : ℝ =>
        jetClearedDefectDirichletSeries Z (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_const.sub (hζ_cont.mul hF_cont)
    have hHB_cont : Continuous (fun t : ℝ =>
        jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      ((hdζ_cont.neg).mul hF_cont).mul
        (continuous_finsetSum _ fun m _ => hD_cont.pow m)
    exact (hHB_cont.mul (Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne))).mul
      (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
  have hdom_shift : Integrable (fun t : ℝ => (1 + (t + ω) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_add_right ω
  have hgrow_t : ∀ t : ℝ,
      (2 + |t|) ^ A_K ≤ (2 + |ω|) ^ A_K * (1 + |t + ω|) ^ A_K := fun t => by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ A_K
    have h1 : |t| ≤ |t + ω| + |ω| := by
      have := abs_sub (t + ω) ω
      rwa [add_sub_cancel_right] at this
    nlinarith [abs_nonneg (t + ω), abs_nonneg ω]
  have hg_pt_all : ∀ t : ℝ,
      ‖g t‖ ≤
        (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L) /
          (1 + |t + ω|) ^ (M_dec + 2) := by
    intro t
    dsimp only [g]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre_cL : ((c_L : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I).re = c_L := by simp
    rw [hre_cL]
    have h1 := (hHB_bd hX1 hZ1 hZ_3X t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrow_t t) hCK_pos.le) (by positivity))
    have h2 := hCΦ_bd c_L ⟨le_rfl, le_rfl⟩ (t + ω)
    calc ‖jetClearedHeathBrownSeries Z K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            (X : ℝ) ^ c_L *
            ‖smoothDyadicMellinSymbol ((c_L : ℂ) + ((t + ω : ℝ) : ℂ) * Complex.I)‖
        ≤ ((C_K * ((2 + |ω|) ^ A_K * (1 + |t + ω|) ^ A_K) * (X : ℝ) ^ K) * (X : ℝ) ^ c_L) *
            (C_Φ / (1 + |t + ω|) ^ (A_K + M_dec + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)) h2
            (norm_nonneg _) (by positivity)
      _ = (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L) *
            ((1 + |t + ω|) ^ A_K / (1 + |t + ω|) ^ (A_K + M_dec + 2)) := by ring
      _ = (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L) /
            (1 + |t + ω|) ^ (M_dec + 2) := by
          rw [pow_add (1 + |t + ω|) A_K (M_dec + 2)]
          have hpos : (0 : ℝ) < (1 + |t + ω|) ^ A_K := by positivity
          field_simp [hpos.ne']
  have hg_int : Integrable g := by
    refine Integrable.mono'
      (hdom_shift.const_mul (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L))
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have hden_ge : 1 + (t + ω) ^ 2 ≤ (1 + |t + ω|) ^ (M_dec + 2) := by
      have hsq : 1 + (t + ω) ^ 2 ≤ (1 + |t + ω|) ^ 2 := by
        have : (t + ω) ^ 2 = |t + ω| ^ 2 := (sq_abs _).symm
        nlinarith only [this, abs_nonneg (t + ω)]
      exact hsq.trans (pow_le_pow_right₀ (by linarith [abs_nonneg (t + ω)]) (by omega))
    exact (hg_pt_all t).trans
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq
        (div_eq_mul_inv _ _))
  set S_col : Set ℝ := Set.Icc (-ω - (X : ℝ) ^ δ) (-ω + (X : ℝ) ^ δ)
  have hformula := smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral σ ω hX1 hZ1 hK1 hcov
  have hdiff_eq :
      (smoothedDyadicVonMangoldtMode s_ω X - smoothedDyadicSmoothMode s_ω X) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g t =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_colᶜ, g t := by
    dsimp only [s_ω] at hformula ⊢
    rw [hformula]
    have hsplit := (MeasureTheory.integral_add_compl (s := S_col) measurableSet_Icc hg_int).symm
    dsimp only [g, c_L] at hsplit ⊢
    rw [hsplit, mul_add, add_sub_cancel_left]
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set B_amp : ℝ := C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ (1 / 2 - 2 * σ - 1)
  have hpt_tail : ∀ t ∈ S_colᶜ, ‖g t‖ ≤ B_amp * (1 + (t + ω) ^ 2)⁻¹ := by
    intro t ht
    have hgt_δ : (X : ℝ) ^ δ < |t + ω| := by
      by_contra hle
      replace hle := abs_le.mp (not_lt.mp hle)
      exact ht ⟨by linarith [hle.1], by linarith [hle.2]⟩
    have hM_pow : (X : ℝ) ^ K * (X : ℝ) ≤ (1 + |t + ω|) ^ M_dec := by
      calc (X : ℝ) ^ K * (X : ℝ)
          = (X : ℝ) ^ (K + 1) := (pow_succ (X : ℝ) K).symm
        _ = (X : ℝ) ^ (((K + 1 : ℕ) : ℝ)) := (Real.rpow_natCast (X : ℝ) (K + 1)).symm
        _ ≤ (X : ℝ) ^ ((M_dec : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hM_δ
        _ = ((X : ℝ) ^ δ) ^ M_dec := by
            rw [mul_comm (M_dec : ℝ) δ, Real.rpow_mul hX_pos.le, Real.rpow_natCast]
        _ ≤ (1 + |t + ω|) ^ M_dec := pow_le_pow_left₀ (by positivity) (by linarith) M_dec
    have hsq : 1 + (t + ω) ^ 2 ≤ (1 + |t + ω|) ^ 2 := by
      have : (t + ω) ^ 2 = |t + ω| ^ 2 := (sq_abs _).symm
      nlinarith only [this, abs_nonneg (t + ω)]
    have hden_prod : ((X : ℝ) ^ K * (X : ℝ)) * (1 + (t + ω) ^ 2) ≤ (1 + |t + ω|) ^ (M_dec + 2) := by
      rw [pow_add]
      exact mul_le_mul hM_pow hsq (by positivity) (by positivity)
    have hX_sub : (X : ℝ) ^ c_L / (X : ℝ) = (X : ℝ) ^ (1 / 2 - 2 * σ - 1) := by
      dsimp only [c_L]
      rw [Real.rpow_sub hX_pos, Real.rpow_one]
    calc ‖g t‖
        ≤ (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L) /
            (1 + |t + ω|) ^ (M_dec + 2) := hg_pt_all t
      _ ≤ (C_K * C_Φ * (2 + |ω|) ^ A_K * (X : ℝ) ^ K * (X : ℝ) ^ c_L) /
            (((X : ℝ) ^ K * (X : ℝ)) * (1 + (t + ω) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_prod
      _ = (C_K * C_Φ * (2 + |ω|) ^ A_K * ((X : ℝ) ^ c_L / (X : ℝ))) * (1 + (t + ω) ^ 2)⁻¹ := by
          have hXK_ne : (X : ℝ) ^ K ≠ 0 := pow_ne_zero K hX_pos.ne'
          field_simp [hXK_ne, hX_pos.ne', (by positivity : (0 : ℝ) < 1 + (t + ω) ^ 2).ne']
      _ = B_amp * (1 + (t + ω) ^ 2)⁻¹ := by rw [hX_sub]
  have hnorm_tail :
      ‖∫ t in S_colᶜ, g t‖ ≤ B_amp * I_sq := by
    have h1 := (MeasureTheory.norm_integral_le_integral_norm g).trans
      (MeasureTheory.setIntegral_mono_on hg_int.norm.integrableOn
        (hdom_shift.const_mul B_amp).integrableOn measurableSet_Icc.compl hpt_tail)
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 : (∫ t in S_colᶜ, (1 + (t + ω) ^ 2)⁻¹) ≤ I_sq := by
      refine (MeasureTheory.setIntegral_le_integral hdom_shift
        (Eventually.of_forall fun _ => by positivity)).trans_eq ?_
      exact MeasureTheory.integral_add_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) ω
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by dsimp only [B_amp]; positivity))
  calc (1 / (2 * Real.pi)) * ‖∫ t in S_colᶜ, g t‖
      ≤ (1 / (2 * Real.pi)) * (B_amp * I_sq) :=
        mul_le_mul_of_nonneg_left hnorm_tail (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (B_amp * (I_sq + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [B_amp]; positivity))
          (by positivity)
    _ = ((C_K * C_Φ * (I_sq + 1)) / (2 * Real.pi)) *
          (2 + |ω|) ^ A_K * (X : ℝ) ^ (1 / 2 - 2 * σ - 1) := by
        dsimp only [B_amp]; ring
    _ ≤ C_tail * (2 + |ω|) ^ A_K * (X : ℝ) ^ (1 / 2 - 2 * σ - 1) := by
        dsimp only [C_tail]
        have hnn : 0 ≤ (2 + |ω|) ^ A_K * (X : ℝ) ^ (1 / 2 - 2 * σ - 1) := by positivity
        nlinarith only [hnn]

/-- Helper bounding `‖smoothedDyadicVonMangoldtMode (1 / 2 - i m) X - smoothedDyadicSmoothMode (1 / 2 - i m) X‖`
from a single-scale critical-line micro-collar bound on `‖jetClearedMoebiusDirichletPoly (3 * X)‖`. -/
private lemma exists_criticalLineCollar_K1_transfer_constants
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C_col C_rem : ℝ) (N_dζ A_1 : ℕ),
      0 < C_col ∧ 0 < C_rem ∧ 1 ≤ N_dζ ∧ 1 ≤ A_1 ∧
      ∀ (m : ℤ) {X : ℕ}, 1 ≤ X →
        ∀ {M_col : ℝ}, 0 ≤ M_col →
          (∀ t ∈ Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ),
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              M_col) →
          let s_m : ℂ := ((1 / 2 : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I
          ‖smoothedDyadicVonMangoldtMode s_m X - smoothedDyadicSmoothMode s_m X‖ ≤
            C_col * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col +
              C_rem * (2 + |(m : ℝ)|) ^ A_1 * (X : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨_, _, _, C_dζ, N_dζ, _, hCdζ_pos, hNdζ1, _, hdζ_bd⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  obtain ⟨C_tail, A_1, hCtail_pos, hA1, htail_bd⟩ :=
    exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le (1 / 4 : ℝ) (le_rfl : 1 ≤ 1) hδ
  have hΦ0_int : Integrable (fun u : ℝ => smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)) :=
    integrable_smoothDyadicMellinSymbol_any_line 0
  set V_0 : ℝ := ∫ u : ℝ, ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖
  have hV0_nn : 0 ≤ V_0 := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  set C_col : ℝ := (C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1
  refine ⟨C_col, C_tail, N_dζ, A_1, by dsimp only [C_col]; positivity, hCtail_pos, hNdζ1, hA1,
    fun m {X} hX1 {M_col} hM_nn hF_col => ?_⟩
  intro s_m
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hZ1 : 1 ≤ 3 * X := by omega
  have hcov : 3 * X < (3 * X + 1) ^ 1 := by simp
  have htail := htail_bd (Z := 3 * X) hX1 hZ1 le_rfl hcov (m : ℝ)
  have hs_eq : (((2 * (1 / 4 : ℝ) : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I) = s_m := by
    dsimp only [s_m]; norm_num
  have hc_eq : ((1 / 2 - 2 * (1 / 4 : ℝ) : ℝ)) = 0 := by norm_num
  have hexp_tail : (1 / 2 - 2 * (1 / 4 : ℝ) - 1 : ℝ) = -1 := by norm_num
  rw [hs_eq, hc_eq, hexp_tail] at htail
  set S_col : Set ℝ := Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ)
  let g₀ : ℝ → ℂ := fun t =>
    jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      (X : ℂ) ^ (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)
  set B_col : ℝ := C_dζ * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ.le
  have hpt_col : ∀ t ∈ S_col,
      ‖g₀ t‖ ≤ B_col * ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
    intro t ht
    dsimp only [g₀]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre0 : (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [hre0, Real.rpow_zero, mul_one, Complex.ofReal_zero]
    have hHB1 :
        ‖jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
          ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      unfold jetClearedHeathBrownSeries
      simp [norm_mul]
    rw [hHB1]
    have ht_abs : |t| ≤ |(m : ℝ)| + (X : ℝ) ^ δ := by
      have h1 : |t + (m : ℝ)| ≤ (X : ℝ) ^ δ :=
        abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 := abs_sub (t + (m : ℝ)) (m : ℝ)
      rw [add_sub_cancel_right] at h2
      linarith
    have h2t : 2 + |t| ≤ (3 + |(m : ℝ)|) * (X : ℝ) ^ δ := by
      nlinarith only [ht_abs, hXδ_ge1, abs_nonneg (m : ℝ)]
    have hd_le :
        ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_dζ * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) := by
      calc ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ C_dζ * (2 + |t|) ^ N_dζ := hdζ_bd t
        _ ≤ C_dζ * ((3 + |(m : ℝ)|) * (X : ℝ) ^ δ) ^ N_dζ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2t N_dζ) hCdζ_pos.le
        _ = C_dζ * (3 + |(m : ℝ)|) ^ N_dζ * ((X : ℝ) ^ δ) ^ N_dζ := by rw [mul_pow]; ring
        _ = C_dζ * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ δ) N_dζ, ← Real.rpow_mul hX_pos.le,
              mul_comm δ (N_dζ : ℝ)]
    have hprod_le :
        ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B_col := by
      dsimp only [B_col]
      exact mul_le_mul hd_le (hF_col t ht) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
  have hΦ_shift : Integrable (fun t : ℝ =>
      ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) :=
    (hΦ0_int.norm).comp_add_right (m : ℝ)
  have hcol_norm :
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t‖ ≤
        C_col * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hg0_cont : Continuous g₀ := by
      obtain ⟨_, hdζ_cont, _⟩ := continuous_zeta_and_deriv_criticalLine_and_bounds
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
      exact (hHB1_cont.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).mul
        (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
    have hg0_ion : IntegrableOn (fun t : ℝ => ‖g₀ t‖) S_col :=
      hg0_cont.norm.continuousOn.integrableOn_compact isCompact_Icc
    have h1 := (MeasureTheory.norm_integral_le_integral_norm g₀).trans
      (MeasureTheory.setIntegral_mono_on hg0_ion
        (hΦ_shift.const_mul B_col).integrableOn measurableSet_Icc hpt_col)
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 : (∫ t in S_col,
        ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤ V_0 := by
      refine (MeasureTheory.setIntegral_le_integral hΦ_shift
        (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
      exact MeasureTheory.integral_add_right_eq_self
        (fun u : ℝ => ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖) (m : ℝ)
    have hB_nn : 0 ≤ B_col := by dsimp only [B_col]; positivity
    calc (1 / (2 * Real.pi)) * ‖∫ t in S_col, g₀ t‖
        ≤ (1 / (2 * Real.pi)) * (B_col * V_0) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hB_nn)) (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * (B_col * (V_0 + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB_nn) (by positivity)
      _ = ((C_dζ * (V_0 + 1)) / (2 * Real.pi)) *
            (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col := by
          dsimp only [B_col]; ring
      _ ≤ C_col * (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col := by
          dsimp only [C_col]
          have hnn : 0 ≤ (3 + |(m : ℝ)|) ^ N_dζ * (X : ℝ) ^ ((N_dζ : ℝ) * δ) * M_col := by
            positivity
          nlinarith only [hnn]
  have htri := norm_add_le
    ((smoothedDyadicVonMangoldtMode s_m X - smoothedDyadicSmoothMode s_m X) -
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
  rw [sub_add_cancel] at htri
  linarith only [htri, htail, hcol_norm]

/-- **Theorem 3b (Critical-Line Integer-Collar `zeroReSup` Criterion via `F_{3 X}(1 / 2 + i t)`):**
if `0 ≤ θ₀ < 1 / 2` and for every `ε > 0` and every `δ_max > 0` there exists a collar exponent
`δ ∈ (0, δ_max)` such that on every integer collar `t ∈ [-m - X^δ, -m + X^δ]` (`m ∈ ℤ`, `X ≥ 16`),
`‖jetClearedMoebiusDirichletPoly (3 * X) (1 / 2 + i t)‖ ≤ B_m * X^{θ₀ + ε}`,
then `zeroReSup ≤ 1 / 2 + θ₀`. -/
theorem zeroReSup_le_of_criticalLineCollar_jetClearedMoebius_bound
    {θ₀ : ℝ} (hθ₀_nn : 0 ≤ θ₀) (hθ₀_half : θ₀ < 1 / 2)
    (hcollar : ∀ ε δ_max : ℝ, 0 < ε → 0 < δ_max →
      ∃ δ : ℝ, 0 < δ ∧ δ < δ_max ∧
        ∀ m : ℤ, ∃ B_m : ℝ, 0 < B_m ∧ ∀ X : ℕ, 16 ≤ X →
          ∀ t ∈ Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ),
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              B_m * (X : ℝ) ^ (θ₀ + ε)) :
    _root_.RHTower.zeroReSup ≤ 1 / 2 + θ₀ := by
  by_contra hgt
  replace hgt : 1 / 2 + θ₀ < _root_.RHTower.zeroReSup := not_le.mp hgt
  have hle1 := _root_.RHTower.zeroReSup_le_one
  set ε : ℝ := min (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀) / 2
  have hε0 : 0 < ε := half_pos (lt_min (sub_pos.mpr hgt) (sub_pos.mpr hθ₀_half))
  have hθ_ε_lt : θ₀ + ε < 1 / 2 := by
    have : 2 * ε ≤ 1 / 2 - θ₀ := by dsimp only [ε]; linarith [min_le_right (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀)]
    linarith
  have hsup_gt : 1 / 2 + θ₀ + ε < _root_.RHTower.zeroReSup := by
    have : 2 * ε ≤ _root_.RHTower.zeroReSup - (1 / 2 + θ₀) := by
      dsimp only [ε]
      linarith [min_le_left (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) (1 / 2 - θ₀)]
    linarith
  obtain ⟨_, hdζ_cont, _, C_dζ, N₀, _, hCdζ_pos, hN₀1, _, hdζ_bd⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
  obtain ⟨δ, hδ0, hδ_lt, hBm_all⟩ :=
    hcollar (ε / 2) ((ε / 2) / (N₀ : ℝ)) (half_pos hε0) (div_pos (half_pos hε0) hN₀_pos)
  have hNδ_le : (N₀ : ℝ) * δ ≤ ε / 2 := by
    rw [mul_comm]; exact le_of_lt ((lt_div_iff₀ hN₀_pos).mp hδ_lt)
  obtain ⟨C_tail, A_1, hCtail_pos, _, htail_bd⟩ :=
    exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le (1 / 4 : ℝ) (le_rfl : 1 ≤ 1) hδ0
  have hΦ0_int : Integrable (fun u : ℝ => smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)) :=
    integrable_smoothDyadicMellinSymbol_any_line 0
  set V_0 : ℝ := ∫ u : ℝ, ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖
  have hV0_nn : 0 ≤ V_0 := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  set α : ℝ := 1 / 2 - θ₀ - ε
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := by dsimp only [α]; linarith
  have hsup_le := zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
    (σ := 1 / 4) (α := α) (by norm_num) (by norm_num) hα0 hα_half fun m => by
      obtain ⟨B_m, hBm_pos, hFm⟩ := hBm_all m
      set K_m : ℝ :=
        ((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m : ℝ)|) ^ N₀ * B_m +
          C_tail * (2 + |(m : ℝ)|) ^ A_1 + 1
      refine ⟨K_m, by dsimp only [K_m]; positivity, fun X hX16 => ?_⟩
      intro s₀
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      have htail := htail_bd (Z := 3 * X) hX1 (by omega) le_rfl (by simp) (m : ℝ)
      have hs_eq : (((2 * (1 / 4 : ℝ) : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I) = s₀ := rfl
      have hc_eq : ((1 / 2 - 2 * (1 / 4 : ℝ) : ℝ)) = 0 := by norm_num
      have hexp_tail : (1 / 2 - 2 * (1 / 4 : ℝ) - 1 : ℝ) = -1 := by norm_num
      rw [hs_eq, hc_eq, hexp_tail] at htail
      set S_col : Set ℝ := Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ)
      let g₀ : ℝ → ℂ := fun t =>
        jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)
      have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ0.le
      set M_amp : ℝ := C_dζ * (3 + |(m : ℝ)|) ^ N₀ * B_m * (X : ℝ) ^ (θ₀ + ε)
      have hpt_col : ∀ t ∈ S_col,
          ‖g₀ t‖ ≤ M_amp *
            ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
        intro t ht
        dsimp only [g₀]
        rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        have hre0 : (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
        rw [hre0, Real.rpow_zero, mul_one, Complex.ofReal_zero]
        have hHB1 :
            ‖jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
              ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          unfold jetClearedHeathBrownSeries; simp [norm_mul]
        rw [hHB1]
        have ht_abs : |t| ≤ |(m : ℝ)| + (X : ℝ) ^ δ := by
          have h1 : |t + (m : ℝ)| ≤ (X : ℝ) ^ δ :=
            abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h2 := abs_sub (t + (m : ℝ)) (m : ℝ)
          rw [add_sub_cancel_right] at h2; linarith
        have h2t : 2 + |t| ≤ (3 + |(m : ℝ)|) * (X : ℝ) ^ δ := by
          nlinarith only [ht_abs, hXδ_ge1, abs_nonneg (m : ℝ)]
        have hd_le :
            ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (ε / 2) := by
          calc ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
              ≤ C_dζ * (2 + |t|) ^ N₀ := hdζ_bd t
            _ ≤ C_dζ * ((3 + |(m : ℝ)|) * (X : ℝ) ^ δ) ^ N₀ :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2t N₀) hCdζ_pos.le
            _ = C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ) := by
                rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ δ) N₀, ← Real.rpow_mul hX_pos.le,
                  mul_comm δ (N₀ : ℝ)]; ring
            _ ≤ C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (ε / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hX_ge1 hNδ_le) (by positivity)
        have hprod_le :
            ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
                ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              M_amp := by
          calc _ ≤ (C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (ε / 2)) *
                    (B_m * (X : ℝ) ^ (θ₀ + ε / 2)) :=
                mul_le_mul hd_le (hFm X hX16 t ht) (norm_nonneg _) (by positivity)
            _ = C_dζ * (3 + |(m : ℝ)|) ^ N₀ * B_m *
                  ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (θ₀ + ε / 2)) := by ring
            _ = M_amp := by
                dsimp only [M_amp]
                rw [← Real.rpow_add hX_pos]
                congr 2; ring
        exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
      have hΦ_shift : Integrable (fun t : ℝ =>
          ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) :=
        (hΦ0_int.norm).comp_add_right (m : ℝ)
      have hg0_cont : Continuous g₀ := by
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
        exact (hHB1_cont.mul
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).mul
          (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
      have h1 := (MeasureTheory.norm_integral_le_integral_norm g₀).trans
        (MeasureTheory.setIntegral_mono_on (hg0_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
          (hΦ_shift.const_mul M_amp).integrableOn measurableSet_Icc hpt_col)
      rw [MeasureTheory.integral_const_mul] at h1
      have h2 : (∫ t in S_col,
          ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤ V_0 := by
        refine (MeasureTheory.setIntegral_le_integral hΦ_shift
          (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
        exact MeasureTheory.integral_add_right_eq_self
          (fun u : ℝ => ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖) (m : ℝ)
      have hcol_bd :
          ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t‖ ≤
            (((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m : ℝ)|) ^ N₀ * B_m) *
              (X : ℝ) ^ (θ₀ + ε) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hM_nn : 0 ≤ M_amp := by dsimp only [M_amp]; positivity
        calc (1 / (2 * Real.pi)) * ‖∫ t in S_col, g₀ t‖
            ≤ (1 / (2 * Real.pi)) * (M_amp * (V_0 + 1)) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hM_nn)) (by positivity)
          _ = (((C_dζ * (V_0 + 1)) / (2 * Real.pi)) * (3 + |(m : ℝ)|) ^ N₀ * B_m) *
                (X : ℝ) ^ (θ₀ + ε) := by dsimp only [M_amp]; ring
          _ ≤ (((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m : ℝ)|) ^ N₀ * B_m) *
                (X : ℝ) ^ (θ₀ + ε) := by
              have hnn : 0 ≤ (3 + |(m : ℝ)|) ^ N₀ * B_m * (X : ℝ) ^ (θ₀ + ε) := by positivity
              nlinarith only [hnn]
      have htail_rpow : (X : ℝ) ^ (-1 : ℝ) ≤ (X : ℝ) ^ (θ₀ + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      have hexp_target : (1 - 2 * (1 / 4 : ℝ) - α : ℝ) = θ₀ + ε := by dsimp only [α]; ring
      rw [hexp_target]
      have htri := norm_add_le
        ((smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
      rw [sub_add_cancel] at htri
      have hrem_le :
          C_tail * (2 + |(m : ℝ)|) ^ A_1 * (X : ℝ) ^ (-1 : ℝ) ≤
            (C_tail * (2 + |(m : ℝ)|) ^ A_1) * (X : ℝ) ^ (θ₀ + ε) :=
        mul_le_mul_of_nonneg_left htail_rpow (by positivity)
      have hX_nn : 0 ≤ (X : ℝ) ^ (θ₀ + ε) := Real.rpow_nonneg hX_pos.le _
      dsimp only [K_m]
      linarith only [htri, htail, hrem_le, hcol_bd, hX_nn]
  dsimp only [α] at hsup_le
  linarith only [hsup_le, hsup_gt]

/-- **Theorem 3c (Critical-Line Integer-Collar `RiemannHypothesis` Criterion via `F_{3 X}(1 / 2 + i t)`):**
if for every `ε > 0` and every `δ_max > 0` there exists a collar exponent `δ ∈ (0, δ_max)` such that
`sup_{|t + m| ≤ X^δ} ‖jetClearedMoebiusDirichletPoly (3 * X) (1 / 2 + i t)‖ = O_{m, ε}(X^ε)` across
every integer ordinate `m ∈ ℤ`, then `zetaZeroWidth = 0` and `RiemannHypothesis` hold. -/
theorem riemannHypothesis_of_criticalLineCollar_jetClearedMoebius_bound
    (hcollar : ∀ ε δ_max : ℝ, 0 < ε → 0 < δ_max →
      ∃ δ : ℝ, 0 < δ ∧ δ < δ_max ∧
        ∀ m : ℤ, ∃ B_m : ℝ, 0 < B_m ∧ ∀ X : ℕ, 16 ≤ X →
          ∀ t ∈ Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ),
            ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              B_m * (X : ℝ) ^ ε) :
    zetaZeroWidth = 0 ∧ RiemannHypothesis := by
  have hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 := by
    simpa only [add_zero] using
      zeroReSup_le_of_criticalLineCollar_jetClearedMoebius_bound (θ₀ := 0)
        le_rfl (by norm_num) (by simpa only [zero_add] using hcollar)
  have hw0 : zetaZeroWidth = 0 := by
    apply le_antisymm _ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
    unfold zetaZeroWidth
    linarith [hsup]
  exact ⟨hw0, riemannHypothesis_iff_zetaZeroWidth_eq_zero.mpr hw0⟩

/-- **Theorem 3d (Contrapositive Critical-Line Integer-Collar Lower Bound Forced by Off-Line Zeros):**
whenever `0 ≤ θ₀ < 1 / 2` and `1 / 2 + θ₀ < zeroReSup`, for every `ε > 0` there exist a single
integer ordinate `m₀ ∈ ℤ` and a collar threshold `δ₀ > 0` such that for every `0 < δ < δ₀`,
for infinitely many `X ∈ ℕ` (`∃ᶠ X in atTop`), there exists a critical-line ordinate
`t ∈ [-m₀ - X^δ, -m₀ + X^δ]` with
`X^{θ₀ - ε} ≤ ‖jetClearedMoebiusDirichletPoly (3 * X) (1 / 2 + i t)‖`. -/
theorem frequently_criticalLineCollar_jetClearedMoebius_ge_of_lt_zeroReSup
    {θ₀ : ℝ} (hθ₀_nn : 0 ≤ θ₀) (hgt : 1 / 2 + θ₀ < _root_.RHTower.zeroReSup)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : ℤ) (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        ∃ᶠ X : ℕ in atTop,
          ∃ t ∈ Set.Icc (-(m₀ : ℝ) - (X : ℝ) ^ δ) (-(m₀ : ℝ) + (X : ℝ) ^ δ),
            (X : ℝ) ^ (θ₀ - ε) ≤
              ‖jetClearedMoebiusDirichletPoly (3 * X)
                  (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hle1 := _root_.RHTower.zeroReSup_le_one
  set ε₁ : ℝ := min (ε / 2) ((_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hgt))
  have hε₁_le : ε₁ ≤ ε / 2 := min_le_left _ _
  have hsup_gt : 1 / 2 + θ₀ + ε₁ < _root_.RHTower.zeroReSup := by
    have : ε₁ ≤ (_root_.RHTower.zeroReSup - (1 / 2 + θ₀)) / 2 := min_le_right _ _
    linarith
  set α₁ : ℝ := 1 / 2 - θ₀ - ε₁
  have hα₁_0 : 0 < α₁ := by dsimp only [α₁]; linarith
  have hα₁_half : α₁ < 1 / 2 := by dsimp only [α₁]; linarith
  obtain ⟨ρ, hρ_re, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup
    (b := 1 - α₁) (by dsimp only [α₁]; linarith) (by dsimp only [α₁]; linarith)
  set m₀ : ℤ := ⌊-ρ.im⌋
  obtain ⟨_, hdζ_cont, _, C_dζ, N₀, _, hCdζ_pos, hN₀1, _, hdζ_bd⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
  set δ₀ : ℝ := (ε / 2) / (N₀ : ℝ)
  refine ⟨m₀, δ₀, div_pos (half_pos hε) hN₀_pos, fun {δ} hδ0 hδ_lt => ?_⟩
  by_contra hnot_freq
  rw [Filter.not_frequently] at hnot_freq
  push Not at hnot_freq
  obtain ⟨X_start, hX_start⟩ := Filter.eventually_atTop.mp hnot_freq
  have hNδ_le : (N₀ : ℝ) * δ ≤ ε / 2 := by
    rw [mul_comm]; exact le_of_lt ((lt_div_iff₀ hN₀_pos).mp hδ_lt)
  obtain ⟨C_tail, A_1, hCtail_pos, _, htail_bd⟩ :=
    exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le (1 / 4 : ℝ) (le_rfl : 1 ≤ 1) hδ0
  have hΦ0_int : Integrable (fun u : ℝ => smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)) :=
    integrable_smoothDyadicMellinSymbol_any_line 0
  set V_0 : ℝ := ∫ u : ℝ, ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖
  have hV0_nn : 0 ≤ V_0 := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  set s_m₀ : ℂ := ((2 * (1 / 4 : ℝ) : ℝ) : ℂ) - ((m₀ : ℝ) : ℂ) * Complex.I
  -- Finite maximum over `16 ≤ X < max 16 X_start`:
  set X_cut : ℕ := max 16 X_start
  set M_fin : ℝ := ∑ X ∈ Finset.Ico 16 X_cut,
    ‖smoothedDyadicVonMangoldtMode s_m₀ X - smoothedDyadicSmoothMode s_m₀ X‖ /
      (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α₁)
  have hMfin_nn : 0 ≤ M_fin :=
    Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set K_asy : ℝ :=
    ((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m₀ : ℝ)|) ^ N₀ +
      C_tail * (2 + |(m₀ : ℝ)|) ^ A_1 + M_fin + 1
  have hcontra := (not_smoothedDyadicMode_bound_at_floor_and_ceil_of_zeta_zero
    (σ := 1 / 4) (α := α₁) (by norm_num) (by norm_num) hα₁_0 hα₁_half hρ_re hζ).1
  refine hcontra ⟨K_asy, by dsimp only [K_asy]; positivity, fun X hX16 => ?_⟩
  change ‖smoothedDyadicVonMangoldtMode s_m₀ X - smoothedDyadicSmoothMode s_m₀ X‖ ≤
    K_asy * (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α₁)
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  by_cases hlt_cut : X < X_cut
  · have hmem_ico : X ∈ Finset.Ico 16 X_cut := Finset.mem_Ico.mpr ⟨hX16, hlt_cut⟩
    have hterm_le :
        ‖smoothedDyadicVonMangoldtMode s_m₀ X - smoothedDyadicSmoothMode s_m₀ X‖ /
            (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α₁) ≤ M_fin :=
      Finset.single_le_sum (fun _ _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hmem_ico
    have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mp hterm_le
    have hextra : 0 ≤ (K_asy - M_fin) * (X : ℝ) ^ (1 - 2 * (1 / 4 : ℝ) - α₁) := by
      refine mul_nonneg ?_ (Real.rpow_nonneg hX_pos.le _)
      dsimp only [K_asy]; positivity
    linarith only [hdiv, hextra]
  · have hX_ge_start : X_start ≤ X := le_trans (le_max_right 16 X_start) (not_lt.mp hlt_cut)
    have hF_lt := hX_start X hX_ge_start
    have htail := htail_bd (Z := 3 * X) hX1 (by omega) le_rfl (by simp) (m₀ : ℝ)
    have hc_eq : ((1 / 2 - 2 * (1 / 4 : ℝ) : ℝ)) = 0 := by norm_num
    have hexp_tail : (1 / 2 - 2 * (1 / 4 : ℝ) - 1 : ℝ) = -1 := by norm_num
    rw [hc_eq, hexp_tail] at htail
    set S_col : Set ℝ := Set.Icc (-(m₀ : ℝ) - (X : ℝ) ^ δ) (-(m₀ : ℝ) + (X : ℝ) ^ δ)
    let g₀ : ℝ → ℂ := fun t =>
      jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ (((0 : ℝ) : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I) *
        smoothDyadicMellinSymbol (((0 : ℝ) : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I)
    have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ0.le
    set exp_tar : ℝ := 1 - 2 * (1 / 4 : ℝ) - α₁
    have hexp_le : (N₀ : ℝ) * δ + (θ₀ - ε) ≤ exp_tar := by
      dsimp only [exp_tar, α₁]; linarith
    set M_amp : ℝ := C_dζ * (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ exp_tar
    have hpt_col : ∀ t ∈ S_col,
        ‖g₀ t‖ ≤ M_amp *
          ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
      intro t ht
      dsimp only [g₀]
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre0 : (((0 : ℝ) : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre0, Real.rpow_zero, mul_one, Complex.ofReal_zero]
      have hHB1 :
          ‖jetClearedHeathBrownSeries (3 * X) 1 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
            ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
        unfold jetClearedHeathBrownSeries; simp [norm_mul]
      rw [hHB1]
      have ht_abs : |t| ≤ |(m₀ : ℝ)| + (X : ℝ) ^ δ := by
        have h1 : |t + (m₀ : ℝ)| ≤ (X : ℝ) ^ δ :=
          abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 := abs_sub (t + (m₀ : ℝ)) (m₀ : ℝ)
        rw [add_sub_cancel_right] at h2; linarith
      have h2t : 2 + |t| ≤ (3 + |(m₀ : ℝ)|) * (X : ℝ) ^ δ := by
        nlinarith only [ht_abs, hXδ_ge1, abs_nonneg (m₀ : ℝ)]
      have hd_le :
          ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C_dζ * (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ) := by
        calc ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ C_dζ * (2 + |t|) ^ N₀ := hdζ_bd t
          _ ≤ C_dζ * ((3 + |(m₀ : ℝ)|) * (X : ℝ) ^ δ) ^ N₀ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2t N₀) hCdζ_pos.le
          _ = C_dζ * (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ) := by
              rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ δ) N₀, ← Real.rpow_mul hX_pos.le,
                mul_comm δ (N₀ : ℝ)]; ring
      have hprod_le :
          ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖jetClearedMoebiusDirichletPoly (3 * X) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            M_amp := by
        calc _ ≤ (C_dζ * (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ)) *
                  (X : ℝ) ^ (θ₀ - ε) :=
              mul_le_mul hd_le (le_of_lt (hF_lt t ht)) (norm_nonneg _) (by positivity)
          _ = C_dζ * (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ + (θ₀ - ε)) := by
              rw [mul_assoc, ← Real.rpow_add hX_pos]
          _ ≤ M_amp :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le) (by positivity)
      exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    have hΦ_shift : Integrable (fun t : ℝ =>
        ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I)‖) :=
      (hΦ0_int.norm).comp_add_right (m₀ : ℝ)
    have hg0_cont : Continuous g₀ := by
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
      exact (hHB1_cont.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).mul
        (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
    have h1 := (MeasureTheory.norm_integral_le_integral_norm g₀).trans
      (MeasureTheory.setIntegral_mono_on (hg0_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
        (hΦ_shift.const_mul M_amp).integrableOn measurableSet_Icc hpt_col)
    rw [MeasureTheory.integral_const_mul] at h1
    have h2 : (∫ t in S_col,
        ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m₀ : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤ V_0 := by
      refine (MeasureTheory.setIntegral_le_integral hΦ_shift
        (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
      exact MeasureTheory.integral_add_right_eq_self
        (fun u : ℝ => ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖) (m₀ : ℝ)
    have hcol_bd :
        ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t‖ ≤
          (((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m₀ : ℝ)|) ^ N₀) *
            (X : ℝ) ^ exp_tar := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hM_nn : 0 ≤ M_amp := by dsimp only [M_amp]; positivity
      calc (1 / (2 * Real.pi)) * ‖∫ t in S_col, g₀ t‖
          ≤ (1 / (2 * Real.pi)) * (M_amp * (V_0 + 1)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hM_nn)) (by positivity)
        _ = (((C_dζ * (V_0 + 1)) / (2 * Real.pi)) * (3 + |(m₀ : ℝ)|) ^ N₀) *
              (X : ℝ) ^ exp_tar := by dsimp only [M_amp]; ring
        _ ≤ (((C_dζ * (V_0 + 1)) / (2 * Real.pi) + 1) * (3 + |(m₀ : ℝ)|) ^ N₀) *
              (X : ℝ) ^ exp_tar := by
            have hnn : 0 ≤ (3 + |(m₀ : ℝ)|) ^ N₀ * (X : ℝ) ^ exp_tar := by positivity
            nlinarith only [hnn]
    have htail_rpow : (X : ℝ) ^ (-1 : ℝ) ≤ (X : ℝ) ^ exp_tar :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [exp_tar]; linarith)
    have hrem_le :
        C_tail * (2 + |(m₀ : ℝ)|) ^ A_1 * (X : ℝ) ^ (-1 : ℝ) ≤
          (C_tail * (2 + |(m₀ : ℝ)|) ^ A_1) * (X : ℝ) ^ exp_tar :=
      mul_le_mul_of_nonneg_left htail_rpow (by positivity)
    have htri := norm_add_le
      ((smoothedDyadicVonMangoldtMode s_m₀ X - smoothedDyadicSmoothMode s_m₀ X) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g₀ t)
    rw [sub_add_cancel] at htri
    have hX_nn : 0 ≤ (X : ℝ) ^ exp_tar := Real.rpow_nonneg hX_pos.le _
    dsimp only [K_asy, exp_tar] at hcol_bd hrem_le hX_nn ⊢
    nlinarith only [htri, htail, hrem_le, hcol_bd, hMfin_nn, hX_nn]

/-- **Theorem 3e (All-Order `(K - 1)`-Fold Critical-Line Defect Amplification for `zeroReSup`):**
for every Heath–Brown order `K ≥ 2` (`Z_X = ⌈(3 X)^{1 / K}⌉₊`) and every defect-saving exponent
`0 < η ≤ 1 / 2`, if for every `ε > 0` and every `δ_max > 0` there exists `δ ∈ (0, δ_max)` such that
on every integer collar `t ∈ [-m - X^δ, -m + X^δ]` (`m ∈ ℤ`, `X ≥ 16`),
`‖1 - ζ(1 / 2 + i t) F_{Z_X}(1 / 2 + i t)‖ ≤ B_m * Z_X^{1 / 2 - η + ε}`,
then `zeroReSup ≤ 1 - ((K - 1) / K) * η` (and `η = 1 / 2` forces `zeroReSup ≤ 1 / 2 + 1 / (2 K)`
for every `K ≥ 2`). -/
theorem zeroReSup_le_of_criticalLineCollar_higherHeathBrown_defect_bound
    {K : ℕ} (hK2 : 2 ≤ K) {η : ℝ} (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hcollar : ∀ ε δ_max : ℝ, 0 < ε → 0 < δ_max →
      ∃ δ : ℝ, 0 < δ ∧ δ < δ_max ∧
        ∀ m : ℤ, ∃ B_m : ℝ, 0 < B_m ∧ ∀ X : ℕ, 16 ≤ X →
          let Z_X : ℕ := Nat.ceil ((3 * (X : ℝ)) ^ (1 / (K : ℝ)))
          ∀ t ∈ Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ),
            ‖jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              B_m * (Z_X : ℝ) ^ (1 / 2 - η + ε)) :
    _root_.RHTower.zeroReSup ≤ 1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgain_pos : 0 < (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η := by positivity
  have hgain_lt_half : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η < 1 / 2 := by
    have hfrac_lt1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) < 1 := by
      rw [div_lt_one hK_pos]
      exact Nat.cast_lt.mpr (by omega)
    nlinarith only [hfrac_lt1, hη0, hη_half]
  by_contra hgt
  replace hgt : 1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η < _root_.RHTower.zeroReSup := not_le.mp hgt
  set Δ : ℝ := min (_root_.RHTower.zeroReSup - (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η))
    ((((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η) / 2
  have hΔ0 : 0 < Δ := half_pos (lt_min (sub_pos.mpr hgt) hgain_pos)
  set α : ℝ := (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η - Δ
  have hα0 : 0 < α := by
    have : 2 * Δ ≤ (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η := by
      dsimp only [Δ]; linarith [min_le_right (_root_.RHTower.zeroReSup - (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η)) ((((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η)]
    dsimp only [α]; linarith
  have hα_half : α < 1 / 2 := by dsimp only [α]; linarith
  have hsup_gt : 1 - α < _root_.RHTower.zeroReSup := by
    have : 2 * Δ ≤ _root_.RHTower.zeroReSup - (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η) := by
      dsimp only [Δ]; linarith [min_le_left (_root_.RHTower.zeroReSup - (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η)) ((((K - 1 : ℕ) : ℝ) / (K : ℝ)) * η)]
    dsimp only [α]; linarith
  obtain ⟨C_M, hCM_pos, hFM_bd⟩ := exists_norm_jetClearedMoebiusDirichletPoly_criticalLine_le
  obtain ⟨hζ_cont, hdζ_cont, _, C_dζ, N₀, _, hCdζ_pos, hN₀1, _, hdζ_bd⟩ :=
    continuous_zeta_and_deriv_criticalLine_and_bounds
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
  set ε_def : ℝ := min η ((Δ / 2) * (K : ℝ) / ((K - 1 : ℕ) : ℝ))
  have hε_pos : 0 < ε_def := lt_min hη0 (by positivity)
  have hε_le_η : ε_def ≤ η := min_le_left _ _
  have hε_amp : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ε_def ≤ Δ / 2 := by
    have h1 : ε_def ≤ (Δ / 2) * (K : ℝ) / ((K - 1 : ℕ) : ℝ) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((K - 1 : ℕ) : ℝ) / (K : ℝ))
    have hid : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((Δ / 2) * (K : ℝ) / ((K - 1 : ℕ) : ℝ)) = Δ / 2 := by
      field_simp [hK_pos.ne', hK1_pos.ne']
    rwa [hid] at h2
  obtain ⟨δ, hδ0, hδ_lt, hBm_all⟩ :=
    hcollar ε_def ((Δ / 2) / (N₀ : ℝ)) hε_pos (div_pos (half_pos hΔ0) hN₀_pos)
  have hNδ_le : (N₀ : ℝ) * δ ≤ Δ / 2 := by
    rw [mul_comm]; exact le_of_lt ((lt_div_iff₀ hN₀_pos).mp hδ_lt)
  obtain ⟨C_tail, A_K, hCtail_pos, _, htail_bd⟩ :=
    exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le (1 / 4 : ℝ) hK1 hδ0
  have hΦ0_int : Integrable (fun u : ℝ => smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)) :=
    integrable_smoothDyadicMellinSymbol_any_line 0
  set V_0 : ℝ := ∫ u : ℝ, ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖
  have hV0_nn : 0 ≤ V_0 := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hsup_le := zeroReSup_le_of_integerLattice_smoothedDyadicMode_bound
    (σ := 1 / 4) (α := α) (by norm_num) (by norm_num) hα0 hα_half fun m => by
      obtain ⟨B_m, hBm_pos, hDm⟩ := hBm_all m
      set C_Zscale : ℝ := (6 : ℝ) ^ ((K : ℝ) / 2)
      set C_Bpow : ℝ := ((K : ℝ) + 1) * (B_m + 1) ^ K
      set K_m : ℝ :=
        ((C_dζ * C_M * C_Bpow * C_Zscale * (V_0 + 1)) / (2 * Real.pi) + 1) *
            (3 + |(m : ℝ)|) ^ N₀ +
          C_tail * (2 + |(m : ℝ)|) ^ A_K + 1
      refine ⟨K_m, by dsimp only [K_m, C_Zscale, C_Bpow]; positivity, fun X hX16 => ?_⟩
      intro s₀
      have hX1 : 1 ≤ X := by omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
      set y_X : ℝ := (3 * (X : ℝ)) ^ (1 / (K : ℝ))
      set Z_X : ℕ := Nat.ceil y_X
      have hy_ge1 : 1 ≤ y_X := Real.one_le_rpow (by linarith) (by positivity)
      have hZX_ge_y : y_X ≤ (Z_X : ℝ) := Nat.le_ceil y_X
      have hZX_ge1_r : (1 : ℝ) ≤ (Z_X : ℝ) := le_trans hy_ge1 hZX_ge_y
      have hZX1 : 1 ≤ Z_X := Nat.one_le_cast.mp hZX_ge1_r
      have hZX_3X : Z_X ≤ 3 * X := by
        apply Nat.ceil_le.mpr
        have hinv_le1 : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK1) hK_pos.le
        calc y_X ≤ (3 * (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hinv_le1
          _ = ((3 * X : ℕ) : ℝ) := by rw [Real.rpow_one]; push_cast; rfl
      have hcov : 3 * X < (Z_X + 1) ^ K := by
        have hyK : y_X ^ K = 3 * (X : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have : (1 / (K : ℝ)) * (K : ℝ) = 1 := one_div_mul_cancel hK_pos.ne'
          rw [this, Real.rpow_one]
        have hlt_r : ((3 * X : ℕ) : ℝ) < (((Z_X + 1) ^ K : ℕ) : ℝ) := by
          push_cast
          rw [← hyK]
          exact pow_lt_pow_left₀ (by linarith [hZX_ge_y]) (by positivity) (by omega : K ≠ 0)
        exact Nat.cast_lt.mp hlt_r
      have hZX_hi : (Z_X : ℝ) ≤ 2 * y_X := by
        have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ y_X)).le
        dsimp only [Z_X]
        linarith
      have htail := htail_bd (Z := Z_X) hX1 hZX1 hZX_3X hcov (m : ℝ)
      have hs_eq : (((2 * (1 / 4 : ℝ) : ℝ) : ℂ) - ((m : ℝ) : ℂ) * Complex.I) = s₀ := rfl
      have hc_eq : ((1 / 2 - 2 * (1 / 4 : ℝ) : ℝ)) = 0 := by norm_num
      have hexp_tail : (1 / 2 - 2 * (1 / 4 : ℝ) - 1 : ℝ) = -1 := by norm_num
      rw [hs_eq, hc_eq, hexp_tail] at htail
      set S_col : Set ℝ := Set.Icc (-(m : ℝ) - (X : ℝ) ^ δ) (-(m : ℝ) + (X : ℝ) ^ δ)
      let g_K : ℝ → ℂ := fun t =>
        jetClearedHeathBrownSeries Z_X K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (X : ℂ) ^ (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I) *
          smoothDyadicMellinSymbol (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)
      have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_ge1 hδ0.le
      set e_Z : ℝ := 1 / 2 - η + ε_def
      have heZ_pos : 0 ≤ e_Z := by dsimp only [e_Z]; linarith
      set exp_tar : ℝ := 1 - 2 * (1 / 4 : ℝ) - α
      set M_amp : ℝ :=
        C_dζ * C_M * C_Bpow * C_Zscale * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ exp_tar
      have hZX_pow_le :
          (Z_X : ℝ) ^ ((1 / 2 : ℝ) + ((K - 1 : ℕ) : ℝ) * e_Z) ≤
            C_Zscale * (X : ℝ) ^ (1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def)) := by
        set p_Z : ℝ := (1 / 2 : ℝ) + ((K - 1 : ℕ) : ℝ) * e_Z
        have hpZ_nn : 0 ≤ p_Z := by dsimp only [p_Z]; positivity
        have hpZ_le : p_Z ≤ (K : ℝ) / 2 := by
          have heZ_half : e_Z ≤ 1 / 2 := by dsimp only [e_Z]; linarith
          have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub hK1, Nat.cast_one]
          dsimp only [p_Z]
          nlinarith only [heZ_half, hKm1, hK1_pos]
        have h6y : (Z_X : ℝ) ≤ 6 ^ (1 : ℝ) * (X : ℝ) ^ (1 / (K : ℝ)) := by
          rw [Real.rpow_one]
          have h3_le : (3 : ℝ) ^ (1 / (K : ℝ)) ≤ 3 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (div_le_one_of_le₀ (by exact_mod_cast hK1) hK_pos.le)).trans_eq (Real.rpow_one 3)
          calc (Z_X : ℝ) ≤ 2 * (3 * (X : ℝ)) ^ (1 / (K : ℝ)) := hZX_hi
            _ = 2 * (3 : ℝ) ^ (1 / (K : ℝ)) * (X : ℝ) ^ (1 / (K : ℝ)) := by
                rw [Real.mul_rpow (by norm_num) hX_pos.le]; ring
            _ ≤ 6 * (X : ℝ) ^ (1 / (K : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hX_pos.le _)
        have hp_div : p_Z * (1 / (K : ℝ)) =
            1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def) := by
          have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub hK1, Nat.cast_one]
          dsimp only [p_Z, e_Z]
          rw [hKm1]
          field_simp [hK_pos.ne'] <;> ring
        calc (Z_X : ℝ) ^ p_Z
            ≤ (6 ^ (1 : ℝ) * (X : ℝ) ^ (1 / (K : ℝ))) ^ p_Z :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) h6y hpZ_nn
          _ = (6 ^ (1 : ℝ)) ^ p_Z * ((X : ℝ) ^ (1 / (K : ℝ))) ^ p_Z :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hX_pos.le _)
          _ ≤ (6 : ℝ) ^ ((K : ℝ) / 2) * (X : ℝ) ^ ((1 / (K : ℝ)) * p_Z) := by
              rw [Real.rpow_one, ← Real.rpow_mul hX_pos.le]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpZ_le)
                (Real.rpow_nonneg hX_pos.le _)
          _ = C_Zscale * (X : ℝ) ^ (1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def)) := by
              rw [mul_comm (1 / (K : ℝ)) p_Z, hp_div]
      have hpt_col : ∀ t ∈ S_col,
          ‖g_K t‖ ≤ M_amp *
            ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
        intro t ht
        dsimp only [g_K]
        rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
          Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        have hre0 : (((0 : ℝ) : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
        rw [hre0, Real.rpow_zero, mul_one, Complex.ofReal_zero]
        unfold jetClearedHeathBrownSeries
        rw [norm_mul, norm_mul, norm_neg]
        have ht_abs : |t| ≤ |(m : ℝ)| + (X : ℝ) ^ δ := by
          have h1 : |t + (m : ℝ)| ≤ (X : ℝ) ^ δ :=
            abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have h2 := abs_sub (t + (m : ℝ)) (m : ℝ)
          rw [add_sub_cancel_right] at h2; linarith
        have h2t : 2 + |t| ≤ (3 + |(m : ℝ)|) * (X : ℝ) ^ δ := by
          nlinarith only [ht_abs, hXδ_ge1, abs_nonneg (m : ℝ)]
        have hd_le :
            ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (Δ / 2) := by
          calc ‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
              ≤ C_dζ * (2 + |t|) ^ N₀ := hdζ_bd t
            _ ≤ C_dζ * ((3 + |(m : ℝ)|) * (X : ℝ) ^ δ) ^ N₀ :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2t N₀) hCdζ_pos.le
            _ = C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ ((N₀ : ℝ) * δ) := by
                rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ δ) N₀, ← Real.rpow_mul hX_pos.le,
                  mul_comm δ (N₀ : ℝ)]; ring
            _ ≤ C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (Δ / 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hX_ge1 hNδ_le) (by positivity)
        have hF_le :
            ‖jetClearedMoebiusDirichletPoly Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C_M * (Z_X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact hFM_bd hZX1 t
        have hsum_D :
            ‖∑ j ∈ Finset.range K,
                (jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ j‖ ≤
              C_Bpow * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z) := by
          refine (norm_sum_le _ _).trans ?_
          calc (∑ j ∈ Finset.range K,
                  ‖(jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ j‖)
              ≤ ∑ _j ∈ Finset.range K, ((B_m + 1) ^ K * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj_lt : j < K := Finset.mem_range.mp hj
                have hj_le1 : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                rw [norm_pow]
                calc ‖jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ j
                    ≤ ((B_m + 1) * (Z_X : ℝ) ^ e_Z) ^ j := by
                      refine pow_le_pow_left₀ (norm_nonneg _) ((hDm X hX16 t ht).trans ?_) j
                      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  _ = (B_m + 1) ^ j * (Z_X : ℝ) ^ ((j : ℝ) * e_Z) := by
                      rw [mul_pow, ← Real.rpow_natCast ((Z_X : ℝ) ^ e_Z) j,
                        ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm e_Z (j : ℝ)]
                  _ ≤ (B_m + 1) ^ K * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z) :=
                      mul_le_mul
                        (pow_le_pow_right₀ (by linarith) hj_lt.le)
                        (Real.rpow_le_rpow_of_exponent_le hZX_ge1_r
                          (mul_le_mul_of_nonneg_right hj_le1 heZ_pos))
                        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            _ = (K : ℝ) * ((B_m + 1) ^ K * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ C_Bpow * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z) := by
                dsimp only [C_Bpow]
                have hnn : 0 ≤ (B_m + 1) ^ K * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z) := by
                  positivity
                nlinarith only [hnn]
        have hexp_join :
            (Δ / 2) + (1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def)) ≤ exp_tar := by
          dsimp only [exp_tar, α]
          linarith only [hε_amp]
        have hHB_le :
            (‖deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖jetClearedMoebiusDirichletPoly Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) *
              ‖∑ j ∈ Finset.range K,
                (jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ j‖ ≤
              M_amp := by
          calc _ ≤ ((C_dζ * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (Δ / 2)) *
                      (C_M * (Z_X : ℝ) ^ (1 / 2 : ℝ))) *
                    (C_Bpow * (Z_X : ℝ) ^ (((K - 1 : ℕ) : ℝ) * e_Z)) :=
                mul_le_mul
                  (mul_le_mul hd_le hF_le (norm_nonneg _) (by positivity))
                  hsum_D (norm_nonneg _) (by positivity)
            _ = C_dζ * C_M * C_Bpow * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (Δ / 2) *
                  (Z_X : ℝ) ^ ((1 / 2 : ℝ) + ((K - 1 : ℕ) : ℝ) * e_Z) := by
                rw [Real.rpow_add (Nat.cast_pos.mpr hZX1)]; ring
            _ ≤ C_dζ * C_M * C_Bpow * (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ (Δ / 2) *
                  (C_Zscale * (X : ℝ) ^ (1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def))) :=
                mul_le_mul_of_nonneg_left hZX_pow_le (by dsimp only [C_Bpow]; positivity)
            _ = C_dζ * C_M * C_Bpow * C_Zscale * (3 + |(m : ℝ)|) ^ N₀ *
                  (X : ℝ) ^ ((Δ / 2) + (1 / 2 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (η - ε_def))) := by
                rw [Real.rpow_add hX_pos]; ring
            _ ≤ M_amp :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_join)
                  (by dsimp only [C_Bpow, C_Zscale]; positivity)
        exact mul_le_mul_of_nonneg_right hHB_le (norm_nonneg _)
      have hΦ_shift : Integrable (fun t : ℝ =>
          ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) :=
        (hΦ0_int.norm).comp_add_right (m : ℝ)
      have hgK_cont : Continuous g_K := by
        have hF_cont : Continuous (fun t : ℝ =>
            jetClearedMoebiusDirichletPoly Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          (fun z => (analyticAt_jetClearedMoebiusDirichletPoly Z_X z).differentiableAt).continuous.comp
            (by fun_prop)
        have hD_cont : Continuous (fun t : ℝ =>
            jetClearedDefectDirichletSeries Z_X (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          continuous_const.sub (hζ_cont.mul hF_cont)
        have hHB_cont : Continuous (fun t : ℝ =>
            jetClearedHeathBrownSeries Z_X K (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          ((hdζ_cont.neg).mul hF_cont).mul
            (continuous_finsetSum _ fun j _ => hD_cont.pow j)
        exact (hHB_cont.mul
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).mul
          (smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop))
      have h1 := (MeasureTheory.norm_integral_le_integral_norm g_K).trans
        (MeasureTheory.setIntegral_mono_on (hgK_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
          (hΦ_shift.const_mul M_amp).integrableOn measurableSet_Icc hpt_col)
      rw [MeasureTheory.integral_const_mul] at h1
      have h2 : (∫ t in S_col,
          ‖smoothDyadicMellinSymbol ((0 : ℂ) + ((t + (m : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤ V_0 := by
        refine (MeasureTheory.setIntegral_le_integral hΦ_shift
          (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq ?_
        exact MeasureTheory.integral_add_right_eq_self
          (fun u : ℝ => ‖smoothDyadicMellinSymbol ((0 : ℂ) + (u : ℂ) * Complex.I)‖) (m : ℝ)
      have hcol_bd :
          ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g_K t‖ ≤
            (((C_dζ * C_M * C_Bpow * C_Zscale * (V_0 + 1)) / (2 * Real.pi) + 1) *
              (3 + |(m : ℝ)|) ^ N₀) * (X : ℝ) ^ exp_tar := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hM_nn : 0 ≤ M_amp := by dsimp only [M_amp, C_Bpow, C_Zscale]; positivity
        calc (1 / (2 * Real.pi)) * ‖∫ t in S_col, g_K t‖
            ≤ (1 / (2 * Real.pi)) * (M_amp * (V_0 + 1)) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hM_nn)) (by positivity)
          _ = (((C_dζ * C_M * C_Bpow * C_Zscale * (V_0 + 1)) / (2 * Real.pi)) *
                (3 + |(m : ℝ)|) ^ N₀) * (X : ℝ) ^ exp_tar := by dsimp only [M_amp]; ring
          _ ≤ (((C_dζ * C_M * C_Bpow * C_Zscale * (V_0 + 1)) / (2 * Real.pi) + 1) *
                (3 + |(m : ℝ)|) ^ N₀) * (X : ℝ) ^ exp_tar := by
              have hnn : 0 ≤ (3 + |(m : ℝ)|) ^ N₀ * (X : ℝ) ^ exp_tar := by positivity
              nlinarith only [hnn]
      have htail_rpow : (X : ℝ) ^ (-1 : ℝ) ≤ (X : ℝ) ^ exp_tar :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [exp_tar]; linarith)
      have hrem_le :
          C_tail * (2 + |(m : ℝ)|) ^ A_K * (X : ℝ) ^ (-1 : ℝ) ≤
            (C_tail * (2 + |(m : ℝ)|) ^ A_K) * (X : ℝ) ^ exp_tar :=
        mul_le_mul_of_nonneg_left htail_rpow (by positivity)
      have htri := norm_add_le
        ((smoothedDyadicVonMangoldtMode s₀ X - smoothedDyadicSmoothMode s₀ X) -
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g_K t)
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S_col, g_K t)
      rw [sub_add_cancel] at htri
      have hX_nn : 0 ≤ (X : ℝ) ^ exp_tar := Real.rpow_nonneg hX_pos.le _
      dsimp only [K_m, exp_tar] at hcol_bd hrem_le hX_nn ⊢
      linarith only [htri, htail, hrem_le, hcol_bd, hX_nn]
  linarith only [hsup_le, hsup_gt]

#print axioms analyticAt_entireJetClearedDefect_and_eq
#print axioms analyticAt_entireJetHeathBrownReg_and_eq
#print axioms exists_norm_smoothDyadicMellinSymbol_any_strip_le
#print axioms smoothDyadicWindow_eq_mellin_integral_any_line
#print axioms smoothedDyadicMode_eq_criticalLine_jetHeathBrown_integral
#print axioms exists_norm_smoothedDyadicMode_sub_criticalLineCollar_le
#print axioms zeroReSup_le_of_criticalLineCollar_jetClearedMoebius_bound
#print axioms riemannHypothesis_of_criticalLineCollar_jetClearedMoebius_bound
#print axioms frequently_criticalLineCollar_jetClearedMoebius_ge_of_lt_zeroReSup
#print axioms zeroReSup_le_of_criticalLineCollar_higherHeathBrown_defect_bound

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

end
