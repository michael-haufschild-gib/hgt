import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.ComplexModeJetClearedVaughanAndBlindLatticeDichotomy
import GaloisForLFunctions.RHTower.ZetaLogDerivResidue

/-!
# All-Strip Blind-Lattice Pinning, Coprime-Ratio and Two-Frequency Elimination, and Shift-Free Compact-Clock-Window Pure Type-II `IsRuler`s Across `0 < σ < 1 / 2`

This module resolves the super-quarter (`1 / 4 < σ < 1 / 2`, i.e. `1 / 2 < Re s < 1`) blind-lattice
and endpoint-shift barriers of Routes `CBH` and `RMV` (`#cbh-unshifted-power`,
`dyadicBlindLattice_obstruction_above_quarter`):

1. **Unified ratio-`R` Mellin–Landau blind-lattice pinning across all `0 < σ < 1 / 2`
   (`zeta_zero_mem_ratioBlindLattice_of_modeBound`,
   `zeta_zero_mem_dyadicBlindLattice_of_modeTypeII`)**:
   - For every integer ratio `R ≥ 2`, `0 < σ < 1 / 2`, `ω ∈ ℝ`, and `0 < α < 1 / 2`
     (`s₀ = 2σ + iω`), `O(X^{1 - 2σ - α})` decay of `ratioVonMangoldtMode R s₀ X - ratioSmoothMode R s₀ X`
     (or, at `R = 2`, of `jetClearedDyadicTypeIIMode U_X U_X s₀ X` along `u = v = (1 - α) / 3`)
     holomorphically continues the `x^{s₀}`-rescaled Mellin transform across `Re z > 1 - α`,
     pinning **every** `ζ`-zero `ρ` with `Re ρ > 1 - α` to the discrete vertical lattice
     `ρ = 2σ + i(ω + 2π k / log R)` (`k ∈ ℤ \ {0}`).

2. **Super-Stage-3 single-frequency shift-free dyadic pure Type-II `IsRuler`
   (`isRuler_balancedJetClearedModeTypeIIReading_above_69993`,
   `balancedJetClearedModeTypeIIReading_above_69993_zero_iff_riemannHypothesis`)**:
   - Throughout `69993 / 160000 < σ < 1 / 2` (`2σ > 69993 / 80000 ≥ zeroReSup`), `ζ` has no zeros
     on `Re ρ = 2σ`, so even a **single** frequency `ω ∈ ℝ` (including `ω = 0`) makes
     `BalancedJetClearedModeTypeIIReading σ ω` an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`.

3. **All-strip two-frequency and single-frequency coprime-ratio `(R = 2, 3)` shift-free `IsRuler`s
   (`isRuler_twoFrequencyJetClearedModeTypeIIReading`,
   `twoFrequencyJetClearedModeTypeIIReading_zero_one_iff_riemannHypothesis`,
   `isRuler_dyadicTriadicModeWidthReading`,
   `dyadicTriadicModeWidthReading_zero_iff_riemannHypothesis`)**:
   - Across **all** `0 < σ < 1 / 2`, either two dyadic frequencies `ω₁ - ω₂ ∉ (2π / log 2)ℤ`
     (in particular `ω₁ = 0, ω₂ = 1`) or one frequency across coprime ratios `R ∈ {2, 3}`
     (`3^a ≠ 2^b` for `a, b ≥ 1`) eliminates the blind lattice completely.

4. **All-strip shift-free compact-clock-window `L¹([t₁, t₂])` and `L²([t₁, t₂])` pure Type-II
   `IsRuler`s (`isRuler_allStrip_balancedJetClearedClockL1TypeIIReading`,
   `isRuler_allStrip_balancedJetClearedClockL2TypeIIReading`,
   `allStrip_balancedJetClearedClockL2TypeIIReading_sub_69993_seed`,
   `allStrip_balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis`)**:
   - Across **all** `0 < σ < 1 / 2`, **all** `t₁ < t₂` (even with `0 ∈ [t₁, t₂]`), and **all**
     `k₀ ∈ ℤ \ {0}`, shift-free compact-window `L¹` and `L²` decay of `jetClearedDyadicTypeIIMode`
     measure `zetaZeroWidth` exactly on `[0, 1 / 2)` with zero shift profile `(c₁ ≡ 0, c₀ = 0)`.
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

/-! ### Part 1: Ratio-`R` Complex Modes and the Entire Divided-Power Mellin Symbol -/

/-- Ratio-`R` von Mangoldt Dirichlet-mode sum `∑_{X ≤ n < R X} Λ(n) n^{-s}`. -/
def ratioVonMangoldtMode (R : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico X (R * X), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s)

/-- Smooth main term `((R^{1 - s} - 1) X^{1 - s}) / (1 - s)` of `ratioVonMangoldtMode R s X`. -/
def ratioSmoothMode (R : ℕ) (s : ℂ) (X : ℕ) : ℂ :=
  (((R : ℂ) ^ (1 - s) - 1) * (X : ℂ) ^ (1 - s)) / (1 - s)

/-- Entire divided-power Mellin symbol `Φ_R(w) = dslope (u ↦ R^u) 0 w`, equal to `log R` at `w = 0`
and `(R^w - 1) / w` for `w ≠ 0`. -/
def ratioMellinSymbol (R : ℕ) (w : ℂ) : ℂ :=
  dslope (fun u : ℂ => (R : ℂ) ^ u) 0 w

/-- Two-frequency shift-free dyadic pure Type-II width reading at `2σ + iω₁` and `2σ + iω₂`. -/
def TwoFrequencyJetClearedModeTypeIIReading (σ ω₁ ω₂ β : ℝ) : Prop :=
  BalancedJetClearedModeTypeIIReading σ ω₁ β ∧ BalancedJetClearedModeTypeIIReading σ ω₂ β

/-- Shift-free ratio-`R` prime-power mode width reading at `s = 2σ + iω`. -/
def RatioModeWidthReading (R : ℕ) (σ ω β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X →
      let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
      ‖ratioVonMangoldtMode R s X - ratioSmoothMode R s X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α)

/-- Single-frequency coprime-ratio `(R = 2, 3)` shift-free mode width reading at `s = 2σ + iω`. -/
def DyadicTriadicModeWidthReading (σ ω β : ℝ) : Prop :=
  RatioModeWidthReading 2 σ ω β ∧ RatioModeWidthReading 3 σ ω β

lemma ratioModes_two_eq (s : ℂ) (X : ℕ) :
    ratioVonMangoldtMode 2 s X = CriticalBorn.dyadicVonMangoldtMode s X ∧
    ratioSmoothMode 2 s X = CriticalBorn.dyadicSmoothMode s X :=
  ⟨rfl, by simp [ratioSmoothMode, CriticalBorn.dyadicSmoothMode]⟩

private lemma ofReal_mul_cpow_r {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

private lemma ofReal_div_cpow_r {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x / y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z / (y : ℂ) ^ z := by
  have hq : 0 < x / y := div_pos hx hy
  have hy_ne : (y : ℂ) ^ z ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [norm_zero, Complex.norm_cpow_eq_rpow_re_of_pos hy] at hn
    exact (Real.rpow_pos_of_pos hy _).ne' hn
  rw [eq_div_iff hy_ne, ← ofReal_mul_cpow_r hq hy z, div_mul_cancel₀ x hy.ne']

private lemma hasDerivAt_ofReal_cpow_pos_r {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simpa using hx))
  have hcomp := hout.comp x hb
  change HasDerivAt ((fun z : ℂ => z ^ c) ∘ Complex.ofReal) _ x
  exact hcomp.congr_deriv (by ring)

private lemma continuous_nat_cpow_of_pos {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) {g : X → ℂ} (hg : Continuous g) :
    Continuous (fun x : X => (n : ℂ) ^ (g x)) := by
  have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfn : (fun x : X => (n : ℂ) ^ (g x)) =
      fun x : X => Complex.exp (Complex.log (n : ℂ) * g x) := by
    ext x; exact Complex.cpow_def_of_ne_zero hnc_ne (g x)
  rw [hfn]
  exact Complex.continuous_exp.comp (continuous_const.mul hg)

lemma differentiable_ratioMellinSymbol {R : ℕ} (hR : 2 ≤ R) :
    Differentiable ℂ (ratioMellinSymbol R) ∧
    ratioMellinSymbol R 0 = (Real.log (R : ℝ) : ℂ) ∧
    ∀ {w : ℂ}, w ≠ 0 → ratioMellinSymbol R w = ((R : ℂ) ^ w - 1) / w := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRc_ne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogR : Complex.log (R : ℂ) = (Real.log (R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hR_pos.le]
  have hcpow_eq : (fun u : ℂ => (R : ℂ) ^ u) =
      fun u : ℂ => Complex.exp ((Real.log (R : ℝ) : ℂ) * u) := by
    ext u; rw [Complex.cpow_def_of_ne_zero hRc_ne, hlogR]
  have hd_pow : Differentiable ℂ (fun u : ℂ => (R : ℂ) ^ u) := by
    rw [hcpow_eq]
    exact Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)
  have hdiff : Differentiable ℂ (ratioMellinSymbol R) := by
    unfold ratioMellinSymbol
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd_pow.differentiableOn)
  have hzero : ratioMellinSymbol R 0 = (Real.log (R : ℝ) : ℂ) := by
    unfold ratioMellinSymbol
    rw [dslope_same, hcpow_eq]
    have hd0 : HasDerivAt (fun u : ℂ => Complex.exp ((Real.log (R : ℝ) : ℂ) * u))
        ((Real.log (R : ℝ) : ℂ)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.log (R : ℝ) : ℂ)).cexp
      simpa using h1
    exact hd0.deriv
  refine ⟨hdiff, hzero, fun {w} hw => ?_⟩
  unfold ratioMellinSymbol
  rw [dslope_of_ne _ hw, slope_def_field, Complex.cpow_zero, sub_zero]

lemma ratioMellinSymbol_eq_zero_iff {R : ℕ} (hR : 2 ≤ R) {w : ℂ} :
    ratioMellinSymbol R w = 0 ↔
      ∃ k : ℤ, k ≠ 0 ∧ w = ((2 * Real.pi * (k : ℝ) / Real.log (R : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hlogRc_ne : (Real.log (R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR_pos.ne'
  have hRc_ne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogR : Complex.log (R : ℂ) = (Real.log (R : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
  have hlogC_ne : Complex.log (R : ℂ) ≠ 0 := by rw [hlogR]; exact hlogRc_ne
  obtain ⟨_, h0, hne⟩ := differentiable_ratioMellinSymbol hR
  constructor
  · intro hsym
    have hw0 : w ≠ 0 := by
      intro rfl; rw [h0] at hsym; exact hlogRc_ne hsym
    rw [hne hw0, div_eq_zero_iff, or_iff_left hw0, sub_eq_zero,
      Complex.cpow_def_of_ne_zero hRc_ne, hlogR, Complex.exp_eq_one_iff] at hsym
    obtain ⟨k, hk⟩ := hsym
    have hk0 : k ≠ 0 := by
      intro rfl; simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hk
      rcases hk with h | h
      · exact hlogRc_ne h
      · exact hw0 h
    refine ⟨k, hk0, ?_⟩
    have hmul_eq : w = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / (Real.log (R : ℝ) : ℂ) := by
      rw [eq_div_iff hlogRc_ne, mul_comm]; exact hk
    rw [hmul_eq]; push_cast; field_simp [hlogRc_ne, hlogC_ne]
  · rintro ⟨k, hk0, rfl⟩
    set η : ℝ := 2 * Real.pi * (k : ℝ) / Real.log (R : ℝ)
    have hη_ne : η ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk0))
        hlogR_pos.ne'
    have hw0 : (η : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hη_ne) Complex.I_ne_zero
    rw [hne hw0, Complex.cpow_def_of_ne_zero hRc_ne, hlogR]
    have harg : (Real.log (R : ℝ) : ℂ) * ((η : ℂ) * Complex.I) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [η]; push_cast; field_simp [hlogRc_ne, hlogC_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-! ### Part 2: Unified Ratio-`R` Continuous-Cutoff Mellin Clearing and Zero-Order Pinning -/

/-- Weighted average `∫_{t₁}^{t₂} φ(τ) Φ_R(z - s(τ)) dτ` of the entire symbol `ratioMellinSymbol R`. -/
def weightedRatioSymbol (R : ℕ) (σ t₁ t₂ : ℝ) (ω_fn : ℝ → ℝ) (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ τ in t₁..t₂,
    φ τ * ratioMellinSymbol R (z - (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I))

private lemma differentiable_weightedRatioSymbol {R : ℕ} (hR : 2 ≤ R) (σ t₁ t₂ : ℝ)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Differentiable ℂ (weightedRatioSymbol R σ t₁ t₂ ω_fn φ) := by
  intro z₀
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)
  have hΦ_diff : Differentiable ℂ (ratioMellinSymbol R) := (differentiable_ratioMellinSymbol hR).1
  have hΦ_an : AnalyticOnNhd ℂ (ratioMellinSymbol R) Set.univ :=
    hΦ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hdΦ_cont : Continuous (deriv (ratioMellinSymbol R)) :=
    continuous_iff_continuousAt.mpr fun w => (hΦ_an w (Set.mem_univ w)).deriv.continuousAt
  let F : ℂ → ℝ → ℂ := fun z τ => φ τ * ratioMellinSymbol R (z - s_fn τ)
  let F' : ℂ → ℝ → ℂ := fun z τ => φ τ * deriv (ratioMellinSymbol R) (z - s_fn τ)
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z =>
    hφ.mul (hΦ_diff.continuous.comp (continuous_const.sub hs_cont))
  have hF'_uncurry : Continuous (Function.uncurry F') :=
    (hφ.comp continuous_snd).mul
      (hdΦ_cont.comp (continuous_fst.sub (hs_cont.comp continuous_snd)))
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ 1 |>.prod (isCompact_uIcc (a := t₁) (b := t₂))).exists_bound_of_continuousOn
    hF'_uncurry.continuousOn
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := t₁) (b := t₂) (F := F) (F' := F') (x₀ := z₀)
    (s := Metric.ball z₀ 1) (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z => (hF_cont z).aestronglyMeasurable)
    ((hF_cont z₀).intervalIntegrable t₁ t₂)
    ((hφ.mul (hdΦ_cont.comp (continuous_const.sub hs_cont))).aestronglyMeasurable)
    (Eventually.of_forall fun τ hτ z hz =>
      hB (z, τ) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hτ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun τ _ z _ => by
      have hd1 : HasDerivAt (fun w : ℂ => w - s_fn τ) 1 z := (hasDerivAt_id z).sub_const (s_fn τ)
      have hd2 : HasDerivAt (ratioMellinSymbol R) (deriv (ratioMellinSymbol R) (z - s_fn τ)) (z - s_fn τ) :=
        hΦ_diff.differentiableAt.hasDerivAt
      exact ((hd2.comp z hd1).const_mul (φ τ)).congr_deriv (by ring))).2
  exact hderiv.differentiableAt

/-- Continuous-cutoff `x^{s(τ)}`-rescaled kernel on `(0, ∞)` whose Mellin transform at `-z`
reconstructs `weightedRatioSymbol R σ t₁ t₂ ω_fn φ z * (-ζ'(z)/ζ(z)) - weightedRatioSymbol ... 1 / (z - 1)`. -/
private def ratioMellinKernel (R : ℕ) (σ t₁ t₂ : ℝ) (ω_fn : ℝ → ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x ≤ 0 then 0
  else
    let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))) -
    (if 1 < x then
      weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (x : ℂ)
     else 0)

private lemma ratioMellinKernel_eq_zero_of_lt {R : ℕ} (hR : 2 ≤ R) (σ t₁ t₂ : ℝ)
    (ω_fn : ℝ → ℝ) (φ : ℝ → ℂ) {x : ℝ} (hx : x < (2 : ℝ) / (R : ℝ)) :
    ratioMellinKernel R σ t₁ t₂ ω_fn φ x = 0 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2R_le1 : (2 : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr (by exact_mod_cast hR)
  unfold ratioMellinKernel
  by_cases hx0 : x ≤ 0
  · rw [if_pos hx0]
  · rw [if_neg hx0]
    dsimp only
    have hx_pos : 0 < x := not_le.mp hx0
    have hRx_lt2 : (R : ℝ) * x < 2 := (lt_div_iff₀' hR_pos).mp hx
    have hfl_le1 : ⌊(R : ℝ) * x⌋₊ ≤ 1 := by
      by_contra hgt
      have h2 : (2 : ℝ) ≤ (⌊(R : ℝ) * x⌋₊ : ℝ) := by exact_mod_cast (not_le.mp hgt)
      have hle : (⌊(R : ℝ) * x⌋₊ : ℝ) ≤ (R : ℝ) * x := Nat.floor_le (by positivity)
      linarith
    have hsum0 : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I)) *
            (x : ℂ) ^ (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I))) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_cases : n = 1 := by rw [Finset.mem_Ioc] at hn; omega
      subst hn_cases
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    rw [hsum0, if_neg (by linarith), sub_zero]

private lemma continuousOn_psi_mode_r (σ t₁ t₂ : ℝ)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {n : ℕ} (hn1 : 1 ≤ n) :
    let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
    ContinuousOn (fun x : ℝ =>
      ∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ)) (Set.Ioi 0) := by
  intro s_fn x hx
  have hx_pos : 0 < x := hx
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)
  -- Express `(x : ℂ) ^ (s_fn τ) = exp (log (max (x / 2) y) * s_fn τ)` on `Ioi (x / 2)`.
  set a : ℝ := x / 2
  have ha_pos : 0 < a := half_pos hx_pos
  let G : ℝ → ℝ → ℂ := fun y τ =>
    φ τ * (n : ℂ) ^ (-(s_fn τ)) * Complex.exp ((Real.log (max a y) : ℂ) * s_fn τ)
  have hG_cont : Continuous (Function.uncurry G) := by
    have hmax_ne : ∀ p : ℝ × ℝ, max a p.1 ≠ 0 := fun p =>
      (lt_of_lt_of_le ha_pos (le_max_left a p.1)).ne'
    have hlog_c : Continuous (fun p : ℝ × ℝ => (Real.log (max a p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.max continuous_fst).log hmax_ne)
    have hn_c : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (-(s_fn p.2))) :=
      continuous_nat_cpow_of_pos hn1 (hs_cont.neg.comp continuous_snd)
    exact ((hφ.comp continuous_snd).mul hn_c).mul
      (Complex.continuous_exp.comp (hlog_c.mul (hs_cont.comp continuous_snd)))
  have hint_G_cont : Continuous (fun y : ℝ => ∫ τ in t₁..t₂, G y τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG_cont t₁ t₂
  have hev : (fun y : ℝ => ∫ τ in t₁..t₂, G y τ) =ᶠ[𝓝 x]
      fun y : ℝ => ∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (y : ℂ) ^ (s_fn τ) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show a < x by dsimp only [a]; linarith)] with y hy
    have hy_pos : 0 < y := lt_trans ha_pos hy
    have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    refine intervalIntegral.integral_congr fun τ _ => ?_
    dsimp only [G]
    rw [max_eq_right hy.le, Complex.cpow_def_of_ne_zero hyc_ne, Complex.ofReal_log hy_pos.le]
  exact (hint_G_cont.continuousAt.congr hev).continuousWithinAt

private lemma ratioMellinKernel_eq_indicator_sum_on_Ioc {R : ℕ} (hR : 2 ≤ R) (σ t₁ t₂ : ℝ)
    (ω_fn : ℝ → ℝ) (φ : ℝ → ℂ) {B x : ℝ} (hx0 : 0 < x) (hxB : x ≤ B) :
    let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
    let ψ_mode : ℕ → ℝ → ℂ := fun n y =>
      ∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (y : ℂ) ^ (s_fn τ)
    ratioMellinKernel R σ t₁ t₂ ω_fn φ x =
      (∑ n ∈ Finset.Icc 2 ⌊(R : ℝ) * B⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator (ψ_mode n) x) -
      (Set.Ioi (1 : ℝ)).indicator
        (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ)) x := by
  intro s_fn ψ_mode
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold ratioMellinKernel
  rw [if_neg (not_le.mpr hx0)]
  dsimp only
  have h_sum_part :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ_mode n x) =
        ∑ n ∈ Finset.Icc 2 ⌊(R : ℝ) * B⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator (ψ_mode n) x := by
    have hfl_mono : ⌊(R : ℝ) * x⌋₊ ≤ ⌊(R : ℝ) * B⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hxB hR_pos.le)
    have hlhs :
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ_mode n x) =
          ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊).filter (fun n : ℕ => 2 ≤ n),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ_mode n x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hn_lt2 : n < 2 := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨hn, not_lt.mp hge⟩)
      have hn1 : n = 1 := by have := (Finset.mem_Ioc.mp hn).1; omega
      subst hn1; simp [ArithmeticFunction.vonMangoldt_apply_one]
    have hrhs :
        (∑ n ∈ Finset.Icc 2 ⌊(R : ℝ) * B⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator (ψ_mode n) x) =
          ∑ n ∈ (Finset.Icc 2 ⌊(R : ℝ) * B⌋₊).filter
              (fun n : ℕ => x ∈ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ_mode n x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hmem : x ∈ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)
      · rw [Set.indicator_of_mem hmem, if_pos hmem]
      · rw [Set.indicator_of_notMem hmem, if_neg hmem, mul_zero]
    rw [hlhs, hrhs]
    have hset_eq :
        (Finset.Ioc ⌊x⌋₊ ⌊(R : ℝ) * x⌋₊).filter (fun n : ℕ => 2 ≤ n) =
          (Finset.Icc 2 ⌊(R : ℝ) * B⌋₊).filter
            (fun n : ℕ => x ∈ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨⟨hgt_fl, hle_fl⟩, hn2⟩
        have hx_lt_n : x < (n : ℝ) := (Nat.floor_lt hx0.le).mp hgt_fl
        have hn_le_Rx : (n : ℝ) ≤ (R : ℝ) * x := (Nat.le_floor_iff (by positivity)).mp hle_fl
        exact ⟨⟨hn2, hle_fl.trans hfl_mono⟩, ⟨(div_le_iff₀' hR_pos).mpr hn_le_Rx, hx_lt_n⟩⟩
      · rintro ⟨⟨hn2, _⟩, ⟨hdiv_le, hx_lt_n⟩⟩
        have hgt_fl : ⌊x⌋₊ < n := (Nat.floor_lt hx0.le).mpr hx_lt_n
        have hle_fl : n ≤ ⌊(R : ℝ) * x⌋₊ :=
          (Nat.le_floor_iff (by positivity)).mpr ((div_le_iff₀' hR_pos).mp hdiv_le)
        exact ⟨⟨hgt_fl, hle_fl⟩, hn2⟩
    rw [hset_eq]
  have h_ind_part :
      (if 1 < x then weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (x : ℂ) else 0) =
        (Set.Ioi (1 : ℝ)).indicator
          (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ)) x := by
    by_cases hx1 : 1 < x
    · rw [if_pos hx1, Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from hx1)]
    · rw [if_neg hx1, Set.indicator_of_notMem (show x ∉ Set.Ioi (1 : ℝ) from hx1)]
  dsimp only [ψ_mode, s_fn] at h_sum_part
  rw [h_sum_part, h_ind_part]

private lemma locallyIntegrableOn_ratioMellinKernel {R : ℕ} (hR : 2 ≤ R) (σ t₁ t₂ : ℝ)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    LocallyIntegrableOn (ratioMellinKernel R σ t₁ t₂ ω_fn φ) (Set.Ioi 0) := by
  intro x hx
  have hx_pos : 0 < x := hx
  set K : Set ℝ := Set.Icc (x / 2) (x + 1)
  have ha_pos : 0 < x / 2 := half_pos hx_pos
  have hK_sub : K ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha_pos hy.1
  have hK_mem : K ∈ 𝓝[Set.Ioi 0] x :=
    Filter.mem_of_superset
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : x / 2 < x) (lt_add_one x)))
      Set.Ioo_subset_Icc_self
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  let ψ_mode : ℕ → ℝ → ℂ := fun n y =>
    ∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (y : ℂ) ^ (s_fn τ)
  have hsum_int : IntegrableOn
      (fun y : ℝ => ∑ n ∈ Finset.Icc 2 ⌊(R : ℝ) * (x + 1)⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator (ψ_mode n) y) K := by
    refine integrable_finsetSum _ fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) (Finset.mem_Icc.mp hn).1
    have hcont_K : ContinuousOn (ψ_mode n) K :=
      (continuousOn_psi_mode_r σ t₁ t₂ hω hφ hn1).mono hK_sub
    exact ((hcont_K.integrableOn_compact isCompact_Icc).indicator measurableSet_Ico).const_mul _
  have hlin_int : IntegrableOn
      ((Set.Ioi (1 : ℝ)).indicator
        (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ))) K :=
    (((continuous_const.mul Complex.continuous_ofReal).continuousOn.integrableOn_compact
      isCompact_Icc).indicator measurableSet_Ioi)
  refine ⟨K, hK_mem, (hsum_int.sub hlin_int).congr_fun (fun y hy => ?_) measurableSet_Icc⟩
  exact (ratioMellinKernel_eq_indicator_sum_on_Ioc hR σ t₁ t₂ ω_fn φ (hK_sub hy) hy.2).symm

private lemma ratioMellinKernel_isBigO_atTop {R : ℕ} (hR : 2 ≤ R)
    {σ t₁ t₂ Ω α K_d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (hΩ_nn : 0 ≤ Ω)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) (hω_bd : ∀ τ ∈ Set.Icc t₁ t₂, |ω_fn τ| ≤ Ω)
    {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hKd : 0 < K_d)
    (hmode : ∀ X : ℕ, 2 ≤ X →
      (∫ τ in t₁..t₂,
        ‖ratioVonMangoldtMode R (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I) X -
          ratioSmoothMode R (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α)) :
    ratioMellinKernel R σ t₁ t₂ ω_fn φ =O[atTop] (fun x : ℝ => x ^ (1 - α)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)
  obtain ⟨M_φ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  set B_φ : ℝ := max M_φ 1
  have hBφ_pos : 0 < B_φ := lt_of_lt_of_le zero_lt_one (le_max_right M_φ 1)
  have hφ_le : ∀ τ ∈ Set.Icc t₁ t₂, ‖φ τ‖ ≤ B_φ := fun τ hτ =>
    (hMφ τ hτ).trans (le_max_left M_φ 1)
  -- Bound `log (2 R x) ≤ (2 R / (1 - α)) x^{1 - α}` for `x ≥ 2`.
  set C_top : ℝ := 2 * B_φ * (K_d + (t₂ - t₁) * ((R : ℝ) + 1) * (2 * (R : ℝ) / (1 - α) + 2))
  refine Asymptotics.IsBigO.of_bound C_top ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_two hx2
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx2
  set X : ℕ := ⌊x⌋₊
  have hX2 : 2 ≤ X := Nat.le_floor hx2
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_X1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_le_2X : x ≤ 2 * (X : ℝ) := by
    have : (2 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX2
    linarith
  -- Express `ratioMellinKernel` at `x > 1` as a single `τ`-integral.
  have hkern_int :
      ratioMellinKernel R σ t₁ t₂ ω_fn φ x =
        ∫ τ in t₁..t₂,
          φ τ * (x : ℂ) ^ (s_fn τ) *
            ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
              ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ)) := by
    unfold ratioMellinKernel
    rw [if_neg (not_le.mpr hx_pos), if_pos hx1]
    have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hΦ_cont : Continuous (ratioMellinSymbol R) :=
      (differentiable_ratioMellinSymbol hR).1.continuous
    have hxs_cont : Continuous (fun τ : ℝ => (x : ℂ) ^ (s_fn τ)) := by
      have hfn : (fun τ : ℝ => (x : ℂ) ^ (s_fn τ)) =
          fun τ : ℝ => Complex.exp (Complex.log (x : ℂ) * s_fn τ) := by
        ext τ; exact Complex.cpow_def_of_ne_zero hxc_ne _
      rw [hfn]; exact Complex.continuous_exp.comp (continuous_const.mul hs_cont)
    have hterm_int : ∀ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
        IntervalIntegrable
          (fun τ : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))) volume t₁ t₂ := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact (continuous_const.mul
        ((hφ.mul (continuous_nat_cpow_of_pos hn1 hs_cont.neg)).mul hxs_cont)).intervalIntegrable t₁ t₂
    have h1 : (∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))) =
        ∫ τ in t₁..t₂, ∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ)) := by
      have hpull : ∀ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ)) =
          ∫ τ in t₁..t₂, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ)) :=
        fun n _ => (intervalIntegral.integral_const_mul _ _).symm
      rw [Finset.sum_congr rfl hpull, ← intervalIntegral.integral_finsetSum hterm_int]
    have h2 : weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (x : ℂ) =
        ∫ τ in t₁..t₂, φ τ * (x : ℂ) ^ (s_fn τ) *
          (ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ)) := by
      unfold weightedRatioSymbol
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      have hcp : (x : ℂ) ^ (s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) = (x : ℂ) := by
        rw [← Complex.cpow_add _ _ hxc_ne, show s_fn τ + (1 - s_fn τ) = 1 by ring, Complex.cpow_one]
      calc φ τ * ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ)
          = φ τ * ratioMellinSymbol R (1 - s_fn τ) *
              ((x : ℂ) ^ (s_fn τ) * (x : ℂ) ^ (1 - s_fn τ)) := by rw [hcp]
        _ = φ τ * (x : ℂ) ^ (s_fn τ) *
              (ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ)) := by ring
    have hint1 : IntervalIntegrable
        (fun τ : ℝ => ∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))) volume t₁ t₂ := by
      have hc : Continuous (fun τ : ℝ => ∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))) :=
        continuous_finsetSum _ fun n hn =>
          continuous_const.mul
            ((hφ.mul (continuous_nat_cpow_of_pos (by have := (Finset.mem_Ioc.mp hn).1; omega)
              hs_cont.neg)).mul hxs_cont)
      exact hc.intervalIntegrable t₁ t₂
    have hint2 : IntervalIntegrable
        (fun τ : ℝ => φ τ * (x : ℂ) ^ (s_fn τ) *
          (ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ))) volume t₁ t₂ := by
      have hx1s_cont : Continuous (fun τ : ℝ => (x : ℂ) ^ (1 - s_fn τ)) := by
        have hfn : (fun τ : ℝ => (x : ℂ) ^ (1 - s_fn τ)) =
            fun τ : ℝ => Complex.exp (Complex.log (x : ℂ) * (1 - s_fn τ)) := by
          ext τ; exact Complex.cpow_def_of_ne_zero hxc_ne _
        rw [hfn]; exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub hs_cont))
      exact ((hφ.mul hxs_cont).mul
        ((hΦ_cont.comp (continuous_const.sub hs_cont)).mul hx1s_cont)).intervalIntegrable t₁ t₂
    dsimp only [X] at h1 ⊢
    rw [h1, h2, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Bound the pointwise difference inside the `τ`-integral.
  have hRX_le : R * X ≤ ⌊(R : ℝ) * x⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr
      (by push_cast; exact mul_le_mul_of_nonneg_left hX_le_x hR_pos.le)
  have hfl_lt_RX : ⌊(R : ℝ) * x⌋₊ < R * X + R := by
    have hlt : (R : ℝ) * x < ((R * X + R : ℕ) : ℝ) := by
      push_cast; nlinarith only [hx_lt_X1, hR_pos]
    exact (Nat.floor_lt (by positivity)).mpr hlt
  have hR2_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h2Rx_pos : 0 < 2 * (R : ℝ) * x := by positivity
  have h2Rx_ge1 : (1 : ℝ) ≤ 2 * (R : ℝ) * x := by nlinarith only [hR2_real, hx2]
  have hlog_bd : Real.log (2 * (R : ℝ) * x) ≤ (2 * (R : ℝ) / (1 - α)) * x ^ (1 - α) := by
    have hp : 0 < 1 - α := by linarith
    have hexp := Real.add_one_le_exp ((1 - α) * Real.log (2 * (R : ℝ) * x))
    rw [mul_comm (1 - α), ← Real.rpow_def_of_pos h2Rx_pos] at hexp
    have h1 : Real.log (2 * (R : ℝ) * x) ≤ (1 / (1 - α)) * (2 * (R : ℝ) * x) ^ (1 - α) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hp]; linarith
    have h2 : (2 * (R : ℝ) * x) ^ (1 - α) ≤ (2 * (R : ℝ)) * x ^ (1 - α) := by
      rw [Real.mul_rpow (by positivity) hx_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _)
    calc Real.log (2 * (R : ℝ) * x)
        ≤ (1 / (1 - α)) * ((2 * (R : ℝ)) * x ^ (1 - α)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (2 * (R : ℝ) / (1 - α)) * x ^ (1 - α) := by ring
  have hpt_tau : ∀ τ ∈ Set.Icc t₁ t₂,
      ‖φ τ * (x : ℂ) ^ (s_fn τ) *
          ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
            ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ))‖ ≤
        2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
            (X : ℝ) ^ (2 * σ) +
          2 * B_φ * ((R : ℝ) + 1) * (2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α) := by
    intro τ hτ
    have hs_re : (s_fn τ).re = 2 * σ := by simp [s_fn]
    have h1s_ne : 1 - s_fn τ ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.one_re, hs_re, Complex.zero_re] at this; linarith
    have hxs_norm : ‖(x : ℂ) ^ (s_fn τ)‖ = x ^ (2 * σ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
    have hx_over_X : x ^ (2 * σ) ≤ 2 * (X : ℝ) ^ (2 * σ) := by
      calc x ^ (2 * σ) ≤ (2 * (X : ℝ)) ^ (2 * σ) :=
            Real.rpow_le_rpow hx_pos.le hx_le_2X (by positivity)
        _ = (2 : ℝ) ^ (2 * σ) * (X : ℝ) ^ (2 * σ) := Real.mul_rpow zero_le_two hX_pos.le
        _ ≤ 2 * (X : ℝ) ^ (2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hX_pos.le _)
    -- Difference between `Ioc X ⌊R x⌋₊` and `Ico X (R * X)`.
    have hRX_gt_X : X < R * X := by
      have : 1 * X < R * X := Nat.mul_lt_mul_of_pos_right (by omega : 1 < R) hX1
      simpa using this
    have hico_eq : Finset.Ico X (R * X) = insert X (Finset.Ioc X (R * X - 1)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hioc_eq : Finset.Ioc X ⌊(R : ℝ) * x⌋₊ =
        Finset.Ioc X (R * X - 1) ∪ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊ := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_u : Disjoint (Finset.Ioc X (R * X - 1)) (Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊) := by
      rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Ioc] at a; rw [Finset.mem_Icc] at b; omega
    have hvm_diff :
        (∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ratioVonMangoldtMode R (s_fn τ) X =
        (∑ n ∈ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ((ArithmeticFunction.vonMangoldt X : ℝ) : ℂ) * (X : ℂ) ^ (-(s_fn τ)) := by
      unfold ratioVonMangoldtMode
      rw [hioc_eq, Finset.sum_union hdisj_u, hico_eq, Finset.sum_insert (by simp)]
      ring
    have hterm_bd : ∀ n : ℕ, X ≤ n → (n : ℝ) ≤ 2 * (R : ℝ) * x →
        ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))‖ ≤
          Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) := by
      intro n hnX hn_hi
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hX1 hnX)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.neg_re, hs_re]
      exact mul_le_mul
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_hi))
        (Real.rpow_le_rpow_of_nonpos hX_pos (Nat.cast_le.mpr hnX) (by linarith))
        (Real.rpow_nonneg hn_pos.le _) (Real.log_nonneg h2Rx_ge1)
    have hvm_diff_norm :
        ‖(∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ratioVonMangoldtMode R (s_fn τ) X‖ ≤
        ((R : ℝ) + 1) * Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) := by
      rw [hvm_diff]
      have h1 : ‖∑ n ∈ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))‖ ≤
          (R : ℝ) * (Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ))) := by
        have hcard : ((Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊).card : ℝ) ≤ (R : ℝ) := by
          have hc : (Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊).card ≤ R := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hc
        calc ‖∑ n ∈ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊,
                ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))‖
            ≤ ∑ _n ∈ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊,
                (Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
              obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
              refine hterm_bd n (le_trans (Nat.le_mul_of_pos_left X (by omega)) hlo) ?_
              have hfl_le : (⌊(R : ℝ) * x⌋₊ : ℝ) ≤ (R : ℝ) * x := Nat.floor_le (by positivity)
              have hnhi : (n : ℝ) ≤ (⌊(R : ℝ) * x⌋₊ : ℝ) := Nat.cast_le.mpr hhi
              nlinarith only [hfl_le, hnhi, hR_pos, hx_pos]
          _ = ((Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊).card : ℝ) *
                (Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (R : ℝ) * (Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ))) :=
              mul_le_mul_of_nonneg_right hcard
                (mul_nonneg (Real.log_nonneg h2Rx_ge1) (Real.rpow_nonneg hX_pos.le _))
      have h2 : ‖((ArithmeticFunction.vonMangoldt X : ℝ) : ℂ) * (X : ℂ) ^ (-(s_fn τ))‖ ≤
          Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) :=
        hterm_bd X le_rfl (by nlinarith only [hR2_real, hX_le_x, hx_pos])
      have htri := norm_sub_le
        (∑ n ∈ Finset.Icc (R * X) ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ)))
        (((ArithmeticFunction.vonMangoldt X : ℝ) : ℂ) * (X : ℂ) ^ (-(s_fn τ)))
      linarith [htri, h1, h2,
        show (R : ℝ) * (Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ))) +
            Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) =
          ((R : ℝ) + 1) * Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) by ring]
    -- Smooth difference `Φ_R(1 - s) x^{1 - s} - ratioSmoothMode R s X`.
    have hsm_diff_norm :
        ‖ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) -
            ratioSmoothMode R (s_fn τ) X‖ ≤
          ((R : ℝ) + 1) * (X : ℝ) ^ (-(2 * σ)) := by
      have hsym_ne := (differentiable_ratioMellinSymbol hR).2.2 h1s_ne
      unfold ratioSmoothMode
      rw [hsym_ne]
      have hsub_sm :
          ((R : ℂ) ^ (1 - s_fn τ) - 1) / (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) -
              ((R : ℂ) ^ (1 - s_fn τ) - 1) * (X : ℂ) ^ (1 - s_fn τ) / (1 - s_fn τ) =
            ((R : ℂ) ^ (1 - s_fn τ) - 1) *
              (((x : ℂ) ^ (1 - s_fn τ) - (X : ℂ) ^ (1 - s_fn τ)) / (1 - s_fn τ)) := by
        field_simp [h1s_ne]; try ring
      rw [hsub_sm, norm_mul]
      have hR_pow_bd : ‖(R : ℂ) ^ (1 - s_fn τ) - 1‖ ≤ (R : ℝ) + 1 := by
        have ht_r := norm_sub_le ((R : ℂ) ^ (1 - s_fn τ)) 1
        have hnormR : ‖(R : ℂ) ^ (1 - s_fn τ)‖ = (R : ℝ) ^ (1 - 2 * σ) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hR_pos,
            Complex.sub_re, Complex.one_re, hs_re]
        rw [hnormR, norm_one] at ht_r
        have hle_R : (R : ℝ) ^ (1 - 2 * σ) ≤ (R : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ R))
            (by linarith)).trans_eq (Real.rpow_one _)
        linarith
      have hftc_sm :
          ‖((x : ℂ) ^ (1 - s_fn τ) - (X : ℂ) ^ (1 - s_fn τ)) / (1 - s_fn τ)‖ ≤
            (X : ℝ) ^ (-(2 * σ)) := by
        have hint_v : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-(s_fn τ))) volume (X : ℝ) x :=
          (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun u hu =>
            Or.inl (by simp; linarith [hX_pos, hu.1])).intervalIntegrable_of_Icc hX_le_x
        have hd_v : ∀ u ∈ Set.uIcc (X : ℝ) x,
            HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s_fn τ) / (1 - s_fn τ))
              ((u : ℂ) ^ (-(s_fn τ))) u := by
          intro u hu; rw [Set.uIcc_of_le hX_le_x] at hu
          exact ((hasDerivAt_ofReal_cpow_pos_r (c := 1 - s_fn τ)
            (lt_of_lt_of_le hX_pos hu.1)).div_const (1 - s_fn τ)).congr_deriv
            (by rw [show (1 : ℂ) - s_fn τ - 1 = -(s_fn τ) by ring, mul_div_cancel_left₀ _ h1s_ne])
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
        rw [Complex.ofReal_natCast, ← sub_div] at hftc
        rw [← hftc]
        have hm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (X : ℝ)) (b := x) (C := (X : ℝ) ^ (-(2 * σ)))
          (f := fun u : ℝ => (u : ℂ) ^ (-(s_fn τ))) fun u hu => by
            rw [Set.uIoc_of_le hX_le_x] at hu
            have hu0 : 0 < u := lt_of_lt_of_le hX_pos hu.1.le
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, hs_re]
            exact Real.rpow_le_rpow_of_nonpos hX_pos hu.1.le (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr hX_le_x)] at hm
        calc ‖∫ u in (X : ℝ)..x, (u : ℂ) ^ (-(s_fn τ))‖
            ≤ (X : ℝ) ^ (-(2 * σ)) * (x - (X : ℝ)) := hm
          _ ≤ (X : ℝ) ^ (-(2 * σ)) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) ^ (-(2 * σ)) := mul_one _
      exact mul_le_mul hR_pow_bd hftc_sm (norm_nonneg _) (by positivity)
    -- Combine the three pieces and multiply by `‖φ τ‖ * x^{2σ} ≤ 2 B_φ X^{2σ}`.
    have hsplit3 :
        (∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) =
        (ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X) +
          ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
            ratioVonMangoldtMode R (s_fn τ) X) -
          (ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) -
            ratioSmoothMode R (s_fn τ) X) := by ring
    have htri1 := norm_sub_le
      ((ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X) +
        ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ratioVonMangoldtMode R (s_fn τ) X))
      (ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ) - ratioSmoothMode R (s_fn τ) X)
    have htri2 := norm_add_le
      (ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X)
      ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
        ratioVonMangoldtMode R (s_fn τ) X)
    rw [← hsplit3] at htri1
    rw [norm_mul, norm_mul, hxs_norm]
    have hpref_le : ‖φ τ‖ * x ^ (2 * σ) ≤ 2 * B_φ * (X : ℝ) ^ (2 * σ) := by
      calc ‖φ τ‖ * x ^ (2 * σ)
          ≤ B_φ * (2 * (X : ℝ) ^ (2 * σ)) :=
            mul_le_mul (hφ_le τ hτ) hx_over_X (Real.rpow_nonneg hx_pos.le _) hBφ_pos.le
        _ = 2 * B_φ * (X : ℝ) ^ (2 * σ) := by ring
    have hX_cancel : (X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ)) = 1 := by
      rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
    have h1_le_pow : (1 : ℝ) ≤ x ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
    calc ‖φ τ‖ * x ^ (2 * σ) *
          ‖(∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
            ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ)‖
        ≤ (2 * B_φ * (X : ℝ) ^ (2 * σ)) *
            (‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ +
              ((R : ℝ) + 1) * (Real.log (2 * (R : ℝ) * x) + 1) * (X : ℝ) ^ (-(2 * σ))) := by
          refine mul_le_mul hpref_le ?_ (norm_nonneg _) (by positivity)
          linarith [htri1, htri2, hvm_diff_norm, hsm_diff_norm,
            show ((R : ℝ) + 1) * Real.log (2 * (R : ℝ) * x) * (X : ℝ) ^ (-(2 * σ)) +
                ((R : ℝ) + 1) * (X : ℝ) ^ (-(2 * σ)) =
              ((R : ℝ) + 1) * (Real.log (2 * (R : ℝ) * x) + 1) * (X : ℝ) ^ (-(2 * σ)) by ring]
      _ = 2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
              (X : ℝ) ^ (2 * σ) +
            2 * B_φ * ((R : ℝ) + 1) * (Real.log (2 * (R : ℝ) * x) + 1) *
              ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-(2 * σ))) := by ring
      _ = 2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
              (X : ℝ) ^ (2 * σ) +
            2 * B_φ * ((R : ℝ) + 1) * (Real.log (2 * (R : ℝ) * x) + 1) := by
          rw [hX_cancel, mul_one]
      _ ≤ 2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
              (X : ℝ) ^ (2 * σ) +
            2 * B_φ * ((R : ℝ) + 1) * ((2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α)) := by
          have hextra : Real.log (2 * (R : ℝ) * x) + 1 ≤ (2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α) := by
            linarith only [hlog_bd, h1_le_pow,
              show ((2 * (R : ℝ) / (1 - α)) + 2) * x ^ (1 - α) =
                (2 * (R : ℝ) / (1 - α)) * x ^ (1 - α) + 2 * x ^ (1 - α) by ring]
          have hcoef_nn : 0 ≤ 2 * B_φ * ((R : ℝ) + 1) := by positivity
          have hm_ex := mul_le_mul_of_nonneg_left hextra hcoef_nn
          linarith only [hm_ex]
      _ = 2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
              (X : ℝ) ^ (2 * σ) +
            2 * B_φ * ((R : ℝ) + 1) * (2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α) := by ring
  -- Integrate `hpt_tau` over `τ ∈ [t₁, t₂]`.
  rw [hkern_int, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hcont_integrand : Continuous (fun τ : ℝ =>
      ‖φ τ * (x : ℂ) ^ (s_fn τ) *
        ((∑ n ∈ Finset.Ioc X ⌊(R : ℝ) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(s_fn τ))) -
          ratioMellinSymbol R (1 - s_fn τ) * (x : ℂ) ^ (1 - s_fn τ))‖) := by
    have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hΦ_cont : Continuous (ratioMellinSymbol R) :=
      (differentiable_ratioMellinSymbol hR).1.continuous
    have hxs_c : Continuous (fun τ : ℝ => (x : ℂ) ^ (s_fn τ)) := by
      have hf : (fun τ : ℝ => (x : ℂ) ^ (s_fn τ)) =
          fun τ : ℝ => Complex.exp (Complex.log (x : ℂ) * s_fn τ) := by
        ext τ; exact Complex.cpow_def_of_ne_zero hxc_ne _
      rw [hf]; exact Complex.continuous_exp.comp (continuous_const.mul hs_cont)
    have hx1s_c : Continuous (fun τ : ℝ => (x : ℂ) ^ (1 - s_fn τ)) := by
      have hf : (fun τ : ℝ => (x : ℂ) ^ (1 - s_fn τ)) =
          fun τ : ℝ => Complex.exp (Complex.log (x : ℂ) * (1 - s_fn τ)) := by
        ext τ; exact Complex.cpow_def_of_ne_zero hxc_ne _
      rw [hf]; exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub hs_cont))
    refine ((hφ.mul hxs_c).mul ((continuous_finsetSum _ fun n hn =>
      continuous_const.mul (continuous_nat_cpow_of_pos (by have := (Finset.mem_Ioc.mp hn).1; omega)
        hs_cont.neg)).sub
      ((hΦ_cont.comp (continuous_const.sub hs_cont)).mul hx1s_c))).norm
  have hcont_mode : Continuous (fun τ : ℝ =>
      ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖) := by
    have h1 : Continuous (fun τ : ℝ => ratioVonMangoldtMode R (s_fn τ) X) :=
      continuous_finsetSum _ fun n hn =>
        continuous_const.mul (continuous_nat_cpow_of_pos (le_trans hX1 (Finset.mem_Ico.mp hn).1) hs_cont.neg)
    have h1s_ne : ∀ τ : ℝ, 1 - s_fn τ ≠ 0 := fun τ h0 => by
      have hr := congrArg Complex.re h0; simp [s_fn] at hr; linarith
    have h2 : Continuous (fun τ : ℝ => ratioSmoothMode R (s_fn τ) X) := by
      unfold ratioSmoothMode
      exact (((continuous_nat_cpow_of_pos (by omega : 1 ≤ R) (continuous_const.sub hs_cont)).sub
        continuous_const).mul
        (continuous_nat_cpow_of_pos hX1 (continuous_const.sub hs_cont))).div
        (continuous_const.sub hs_cont) h1s_ne
    exact (h1.sub h2).norm
  have hmaj_int : IntervalIntegrable
      (fun τ : ℝ =>
        (2 * B_φ * (X : ℝ) ^ (2 * σ)) *
            ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ +
          2 * B_φ * ((R : ℝ) + 1) * (2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α))
      volume t₁ t₂ :=
    ((hcont_mode.const_mul (2 * B_φ * (X : ℝ) ^ (2 * σ))).intervalIntegrable t₁ t₂).add
      intervalIntegrable_const
  have hm := (intervalIntegral.norm_integral_le_integral_norm ht.le).trans
    (intervalIntegral.integral_mono_on (μ := volume) ht.le
      (hcont_integrand.intervalIntegrable t₁ t₂) hmaj_int
      (fun τ hτ => by
        have h := hpt_tau τ hτ
        linarith [h,
          show 2 * B_φ * ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ *
              (X : ℝ) ^ (2 * σ) =
            (2 * B_φ * (X : ℝ) ^ (2 * σ)) *
              ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖ by ring]))
  rw [intervalIntegral.integral_add
      ((hcont_mode.const_mul (2 * B_φ * (X : ℝ) ^ (2 * σ))).intervalIntegrable t₁ t₂)
      (intervalIntegrable_const (c := 2 * B_φ * ((R : ℝ) + 1) * (2 * (R : ℝ) / (1 - α) + 2) * x ^ (1 - α))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hm
  have hX_mode_pow :
      (X : ℝ) ^ (2 * σ) * (∫ τ in t₁..t₂,
          ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖) ≤
        K_d * x ^ (1 - α) := by
    calc (X : ℝ) ^ (2 * σ) * (∫ τ in t₁..t₂,
            ‖ratioVonMangoldtMode R (s_fn τ) X - ratioSmoothMode R (s_fn τ) X‖)
        ≤ (X : ℝ) ^ (2 * σ) * (K_d * (X : ℝ) ^ (1 - 2 * σ - α)) :=
          mul_le_mul_of_nonneg_left (hmode X hX2) (Real.rpow_nonneg hX_pos.le _)
      _ = K_d * ((X : ℝ) ^ (2 * σ) * (X : ℝ) ^ (1 - 2 * σ - α)) := by ring
      _ = K_d * (X : ℝ) ^ (1 - α) := by
          rw [← Real.rpow_add hX_pos]; congr 2; ring
      _ ≤ K_d * x ^ (1 - α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX_pos.le hX_le_x (by linarith)) hKd.le
  have _ := hΩ_nn; have _ := hω_bd; have _ := hdt_pos
  dsimp only [C_top]
  nlinarith only [hm, hX_mode_pow, hBφ_pos]

private lemma mellin_ratioMellinKernel_eq_on_gt_one {R : ℕ} (hR : 2 ≤ R)
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {z : ℂ} (hz1 : 1 < z.re)
    (hint_mellin : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-z - 1) • ratioMellinKernel R σ t₁ t₂ ω_fn φ x) (Set.Ioi 0)) :
    mellin (ratioMellinKernel R σ t₁ t₂ ω_fn φ) (-z) =
      weightedRatioSymbol R σ t₁ t₂ ω_fn φ z * (-deriv riemannZeta z / riemannZeta z) -
        weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 / (z - 1) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_ne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz1; exact lt_irrefl 1 hz1
  have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω).mul continuous_const)
  let ψ_mode : ℕ → ℝ → ℂ := fun n y =>
    ∫ τ in t₁..t₂, φ τ * (n : ℂ) ^ (-(s_fn τ)) * (y : ℂ) ^ (s_fn τ)
  let g_mellin : ℝ → ℂ := fun x => (x : ℂ) ^ (-z - 1) * ratioMellinKernel R σ t₁ t₂ ω_fn φ x
  -- Monotone exhaustion `(0, ∞) = ⋃ N : ℕ, Ioc 0 (N + 2)`.
  let S_N : ℕ → Set ℝ := fun m => Set.Ioc 0 ((m + 2 : ℕ) : ℝ)
  have hS_meas : ∀ m : ℕ, MeasurableSet (S_N m) := fun _ => measurableSet_Ioc
  have hS_mono : Monotone S_N := fun _ _ h => Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr (by omega))
  have hS_union : (⋃ m : ℕ, S_N m) = Set.Ioi (0 : ℝ) := by
    ext x; simp only [Set.mem_iUnion, S_N, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨_, hx0, _⟩ => hx0, fun hx0 => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge x
    exact ⟨m, hx0, hm.trans (by exact_mod_cast (by omega : m ≤ m + 2))⟩
  have hlim_lhs : Tendsto (fun m : ℕ => ∫ x in S_N m, g_mellin x) atTop
      (𝓝 (mellin (ratioMellinKernel R σ t₁ t₂ ω_fn φ) (-z))) := by
    rw [mellin]
    have hsm : (fun x : ℝ => (x : ℂ) ^ (-z - 1) • ratioMellinKernel R σ t₁ t₂ ω_fn φ x) = g_mellin := by
      ext x; simp [g_mellin]
    rw [hsm] at hint_mellin ⊢
    rw [← hS_union] at hint_mellin ⊢
    exact MeasureTheory.tendsto_setIntegral_of_monotone hS_meas hS_mono hint_mellin
  -- Single-`n` full interval integral `∫_{n / R}^n x^{-z - 1} ψ_mode n x dx = weightedRatioSymbol ... z * n^{-z}`.
  have hfull_n : ∀ n : ℕ, 2 ≤ n →
      (∫ x in Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ), (x : ℂ) ^ (-z - 1) * ψ_mode n x) =
        weightedRatioSymbol R σ t₁ t₂ ω_fn φ z * (n : ℂ) ^ (-z) := by
    intro n hn2
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnR_pos : 0 < (n : ℝ) / (R : ℝ) := div_pos hn_pos hR_pos
    have hnR_le : (n : ℝ) / (R : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ R))
    -- Convert `setIntegral` on `Ico (n/R) n` to `intervalIntegral` on `(n/R)..n`.
    have hset_eq :
        (∫ x in Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ), (x : ℂ) ^ (-z - 1) * ψ_mode n x) =
          ∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), (x : ℂ) ^ (-z - 1) * ψ_mode n x := by
      rw [intervalIntegral.integral_of_le hnR_le]
      exact MeasureTheory.integral_Ico_eq_integral_Ioc
    rw [hset_eq]
    -- Fubini swap on the compact rectangle `[n / R, n] × [t₁, t₂]`.
    let F_box : ℝ → ℝ → ℂ := fun x τ =>
      (x : ℂ) ^ (-z - 1) * (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))
    have hF_box_cont : ContinuousOn (Function.uncurry F_box)
        (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) ×ˢ Set.Icc t₁ t₂) := by
      have hx_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-z - 1))
          (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) ×ˢ Set.Icc t₁ t₂) := fun p hp =>
        (Complex.continuousAt_ofReal_cpow_const p.1 (-z - 1)
          (Or.inr (lt_of_lt_of_le hnR_pos hp.1.1).ne')).continuousWithinAt.comp
          continuous_fst.continuousWithinAt (fun _ h => h.1)
      have hxs_c : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s_fn p.2))
          (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) ×ˢ Set.Icc t₁ t₂) := by
        have hfn_eq : Set.EqOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s_fn p.2))
            (fun p : ℝ × ℝ => Complex.exp ((Real.log (max ((n : ℝ) / (R : ℝ)) p.1) : ℂ) * s_fn p.2))
            (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) ×ˢ Set.Icc t₁ t₂) := by
          rintro ⟨x, τ⟩ ⟨hx_m, _⟩
          dsimp only at hx_m ⊢
          have hx0 : 0 < x := lt_of_lt_of_le hnR_pos hx_m.1
          rw [max_eq_right hx_m.1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            Complex.ofReal_log hx0.le]
        have hc_exp : Continuous (fun p : ℝ × ℝ =>
            Complex.exp ((Real.log (max ((n : ℝ) / (R : ℝ)) p.1) : ℂ) * s_fn p.2)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              ((continuous_const.max continuous_fst).log fun p =>
                (lt_of_lt_of_le hnR_pos (le_max_left _ p.1)).ne')).mul
              (hs_cont.comp continuous_snd))
        exact hc_exp.continuousOn.congr hfn_eq
      have hn_c : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (-(s_fn p.2))) :=
        continuous_nat_cpow_of_pos hn1 (hs_cont.neg.comp continuous_snd)
      exact hx_c.mul (((hφ.comp continuous_snd).continuousOn.mul hn_c.continuousOn).mul hxs_c)
    have hpull_x :
        (∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), (x : ℂ) ^ (-z - 1) * ψ_mode n x) =
          ∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), ∫ τ in t₁..t₂, F_box x τ := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [ψ_mode, F_box]
      exact (intervalIntegral.integral_const_mul _ _).symm
    have hswap_box :
        (∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), ∫ τ in t₁..t₂, F_box x τ) =
          ∫ τ in t₁..t₂, ∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), F_box x τ := by
      simp only [intervalIntegral.integral_of_le hnR_le, intervalIntegral.integral_of_le ht.le]
      refine MeasureTheory.integral_integral_swap ?_
      rw [Measure.prod_restrict]
      exact (hF_box_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [hpull_x, hswap_box]
    -- Evaluate inner `x`-integral for each `τ`.
    have hinner_tau : ∀ τ : ℝ,
        (∫ x in ((n : ℝ) / (R : ℝ))..(n : ℝ), F_box x τ) =
          (φ τ * ratioMellinSymbol R (z - s_fn τ)) * (n : ℂ) ^ (-z) := by
      intro τ
      set w : ℂ := z - s_fn τ
      have hw_ne : w ≠ 0 := by
        intro h0; have hr := congrArg Complex.re h0
        simp [w, s_fn] at hr; linarith
      have hneg_w_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
      have hcongr_x : Set.EqOn (fun x : ℝ => F_box x τ)
          (fun x : ℝ => (φ τ * (n : ℂ) ^ (-(s_fn τ))) * (x : ℂ) ^ (-w - 1))
          (Set.uIcc ((n : ℝ) / (R : ℝ)) (n : ℝ)) := by
        intro x hx_m; rw [Set.uIcc_of_le hnR_le] at hx_m
        have hx0 : 0 < x := lt_of_lt_of_le hnR_pos hx_m.1
        have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        dsimp only [F_box, w]
        have hcp : (x : ℂ) ^ (-z - 1) * (x : ℂ) ^ (s_fn τ) = (x : ℂ) ^ (-(z - s_fn τ) - 1) := by
          rw [← Complex.cpow_add _ _ hxc_ne]; congr 1; ring
        calc (x : ℂ) ^ (-z - 1) * (φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))
            = (φ τ * (n : ℂ) ^ (-(s_fn τ))) * ((x : ℂ) ^ (-z - 1) * (x : ℂ) ^ (s_fn τ)) := by ring
          _ = (φ τ * (n : ℂ) ^ (-(s_fn τ))) * (x : ℂ) ^ (-(z - s_fn τ) - 1) := by rw [hcp]
      rw [intervalIntegral.integral_congr hcongr_x, intervalIntegral.integral_const_mul]
      have hint_xw : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-w - 1)) volume
          ((n : ℝ) / (R : ℝ)) (n : ℝ) :=
        (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun x hx =>
          Or.inl (by simp; linarith [hnR_pos, hx.1])).intervalIntegrable_of_Icc hnR_le
      have hd_xw : ∀ x ∈ Set.uIcc ((n : ℝ) / (R : ℝ)) (n : ℝ),
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-w) / (-w)) ((x : ℂ) ^ (-w - 1)) x := by
        intro x hx_m; rw [Set.uIcc_of_le hnR_le] at hx_m
        exact ((hasDerivAt_ofReal_cpow_pos_r (c := -w)
          (lt_of_lt_of_le hnR_pos hx_m.1)).div_const (-w)).congr_deriv
          (mul_div_cancel_left₀ _ hneg_w_ne)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_xw hint_xw,
        ofReal_div_cpow_r hn_pos hR_pos (-w)]
      simp only [Complex.ofReal_natCast]
      have hsym_w := (differentiable_ratioMellinSymbol hR).2.2 hw_ne
      have hR_inv : (R : ℂ) ^ (-w) = ((R : ℂ) ^ w)⁻¹ := Complex.cpow_neg (R : ℂ) w
      have hRw_ne : (R : ℂ) ^ w ≠ 0 := by
        intro h0; have hn := congrArg norm h0
        rw [norm_zero, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hR_pos] at hn
        exact (Real.rpow_pos_of_pos hR_pos _).ne' hn
      have hn_combine : (n : ℂ) ^ (-(s_fn τ)) * (n : ℂ) ^ (-w) = (n : ℂ) ^ (-z) := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega))]; congr 1
        dsimp only [w]; ring
      rw [hsym_w, hR_inv]
      have halg :
          (φ τ * (n : ℂ) ^ (-(s_fn τ))) *
              ((n : ℂ) ^ (-w) / (-w) - ((n : ℂ) ^ (-w) / ((R : ℂ) ^ w)⁻¹) / (-w)) =
            (φ τ * (((R : ℂ) ^ w - 1) / w)) * ((n : ℂ) ^ (-(s_fn τ)) * (n : ℂ) ^ (-w)) := by
        field_simp [hw_ne, hneg_w_ne, hRw_ne]; try ring
      rw [halg, hn_combine]
    rw [intervalIntegral.integral_congr fun τ _ => hinner_tau τ,
      intervalIntegral.integral_mul_const]
    rfl
  -- Bound the boundary clipped terms `N < n ≤ R * N` and take `m → ∞` (`N = m + 2`).
  obtain ⟨M_φ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  set B_φ : ℝ := max M_φ 1
  have hBφ_nn : 0 ≤ B_φ := le_trans zero_le_one (le_max_right M_φ 1)
  have hL_summable : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hz1
  have hL_norm_summable : Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by
    have hn := summable_norm_iff.mpr hL_summable
    refine hn.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
  -- Show `∫_{S_N m} g_mellin` tends to the target RHS.
  have hlim_rhs : Tendsto (fun m : ℕ => ∫ x in S_N m, g_mellin x) atTop
      (𝓝 (weightedRatioSymbol R σ t₁ t₂ ω_fn φ z * (-deriv riemannZeta z / riemannZeta z) -
        weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 / (z - 1))) := by
    -- Decompose `∫_{Ioc 0 N} g_mellin` for `N = m + 2` into `main_N + clip_N - smooth_N`.
    let main_seq (m : ℕ) : ℂ :=
      weightedRatioSymbol R σ t₁ t₂ ω_fn φ z *
        ∑ n ∈ Finset.range (m + 3),
          LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z n
    let smooth_seq (m : ℕ) : ℂ :=
      weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 *
        ((1 - (((m + 2 : ℕ) : ℝ) : ℂ) ^ (1 - z)) / (z - 1))
    let clip_seq (m : ℕ) : ℂ :=
      (∫ x in S_N m, g_mellin x) - (main_seq m - smooth_seq m)
    have hmain_lim : Tendsto main_seq atTop
        (𝓝 (weightedRatioSymbol R σ t₁ t₂ ω_fn φ z * (-deriv riemannZeta z / riemannZeta z))) := by
      have htsum := hL_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
      have hl : Tendsto main_seq atTop
          (𝓝 (weightedRatioSymbol R σ t₁ t₂ ω_fn φ z *
            LSeries (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z)) :=
        htsum.const_mul (weightedRatioSymbol R σ t₁ t₂ ω_fn φ z)
      rwa [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1] at hl
    have hsmooth_lim : Tendsto smooth_seq atTop
        (𝓝 (weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 / (z - 1))) := by
      have hpow0 : Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun m => ?_)
          ((tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re]
        dsimp only [Function.comp_apply]
        exact le_of_eq (by congr 1; ring)
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ)).sub hpow0).div_const (z - 1)).const_mul
        (weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1)
      simpa [smooth_seq, sub_zero, div_eq_mul_inv] using h1
    have hclip_lim : Tendsto clip_seq atTop (𝓝 0) := by
      set C_clip : ℝ := (t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1)
      have htail_zero : Tendsto (fun m : ℕ =>
          C_clip * ∑' k : ℕ,
            (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) := by
        have hrem : Tendsto (fun N : ℕ =>
            ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + N) : ℝ) * ((k + N : ℕ) : ℝ) ^ (-z.re))
            atTop (𝓝 0) := by
          have h1 := hL_norm_summable.hasSum.tendsto_sum_nat
          have h2 : ∀ N : ℕ,
              (∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + N) : ℝ) * ((k + N : ℕ) : ℝ) ^ (-z.re)) =
                (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) -
                  ∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re) :=
            fun N => by linarith [hL_norm_summable.sum_add_tsum_nat_add N]
          simp_rw [h2]
          have hsub := (tendsto_const_nhds
            (x := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re))).sub h1
          rwa [sub_self] at hsub
        simpa using (hrem.comp (tendsto_add_atTop_nat 3)).const_mul C_clip
      refine squeeze_zero_norm (fun m => ?_) htail_zero
      set N : ℕ := m + 2
      have hN2 : 2 ≤ N := by dsimp only [N]; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Evaluate `∫_{Ioc 0 N} g_mellin` using `ratioMellinKernel_eq_indicator_sum_on_Ioc`.
      have hfl_RN : ⌊(R : ℝ) * (N : ℝ)⌋₊ = R * N := by
        rw [← Nat.cast_mul]; exact Nat.floor_natCast (R * N)
      have hpt_N : Set.EqOn g_mellin
          (fun x : ℝ =>
            (∑ n ∈ Finset.Icc 2 (R * N),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator
                  (fun y => (y : ℂ) ^ (-z - 1) * ψ_mode n y) x) -
            (Set.Ioi (1 : ℝ)).indicator
              (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ) ^ (-z)) x)
          (Set.Ioc 0 (N : ℝ)) := by
        intro x hx_m
        dsimp only [g_mellin]
        rw [ratioMellinKernel_eq_indicator_sum_on_Ioc hR σ t₁ t₂ ω_fn φ hx_m.1 hx_m.2, hfl_RN,
          mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hm_n : x ∈ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)
          · rw [Set.indicator_of_mem hm_n, Set.indicator_of_mem hm_n]; ring
          · rw [Set.indicator_of_notMem hm_n, Set.indicator_of_notMem hm_n]; ring
        · by_cases hx1 : x ∈ Set.Ioi (1 : ℝ)
          · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx1]
            have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_m.1.ne'
            have hcp : (x : ℂ) ^ (-z - 1) * (x : ℂ) = (x : ℂ) ^ (-z) := by
              calc (x : ℂ) ^ (-z - 1) * (x : ℂ)
                  = (x : ℂ) ^ (-z - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
                _ = (x : ℂ) ^ ((-z - 1) + 1) := (Complex.cpow_add _ _ hxc_ne).symm
                _ = (x : ℂ) ^ (-z) := by congr 1; ring
            calc (x : ℂ) ^ (-z - 1) * (weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (x : ℂ))
                = weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * ((x : ℂ) ^ (-z - 1) * (x : ℂ)) := by ring
              _ = weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (x : ℂ) ^ (-z) := by rw [hcp]
          · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx1, mul_zero]
      have hterm_ioc_int : ∀ n ∈ Finset.Icc 2 (R * N),
          IntegrableOn
            (fun x : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator
                (fun y => (y : ℂ) ^ (-z - 1) * ψ_mode n y) x)
            (Set.Ioc 0 (N : ℝ)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnR_pos : 0 < (n : ℝ) / (R : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hR_pos
        have hsub_K : Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ) ⊆ Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) :=
          Set.Ico_subset_Icc_self
        have hc_K : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (-z - 1) * ψ_mode n y)
            (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ)) := by
          refine (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun y hy =>
            Or.inl (by simp; linarith [hnR_pos, hy.1])).mul ?_
          exact (continuousOn_psi_mode_r σ t₁ t₂ hω hφ (by omega)).mono fun y hy =>
            lt_of_lt_of_le hnR_pos hy.1
        have hint_all : IntegrableOn
            ((Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)).indicator
              (fun y : ℝ => (y : ℂ) ^ (-z - 1) * ψ_mode n y))
            (Set.Ioc 0 (N : ℝ)) := by
          have hf_ico : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-z - 1) * ψ_mode n y)
              (Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)) :=
            (hc_K.integrableOn_compact isCompact_Icc).mono_set hsub_K
          exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr hf_ico).integrableOn
        exact hint_all.const_mul _
      have hsmooth_ioc_int : IntegrableOn
          ((Set.Ioi (1 : ℝ)).indicator
            (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ) ^ (-z)))
          (Set.Ioc 0 (N : ℝ)) := by
        have hc_s : ContinuousOn
            (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ) ^ (-z))
            (Set.Icc (1 : ℝ) (N : ℝ)) :=
          continuousOn_const.mul
            (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun y hy =>
              Or.inl (by simp; linarith [hy.1]))
        have hf_ioc : IntegrableOn
            (fun y : ℝ => weightedRatioSymbol R σ t₁ t₂ ω_fn φ 1 * (y : ℂ) ^ (-z))
            (Set.Ioc (1 : ℝ) (N : ℝ)) :=
          (hc_s.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        refine (((MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr
          hf_ioc).integrableOn).congr_fun (fun y hy => ?_) measurableSet_Ioc
        by_cases hy1 : 1 < y
        · rw [Set.indicator_of_mem (show y ∈ Set.Ioc (1 : ℝ) (N : ℝ) from ⟨hy1, hy.2⟩),
            Set.indicator_of_mem (show y ∈ Set.Ioi (1 : ℝ) from hy1)]
        · rw [Set.indicator_of_notMem (fun h : y ∈ Set.Ioc (1 : ℝ) (N : ℝ) => hy1 h.1),
            Set.indicator_of_notMem (fun h : y ∈ Set.Ioi (1 : ℝ) => hy1 h)]
      have hint_decomp :
          (∫ x in S_N m, g_mellin x) =
            (∑ n ∈ Finset.Icc 2 (R * N),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_mode n x) -
            smooth_seq m := by
        dsimp only [S_N]
        rw [show ((m + 2 : ℕ) : ℝ) = (N : ℝ) from rfl,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt_N,
          MeasureTheory.integral_sub (integrable_finsetSum _ hterm_ioc_int) hsmooth_ioc_int,
          MeasureTheory.integral_finsetSum _ hterm_ioc_int]
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ico]
        · rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi]
          have hinter_1 : Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) := by
            ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
          have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
          rw [hinter_1, ← intervalIntegral.integral_of_le h1N,
            intervalIntegral.integral_const_mul]
          have hint_xz : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (-z)) volume 1 (N : ℝ) :=
            (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun y hy =>
              Or.inl (by simp; linarith [hy.1])).intervalIntegrable_of_Icc h1N
          have hd_xz : ∀ y ∈ Set.uIcc (1 : ℝ) (N : ℝ),
              HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - z) / (1 - z)) ((y : ℂ) ^ (-z)) y := by
            intro y hy; rw [Set.uIcc_of_le h1N] at hy
            have h1z_ne : (1 : ℂ) - z ≠ 0 := fun h => hz1_ne (by linear_combination -h)
            exact ((hasDerivAt_ofReal_cpow_pos_r (c := 1 - z)
              (lt_of_lt_of_le zero_lt_one hy.1)).div_const (1 - z)).congr_deriv
              (by rw [show (1 : ℂ) - z - 1 = -z by ring, mul_div_cancel_left₀ _ h1z_ne])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_xz hint_xz,
            Complex.ofReal_one, Complex.one_cpow]
          dsimp only [smooth_seq, N]
          have h1z_ne : (1 : ℂ) - z ≠ 0 := fun h => hz1_ne (by linear_combination -h)
          field_simp [hz1_ne, h1z_ne]; try ring
      -- Split `Icc 2 (R * N) = Icc 2 N ∪ Icc (N + 1) (R * N)`.
      have hunion_N : Finset.Icc 2 N ∪ Finset.Icc (N + 1) (R * N) = Finset.Icc 2 (R * N) := by
        have hN_le_RN : N ≤ R * N := Nat.le_mul_of_pos_left N (by omega)
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_N : Disjoint (Finset.Icc 2 N) (Finset.Icc (N + 1) (R * N)) := by
        rw [Finset.disjoint_left]; intro n a b; rw [Finset.mem_Icc] at a b; omega
      have hmain_eq_sum :
          (∑ n ∈ Finset.Icc 2 N,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_mode n x) =
            main_seq m := by
        have hhead_congr : ∀ n ∈ Finset.Icc 2 N,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                (x : ℂ) ^ (-z - 1) * ψ_mode n x) =
            weightedRatioSymbol R σ t₁ t₂ ω_fn φ z *
              LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) z n := by
          intro n hn
          obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
          have hnR_pos : 0 < (n : ℝ) / (R : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hR_pos
          have hinter_full :
              Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ) =
                Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ) :=
            Set.inter_eq_right.mpr fun x hx =>
              ⟨lt_of_lt_of_le hnR_pos hx.1, hx.2.le.trans (Nat.cast_le.mpr hnN)⟩
          rw [hinter_full, hfull_n n hn2, LSeries.term_of_ne_zero (by omega),
            Complex.cpow_neg (n : ℂ) z, div_eq_mul_inv]
          ring
        rw [Finset.sum_congr rfl hhead_congr, ← Finset.mul_sum]
        dsimp only [main_seq]
        congr 1
        have hrange_eq : Finset.range (m + 3) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; dsimp only [N]; omega
        rw [hrange_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp [LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
      have hclip_eq :
          clip_seq m =
            ∑ n ∈ Finset.Icc (N + 1) (R * N),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_mode n x := by
        dsimp only [clip_seq]
        rw [hint_decomp, ← hunion_N, Finset.sum_union hdisj_N, hmain_eq_sum]
        ring
      rw [hclip_eq]
      -- Bound each clipped term `N + 1 ≤ n ≤ R * N` by `C_clip * Λ(n) * n^{-z.re}`.
      have hclip_term : ∀ n ∈ Finset.Icc (N + 1) (R * N),
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                (x : ℂ) ^ (-z - 1) * ψ_mode n x‖ ≤
            C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by
        intro n hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnR_pos : 0 < (n : ℝ) / (R : ℝ) := div_pos hn_pos hR_pos
        have hsub_sub :
            Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ) ⊆
              Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ) := fun x hx => ⟨hx.2.1, hx.2.2.le⟩
        have hpt_x : ∀ x ∈ Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
            ‖(x : ℂ) ^ (-z - 1) * ψ_mode n x‖ ≤
              (t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-z.re - 1) := by
          intro x hx_m
          have hx0 : 0 < x := lt_of_lt_of_le hnR_pos hx_m.2.1
          have hpsi_bd : ‖ψ_mode n x‖ ≤ (t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (2 * σ) := by
            dsimp only [ψ_mode]
            have hm := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := t₁) (b := t₂)
              (f := fun τ : ℝ => φ τ * (n : ℂ) ^ (-(s_fn τ)) * (x : ℂ) ^ (s_fn τ))
              (C := B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (2 * σ)) fun τ hτ => by
                rw [Set.uIoc_of_le ht.le] at hτ
                have hφ_b : ‖φ τ‖ ≤ B_φ := (hMφ τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left M_φ 1)
                rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
                  Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
                  Complex.norm_cpow_eq_rpow_re_of_pos hx0]
                simp only [s_fn, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
                  Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
                  mul_one, sub_self, add_zero]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hφ_b (Real.rpow_nonneg hn_pos.le _))
                  (Real.rpow_nonneg hx0.le _)
            rw [abs_of_nonneg (sub_nonneg.mpr ht.le)] at hm
            linarith [hm,
              show B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (2 * σ) * (t₂ - t₁) =
                (t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (2 * σ) by ring]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re,
            Complex.neg_re, Complex.one_re]
          have hxrpow : x ^ (-z.re - 1) * x ^ (2 * σ) = x ^ (-(z.re - 2 * σ + 1)) := by
            rw [← Real.rpow_add hx0]; congr 1; ring
          have hx_le_nR : x ^ (-(z.re - 2 * σ + 1)) ≤
              (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) := by
            have hexp_neg : -(z.re - 2 * σ + 1) ≤ 0 := by linarith
            calc x ^ (-(z.re - 2 * σ + 1))
                ≤ ((n : ℝ) / (R : ℝ)) ^ (-(z.re - 2 * σ + 1)) :=
                  Real.rpow_le_rpow_of_nonpos hnR_pos hx_m.2.1 hexp_neg
              _ = (R : ℝ) ^ (z.re - 2 * σ + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) := by
                  rw [Real.div_rpow hn_pos.le hR_pos.le, div_eq_inv_mul,
                    ← Real.rpow_neg hR_pos.le, neg_neg]
              _ ≤ (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ R))
                      (by linarith))
                    (Real.rpow_nonneg hn_pos.le _)
          have hn_comb : (n : ℝ) ^ (-(2 * σ)) * (n : ℝ) ^ (-(z.re - 2 * σ + 1)) =
              (n : ℝ) ^ (-z.re - 1) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          calc x ^ (-z.re - 1) * ‖ψ_mode n x‖
              ≤ x ^ (-z.re - 1) * ((t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (2 * σ)) :=
                mul_le_mul_of_nonneg_left hpsi_bd (Real.rpow_nonneg hx0.le _)
            _ = (t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) * (x ^ (-z.re - 1) * x ^ (2 * σ)) := by ring
            _ = (t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) * x ^ (-(z.re - 2 * σ + 1)) := by rw [hxrpow]
            _ ≤ (t₂ - t₁) * B_φ * (n : ℝ) ^ (-(2 * σ)) *
                  ((R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))) :=
                mul_le_mul_of_nonneg_left hx_le_nR (by positivity)
            _ = (t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1) *
                  ((n : ℝ) ^ (-(2 * σ)) * (n : ℝ) ^ (-(z.re - 2 * σ + 1))) := by ring
            _ = (t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-z.re - 1) := by rw [hn_comb]
        set S_int := Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ)
        have hS_m : MeasurableSet S_int := measurableSet_Ioc.inter measurableSet_Ico
        have hmaj_S : IntegrableOn
            (fun _ : ℝ => (t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-z.re - 1)) S_int := by
          have hfin : volume S_int < ⊤ :=
            lt_of_le_of_lt (measure_mono hsub_sub) isCompact_Icc.measure_lt_top
          exact integrableOn_const (hs := hfin.ne)
        have hint_n := norm_integral_le_of_norm_le hmaj_S
          ((ae_restrict_mem hS_m).mono fun x hx => hpt_x x hx)
        rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hint_n
        have hvol_le : volume.real S_int ≤ (n : ℝ) := by
          have hle_icc : volume.real S_int ≤ volume.real (Set.Icc ((n : ℝ) / (R : ℝ)) (n : ℝ)) :=
            MeasureTheory.measureReal_mono hsub_sub isCompact_Icc.measure_lt_top.ne
          rw [Real.volume_real_Icc_of_le (div_le_self hn_pos.le (by exact_mod_cast (by omega : 1 ≤ R)))] at hle_icc
          linarith [hle_icc, hnR_pos]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hn_mul : (n : ℝ) * (n : ℝ) ^ (-z.re - 1) = (n : ℝ) ^ (-z.re) := by
          calc (n : ℝ) * (n : ℝ) ^ (-z.re - 1)
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-z.re - 1) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + (-z.re - 1)) := (Real.rpow_add hn_pos _ _).symm
            _ = (n : ℝ) ^ (-z.re) := by congr 1; ring
        calc (ArithmeticFunction.vonMangoldt n : ℝ) * ‖∫ x in S_int, (x : ℂ) ^ (-z - 1) * ψ_mode n x‖
            ≤ (ArithmeticFunction.vonMangoldt n : ℝ) *
                ((n : ℝ) * ((t₂ - t₁) * B_φ * (R : ℝ) ^ (z.re + 1) * (n : ℝ) ^ (-z.re - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
              exact hint_n.trans (mul_le_mul_of_nonneg_right hvol_le (by positivity))
          _ = C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-z.re - 1))) := by
              dsimp only [C_clip]; ring
          _ = C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) := by rw [hn_mul]
      -- Bound finite sum over `Icc (N + 1) (R * N)` by the infinite tail `∑'_{k : ℕ} f (k + (m + 3))`.
      have hshift_sum :
          (∑ n ∈ Finset.Icc (N + 1) (R * N),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) ≤
            ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) := by
        have hbij_range :
            (∑ n ∈ Finset.Icc (N + 1) (R * N),
                (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) =
              ∑ k ∈ Finset.range (R * N - N),
                (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
                  ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) := by
          refine Finset.sum_nbij' (fun n => n - (N + 1)) (fun k => k + (N + 1)) ?_ ?_ ?_ ?_ ?_
          · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
          · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro n hn; have := (Finset.mem_Icc.mp hn).1; omega
          · intro _ _; omega
          · intro n hn
            have hlo := (Finset.mem_Icc.mp hn).1
            have heq : n - (N + 1) + (m + 3) = n := by dsimp only [N] at hlo ⊢; omega
            rw [heq]
        rw [hbij_range]
        exact (hL_norm_summable.comp_injective (add_left_injective (m + 3))).sum_le_tsum
          (Finset.range (R * N - N)) fun k _ =>
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc ‖∑ n ∈ Finset.Icc (N + 1) (R * N),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                ∫ x in Set.Ioc (0 : ℝ) (N : ℝ) ∩ Set.Ico ((n : ℝ) / (R : ℝ)) (n : ℝ),
                  (x : ℂ) ^ (-z - 1) * ψ_mode n x‖
          ≤ ∑ n ∈ Finset.Icc (N + 1) (R * N),
              C_clip * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hclip_term)
        _ = C_clip * ∑ n ∈ Finset.Icc (N + 1) (R * N),
              (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-z.re) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_clip * ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + (m + 3)) : ℝ) *
              ((k + (m + 3) : ℕ) : ℝ) ^ (-z.re) :=
            mul_le_mul_of_nonneg_left hshift_sum (by dsimp only [C_clip]; positivity)
    have hsum_3 := (hmain_lim.sub hsmooth_lim).add hclip_lim
    rw [add_zero] at hsum_3
    refine hsum_3.congr fun m => ?_
    dsimp only [clip_seq]; ring
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Master weighted Mellin–Landau zero-order pinning lemma (`R ≥ 2`, `0 < σ < 1 / 2`):**
if `∫_{t₁}^{t₂} ‖ratioVonMangoldtMode R (s(τ)) X - ratioSmoothMode R (s(τ)) X‖ dτ ≤ K_d X^{1 - 2σ - α}`
across all `X ≥ 2` (`0 < α < 1 / 2`), then for every continuous test weight `φ : ℝ → ℂ` and every
zero `ρ` of `ζ` with `Re ρ > 1 - α`, `∫_{t₁}^{t₂} φ(τ) Φ_R(ρ - s(τ)) dτ = 0`. -/
lemma weightedRatioSymbol_eq_zero_of_zeta_eq_zero
    {R : ℕ} (hR : 2 ≤ R)
    {σ t₁ t₂ Ω α K_d : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (hΩ_nn : 0 ≤ Ω)
    {ω_fn : ℝ → ℝ} (hω : Continuous ω_fn) (hω_bd : ∀ τ ∈ Set.Icc t₁ t₂, |ω_fn τ| ≤ Ω)
    {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hKd : 0 < K_d)
    (hmode : ∀ X : ℕ, 2 ≤ X →
      (∫ τ in t₁..t₂,
        ‖ratioVonMangoldtMode R (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I) X -
          ratioSmoothMode R (((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α))
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0) :
    weightedRatioSymbol R σ t₁ t₂ ω_fn φ ρ = 0 := by
  have hρ_ne1 : ρ ≠ 1 := by
    intro rfl
    have h1 := riemannZeta_ne_zero_of_one_le_re (s := 1) (by simp)
    exact h1 hζ
  let H_k := ratioMellinKernel R σ t₁ t₂ ω_fn φ
  let Φ_w := weightedRatioSymbol R σ t₁ t₂ ω_fn φ
  have hloc : LocallyIntegrableOn H_k (Set.Ioi 0) :=
    locallyIntegrableOn_ratioMellinKernel hR σ t₁ t₂ hω hφ
  have hbigO_top : H_k =O[atTop] (fun x : ℝ => x ^ (-(α - 1))) := by
    simpa only [neg_sub] using
      ratioMellinKernel_isBigO_atTop hR hσ0 hσ1 ht hΩ_nn hω hω_bd hφ hα0 hα_half hKd hmode
  have hbigO_bot : ∀ b : ℝ, H_k =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
    intro b
    have h2R_pos : 0 < (2 : ℝ) / (R : ℝ) := div_pos zero_lt_two (Nat.cast_pos.mpr (by omega))
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2R_pos)] with x hx
    exact (ratioMellinKernel_eq_zero_of_lt hR σ t₁ t₂ ω_fn φ hx).symm
  have hmellin_diff : ∀ {z : ℂ}, 1 - α < z.re →
      DifferentiableAt ℂ (fun w : ℂ => mellin H_k (-w)) z := by
    intro z hz
    have hm : DifferentiableAt ℂ (mellin H_k) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := α - 1) (b := -z.re - 1)
        hloc hbigO_top (by simp; linarith) (hbigO_bot _) (by simp)
    exact DifferentiableAt.comp (g := mellin H_k) (f := fun w : ℂ => -w) z hm (differentiable_neg z)
  have hmellin_conv : ∀ {z : ℂ}, 1 - α < z.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-z - 1) • H_k x) (Set.Ioi 0) := by
    intro z hz
    exact mellinConvergent_of_isBigO_rpow (a := α - 1) (b := -z.re - 1)
      hloc hbigO_top (by simp; linarith) (hbigO_bot _) (by simp)
  -- Holomorphic pole-cleared quotient on `U = {z : ℂ | 1 - α < z.re}`.
  have hΦw_diff : Differentiable ℂ Φ_w := differentiable_weightedRatioSymbol hR σ t₁ t₂ hω hφ
  have hZ_diff : Differentiable ℂ _root_.RHTower.zetaResidueUnit :=
    fun z => (_root_.RHTower.analyticAt_zetaResidueUnit z).differentiableAt
  let Q_clear : ℂ → ℂ := fun z => mellin H_k (-z) - dslope Φ_w 1 z
  set U : Set ℂ := {z : ℂ | 1 - α < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hQ_diffOn : DifferentiableOn ℂ Q_clear U := by
    intro z hz
    have hd_ds : DifferentiableAt ℂ (dslope Φ_w 1) z :=
      ((Complex.differentiableOn_dslope univ_mem).mpr hΦw_diff.differentiableOn).differentiableAt univ_mem
    exact ((hmellin_diff hz).sub hd_ds).differentiableWithinAt
  -- Holomorphic identity `-Φ_w(z) Z'(z) = Z(z) Q_clear(z)` on `U`.
  let F_id : ℂ → ℂ := fun z =>
    -(Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) - _root_.RHTower.zetaResidueUnit z * Q_clear z
  have hF_an : AnalyticOnNhd ℂ F_id U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hdZ_d : DifferentiableAt ℂ (deriv _root_.RHTower.zetaResidueUnit) z :=
      (_root_.RHTower.analyticAt_zetaResidueUnit z).deriv.differentiableAt
    exact ((((hΦw_diff z).mul hdZ_d).neg).differentiableWithinAt).sub
      ((hZ_diff z).differentiableWithinAt.mul (hQ_diffOn z hz))
  have h2_mem : (2 : ℂ) ∈ U := by show 1 - α < (2 : ℂ).re; norm_num; linarith
  have hev_zero : F_id =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz1
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz1; exact lt_irrefl 1 hz1
    have hζ_ne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz1
    have hZ_eq : _root_.RHTower.zetaResidueUnit z = (z - 1) * riemannZeta z :=
      (_root_.RHTower.zetaResidueUnit_eventuallyEq hz_ne1).eq_of_nhds
    have hdZ_eq : deriv _root_.RHTower.zetaResidueUnit z =
        riemannZeta z + (z - 1) * deriv riemannZeta z := by
      rw [(_root_.RHTower.zetaResidueUnit_eventuallyEq hz_ne1).deriv_eq]
      have hd : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
          (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
        ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz_ne1).hasDerivAt
      rw [hd.deriv, one_mul]
    have hm_eq : mellin H_k (-z) =
        Φ_w z * (-deriv riemannZeta z / riemannZeta z) - Φ_w 1 / (z - 1) :=
      mellin_ratioMellinKernel_eq_on_gt_one hR hσ0 hσ1 ht hω hφ hz1
        (hmellin_conv (by linarith : 1 - α < z.re))
    dsimp only [F_id, Q_clear, Pi.zero_apply]
    rw [dslope_of_ne _ hz_ne1, slope_def_field, hm_eq, hZ_eq, hdZ_eq]
    have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
    field_simp [hz1_ne, hζ_ne]
    ring
  have hEqOn := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt (1 - α)).isPreconnected h2_mem hev_zero
  -- Compare `analyticOrderAt` at `ρ ∈ U`.
  by_contra hΦ_ne
  have hZ0 : _root_.RHTower.zetaResidueUnit ρ = 0 := by
    rw [(_root_.RHTower.zetaResidueUnit_eventuallyEq hρ_ne1).eq_of_nhds, hζ, mul_zero]
  have hZa := _root_.RHTower.analyticAt_zetaResidueUnit ρ
  have hdZa : AnalyticAt ℂ (deriv _root_.RHTower.zetaResidueUnit) ρ := hZa.deriv
  have hΦa : AnalyticAt ℂ Φ_w ρ := (hΦw_diff.differentiableOn.analyticOnNhd isOpen_univ) ρ (Set.mem_univ ρ)
  have hQa : AnalyticAt ℂ Q_clear ρ := (hQ_diffOn.analyticOnNhd hUo) ρ hρ_re
  have hev_ρ : (fun z : ℂ => Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) =ᶠ[𝓝 ρ]
      -(_root_.RHTower.zetaResidueUnit * Q_clear) := by
    filter_upwards [hUo.mem_nhds hρ_re] with z hz
    have hid := sub_eq_zero.mp (hEqOn hz)
    simp only [Pi.neg_apply, Pi.mul_apply] at hid ⊢
    linear_combination -hid
  have hord := analyticOrderAt_congr hev_ρ
  have hleft : analyticOrderAt (fun z : ℂ => Φ_w z * deriv _root_.RHTower.zetaResidueUnit z) ρ =
      analyticOrderAt (deriv _root_.RHTower.zetaResidueUnit) ρ := by
    have h := analyticOrderAt_mul (𝕜 := ℂ) hΦa hdZa
    rw [hΦa.analyticOrderAt_eq_zero.mpr hΦ_ne, zero_add] at h
    exact h
  have hright : analyticOrderAt (-(_root_.RHTower.zetaResidueUnit * Q_clear)) ρ =
      analyticOrderAt _root_.RHTower.zetaResidueUnit ρ + analyticOrderAt Q_clear ρ := by
    rw [analyticOrderAt_neg, analyticOrderAt_mul hZa hQa]
  have hstep : analyticOrderAt (deriv _root_.RHTower.zetaResidueUnit) ρ + 1 =
      analyticOrderAt _root_.RHTower.zetaResidueUnit ρ := by
    simpa [hZ0] using hZa.analyticOrderAt_deriv_add_one
  have htop : analyticOrderAt _root_.RHTower.zetaResidueUnit ρ ≠ ⊤ := by
    intro htop_eq
    have hev := analyticOrderAt_eq_top.mp htop_eq
    have hZ_all : AnalyticOnNhd ℂ _root_.RHTower.zetaResidueUnit Set.univ :=
      fun z _ => _root_.RHTower.analyticAt_zetaResidueUnit z
    have h1 := hZ_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ ρ) hev (Set.mem_univ 1)
    simp at h1
  rw [hleft, hright] at hord
  rw [hord] at hstep
  generalize analyticOrderAt _root_.RHTower.zetaResidueUnit ρ = m at hstep htop
  generalize analyticOrderAt Q_clear ρ = q at hstep
  induction m using ENat.recTopCoe with
  | top => exact htop rfl
  | coe m =>
    induction q using ENat.recTopCoe with
    | top => simp at hstep
    | coe q => norm_cast at hstep; omega

/-! ### Part 3: Single-Frequency Blind-Lattice Pinning, Super-Stage-3 Ruler, Two-Frequency Ruler, and Dyadic–Triadic Ruler -/

/-- **All-strip ratio-`R` blind-lattice pinning theorem (`R ≥ 2`, `0 < σ < 1 / 2`):**
across all `0 < σ < 1 / 2`, `ω ∈ ℝ`, and `0 < α < 1 / 2`, `O(X^{1 - 2σ - α})` decay of
`ratioVonMangoldtMode R (2σ + iω) X - ratioSmoothMode R (2σ + iω) X` pins every `ζ`-zero `ρ` with
`Re ρ > 1 - α` to `Re ρ = 2σ` and `Im ρ = ω + 2π k / log R` (`k ∈ ℤ \ {0}`). -/
theorem zeta_zero_mem_ratioBlindLattice_of_modeBound
    {R : ℕ} (hR : 2 ≤ R)
    {σ α K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hK : 0 < K)
    (hmode : ∀ X : ℕ, 2 ≤ X →
      let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
      ‖ratioVonMangoldtMode R s X - ratioSmoothMode R s X‖ ≤
        K * (X : ℝ) ^ (1 - 2 * σ - α))
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0) :
    ρ.re = 2 * σ ∧
      ∃ k : ℤ, k ≠ 0 ∧ ρ.im = ω + 2 * Real.pi * (k : ℝ) / Real.log (R : ℝ) := by
  have hw0 := weightedRatioSymbol_eq_zero_of_zeta_eq_zero hR hσ0 hσ1
    (t₁ := 0) (t₂ := 1) (Ω := |ω|) zero_lt_one (abs_nonneg ω)
    (ω_fn := fun _ => ω) continuous_const (fun _ _ => le_rfl)
    (φ := fun _ => 1) continuous_const hα0 hα_half hK
    (fun X hX2 => by
      rw [intervalIntegral.integral_const, show (1 : ℝ) - 0 = 1 by norm_num, one_smul]
      exact hmode X hX2)
    hρ_re hζ
  unfold weightedRatioSymbol at hw0
  rw [intervalIntegral.integral_const, show (1 : ℝ) - 0 = 1 by norm_num, one_smul, one_mul,
    ratioMellinSymbol_eq_zero_iff hR] at hw0
  obtain ⟨k, hk0, hdiff⟩ := hw0
  have hre := congrArg Complex.re hdiff
  have him := congrArg Complex.im hdiff
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, zero_add, Complex.sub_im, Complex.add_im] at hre him
  exact ⟨by linarith, k, hk0, by linarith⟩

/-- **All-strip dyadic pure Type-II blind-lattice pinning (`0 < σ < 1 / 2`, `ω ∈ ℝ`):**
if `jetClearedDyadicTypeIIMode U_X U_X (2σ + iω) X = O(X^{1 - 2σ - α})` along
`U_X = max 1 ⌊X^{(1 - α) / 3}⌋₊` (`0 < α < 1 / 2`), then every `ζ`-zero `ρ` with `Re ρ > 1 - α`
satisfies `ρ = dyadicBlindLatticeExponent σ ω k` for some `k ∈ ℤ \ {0}`. -/
theorem zeta_zero_mem_dyadicBlindLattice_of_modeTypeII
    {σ α K_II : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ)
    (hα0 : 0 < α) (hα_half : α < 1 / 2) (hKII : 0 < K_II)
    (htypeII : ∀ X : ℕ, 2 ≤ X →
      let U_X := max 1 ⌊(X : ℝ) ^ ((1 - α) / 3)⌋₊
      let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
      ‖jetClearedDyadicTypeIIMode U_X U_X s X‖ ≤ K_II * (X : ℝ) ^ (1 - 2 * σ - α))
    {ρ : ℂ} (hρ_re : 1 - α < ρ.re) (hζ : riemannZeta ρ = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ρ = dyadicBlindLatticeExponent σ ω k := by
  set u : ℝ := (1 - α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - α := by dsimp only [u]; linarith
  obtain ⟨K_I, hKI_pos, hKI⟩ :=
    unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hu0 hα0 hα_half huv
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
  set s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
  let pad_vm (k : ℕ) : ℝ :=
    ‖CriticalBorn.dyadicVonMangoldtMode s k - CriticalBorn.dyadicSmoothMode s k‖ *
      (k : ℝ) ^ (2 * σ + α - 1)
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := fun k =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_tot : ℝ := K_II + K_I * (1 + |ω|) + (∑ k ∈ Finset.range X₁, pad_vm k) + 1
  have hKtot_pos : 0 < K_tot := by
    dsimp only [K_tot]
    have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    positivity
  have hmode2 : ∀ X : ℕ, 2 ≤ X →
      ‖ratioVonMangoldtMode 2 s X - ratioSmoothMode 2 s X‖ ≤
        K_tot * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro X hX2
    rw [(ratioModes_two_eq s X).1, (ratioModes_two_eq s X).2]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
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
      have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X s
      have heq_vm :
          CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X =
            (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X) +
              jetClearedDyadicTypeIIMode U_X U_X s X := by
        rw [hdecomp]; ring
      rw [heq_vm]
      have htri := norm_add_le
        (jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X)
        (jetClearedDyadicTypeIIMode U_X U_X s X)
      have hb1 := hKI ω X hX2
      have hb2 := htypeII X hX2
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
      have hK_le : K_I * (1 + |ω|) + K_II ≤ K_tot := by dsimp only [K_tot]; linarith
      calc ‖(jetClearedDyadicTypeIMode U_X U_X s X - CriticalBorn.dyadicSmoothMode s X) +
              jetClearedDyadicTypeIIMode U_X U_X s X‖
          ≤ (K_I * (1 + |ω|) + K_II) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            linarith [htri, hb1, hb2,
              show K_I * (1 + |ω|) * (X : ℝ) ^ (1 - 2 * σ - α) +
                  K_II * (X : ℝ) ^ (1 - 2 * σ - α) =
                (K_I * (1 + |ω|) + K_II) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
        _ ≤ K_tot * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hX_pos.le _)
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
      have hscale :
          ‖CriticalBorn.dyadicVonMangoldtMode s X - CriticalBorn.dyadicSmoothMode s X‖ =
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α) := by
        dsimp only [pad_vm]
        rw [mul_assoc, ← Real.rpow_add hX_pos,
          show (2 * σ + α - 1) + (1 - 2 * σ - α) = 0 by ring, Real.rpow_zero, mul_one]
      have hK_ge : pad_vm X ≤ K_tot := by
        dsimp only [K_tot]
        have : 0 ≤ K_II + K_I * (1 + |ω|) := by positivity
        linarith
      rw [hscale]
      exact mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _)
  obtain ⟨hre, k, hk0, him⟩ := zeta_zero_mem_ratioBlindLattice_of_modeBound
    (by omega : 2 ≤ 2) hσ0 hσ1 ω hα0 hα_half hKtot_pos hmode2 hρ_re hζ
  refine ⟨k, hk0, Complex.ext ?_ ?_⟩
  · simp only [dyadicBlindLatticeExponent, hre, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    ring
  · norm_num at him
    simp only [dyadicBlindLatticeExponent, him, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add]

lemma exists_zeta_zero_gt_of_lt_zeroReSup {b : ℝ}
    (_hb_half : 1 / 2 ≤ b) (hb_lt : b < _root_.RHTower.zeroReSup) :
    ∃ ρ : ℂ, b < ρ.re ∧ riemannZeta ρ = 0 := by
  by_contra hno
  have hle_all : ∀ q : _root_.RHTower.XiZeroCopy, (q.1 : ℂ).re ≤ b := by
    intro q
    by_contra hgt
    have hre_gt : b < (q.1 : ℂ).re := not_le.mp hgt
    have hζ0 : riemannZeta (q.1 : ℂ) = 0 := _root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy q
    exact hno ⟨(q.1 : ℂ), hre_gt, hζ0⟩
  have hsup_le := _root_.RHTower.zeroReSup_le_of_forall_re_le hle_all
  linarith

/-- **Super-Stage-3 single-frequency shift-free dyadic pure Type-II `IsRuler`
(`69993 / 160000 < σ < 1 / 2`, `ω ∈ ℝ`):**
throughout `69993 / 160000 < σ < 1 / 2` (`2σ > 69993 / 80000 ≥ zeroReSup`), even a single frequency
`ω ∈ ℝ` (including `ω = 0`) makes `BalancedJetClearedModeTypeIIReading σ ω` an exact `IsRuler`
for `zetaZeroWidth` on `[0, 1 / 2)`. -/
theorem isRuler_balancedJetClearedModeTypeIIReading_above_69993
    {σ : ℝ} (hσ_lo : 69993 / 160000 < σ) (hσ_hi : σ < 1 / 2) (ω : ℝ) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedModeTypeIIReading σ ω) := by
  have hσ0 : 0 < σ := by linarith
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup => (clockL1_of_zeroReSup_le hσ0 hσ_hi zero_lt_one 0 hβ_half hsup).2.2 ω,
    fun hpt => ?_⟩
  by_contra hgt
  replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
  set b_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
  have hb_half : 1 / 2 ≤ b_mid := by dsimp only [b_mid]; linarith
  have hb_lt : b_mid < _root_.RHTower.zeroReSup := by dsimp only [b_mid]; linarith
  obtain ⟨ρ, hρ_gt, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup hb_half hb_lt
  set α : ℝ := 1 - b_mid
  have hα0 : 0 < α := by
    have := _root_.RHTower.zeroReSup_le_one
    dsimp only [α, b_mid]; linarith
  have hα_lt : α < 1 / 2 - β := by dsimp only [α, b_mid]; linarith
  have hα_half : α < 1 / 2 := by linarith
  obtain ⟨K_II, hKII_pos, hKII⟩ := hpt α hα0 hα_lt
  obtain ⟨k, _, hρ_eq⟩ := zeta_zero_mem_dyadicBlindLattice_of_modeTypeII
    hσ0 hσ_hi ω hα0 hα_half hKII_pos hKII (by dsimp only [α]; linarith) hζ
  have hρ_re_eq : ρ.re = 2 * σ := by
    rw [hρ_eq]
    simp only [dyadicBlindLatticeExponent, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hρ_re_le : ρ.re ≤ 69993 / 80000 := by
    by_contra hgt_re
    exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
      (not_le.mp hgt_re) hζ
  linarith

/-- **Super-Stage-3 single-frequency shift-free `RiemannHypothesis` equivalence
(`69993 / 160000 < σ < 1 / 2`, `ω ∈ ℝ`).** -/
theorem balancedJetClearedModeTypeIIReading_above_69993_zero_iff_riemannHypothesis
    {σ : ℝ} (hσ_lo : 69993 / 160000 < σ) (hσ_hi : σ < 1 / 2) (ω : ℝ) :
    BalancedJetClearedModeTypeIIReading σ ω 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_balancedJetClearedModeTypeIIReading_above_69993 hσ_lo hσ_hi ω 0
      ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

/-- **All-strip two-frequency shift-free dyadic pure Type-II `IsRuler` (`0 < σ < 1 / 2`):**
whenever `ω₁ - ω₂ ∉ (2π / log 2)ℤ`, `TwoFrequencyJetClearedModeTypeIIReading σ ω₁ ω₂` is an exact
`IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)` across the entire open strip `0 < σ < 1 / 2`. -/
theorem isRuler_twoFrequencyJetClearedModeTypeIIReading
    {σ ω₁ ω₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (hincomm : ∀ k : ℤ, ω₁ - ω₂ ≠ 2 * Real.pi * (k : ℝ) / Real.log 2) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (TwoFrequencyJetClearedModeTypeIIReading σ ω₁ ω₂) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup =>
      ⟨(clockL1_of_zeroReSup_le hσ0 hσ1 zero_lt_one 0 hβ_half hsup).2.2 ω₁,
       (clockL1_of_zeroReSup_le hσ0 hσ1 zero_lt_one 0 hβ_half hsup).2.2 ω₂⟩,
    fun ⟨hpt1, hpt2⟩ => ?_⟩
  by_contra hgt
  replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
  set b_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
  obtain ⟨ρ, hρ_gt, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup (b := b_mid)
    (by dsimp only [b_mid]; linarith) (by dsimp only [b_mid]; linarith)
  set α : ℝ := 1 - b_mid
  have hα0 : 0 < α := by
    have := _root_.RHTower.zeroReSup_le_one; dsimp only [α, b_mid]; linarith
  have hα_lt : α < 1 / 2 - β := by dsimp only [α, b_mid]; linarith
  have hα_half : α < 1 / 2 := by linarith
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := hpt1 α hα0 hα_lt
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := hpt2 α hα0 hα_lt
  obtain ⟨k₁, _, hρ₁⟩ := zeta_zero_mem_dyadicBlindLattice_of_modeTypeII
    hσ0 hσ1 ω₁ hα0 hα_half hK₁_pos hK₁ (by dsimp only [α]; linarith) hζ
  obtain ⟨k₂, _, hρ₂⟩ := zeta_zero_mem_dyadicBlindLattice_of_modeTypeII
    hσ0 hσ1 ω₂ hα0 hα_half hK₂_pos hK₂ (by dsimp only [α]; linarith) hζ
  have him_eq : (dyadicBlindLatticeExponent σ ω₁ k₁).im =
      (dyadicBlindLatticeExponent σ ω₂ k₂).im := by rw [← hρ₁, ← hρ₂]
  simp only [dyadicBlindLatticeExponent, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him_eq
  apply hincomm (k₂ - k₁)
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  push_cast
  field_simp [hlog2_ne] at him_eq ⊢
  linarith

/-- **Explicit `(ω₁, ω₂) = (0, 1)` all-strip two-frequency `RiemannHypothesis` equivalence
(`0 < σ < 1 / 2`).** -/
theorem twoFrequencyJetClearedModeTypeIIReading_zero_one_iff_riemannHypothesis
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    TwoFrequencyJetClearedModeTypeIIReading σ 0 1 0 ↔ RiemannHypothesis := by
  have hincomm : ∀ k : ℤ, (0 : ℝ) - 1 ≠ 2 * Real.pi * (k : ℝ) / Real.log 2 := by
    intro k hk
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have habs := congrArg abs hk
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, abs_div, abs_mul, abs_mul,
      abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos] at habs
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at habs
    · have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hnum : (6 : ℝ) < 2 * Real.pi * |(k : ℝ)| := by nlinarith
      have hdiv_gt : (6 : ℝ) < 2 * Real.pi * |(k : ℝ)| / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith
      linarith
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_twoFrequencyJetClearedModeTypeIIReading hσ0 hσ1 hincomm 0 ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

private lemma ratioMode_bound_of_zeroReSup_lt {R : ℕ} (hR : 2 ≤ R)
    {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (_hα0 : 0 < α) (_hα_half : α < 1 / 2)
    (hsup : _root_.RHTower.zeroReSup < 1 - α) :
    ∃ K_R : ℝ, 0 < K_R ∧
      ∀ (ω : ℝ) (Y : ℕ), 2 ≤ Y →
        let s : ℂ := ((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
        ‖ratioVonMangoldtMode R s Y - ratioSmoothMode R s Y‖ ≤
          K_R * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := (_root_.RHTower.zeroReSup + (1 - α)) / 2
  have hθ_gt : _root_.RHTower.zeroReSup < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 - α := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (_root_.RHTower.half_le_zeroReSup.trans hθ_gt.le)
  obtain ⟨C_psi, hC_psi0, hC_psi⟩ := _root_.RHTower.exists_abs_chebyshevPsi_sub_le_rpow hθ_gt
  set K_R : ℝ := (2 + (R : ℝ)) * C_psi * (R : ℝ) ^ θ + (2 + (1 + 1 / (2 * σ))) + 1
  refine ⟨K_R, by dsimp only [K_R]; positivity, ?_⟩
  intro ω Y hY2 s
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := Nat.one_le_cast.mpr hY1
  have hs_re : s.re = 2 * σ := by simp [s]
  have h1s_ne : 1 - s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.one_re, hs_re, Complex.zero_re] at this; linarith
  have hs_norm : ‖s‖ ≤ 1 + |ω| := by
    have ht := norm_add_le ((2 * σ : ℝ) : ℂ) ((ω : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * σ),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at ht
    dsimp only [s]; linarith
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
      rw [h_ioc, Finset.sum_insert (by simp)]; ring
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; push_cast; ring
    linarith
  have hRY_gt_Y : Y ≤ R * Y - 1 := by
    have : 1 * Y < R * Y := Nat.mul_lt_mul_of_pos_right (by omega : 1 < R) hY1
    omega
  have hsbp_E :
      (∑ n ∈ Finset.Ico Y (R * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s)) =
        (E_psi (R * Y - 1) : ℂ) * ((R * Y - 1 : ℕ) : ℂ) ^ (-s) -
          (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s) +
          ∑ n ∈ Finset.Ico Y (R * Y - 1),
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
          show Y + (d + 1) = (Y + d) + 1 by omega, Finset.sum_Ico_succ_top hYd,
          show (Y + d + 1 - 1 : ℕ) = Y + d by omega]
        push_cast; ring
    rw [show R * Y = (R * Y - 1) + 1 by omega]
    exact hgen (R * Y - 1) hRY_gt_Y
  have hE_bd : ∀ k : ℕ, 1 ≤ k → k ≤ R * Y → |E_psi k| ≤ C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ := by
    intro k hk1 hkRY
    calc |E_psi k| ≤ C_psi * (k : ℝ) ^ θ := hC_psi (k : ℝ) (Nat.one_le_cast.mpr hk1)
      _ ≤ C_psi * (((R * Y : ℕ) : ℝ)) ^ θ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg k) (Nat.cast_le.mpr hkRY) hθ_pos.le) hC_psi0
      _ = C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ := by
          rw [Nat.cast_mul, Real.mul_rpow hR_pos.le hY_pos.le]; ring
  have hstep_s : ∀ n : ℕ, Y ≤ n →
      ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1) := by
    intro n hnY
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hY_pos (Nat.cast_le.mpr hnY)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
    have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1))
        volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      (continuousOn_const.mul
        (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun v hv =>
          Or.inl (by simp; linarith [hn_pos, hv.1]))).intervalIntegrable_of_Icc hn_le
    have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
      intro v hv; rw [Set.uIcc_of_le hn_le] at hv
      exact hasDerivAt_ofReal_cpow_pos_r (lt_of_lt_of_le hn_pos hv.1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
    rw [← neg_sub (((n + 1 : ℕ) : ℂ) ^ (-s)) ((n : ℂ) ^ (-s)), norm_neg,
      show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) from (Complex.ofReal_natCast (n + 1)).symm,
      show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
    have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (C := ‖s‖ * (Y : ℝ) ^ (-(2 * σ) - 1))
      (f := fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) fun v hv => by
        rw [Set.uIoc_of_le hn_le] at hv
        have hv_Y : (Y : ℝ) ≤ v := le_trans (Nat.cast_le.mpr hnY) hv.1.le
        have hv0 : 0 < v := lt_of_lt_of_le hY_pos hv_Y
        rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
          Complex.sub_re, Complex.neg_re, Complex.one_re, hs_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hY_pos hv_Y (by linarith)) (norm_nonneg s)
    rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_v
  -- Unit sum `∑_{Y ≤ n < R Y} n^{-s} - ratioSmoothMode R s Y`.
  have hunit_sum_bd :
      ‖(∑ n ∈ Finset.Ico Y (R * Y), (n : ℂ) ^ (-s)) - ratioSmoothMode R s Y‖ ≤
        (1 + ‖s‖ * (1 + 1 / (2 * σ))) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    have hcont_u : ∀ A B : ℝ, 1 ≤ A → A ≤ B →
        IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s)) volume A B := fun A B hA hAB =>
      (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun u hu =>
        Or.inl (by simp; linarith [hA, hu.1])).intervalIntegrable_of_Icc hAB
    have hadj_u : ∀ K : ℕ, Y ≤ K →
        (∑ n ∈ Finset.Ico Y K, ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)) =
          ∫ u in (Y : ℝ)..(K : ℝ), (u : ℂ) ^ (-s) := by
      intro K hYK; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hYK
      induction d with
      | zero => simp
      | succ d ih =>
        have hYd : Y ≤ Y + d := by omega
        rw [show Y + (d + 1) = (Y + d) + 1 by omega, Finset.sum_Ico_succ_top hYd, ih hYd]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_u (Y : ℝ) ((Y + d : ℕ) : ℝ) hY_ge1 (Nat.cast_le.mpr hYd))
          (hcont_u ((Y + d : ℕ) : ℝ) (((Y + d) + 1 : ℕ) : ℝ)
            (Nat.one_le_cast.mpr (le_trans hY1 hYd)) (Nat.cast_le.mpr (Nat.le_succ _)))
    have hYR_le : (Y : ℝ) ≤ ((R * Y : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_mul_of_pos_left Y (by omega))
    have hint_sm : (∫ u in (Y : ℝ)..((R * Y : ℕ) : ℝ), (u : ℂ) ^ (-s)) = ratioSmoothMode R s Y := by
      have hd : ∀ u ∈ Set.uIcc (Y : ℝ) ((R * Y : ℕ) : ℝ),
          HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
        intro u hu; rw [Set.uIcc_of_le hYR_le] at hu
        exact ((hasDerivAt_ofReal_cpow_pos_r (c := 1 - s)
          (lt_of_lt_of_le hY_pos hu.1)).div_const (1 - s)).congr_deriv
          (by rw [show (1 : ℂ) - s - 1 = -s by ring, mul_div_cancel_left₀ _ h1s_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_u _ _ hY_ge1 hYR_le),
        show ((R * Y : ℕ) : ℝ) = (R : ℝ) * (Y : ℝ) by push_cast; ring,
        ofReal_mul_cpow_r hR_pos hY_pos (1 - s)]
      simp only [Complex.ofReal_natCast, ratioSmoothMode]
      field_simp [h1s_ne]; try ring
    rw [← hint_sm, ← hadj_u (R * Y) (Nat.le_mul_of_pos_left Y (by omega)), ← Finset.sum_sub_distrib]
    have hunit_step : ∀ n ∈ Finset.Ico Y (R * Y),
        ‖(n : ℂ) ^ (-s) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s)‖ ≤
          ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1) := by
      intro n hn
      have hnY : Y ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hY_pos (Nat.cast_le.mpr hnY)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := hY_ge1.trans (Nat.cast_le.mpr hnY)
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
      have hconst : (n : ℂ) ^ (-s) = ∫ _u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const,
          show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, one_smul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcont_u _ _ hn_ge1 hn_le)]
      have hm_u := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        (C := ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1))
        (f := fun u : ℝ => (n : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) fun u hu => by
          rw [Set.uIoc_of_le hn_le] at hu
          have hint_v : IntervalIntegrable (fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) volume (n : ℝ) u :=
            (continuousOn_const.mul
              (ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun v hv =>
                Or.inl (by simp; linarith [hn_pos, hv.1]))).intervalIntegrable_of_Icc hu.1.le
          have hd_v : ∀ v ∈ Set.uIcc (n : ℝ) u,
              HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) ((-s) * (v : ℂ) ^ (-s - 1)) v := by
            intro v hv; rw [Set.uIcc_of_le hu.1.le] at hv
            exact hasDerivAt_ofReal_cpow_pos_r (lt_of_lt_of_le hn_pos hv.1)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hint_v
          rw [← neg_sub ((u : ℂ) ^ (-s)) ((n : ℂ) ^ (-s)), norm_neg,
            show (n : ℂ) = ((n : ℝ) : ℂ) from (Complex.ofReal_natCast n).symm, ← hftc]
          have hm_v := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (n : ℝ)) (b := u)
            (C := ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1))
            (f := fun v : ℝ => (-s) * (v : ℂ) ^ (-s - 1)) fun v hv => by
              rw [Set.uIoc_of_le hu.1.le] at hv
              have hv0 : 0 < v := lt_of_lt_of_le hn_pos hv.1.le
              rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
                Complex.sub_re, Complex.neg_re, Complex.one_re, hs_re]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hn_pos hv.1.le (by linarith)) (norm_nonneg s)
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)] at hm_v
          have hlen : u - (n : ℝ) ≤ 1 := by
            have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            linarith [hu.2, this]
          calc ‖∫ v in (n : ℝ)..u, (-s) * (v : ℂ) ^ (-s - 1)‖
              ≤ ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1) * (u - (n : ℝ)) := hm_v
            _ ≤ ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = ‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1) := mul_one _
      rwa [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, abs_one, mul_one] at hm_u
    -- Bound `∑_{Y ≤ n < R Y} n^{-2σ - 1} ≤ (1 + 1 / (2σ)) Y^{-2σ}`.
    have hsum_rpow : ∑ n ∈ Finset.Ico Y (R * Y), (n : ℝ) ^ (-(2 * σ) - 1) ≤
        (1 + 1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)) := by
      have hsplit_Y : Finset.Ico Y (R * Y) = insert Y (Finset.Ico (Y + 1) (R * Y)) := by
        have : Y < R * Y := by
          have h1 : 1 * Y < R * Y := Nat.mul_lt_mul_of_pos_right (by omega) hY1
          simpa using h1
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit_Y, Finset.sum_insert (by simp)]
      have hfirst : (Y : ℝ) ^ (-(2 * σ) - 1) ≤ (Y : ℝ) ^ (-(2 * σ)) :=
        Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
      have hstep_i : ∀ n ∈ Finset.Ico (Y + 1) (R * Y),
          (n : ℝ) ^ (-(2 * σ) - 1) ≤ ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-(2 * σ) - 1) := by
        intro n hn
        have hn_lo : Y + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume
            ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith [hn1_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_n
        have hm := intervalIntegral.integral_mono_on (μ := volume) hle_n intervalIntegrable_const hint fun u hu =>
          Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn1_pos hu.1) hu.2 (by linarith)
        simpa only [intervalIntegral.integral_const,
          show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
          one_smul] using hm
      have hadj_r : ∀ K : ℕ, Y + 1 ≤ K →
          (∑ n ∈ Finset.Ico (Y + 1) K, ∫ u in ((n - 1 : ℕ) : ℝ)..(n : ℝ), u ^ (-(2 * σ) - 1)) =
            ∫ u in (Y : ℝ)..((K - 1 : ℕ) : ℝ), u ^ (-(2 * σ) - 1) := by
        intro K hYK; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hYK
        induction d with
        | zero =>
          rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty,
            show Y + 1 - 1 = Y by omega, intervalIntegral.integral_same]
        | succ d ih =>
          have hYd : Y + 1 ≤ Y + 1 + d := by omega
          rw [show Y + 1 + (d + 1) = (Y + 1 + d) + 1 by omega, Finset.sum_Ico_succ_top hYd, ih hYd,
            show (Y + 1 + d + 1 - 1 : ℕ) = Y + 1 + d by omega]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by linarith [hY_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (Nat.cast_le.mpr (by omega)))
            ((ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by have : (0 : ℝ) < ((Y + 1 + d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                         linarith [this, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
              (Nat.cast_le.mpr (by omega)))
      have hY1_le_RY : Y + 1 ≤ R * Y := by omega
      have hle_top : (Y : ℝ) ≤ ((R * Y - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hRY_gt_Y
      have hint_tot : (∫ u in (Y : ℝ)..((R * Y - 1 : ℕ) : ℝ), u ^ (-(2 * σ) - 1)) ≤
          (1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)) := by
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ) - 1)) volume
            (Y : ℝ) ((R * Y - 1 : ℕ) : ℝ) :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith [hY_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_top
        have hd : ∀ u ∈ Set.uIcc (Y : ℝ) ((R * Y - 1 : ℕ) : ℝ),
            HasDerivAt (fun y : ℝ => y ^ (-(2 * σ)) / (-(2 * σ))) (u ^ (-(2 * σ) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hle_top] at hu
          exact ((Real.hasDerivAt_rpow_const (p := -(2 * σ))
            (Or.inl (lt_of_lt_of_le hY_pos hu.1).ne')).div_const (-(2 * σ))).congr_deriv
            (mul_div_cancel_left₀ _ (by linarith))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have htop_np : (((R * Y - 1 : ℕ) : ℝ)) ^ (-(2 * σ)) / (-(2 * σ)) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
        have hbot_eq : -((Y : ℝ) ^ (-(2 * σ)) / (-(2 * σ))) = (1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)) := by
          field_simp [hσ0.ne']
        linarith
      have htail_le := (Finset.sum_le_sum hstep_i).trans ((hadj_r (R * Y) hY1_le_RY).le.trans hint_tot)
      linarith [hfirst, htail_le,
        show (Y : ℝ) ^ (-(2 * σ)) + (1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)) =
          (1 + 1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)) by ring]
    have hpow_le : (Y : ℝ) ^ (-(2 * σ)) ≤ (Y : ℝ) ^ (1 - 2 * σ - α) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
    calc ‖∑ n ∈ Finset.Ico Y (R * Y),
            ((n : ℂ) ^ (-s) - ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (u : ℂ) ^ (-s))‖
        ≤ ∑ n ∈ Finset.Ico Y (R * Y), (‖s‖ * (n : ℝ) ^ (-(2 * σ) - 1)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hunit_step)
      _ = ‖s‖ * ∑ n ∈ Finset.Ico Y (R * Y), (n : ℝ) ^ (-(2 * σ) - 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖s‖ * ((1 + 1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ))) :=
          mul_le_mul_of_nonneg_left hsum_rpow (norm_nonneg s)
      _ ≤ (1 + ‖s‖ * (1 + 1 / (2 * σ))) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
          have : ‖s‖ * ((1 + 1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ))) ≤
              ‖s‖ * (1 + 1 / (2 * σ)) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
            have hc : 0 ≤ ‖s‖ * (1 + 1 / (2 * σ)) := by positivity
            calc ‖s‖ * ((1 + 1 / (2 * σ)) * (Y : ℝ) ^ (-(2 * σ)))
                = (‖s‖ * (1 + 1 / (2 * σ))) * (Y : ℝ) ^ (-(2 * σ)) := by ring
              _ ≤ (‖s‖ * (1 + 1 / (2 * σ))) * (Y : ℝ) ^ (1 - 2 * σ - α) :=
                  mul_le_mul_of_nonneg_left hpow_le hc
          have hnn : 0 ≤ (Y : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_nonneg hY_pos.le _
          linarith
  -- Combine `hunit_sum_bd` and `hsbp_E`.
  have hsplit_vm :
      ratioVonMangoldtMode R s Y - ratioSmoothMode R s Y =
        ((∑ n ∈ Finset.Ico Y (R * Y), (n : ℂ) ^ (-s)) - ratioSmoothMode R s Y) +
          ∑ n ∈ Finset.Ico Y (R * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    unfold ratioVonMangoldtMode
    have hc : ∀ n ∈ Finset.Ico Y (R * Y),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
          (n : ℂ) ^ (-s) + ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
      intro n hn
      rw [hvm_step n (le_trans hY1 (Finset.mem_Ico.mp hn).1)]
      push_cast; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    ring
  rw [hsplit_vm]
  have hpow_θ_le : (Y : ℝ) ^ (θ - 2 * σ) ≤ (Y : ℝ) ^ (1 - 2 * σ - α) :=
    Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
  have hpow_comb : (Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ)) = (Y : ℝ) ^ (θ - 2 * σ) := by
    rw [← Real.rpow_add hY_pos, ← sub_eq_add_neg]
  have hb_top : ‖(E_psi (R * Y - 1) : ℂ) * ((R * Y - 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    have hp1 : (0 : ℝ) < ((R * Y - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp1, Complex.neg_re, hs_re]
    calc |E_psi (R * Y - 1)| * ((R * Y - 1 : ℕ) : ℝ) ^ (-(2 * σ))
        ≤ (C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ) * (Y : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul (hE_bd (R * Y - 1) (by omega) (by omega))
            (Real.rpow_le_rpow_of_nonpos hY_pos (Nat.cast_le.mpr hRY_gt_Y) (by linarith))
            (Real.rpow_nonneg hp1.le _) (by positivity)
      _ = C_psi * (R : ℝ) ^ θ * ((Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ))) := by ring
      _ ≤ C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ (1 - 2 * σ - α) := by
          rw [hpow_comb]; exact mul_le_mul_of_nonneg_left hpow_θ_le (by positivity)
  have hb_bot : ‖(E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s)‖ ≤
      C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, Complex.neg_re, hs_re]
    calc |E_psi (Y - 1)| * (Y : ℝ) ^ (-(2 * σ))
        ≤ (C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ) * (Y : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul (hE_bd (Y - 1) (by omega) (le_trans (by omega : Y - 1 ≤ Y)
              (Nat.le_mul_of_pos_left Y (by omega))))
            le_rfl (Real.rpow_nonneg hY_pos.le _) (by positivity)
      _ = C_psi * (R : ℝ) ^ θ * ((Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ))) := by ring
      _ ≤ C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ (1 - 2 * σ - α) := by
          rw [hpow_comb]; exact mul_le_mul_of_nonneg_left hpow_θ_le (by positivity)
  have hb_mid : ‖∑ n ∈ Finset.Ico Y (R * Y - 1),
      (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
      (R : ℝ) * C_psi * (R : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) := by
    have hcard_le : ((Finset.Ico Y (R * Y - 1)).card : ℝ) ≤ (R : ℝ) * (Y : ℝ) := by
      have hc : (Finset.Ico Y (R * Y - 1)).card ≤ R * Y := by rw [Nat.card_Ico]; omega
      exact_mod_cast hc
    calc ‖∑ n ∈ Finset.Ico Y (R * Y - 1),
            (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ _n ∈ Finset.Ico Y (R * Y - 1),
            ((C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ) * ((1 + |ω|) * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          obtain ⟨hnY, hn_hi⟩ := Finset.mem_Ico.mp hn
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hE_bd n (le_trans hY1 hnY) (by omega))
            ((hstep_s n hnY).trans (mul_le_mul_of_nonneg_right hs_norm (Real.rpow_nonneg hY_pos.le _)))
            (norm_nonneg _) (by positivity)
      _ = ((Finset.Ico Y (R * Y - 1)).card : ℝ) *
            ((C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ) * ((1 + |ω|) * (Y : ℝ) ^ (-(2 * σ) - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((R : ℝ) * (Y : ℝ)) *
            ((C_psi * (R : ℝ) ^ θ * (Y : ℝ) ^ θ) * ((1 + |ω|) * (Y : ℝ) ^ (-(2 * σ) - 1))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (R : ℝ) * C_psi * (R : ℝ) ^ θ * (1 + |ω|) *
            ((Y : ℝ) * (Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ) - 1)) := by ring
      _ = (R : ℝ) * C_psi * (R : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (θ - 2 * σ) := by
          have hy3 : (Y : ℝ) * (Y : ℝ) ^ θ * (Y : ℝ) ^ (-(2 * σ) - 1) = (Y : ℝ) ^ (θ - 2 * σ) := by
            rw [show θ - 2 * σ = (1 + θ) + (-(2 * σ) - 1) by ring,
              Real.rpow_add hY_pos, Real.rpow_add hY_pos, Real.rpow_one]
          rw [hy3]
      _ ≤ (R : ℝ) * C_psi * (R : ℝ) ^ θ * (1 + |ω|) * (Y : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_left hpow_θ_le (by positivity)
  have htri_all := norm_add_le
    ((∑ n ∈ Finset.Ico Y (R * Y), (n : ℂ) ^ (-s)) - ratioSmoothMode R s Y)
    (∑ n ∈ Finset.Ico Y (R * Y), ((E_psi n - E_psi (n - 1) : ℝ) : ℂ) * (n : ℂ) ^ (-s))
  rw [hsbp_E] at htri_all ⊢
  have htri_e1 := norm_add_le
    ((E_psi (R * Y - 1) : ℂ) * ((R * Y - 1 : ℕ) : ℂ) ^ (-s) - (E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
    (∑ n ∈ Finset.Ico Y (R * Y - 1), (E_psi n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)))
  have htri_e2 := norm_sub_le
    ((E_psi (R * Y - 1) : ℂ) * ((R * Y - 1 : ℕ) : ℂ) ^ (-s))
    ((E_psi (Y - 1) : ℂ) * (Y : ℂ) ^ (-s))
  have h1_le_w : (1 : ℝ) ≤ 1 + |ω| := by linarith [abs_nonneg ω]
  have hu_le : (1 + ‖s‖ * (1 + 1 / (2 * σ))) ≤ (2 + (1 + 1 / (2 * σ))) * (1 + |ω|) := by
    have hpos_c : 0 ≤ 1 + 1 / (2 * σ) := by positivity
    nlinarith only [hs_norm, h1_le_w, hpos_c]
  have h2_le : 2 * (C_psi * (R : ℝ) ^ θ) ≤ 2 * C_psi * (R : ℝ) ^ θ * (1 + |ω|) := by
    have hpos_r : 0 ≤ C_psi * (R : ℝ) ^ θ := by positivity
    nlinarith only [h1_le_w, hpos_r]
  have hY_nn : 0 ≤ (Y : ℝ) ^ (1 - 2 * σ - α) := Real.rpow_nonneg hY_pos.le _
  dsimp only [K_R]
  nlinarith only [htri_all, htri_e1, htri_e2, hunit_sum_bd, hb_top, hb_bot, hb_mid,
    hu_le, h2_le, hY_nn, h1_le_w]

/-- **All-strip single-frequency coprime-ratio `(R = 2, 3)` shift-free mode `IsRuler`
(`0 < σ < 1 / 2`, `ω ∈ ℝ`):**
at **any** single frequency `ω ∈ ℝ` (including `ω = 0`, real `s = 2σ ∈ (0, 1)`), joint dyadic
(`[X, 2X)`) and triadic (`[X, 3X)`) shift-free mode decay has empty blind-lattice intersection via
`3^a ≠ 2^b` (`a, b ≥ 1`) and forms an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`. -/
theorem isRuler_dyadicTriadicModeWidthReading
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (DyadicTriadicModeWidthReading σ ω) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup => ⟨fun α hα0 hα_lt => ?_, fun α hα0 hα_lt => ?_⟩, fun ⟨h2, h3⟩ => ?_⟩
  · obtain ⟨K₂, hK₂_pos, hK₂⟩ := ratioMode_bound_of_zeroReSup_lt (by omega : 2 ≤ 2)
      hσ0 hσ1 hα0 (by linarith) (by linarith)
    exact ⟨K₂ * (1 + |ω|), by positivity, fun X hX2 => hK₂ ω X hX2⟩
  · obtain ⟨K₃, hK₃_pos, hK₃⟩ := ratioMode_bound_of_zeroReSup_lt (by omega : 2 ≤ 3)
      hσ0 hσ1 hα0 (by linarith) (by linarith)
    exact ⟨K₃ * (1 + |ω|), by positivity, fun X hX2 => hK₃ ω X hX2⟩
  · by_contra hgt
    replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
    set b_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
    obtain ⟨ρ, hρ_gt, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup (b := b_mid)
      (by dsimp only [b_mid]; linarith) (by dsimp only [b_mid]; linarith)
    set α : ℝ := 1 - b_mid
    have hα0 : 0 < α := by
      have := _root_.RHTower.zeroReSup_le_one; dsimp only [α, b_mid]; linarith
    have hα_lt : α < 1 / 2 - β := by dsimp only [α, b_mid]; linarith
    have hα_half : α < 1 / 2 := by linarith
    obtain ⟨K₂, hK₂_pos, hK₂⟩ := h2 α hα0 hα_lt
    obtain ⟨K₃, hK₃_pos, hK₃⟩ := h3 α hα0 hα_lt
    obtain ⟨_, k₂, hk₂0, him₂⟩ := zeta_zero_mem_ratioBlindLattice_of_modeBound
      (by omega : 2 ≤ 2) hσ0 hσ1 ω hα0 hα_half hK₂_pos hK₂ (by dsimp only [α]; linarith) hζ
    obtain ⟨_, k₃, hk₃0, him₃⟩ := zeta_zero_mem_ratioBlindLattice_of_modeBound
      (by omega : 2 ≤ 3) hσ0 hσ1 ω hα0 hα_half hK₃_pos hK₃ (by dsimp only [α]; linarith) hζ
    -- From `ω + 2π k₂ / log 2 = ω + 2π k₃ / log 3`, deduce `|k₂| log 3 = |k₃| log 2`, so `3^|k₂| = 2^|k₃|`.
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hrat : (k₂ : ℝ) / Real.log 2 = (k₃ : ℝ) / Real.log 3 := by
      have h1 : 2 * Real.pi * ((k₂ : ℝ) / Real.log 2) = 2 * Real.pi * ((k₃ : ℝ) / Real.log 3) := by
        norm_num at him₂ him₃
        linarith [him₂, him₃,
          show 2 * Real.pi * ((k₂ : ℝ) / Real.log 2) = 2 * Real.pi * (k₂ : ℝ) / Real.log 2 from
            (mul_div_assoc _ _ _).symm,
          show 2 * Real.pi * ((k₃ : ℝ) / Real.log 3) = 2 * Real.pi * (k₃ : ℝ) / Real.log 3 from
            (mul_div_assoc _ _ _).symm]
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1
    have habs_rat := congrArg abs hrat
    rw [abs_div, abs_div, abs_of_pos hlog2_pos, abs_of_pos hlog3_pos,
      div_eq_div_iff hlog2_pos.ne' hlog3_pos.ne'] at habs_rat
    set a : ℕ := k₂.natAbs
    set b : ℕ := k₃.natAbs
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk₂0)
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk₃0)
    have ha_cast : |(k₂ : ℝ)| = (a : ℝ) := by
      dsimp only [a]; rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    have hb_cast : |(k₃ : ℝ)| = (b : ℝ) := by
      dsimp only [b]; rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [ha_cast, hb_cast] at habs_rat
    have hexp_eq : Real.exp ((a : ℝ) * Real.log 3) = Real.exp ((b : ℝ) * Real.log 2) :=
      congrArg Real.exp habs_rat
    rw [mul_comm (a : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
      mul_comm (b : ℝ), Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast] at hexp_eq
    have hnat_eq : 3 ^ a = 2 ^ b := by exact_mod_cast hexp_eq
    have hmod_odd : (3 ^ a) % 2 = 1 := by
      clear hnat_eq hexp_eq habs_rat
      induction a with
      | zero => simp
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have hmod_even : (2 ^ b) % 2 = 0 := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hb1
      rw [hc, pow_add, pow_one, Nat.mul_mod_right]
    omega

/-- **All-strip single-frequency coprime-ratio `(R = 2, 3)` `RiemannHypothesis` equivalence
(`0 < σ < 1 / 2`, `ω ∈ ℝ`).** -/
theorem dyadicTriadicModeWidthReading_zero_iff_riemannHypothesis
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ω : ℝ) :
    DyadicTriadicModeWidthReading σ ω 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_dyadicTriadicModeWidthReading hσ0 hσ1 ω 0 ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

/-! ### Part 4: All-Strip Shift-Free Compact-Clock-Window `L¹([t₁, t₂])` and `L²([t₁, t₂])` Pure Type-II `IsRuler`s -/

/-- Elementary positivity lemma on `[t₁, t₂]` (`t₁ < t₂`): a continuous nonnegative function with
zero interval integral vanishes identically on `[t₁, t₂]`. -/
lemma eq_zero_on_Icc_of_lt_of_integral_eq_zero {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (hf_cont : Continuous f) (hf_nn : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ f t)
    (hint0 : (∫ t in t₁..t₂, f t) = 0) :
    ∀ t ∈ Set.Icc t₁ t₂, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hf_nn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f t₀ / 2) (half_pos hpos)
  set a : ℝ := max t₁ (t₀ - δ / 2)
  set b : ℝ := min t₂ (t₀ + δ / 2)
  have ht1_a : t₁ ≤ a := le_max_left _ _
  have hb_t2 : b ≤ t₂ := min_le_left _ _
  have ha_lt_b : a < b := by
    dsimp only [a, b]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨ht, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hfloor : ∀ t ∈ Set.Icc a b, f t₀ / 2 ≤ f t := by
    intro t ht_ab
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₀ - δ / 2 ≤ t := le_trans (le_max_right _ _) ht_ab.1
      have h2 : t ≤ t₀ + δ / 2 := le_trans ht_ab.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hlt_half : |f t - f t₀| < f t₀ / 2 := by
      simpa [Real.dist_eq] using hδ_ball hdist
    linarith [(abs_lt.mp hlt_half).1]
  have hsub_int : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) ha_lt_b.le
      intervalIntegrable_const (hf_cont.intervalIntegrable a b) hfloor
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable t₁ a) (hf_cont.intervalIntegrable a b)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable t₁ b) (hf_cont.intervalIntegrable b t₂)
  have hnn1 : 0 ≤ ∫ t in t₁..a, f t :=
    intervalIntegral.integral_nonneg ht1_a fun t ht_m => hf_nn t ⟨ht_m.1, ht_m.2.trans (ha_lt_b.le.trans hb_t2)⟩
  have hnn3 : 0 ≤ ∫ t in b..t₂, f t :=
    intervalIntegral.integral_nonneg hb_t2 fun t ht_m => hf_nn t ⟨(ht1_a.trans ha_lt_b.le).trans ht_m.1, ht_m.2⟩
  have hpos_mid : 0 < (b - a) * (f t₀ / 2) := mul_pos (sub_pos.mpr ha_lt_b) (half_pos hpos)
  linarith

/-- **All-strip shift-free compact-clock-window `L¹([t₁, t₂])` pure Type-II `IsRuler`
(`0 < σ < 1 / 2`, `t₁ < t₂`, `k₀ ≠ 0`):**
across the **entire** open strip `0 < σ < 1 / 2` (eliminating the `σ ≤ 1 / 4` cap, eliminating
Route `CBH`'s unknown endpoint shift functions `(c₁(t), c₀)`, and eliminating `0 ∉ [t₁, t₂]`),
`BalancedJetClearedClockL1TypeIIReading σ t₁ t₂ k₀` is an exact `IsRuler` for `zetaZeroWidth`
on `[0, 1 / 2)`. -/
theorem isRuler_allStrip_balancedJetClearedClockL1TypeIIReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedClockL1TypeIIReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  refine ⟨fun hsup => (clockL1_of_zeroReSup_le hσ0 hσ1 ht k₀ hβ_half hsup).1,
    fun hL1 => ?_⟩
  by_contra hgt
  replace hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hgt
  set b_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
  obtain ⟨ρ, hρ_gt, hζ⟩ := exists_zeta_zero_gt_of_lt_zeroReSup (b := b_mid)
    (by dsimp only [b_mid]; linarith) (by dsimp only [b_mid]; linarith)
  set α : ℝ := 1 - b_mid
  have hα0 : 0 < α := by
    have := _root_.RHTower.zeroReSup_le_one; dsimp only [α, b_mid]; linarith
  have hα_lt : α < 1 / 2 - β := by dsimp only [α, b_mid]; linarith
  have hα_half : α < 1 / 2 := by linarith
  obtain ⟨K_II, hKII_pos, hKII⟩ := hL1 α hα0 hα_lt
  -- Combine `L¹([t₁, t₂])` Type-II decay with Cycle 25's unconditional Type-I decay.
  let ω_fn : ℝ → ℝ := fun τ => -((k₀ : ℝ) * τ)
  have hω_cont : Continuous ω_fn := (continuous_const.mul continuous_id).neg
  set Ω : ℝ := |(k₀ : ℝ)| * max |t₁| |t₂|
  have hΩ_nn : 0 ≤ Ω := by dsimp only [Ω]; positivity
  have hΩ_bd : ∀ τ ∈ Set.Icc t₁ t₂, |ω_fn τ| ≤ Ω := by
    intro τ hτ
    dsimp only [ω_fn]; rw [abs_neg, abs_mul]
    have hτ_abs : |τ| ≤ max |t₁| |t₂| := abs_le.mpr
      ⟨by have := neg_le_abs t₁; linarith [hτ.1, this, le_max_left |t₁| |t₂|],
       by have := le_abs_self t₂; linarith [hτ.2, this, le_max_right |t₁| |t₂|]⟩
    exact mul_le_mul_of_nonneg_left hτ_abs (abs_nonneg _)
  let s_fn : ℝ → ℂ := fun τ => ((2 * σ : ℝ) : ℂ) + (ω_fn τ : ℂ) * Complex.I
  set u : ℝ := (1 - α) / 3
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have huv : u + u < 1 - α := by dsimp only [u]; linarith
  obtain ⟨K_I, hKI_pos, hKI⟩ :=
    unconditional_jetClearedModeTypeI_power_bound hσ0 hσ1 hu0 hu0 hα0 hα_half huv
  have hlim_u : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - u)) atTop atTop :=
    (tendsto_rpow_atTop (by dsimp only [u]; linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop 2).and (hlim_u.eventually_ge_atTop 2))
  let pad_vm (k : ℕ) : ℝ :=
    ((∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ)) +
      2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ)) *
    (k : ℝ) ^ (2 * σ + α - 1)
  have hpad_nn : ∀ k : ℕ, 0 ≤ pad_vm k := fun k => by
    dsimp only [pad_vm]
    have h1 : 0 ≤ ∑ n ∈ Finset.Ico k (2 * k), (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ 2 * (k : ℝ) ^ (1 - 2 * σ) / (1 - 2 * σ) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (by linarith)
    exact mul_nonneg (add_nonneg h1 h2) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  set K_d : ℝ := K_II + (t₂ - t₁) * K_I * (1 + Ω) +
    (t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1
  have hKd_pos : 0 < K_d := by
    dsimp only [K_d]
    have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
    positivity
  have hdyad_L1 : ∀ X : ℕ, 2 ≤ X →
      (∫ τ in t₁..t₂, ‖ratioVonMangoldtMode 2 (s_fn τ) X - ratioSmoothMode 2 (s_fn τ) X‖) ≤
        K_d * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro X hX2
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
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
      have hcont_II : Continuous (fun τ : ℝ => ‖jetClearedDyadicTypeIIMode U_X U_X (s_fn τ) X‖) :=
        (continuous_jetClearedMode_pieces hX1 σ hω_cont).2.2.norm
      have hpt_tau : ∀ τ ∈ Set.Icc t₁ t₂,
          ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            (K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α) +
              ‖jetClearedDyadicTypeIIMode U_X U_X (s_fn τ) X‖ := by
        intro τ hτ
        have hdecomp := dyadicVonMangoldtMode_eq_jetClearedTypeI_add_typeII hUX_lt U_X (s_fn τ)
        have heq : CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X =
            (jetClearedDyadicTypeIMode U_X U_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X) +
              jetClearedDyadicTypeIIMode U_X U_X (s_fn τ) X := by rw [hdecomp]; ring
        rw [heq]
        have htri := norm_add_le
          (jetClearedDyadicTypeIMode U_X U_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X)
          (jetClearedDyadicTypeIIMode U_X U_X (s_fn τ) X)
        have hbI_raw :
            ‖jetClearedDyadicTypeIMode U_X U_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
              K_I * (1 + |ω_fn τ|) * (X : ℝ) ^ (1 - 2 * σ - α) := hKI (ω_fn τ) X hX2
        have hw_le_Ω : 1 + |ω_fn τ| ≤ 1 + Ω := by linarith only [hΩ_bd τ hτ]
        have hbI :
            ‖jetClearedDyadicTypeIMode U_X U_X (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
              K_I * (1 + Ω) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          hbI_raw.trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_le_Ω hKI_pos.le)
              (Real.rpow_nonneg hX_pos.le _))
        linarith
      let c_I0 : ℝ := (K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α)
      have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
        (hcont_vm.intervalIntegrable t₁ t₂)
        ((intervalIntegrable_const (c := c_I0)).add (hcont_II.intervalIntegrable t₁ t₂)) hpt_tau
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := c_I0))
          (hcont_II.intervalIntegrable t₁ t₂),
        intervalIntegral.integral_const, smul_eq_mul] at hm
      have hsfn_rw : ∀ τ : ℝ, s_fn τ =
          (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
        intro τ; dsimp only [s_fn, ω_fn]; push_cast; ring
      have hbII : (∫ τ in t₁..t₂, ‖jetClearedDyadicTypeIIMode U_X U_X (s_fn τ) X‖) ≤
          K_II * (X : ℝ) ^ (1 - 2 * σ - α) := by
        have hKII_X :
            (∫ τ in t₁..t₂,
              ‖jetClearedDyadicTypeIIMode U_X U_X
                (((2 * σ : ℝ) : ℂ) - (((k₀ : ℝ) * τ : ℝ) : ℂ) * Complex.I) X‖) ≤
            K_II * (X : ℝ) ^ (1 - 2 * σ - α) := hKII X hX2
        simp_rw [hsfn_rw]; exact hKII_X
      have hextra : 0 ≤ ((t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) *
          (X : ℝ) ^ (1 - 2 * σ - α) :=
        mul_nonneg (by
          have : 0 ≤ ∑ k ∈ Finset.range X₁, pad_vm k := Finset.sum_nonneg fun k _ => hpad_nn k
          positivity) (Real.rpow_nonneg hX_pos.le _)
      dsimp only [K_d]
      linarith [hm, hbII, hextra,
        show (t₂ - t₁) * ((K_I * (1 + Ω)) * (X : ℝ) ^ (1 - 2 * σ - α)) +
            K_II * (X : ℝ) ^ (1 - 2 * σ - α) +
            ((t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) =
          (K_II + (t₂ - t₁) * K_I * (1 + Ω) +
            (t₂ - t₁) * (∑ k ∈ Finset.range X₁, pad_vm k) + 1) * (X : ℝ) ^ (1 - 2 * σ - α) by ring]
    · have hmem : X ∈ Finset.range X₁ := Finset.mem_range.mpr (Nat.lt_of_not_ge hge)
      have hle_sum : pad_vm X ≤ ∑ k ∈ Finset.range X₁, pad_vm k :=
        Finset.single_le_sum (f := pad_vm) (fun k _ => hpad_nn k) hmem
      have hpt_le : ∀ τ ∈ Set.Icc t₁ t₂,
          ‖CriticalBorn.dyadicVonMangoldtMode (s_fn τ) X - CriticalBorn.dyadicSmoothMode (s_fn τ) X‖ ≤
            pad_vm X * (X : ℝ) ^ (1 - 2 * σ - α) := by
        intro τ _
        have hs_re : (s_fn τ).re = 2 * σ := by simp [s_fn]
        have h1s_ne : 1 - s_fn τ ≠ 0 := by
          intro h0; have := congrArg Complex.re h0
          rw [Complex.sub_re, Complex.one_re, hs_re, Complex.zero_re] at this; linarith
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
            exact ((hasDerivAt_ofReal_cpow_pos_r (c := 1 - s_fn τ)
              (lt_of_lt_of_le hX_pos hv.1)).div_const (1 - s_fn τ)).congr_deriv
              (by rw [show (1 : ℂ) - s_fn τ - 1 = -(s_fn τ) by ring, mul_div_cancel_left₀ _ h1s_ne])
          have hint_eq : (∫ v in (X : ℝ)..(2 * (X : ℝ)), (v : ℂ) ^ (-(s_fn τ))) =
              CriticalBorn.dyadicSmoothMode (s_fn τ) X := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_v hcont_v,
              ofReal_mul_cpow_r zero_lt_two hX_pos (1 - s_fn τ)]
            simp only [Complex.ofReal_ofNat, Complex.ofReal_natCast, CriticalBorn.dyadicSmoothMode]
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
        have : 0 ≤ K_II + (t₂ - t₁) * K_I * (1 + Ω) := by positivity
        nlinarith
      exact hm.trans (mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hX_pos.le _))
  -- Choose `φ(τ) = star (ratioMellinSymbol 2 (ρ - s_fn τ))`.
  let φ_star : ℝ → ℂ := fun τ => star (ratioMellinSymbol 2 (ρ - s_fn τ))
  have hs_cont : Continuous s_fn :=
    continuous_const.add ((Complex.continuous_ofReal.comp hω_cont).mul continuous_const)
  have hΦ2_cont : Continuous (ratioMellinSymbol 2) :=
    (differentiable_ratioMellinSymbol (by omega : 2 ≤ 2)).1.continuous
  have hφ_cont : Continuous φ_star :=
    continuous_star.comp (hΦ2_cont.comp (continuous_const.sub hs_cont))
  have hw0 := weightedRatioSymbol_eq_zero_of_zeta_eq_zero (by omega : 2 ≤ 2) hσ0 hσ1
    ht hΩ_nn hω_cont hΩ_bd hφ_cont hα0 hα_half hKd_pos hdyad_L1
    (by dsimp only [α]; linarith) hζ
  -- Extract `(∫ τ in t₁..t₂, ‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2) = 0`.
  have hint_normSq :
      (∫ τ in t₁..t₂, ‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2) = 0 := by
    have hre0 := congrArg Complex.re hw0
    rw [Complex.zero_re] at hre0
    unfold weightedRatioSymbol at hre0
    have hpt_re : ∀ τ : ℝ,
        φ_star τ * ratioMellinSymbol 2 (ρ - s_fn τ) =
          ((‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2 : ℝ) : ℂ) := by
      intro τ
      dsimp only [φ_star]
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcongr_re :
        (∫ τ in t₁..t₂, φ_star τ * ratioMellinSymbol 2 (ρ - s_fn τ)) =
          ∫ τ in t₁..t₂, ((‖ratioMellinSymbol 2 (ρ - s_fn τ)‖ ^ 2 : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun τ _ => hpt_re τ
    rw [hcongr_re, intervalIntegral.integral_ofReal, Complex.ofReal_re] at hre0
    exact hre0
  have hall_zero := eq_zero_on_Icc_of_lt_of_integral_eq_zero ht
    ((hΦ2_cont.comp (continuous_const.sub hs_cont)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hint_normSq
  -- Evaluate at `τ₁ = t₁` and `τ₂ = t₁ + min ((t₂ - t₁) / 2) (π / (|k₀| * log 2)) ∈ (t₁, t₂]`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk0_abs_pos : 0 < |(k₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₀)
  set δ_t : ℝ := min ((t₂ - t₁) / 2) (Real.pi / (|(k₀ : ℝ)| * Real.log 2))
  have hδ_pos : 0 < δ_t := lt_min (half_pos hdt_pos) (by positivity)
  have hδ_le : δ_t ≤ t₂ - t₁ := (min_le_left _ _).trans (by linarith)
  set τ₂ : ℝ := t₁ + δ_t
  have h0_t1 : ratioMellinSymbol 2 (ρ - s_fn t₁) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero t₁ ⟨le_rfl, ht.le⟩))
  have h0_t2 : ratioMellinSymbol 2 (ρ - s_fn τ₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hall_zero τ₂ ⟨by dsimp only [τ₂]; linarith,
      by dsimp only [τ₂]; linarith⟩))
  obtain ⟨m₁, _, hm₁⟩ := (ratioMellinSymbol_eq_zero_iff (by omega : 2 ≤ 2)).mp h0_t1
  obtain ⟨m₂, _, hm₂⟩ := (ratioMellinSymbol_eq_zero_iff (by omega : 2 ≤ 2)).mp h0_t2
  have hdiff_s : s_fn τ₂ - s_fn t₁ = (ρ - s_fn t₁) - (ρ - s_fn τ₂) := by ring
  have him_diff := congrArg Complex.im hdiff_s
  rw [hm₁, hm₂] at him_diff
  simp only [s_fn, ω_fn, Nat.cast_ofNat, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
    add_zero, zero_add] at him_diff
  -- `-(k₀ * δ_t) = 2π (m₁ - m₂) / log 2`, impossible since `0 < |k₀| * δ_t ≤ π / log 2 < 2π / log 2`.
  have hrel : -((k₀ : ℝ) * δ_t) = 2 * Real.pi * ((m₁ - m₂ : ℤ) : ℝ) / Real.log 2 := by
    have h1 : -((k₀ : ℝ) * τ₂) - -((k₀ : ℝ) * t₁) = -((k₀ : ℝ) * δ_t) := by
      dsimp only [τ₂]; ring
    rw [h1] at him_diff
    push_cast
    field_simp [hlog2_pos.ne'] at him_diff ⊢
    linarith
  have habs_rel := congrArg abs hrel
  rw [abs_neg, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos, abs_of_pos hδ_pos] at habs_rel
  have hprod_pos : 0 < |(k₀ : ℝ)| * δ_t := mul_pos hk0_abs_pos hδ_pos
  have hprod_le : |(k₀ : ℝ)| * δ_t ≤ Real.pi / Real.log 2 := by
    have h1 : δ_t ≤ Real.pi / (|(k₀ : ℝ)| * Real.log 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hk0_abs_pos.le
    have heq : |(k₀ : ℝ)| * (Real.pi / (|(k₀ : ℝ)| * Real.log 2)) = Real.pi / Real.log 2 := by
      field_simp [hk0_abs_pos.ne', hlog2_pos.ne']
    rwa [heq] at h2
  rcases eq_or_ne (m₁ - m₂) 0 with hzero | hnz
  · rw [hzero] at habs_rel; simp at habs_rel
    rcases habs_rel with h | h
    · exact hk₀ h
    · linarith
  · have hm_ge1 : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnz
    have hrhs_ge : 2 * Real.pi / Real.log 2 ≤ 2 * Real.pi * |((m₁ - m₂ : ℤ) : ℝ)| / Real.log 2 := by
      rw [div_le_div_iff_of_pos_right hlog2_pos]
      nlinarith [Real.pi_pos, hm_ge1]
    have hpi_lt : Real.pi / Real.log 2 < 2 * Real.pi / Real.log 2 := by
      rw [div_lt_div_iff_of_pos_right hlog2_pos]; linarith [Real.pi_pos]
    linarith

/-- **All-strip shift-free compact-clock-window `L²([t₁, t₂])` pure Type-II `IsRuler`
(`0 < σ < 1 / 2`, `t₁ < t₂`, `k₀ ≠ 0`):**
across **all** `0 < σ < 1 / 2`, **all** `t₁ < t₂` (including `0 ∈ [t₁, t₂]`), and **all**
`k₀ ∈ ℤ \ {0}`, `BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀` is an exact `IsRuler` for
`zetaZeroWidth` on `[0, 1 / 2)` with zero shift profile `(c₁ ≡ 0, c₀ = 0)`. -/
theorem isRuler_allStrip_balancedJetClearedClockL2TypeIIReading
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) (BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht
  rw [isRuler_allStrip_balancedJetClearedClockL1TypeIIReading hσ0 hσ1 ht hk₀ β hβ]
  constructor
  · intro hL1
    have hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
      have hw := (isRuler_allStrip_balancedJetClearedClockL1TypeIIReading hσ0 hσ1 ht hk₀ β hβ).mpr hL1
      rwa [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
        ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)] at hw
    exact (clockL1_of_zeroReSup_le hσ0 hσ1 ht k₀ hβ_half hsup).2.1
  · intro hL2 α hα0 hα_lt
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
      have hnn : 0 ≤ (f_norm t - ε) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (1 / (2 * ε)) * (f_norm t ^ 2) + ε / 2 - f_norm t =
          (f_norm t - ε) ^ 2 / (2 * ε) := by
        field_simp [hε_pos.ne']; try ring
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
        dsimp only [ε]; rw [mul_comm 2 (1 - 2 * σ - α), Real.rpow_mul hX_pos.le, Real.rpow_two]
      rwa [hpow2] at h
    have h1 : (1 / (2 * ε)) * (∫ t in t₁..t₂, f_norm t ^ 2) ≤ (K₂ / 2) * ε := by
      calc (1 / (2 * ε)) * (∫ t in t₁..t₂, f_norm t ^ 2)
          ≤ (1 / (2 * ε)) * (K₂ * ε ^ 2) := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = (K₂ / 2) * ε := by field_simp [hε_pos.ne']; try ring
    calc (∫ t in t₁..t₂, f_norm t)
        ≤ (K₂ / 2) * ε + (t₂ - t₁) * (ε / 2) := by linarith
      _ = ((K₂ + (t₂ - t₁)) / 2) * ε := by ring

/-- **Unconditional Stage-3 seed (`β = 29993 / 80000`) for `BalancedJetClearedClockL2TypeIIReading`
across the entire open strip `0 < σ < 1 / 2`, `t₁ < t₂`, `k₀ ≠ 0`.** -/
theorem allStrip_balancedJetClearedClockL2TypeIIReading_sub_69993_seed
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le (by norm_num),
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by norm_num)]
    have := zeroReSup_le_69993_div_80000
    linarith
  exact (isRuler_allStrip_balancedJetClearedClockL2TypeIIReading hσ0 hσ1 ht hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le

/-- **All-strip shift-free compact-window `L²` pure Type-II `RiemannHypothesis` equivalence
(`0 < σ < 1 / 2`, `t₁ < t₂`, `k₀ ≠ 0`):**
`BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis`, requiring zero endpoint
shift functions `(c₁ ≡ 0, c₀ = 0)` and no `0 ∉ [t₁, t₂]` restriction. -/
theorem allStrip_balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ht : t₁ < t₂)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BalancedJetClearedClockL2TypeIIReading σ t₁ t₂ k₀ 0 ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero,
    (isRuler_allStrip_balancedJetClearedClockL2TypeIIReading hσ0 hσ1 ht hk₀ 0
      ⟨le_rfl, by norm_num⟩).symm]
  exact ⟨fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg,
    fun h => by linarith⟩

#print axioms zeta_zero_mem_ratioBlindLattice_of_modeBound
#print axioms zeta_zero_mem_dyadicBlindLattice_of_modeTypeII
#print axioms isRuler_balancedJetClearedModeTypeIIReading_above_69993
#print axioms balancedJetClearedModeTypeIIReading_above_69993_zero_iff_riemannHypothesis
#print axioms isRuler_twoFrequencyJetClearedModeTypeIIReading
#print axioms twoFrequencyJetClearedModeTypeIIReading_zero_one_iff_riemannHypothesis
#print axioms isRuler_dyadicTriadicModeWidthReading
#print axioms dyadicTriadicModeWidthReading_zero_iff_riemannHypothesis
#print axioms isRuler_allStrip_balancedJetClearedClockL1TypeIIReading
#print axioms isRuler_allStrip_balancedJetClearedClockL2TypeIIReading
#print axioms allStrip_balancedJetClearedClockL2TypeIIReading_sub_69993_seed
#print axioms allStrip_balancedJetClearedClockL2TypeIIReading_zero_iff_riemannHypothesis

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
end
