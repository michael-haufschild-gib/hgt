import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BertrandAndBarbanVehovCore
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.RoughSemigroupDivisorRigidityMollifierSquareAndHuxleyDispersion
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ZetaFreeBalancedBilinearDirichletReductionAndDivisorBoundedForcing
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation
import GaloisForLFunctions.BezoutValuationIncidence.CoprimeMoebiusSigmaSumsDecay
import GaloisForLFunctions.MultiscaleMollifiedZetaField.TheZerosOfTheMollifierCondense

/-!
# Sharp-Cutoff Double-Pole Obstruction on Route RMV and Three-Way Barban–Vehov `RiemannHypothesis` Equivalence

This module connects `BertrandAndBarbanVehovCore` to the Prime Gas Route RMV, Route CBH, and Route
PGS towers on the Stage-3 residual high-ordinate strip
`1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`:

1. **Universal Bertrand Nonvanishing of `CriticalBorn.moebiusHarmonicSum` (Route CBH & RMV):**
   For every finite cutoff `U ≥ 1`, `CriticalBorn.moebiusHarmonicSum U ≠ 0` with
   `((∏_{1 ≤ d ≤ U} d) : ℝ)⁻¹ ≤ |CriticalBorn.moebiusHarmonicSum U| ≤ 1` (and `< 1` for `U ≥ 2`).
   In particular, the double-dyadic Vaughan Type-I limit `(log 2) · moebiusHarmonicSum V` never
   vanishes at any finite `V ≥ 1`.

2. **Sharp-Cutoff Double-Pole Divergence of `balancedBilinearDirichletPoly U V K (1 - s)`:**
   For all `U, V ≥ 1` and every `s ∈ ℂ` with `0 < Re s < 1` (including under `RiemannHypothesis`),
   `balancedBilinearDirichletPoly U V K (1 - s) / (K^s log K) → (M_U(1) M_V(1)) / (2 s) ≠ 0` and
   `‖balancedBilinearDirichletPoly U V K (1 - s)‖ → +∞` as `K → ∞`, refuting uniform `≤ 1 / 8`
   sharp-cutoff off-line control as `K → ∞`.

3. **Critical-Line-Free `HasStrictPrimeGasWitness` Production and Three-Way `RiemannHypothesis`
   Equivalence via Barban–Vehov Pole Annihilation:**
   Right of `1 / 2 + zetaZeroWidth` (`w ≠ 1`), `poleClearedMoebiusDirichletPoly U w → ζ(w)⁻¹`,
   `1 - ζ(w) M̃_U(w) → 0`, and `poleClearedAnalyticGen U U w → 0` as `U → ∞`. Consequently, on the
   Stage-3 residual strip `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`, `RiemannHypothesis` is
   unconditionally equivalent both to finite bilinear Barban–Vehov domination `< 1 / 4` and to
   quadratic-length (`64 (4U + 1)^2 (1 + 2 ‖w‖)^2 ≤ K + 1`) linear Barban–Vehov domination `< 3 / 4`,
   with no critical-line Gaussian excursion integral.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Set Finset
open scoped BigOperators Topology

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)

/-! ### Part 1: Universal Bertrand Nonvanishing of `CriticalBorn.moebiusHarmonicSum` -/

/-- Exact definitional agreement between `CriticalBorn.moebiusHarmonicSum` and
`harmonicMoebiusPartial`. -/
theorem moebiusHarmonicSum_eq_harmonicMoebiusPartial (U : ℕ) :
    CriticalBorn.moebiusHarmonicSum U = harmonicMoebiusPartial U :=
  rfl

/-- Quantitative Bertrand lower bound on `|CriticalBorn.moebiusHarmonicSum U|` (`U ≥ 1`). -/
theorem inv_prod_le_abs_moebiusHarmonicSum {U : ℕ} (hU : 1 ≤ U) :
    (((∏ d ∈ Finset.Icc 1 U, d : ℕ) : ℝ))⁻¹ ≤ |CriticalBorn.moebiusHarmonicSum U| :=
  inv_prod_le_abs_harmonicMoebiusPartial hU

/-- **Universal Bertrand nonvanishing of `CriticalBorn.moebiusHarmonicSum`:**
for every `U ≥ 1`, `∑_{1 ≤ d ≤ U} μ(d) / d ≠ 0`. -/
theorem moebiusHarmonicSum_ne_zero {U : ℕ} (hU : 1 ≤ U) :
    CriticalBorn.moebiusHarmonicSum U ≠ 0 :=
  harmonicMoebiusPartial_ne_zero hU

/-- Strict sub-unit bound `|CriticalBorn.moebiusHarmonicSum U| ≤ (U - 1) / U < 1` for `U ≥ 2`. -/
theorem abs_moebiusHarmonicSum_le_sub_one_div {U : ℕ} (hU : 2 ≤ U) :
    |CriticalBorn.moebiusHarmonicSum U| ≤ ((U : ℝ) - 1) / (U : ℝ) :=
  abs_harmonicMoebiusPartial_le_sub_one_div hU

/-- Uniform unit bound `|CriticalBorn.moebiusHarmonicSum U| ≤ 1` for all `U : ℕ`. -/
theorem abs_moebiusHarmonicSum_le_one (U : ℕ) :
    |CriticalBorn.moebiusHarmonicSum U| ≤ 1 :=
  abs_harmonicMoebiusPartial_le_one U

/-- Route CBH corollary: the isolated double-step dyadic Vaughan Type-I limit
`(log 2) · moebiusHarmonicSum V` is strictly nonzero at every finite cutoff `V ≥ 1`. -/
theorem log_two_mul_moebiusHarmonicSum_ne_zero {V : ℕ} (hV : 1 ≤ V) :
    Real.log 2 * CriticalBorn.moebiusHarmonicSum V ≠ 0 :=
  mul_ne_zero (Real.log_pos one_lt_two).ne' (moebiusHarmonicSum_ne_zero hV)

/-! ### Part 2: Sharp-Cutoff Double-Pole Divergence of `balancedBilinearDirichletPoly` -/

/-- Exact identity between `balancedBilinearDirichletPoly U V K (1 - s)` and the core parity-cleared
`k^{s - 1}` sum on `[1, K]`. -/
theorem balancedBilinearDirichletPoly_one_sub_eq_core (U V K : ℕ) (s : ℂ) :
    balancedBilinearDirichletPoly U V K (1 - s) =
      ∑ k ∈ Finset.Icc 1 K, (coreParityBilinear U V k : ℂ) * (k : ℂ) ^ (s - 1) := by
  unfold balancedBilinearDirichletPoly
  have hexp : -(1 - s) = s - 1 := by ring
  have hcoeff : ∀ k : ℕ, parityClearedVaughanDualBilinear U V k = (coreParityBilinear U V k : ℂ) := by
    intro k
    unfold parityClearedVaughanDualBilinear coreParityBilinear vaughanDualBilinear
      coreVaughanDualBilinear
    rw [Complex.ofReal_sub]
    congr 1
    split_ifs <;> simp
  have hsub :
      (∑ k ∈ Finset.Icc ((U + 1) * (V + 1)) K,
          parityClearedVaughanDualBilinear U V k * (k : ℂ) ^ (-(1 - s))) =
        ∑ k ∈ Finset.Icc 1 K,
          parityClearedVaughanDualBilinear U V k * (k : ℂ) ^ (-(1 - s)) := by
    refine Finset.sum_subset
      (fun k hk => Finset.mem_Icc.mpr
        ⟨le_trans (Nat.mul_pos (Nat.succ_pos U) (Nat.succ_pos V)) (Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2⟩)
      fun k hk hnot => ?_
    obtain ⟨_, hkK⟩ := Finset.mem_Icc.mp hk
    have hlt : k < (U + 1) * (V + 1) := by
      by_contra hge
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
    rw [parityClearedVaughanDualBilinear_eq_zero_of_lt_succ_mul_succ hlt, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoeff k, hexp]

/-- **Sharp-cutoff double-pole asymptotic of `balancedBilinearDirichletPoly U V K (1 - s)`:**
for all `U, V : ℕ` and every `s ∈ ℂ` with `0 < Re s < 1`,
`balancedBilinearDirichletPoly U V K (1 - s) / (K^s log K) → (M_U(1) M_V(1)) / (2 s)`. -/
theorem tendsto_balancedBilinearDirichletPoly_one_sub_div
    (U V : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto
      (fun K : ℕ =>
        balancedBilinearDirichletPoly U V K (1 - s) /
          ((K : ℂ) ^ s * (Real.log (K : ℝ) : ℂ)))
      atTop
      (𝓝 (((CriticalBorn.moebiusHarmonicSum U * CriticalBorn.moebiusHarmonicSum V : ℝ) : ℂ) /
          (2 * s))) := by
  simpa only [balancedBilinearDirichletPoly_one_sub_eq_core,
    moebiusHarmonicSum_eq_harmonicMoebiusPartial] using
    tendsto_coreParityBilinear_powSum_div U V hs0 hs1

/-- **Unconditional divergence of `‖balancedBilinearDirichletPoly U V K (1 - s)‖` across all
`0 < Re s < 1`:** for every `U ≥ 1`, `V ≥ 1`, and every strip point `0 < Re s < 1` (zero or
non-zero of `ζ` alike), `‖balancedBilinearDirichletPoly U V K (1 - s)‖ → +∞` as `K → ∞`. -/
theorem tendsto_norm_balancedBilinearDirichletPoly_one_sub_atTop
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Tendsto (fun K : ℕ => ‖balancedBilinearDirichletPoly U V K (1 - s)‖) atTop atTop := by
  simpa only [balancedBilinearDirichletPoly_one_sub_eq_core] using
    tendsto_norm_coreParityBilinear_powSum_atTop hU hV hs0 hs1

/-- Refutation of uniform sharp-cutoff `≤ 1 / 8` off-line control in Route RMV: for every `U ≥ 1`,
`V ≥ 1`, `0 < Re s < 1`, and `K₀ : ℕ`, there exists `K ≥ K₀` with
`1 / 8 < ‖balancedBilinearDirichletPoly U V K (1 - s)‖`. -/
theorem exists_gt_eighth_norm_balancedBilinearDirichletPoly_one_sub
    {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (K₀ : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ (1 / 8 : ℝ) < ‖balancedBilinearDirichletPoly U V K (1 - s)‖ := by
  have htop := tendsto_norm_balancedBilinearDirichletPoly_one_sub_atTop hU hV hs0 hs1
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (htop.eventually_gt_atTop (1 / 8 : ℝ))
  exact ⟨max K₀ K₁, le_max_left _ _, hK₁ _ (le_max_right _ _)⟩

/-! ### Part 3: Barban–Vehov `HasStrictPrimeGasWitness` Certificates and Three-Way `RH` Equivalence -/

/-- **Pointwise `HasStrictPrimeGasWitness` certificate from pole-cleared bilinear domination:**
at any `s` with `0 < Re s < 1 / 2`, if `‖poleClearedBilinearDirichletPoly U V K (1 - s)‖ +
poleClearedBilinearTailBound U V K (1 - s) ≤ 1 / 4` for some `U, V, K ≥ 1`, then `riemannZeta s ≠ 0`
and `HasStrictPrimeGasWitness s hs0 Λ` holds for every `Λ > 0`. -/
theorem hasStrictPrimeGasWitness_of_poleClearedBilinear_domination
    {U V K : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hK : 1 ≤ K)
    {s : ℂ} (hs0 : 0 < s.re) (hs_half : s.re < 1 / 2)
    (hdom : ‖poleClearedBilinearDirichletPoly U V K (1 - s)‖ +
      poleClearedBilinearTailBound U V K (1 - s) ≤ 1 / 4) :
    riemannZeta s ≠ 0 ∧ ∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ := by
  have hw_gt : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hw_ne1 : 1 - s ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hlt : ‖poleClearedBilinearDirichletPoly U V K (1 - s)‖ +
      poleClearedBilinearTailBound U V K (1 - s) < ‖1 - (2 : ℂ) ^ (-(1 - s))‖ :=
    lt_of_le_of_lt hdom (quarter_lt_norm_one_sub_two_neg_cpow hw_gt)
  have hζw : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_poleClearedBilinear_lt hU hV hK hw_gt hw_ne1 hlt
  have hs1 : s.re < 1 := by linarith
  have hζs : riemannZeta s ≠ 0 := fun h0 =>
    hζw (_root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hs0 hs1)
  exact ⟨hζs, fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mpr hζs⟩

/-- **Pointwise `HasStrictPrimeGasWitness` certificate from quadratic-length linear Barban–Vehov
domination:** at any `s` with `0 < Re s < 1 / 2`, if `64 (4 U + 1)^2 (1 + 2 ‖1 - s‖)^2 ≤ K + 1` and
`‖poleClearedShortDirichletPoly U K (1 - s)‖ < 3 / 4`, then `riemannZeta s ≠ 0` and
`HasStrictPrimeGasWitness s hs0 Λ` holds for every `Λ > 0`. -/
theorem hasStrictPrimeGasWitness_of_poleClearedShort_quadratic_domination
    {U K : ℕ} (hU : 1 ≤ U) {s : ℂ} (hs0 : 0 < s.re) (hs_half : s.re < 1 / 2)
    (hK : 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖1 - s‖) ^ 2 ≤ (K : ℝ) + 1)
    (hpoly : ‖poleClearedShortDirichletPoly U K (1 - s)‖ < 3 / 4) :
    riemannZeta s ≠ 0 ∧ ∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ := by
  have hw_ge : 1 / 2 ≤ (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hw_ne1 : 1 - s ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hζw : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_poleClearedShort_quadratic_lt hU hw_ge hw_ne1 hK hpoly
  have hs1 : s.re < 1 := by linarith
  have hζs : riemannZeta s ≠ 0 := fun h0 =>
    hζw (_root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip h0 hs0 hs1)
  exact ⟨hζs, fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mpr hζs⟩

private lemma tendsto_harmonicMoebiusPartial_zero :
    Tendsto harmonicMoebiusPartial atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := GaloisForLFunctions.BezoutValuationIncidence.exists_abs_moebiusHarmonicSum_le
  have hlog4 : Tendsto (fun N : ℕ => C / (1 + Real.log (N : ℝ)) ^ 4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + Real.log (N : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ (1 : ℝ)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp h1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlog4
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [sub_zero, Real.norm_eq_abs, ← moebiusHarmonicSum_eq_harmonicMoebiusPartial]
  exact hC N hN

private lemma dirichletPartialSum_moebiusShift_one_eq (U : ℕ) :
    GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift U 1 =
      (harmonicMoebiusPartial U : ℂ) := by
  unfold GaloisForLFunctions.RHTower.dirichletPartialSum harmonicMoebiusPartial
  rw [Complex.ofReal_sum]
  refine Finset.sum_nbij' (fun n => n + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro d hd; obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
    exact Finset.mem_range.mpr (by omega)
  · intro _ _; omega
  · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
  · intro n _
    unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC
    rw [Complex.cpow_neg_one]
    push_cast
    rw [div_eq_mul_inv]

/-- **Condensation of `poleClearedMoebiusDirichletPoly U w` to `ζ(w)⁻¹` right of the zero abscissa:**
for every `w ∈ ℂ` with `1 / 2 + zetaZeroWidth < Re w` and `w ≠ 1`, `riemannZeta w ≠ 0`,
`1 - ζ(w) · poleClearedMoebiusDirichletPoly U w → 0`, and `poleClearedAnalyticGen U U w → 0`
as `U → ∞`. -/
theorem tendsto_poleClearedMoebius_mollifier_zero_of_abscissa_lt
    {w : ℂ} (hw : 1 / 2 + zetaZeroWidth < w.re) (hw1 : w ≠ 1) :
    riemannZeta w ≠ 0 ∧
      Tendsto (fun U : ℕ => 1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) atTop (𝓝 0) ∧
      Tendsto (fun U : ℕ => poleClearedAnalyticGen U U w) atTop (𝓝 0) := by
  set σ_mid : ℝ := (1 / 2 + zetaZeroWidth + w.re) / 2
  have hσ_mid_gt : 1 / 2 + zetaZeroWidth < ((σ_mid : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hσ_mid_lt_w : ((σ_mid : ℝ) : ℂ).re < w.re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hconv_mid :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.moebius_convergesAt_of_abscissa_lt hσ_mid_gt
  have hmul_one :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.dirichletSum_mul_zeta_of_convergesAt
      hconv_mid hσ_mid_lt_w hw1
  have hζ_ne : riemannZeta w ≠ 0 := right_ne_zero_of_mul_eq_one hmul_one
  have hconv_w : GaloisForLFunctions.RHTower.DirichletConvergesAt _root_.RHTower.moebiusShift w :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_mid hσ_mid_lt_w
  -- Split `poleClearedMoebiusDirichletPoly U w` into `dirichletPartialSum moebiusShift U w` + BV tail
  have hsplit_poly :
      ∀ U : ℕ, 1 ≤ U →
        poleClearedMoebiusDirichletPoly U w =
          GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift U w +
            ((-harmonicMoebiusPartial U / harmonicTailWindow U : ℝ) : ℂ) *
              ∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w) := by
    intro U hU
    unfold poleClearedMoebiusDirichletPoly
    have hunion : Finset.Icc 1 U ∪ Finset.Icc (U + 1) (4 * U) = Finset.Icc 1 (4 * U) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Icc (U + 1) (4 * U)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have := (Finset.mem_Icc.mp hd1).2; have := (Finset.mem_Icc.mp hd2).1; omega
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · symm
      unfold GaloisForLFunctions.RHTower.dirichletPartialSum
      refine Finset.sum_nbij' (fun n => n + 1) (fun d => d - 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d hd; obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
        exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
      · intro n hn
        have hnU : n + 1 ≤ U := by have := Finset.mem_range.mp hn; omega
        rw [poleClearedMoebius_apply_of_le (by omega) hnU]
        unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC
        push_cast
        rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
      rw [poleClearedMoebius_apply_window (by omega) hd_hi]
  -- Show the Barban–Vehov tail tends to `0` as `U → ∞`
  have hbv_tail_zero :
      Tendsto
        (fun U : ℕ =>
          ((-harmonicMoebiusPartial U / harmonicTailWindow U : ℝ) : ℂ) *
            ∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w))
        atTop (𝓝 0) := by
    by_cases hw_ge1 : 1 ≤ w.re
    · -- For `Re w ≥ 1`, `‖∑_{U < d ≤ 4U} d^{-w}‖ ≤ ∑_{U < d ≤ 4U} 1/d = H_U`, cancelling `H_U`!
      have habs_m : Tendsto (fun U : ℕ => |harmonicMoebiusPartial U|) atTop (𝓝 0) := by
        simpa using tendsto_harmonicMoebiusPartial_zero.abs
      refine squeeze_zero_norm' ?_ habs_m
      filter_upwards [eventually_ge_atTop 1] with U hU
      have hH_pos : 0 < harmonicTailWindow U := by linarith [one_le_harmonicTailWindow hU]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hH_pos]
      have hwin_le :
          ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖ ≤ harmonicTailWindow U := by
        unfold harmonicTailWindow
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re, one_div,
          ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      calc |harmonicMoebiusPartial U| / harmonicTailWindow U *
              ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
          ≤ |harmonicMoebiusPartial U| / harmonicTailWindow U * harmonicTailWindow U :=
            mul_le_mul_of_nonneg_left hwin_le (by positivity)
        _ = |harmonicMoebiusPartial U| := div_mul_cancel₀ _ hH_pos.ne'
    · -- For `1/2 + zetaZeroWidth < Re w < 1`, apply `norm_dirichletSum_sub_partialSum_le` at `s = 1`
      have hw_lt1 : w.re < 1 := lt_of_not_ge hw_ge1
      have hσ_lt1 : ((σ_mid : ℝ) : ℂ).re < (1 : ℂ).re := by
        rw [Complex.ofReal_re, Complex.one_re]; dsimp only [σ_mid]; linarith
      obtain ⟨C_b, hCb⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
        hconv_mid.choose_spec.cauchySeq.isBounded_range
      set B₀ : ℝ := max C_b 0
      have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
      have hpartial_mid :
          ∀ N : ℕ,
            ‖GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift N (σ_mid : ℂ)‖ ≤
              B₀ := by
        intro N
        have hmem := hCb (Set.mem_range_self N)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left _ _)
      have hconv_one : GaloisForLFunctions.RHTower.DirichletConvergesAt _root_.RHTower.moebiusShift 1 :=
        GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_re_lt hconv_mid hσ_lt1
      have hsum_one_zero :
          GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift 1 = 0 := by
        have ht1 := GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_one
        have ht2 :
            Tendsto
              (fun N : ℕ => GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift N 1)
              atTop (𝓝 (0 : ℂ)) := by
          have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_harmonicMoebiusPartial_zero)
          rw [Complex.ofReal_zero] at hc
          exact hc.congr fun N => (dirichletPartialSum_moebiusShift_one_eq N).symm
        exact tendsto_nhds_unique ht1 ht2
      have hgap : 0 < w.re - σ_mid := by dsimp only [σ_mid]; linarith
      have hmaj : Tendsto (fun U : ℕ => (12 * B₀) * (U : ℝ) ^ (-(w.re - σ_mid))) atTop (𝓝 0) := by
        simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap).const_mul (12 * B₀)
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_ge_atTop 1] with U hU
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
      have hH_ge1 : 1 ≤ harmonicTailWindow U := one_le_harmonicTailWindow hU
      have hH_pos : 0 < harmonicTailWindow U := by linarith
      -- Bound `|harmonicMoebiusPartial U| ≤ 4 * B₀ * U^{σ_mid - 1}` via `norm_dirichletSum_sub_partialSum_le`
      have hMU_le : |harmonicMoebiusPartial U| ≤ 4 * B₀ * (U : ℝ) ^ (σ_mid - 1) := by
        have htail1 := GaloisForLFunctions.RHTower.norm_dirichletSum_sub_partialSum_le
          hpartial_mid hσ_lt1 hconv_one U
        rw [hsum_one_zero, zero_sub, norm_neg, dirichletPartialSum_moebiusShift_one_eq,
          Complex.norm_real, Real.norm_eq_abs] at htail1
        have hdiff_re : ((1 : ℂ) - (σ_mid : ℂ)).re = 1 - σ_mid := by simp
        have hdiff_norm : ‖(1 : ℂ) - (σ_mid : ℂ)‖ = 1 - σ_mid := by
          rw [show (1 : ℂ) - (σ_mid : ℂ) = ((1 - σ_mid : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by dsimp only [σ_mid]; linarith)]
        rw [hdiff_re, hdiff_norm, div_self (by dsimp only [σ_mid]; linarith)] at htail1
        have hU1_le : ((U : ℝ) + 1) ^ (-(1 - σ_mid)) ≤ (U : ℝ) ^ (σ_mid - 1) := by
          rw [show -(1 - σ_mid) = σ_mid - 1 by ring]
          exact Real.rpow_le_rpow_of_nonpos hU_pos (by linarith) (by dsimp only [σ_mid]; linarith)
        calc |harmonicMoebiusPartial U|
            ≤ 2 * B₀ * (1 + 1) * ((U : ℝ) + 1) ^ (-(1 - σ_mid)) := htail1
          _ = 4 * B₀ * ((U : ℝ) + 1) ^ (-(1 - σ_mid)) := by ring
          _ ≤ 4 * B₀ * (U : ℝ) ^ (σ_mid - 1) :=
              mul_le_mul_of_nonneg_left hU1_le (by positivity)
      -- Bound `‖∑_{U < d ≤ 4U} d^{-w}‖ ≤ 3 * U^{1 - w.re}`
      have hwin_le :
          ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖ ≤ 3 * (U : ℝ) ^ (1 - w.re) := by
        have hw_pos : 0 < w.re := by
          have := GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
          linarith
        calc ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
            ≤ ∑ d ∈ Finset.Icc (U + 1) (4 * U), ‖(d : ℂ) ^ (-w)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ Finset.Icc (U + 1) (4 * U), (U : ℝ) ^ (-w.re) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_lo : U + 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast,
                Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
              exact Real.rpow_le_rpow_of_nonpos hU_pos
                (by exact_mod_cast (show U ≤ d by omega)) (by linarith)
          _ = (3 * (U : ℝ)) * (U : ℝ) ^ (-w.re) := by
              rw [Finset.sum_const, Nat.card_Icc, show 4 * U + 1 - (U + 1) = 3 * U by omega,
                nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          _ = 3 * ((U : ℝ) ^ (1 : ℝ) * (U : ℝ) ^ (-w.re)) := by rw [Real.rpow_one]; ring
          _ = 3 * (U : ℝ) ^ (1 - w.re) := by rw [← Real.rpow_add hU_pos]; ring_nf
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hH_pos]
      have hdiv_H : |harmonicMoebiusPartial U| / harmonicTailWindow U ≤ |harmonicMoebiusPartial U| :=
        div_le_self (abs_nonneg _) hH_ge1
      calc |harmonicMoebiusPartial U| / harmonicTailWindow U *
              ‖∑ d ∈ Finset.Icc (U + 1) (4 * U), (d : ℂ) ^ (-w)‖
          ≤ (4 * B₀ * (U : ℝ) ^ (σ_mid - 1)) * (3 * (U : ℝ) ^ (1 - w.re)) :=
            mul_le_mul (hdiv_H.trans hMU_le) hwin_le (norm_nonneg _) (by positivity)
        _ = (12 * B₀) * ((U : ℝ) ^ (σ_mid - 1) * (U : ℝ) ^ (1 - w.re)) := by ring
        _ = (12 * B₀) * (U : ℝ) ^ (-(w.re - σ_mid)) := by
            rw [← Real.rpow_add hU_pos]; congr 2; ring
  have hpoly_lim :
      Tendsto (fun U : ℕ => poleClearedMoebiusDirichletPoly U w)
        atTop (𝓝 (GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift w)) := by
    have hsum_tend := (GaloisForLFunctions.RHTower.tendsto_dirichletSum hconv_w).add hbv_tail_zero
    rw [add_zero] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with U hU
    exact (hsplit_poly U hU).symm
  have hmoll_zero :
      Tendsto (fun U : ℕ => 1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w)
        atTop (𝓝 0) := by
    have hmul :=
      (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := riemannZeta w)).mul hpoly_lim)
    have hval :
        1 - riemannZeta w * GaloisForLFunctions.RHTower.dirichletSum _root_.RHTower.moebiusShift w = 0 := by
      rw [mul_comm, hmul_one, sub_self]
    rwa [hval] at hmul
  have hgen_zero :
      Tendsto (fun U : ℕ => poleClearedAnalyticGen U U w) atTop (𝓝 0) := by
    unfold poleClearedAnalyticGen
    have hprod := ((tendsto_const_nhds (x := 1 - (2 : ℂ) ^ (-w))).mul hmoll_zero).mul hmoll_zero
    simpa using hprod
  exact ⟨hζ_ne, hmoll_zero, hgen_zero⟩

/-- **Three-way critical-line-free `RiemannHypothesis` equivalence on the Stage-3 residual strip
`1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`:**
the following three statements are unconditionally equivalent:
1. `RiemannHypothesis`.
2. Finite bilinear Barban–Vehov domination `< 1 / 4` (with prime-annihilating weights and explicit
   `ζ`-free tail) at every `w` in `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`.
3. Margin-free quadratic-length (`64 (4 U + 1)^2 (1 + 2 ‖w‖)^2 ≤ K + 1`) linear Barban–Vehov
   domination `< 3 / 4` at every `w` in `1 / 2 < Re w ≤ 69993 / 80000 ∧ 184 < |Im w|`. -/
theorem rh_iff_poleClearedBilinear_and_short_quadratic_domination_sub_69993 :
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ U V K : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ 1 ≤ K ∧
          ‖poleClearedBilinearDirichletPoly U V K w‖ +
            poleClearedBilinearTailBound U V K w < 1 / 4) ∧
    (RiemannHypothesis ↔
      ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| →
        ∃ U K : ℕ, 1 ≤ U ∧
          64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 ≤ (K : ℝ) + 1 ∧
          ‖poleClearedShortDirichletPoly U K w‖ < 3 / 4) := by
  have hclose :
      (∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 69993 / 80000 → 184 < |w.im| → riemannZeta w ≠ 0) →
        RiemannHypothesis := by
    intro hwin
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hgt hw_lt1 hζw
    by_cases hhi : (69993 / 80000 : ℝ) < w.re
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        hhi hζw
    · by_cases him : |w.im| ≤ 184
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hw_lt1 (by linarith) him).1 hζw
      · exact hwin w hgt (not_lt.mp hhi) (not_le.mp him) hζw
  constructor
  · constructor
    · intro hRH w hw_lo hw_hi _him
      have hw0 : zetaZeroWidth = 0 :=
        riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH
      have hw_absc : 1 / 2 + zetaZeroWidth < w.re := by rw [hw0, add_zero]; exact hw_lo
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hw_hi; norm_num at hw_hi
      obtain ⟨_, _, hgen_zero⟩ :=
        tendsto_poleClearedMoebius_mollifier_zero_of_abscissa_lt hw_absc hw1
      obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp hgen_zero (1 / 12 : ℝ) (by norm_num)
      set U : ℕ := max 1 U₀
      have hU1 : 1 ≤ U := le_max_left _ _
      have hgen_lt : ‖poleClearedAnalyticGen U U w‖ < 1 / 12 := by
        simpa [dist_zero_right] using hU₀ U (le_max_right _ _)
      have heps : 0 < poleClearedHalfMargin w := by unfold poleClearedHalfMargin; linarith
      have htail_zero : Tendsto (fun K : ℕ => poleClearedBilinearTailBound U U K w) atTop (𝓝 0) := by
        unfold poleClearedBilinearTailBound
        simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop heps).const_mul
          (poleClearedPowerConst U U (poleClearedHalfMargin w) * (1 + ‖w‖ / poleClearedHalfMargin w))
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_zero (1 / 12 : ℝ) (by norm_num)
      set K : ℕ := max 1 K₀
      have hK1 : 1 ≤ K := le_max_left _ _
      have htail_nn : 0 ≤ poleClearedBilinearTailBound U U K w := by
        unfold poleClearedBilinearTailBound poleClearedPowerConst
        have : 0 < poleClearedHalfMargin w := heps
        positivity
      have htail_lt : poleClearedBilinearTailBound U U K w < 1 / 12 := by
        have hd := hK₀ K (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn] at hd
        exact hd
      have hdiff_le := norm_poleClearedAnalyticGen_sub_dirichletPoly_le hU1 hU1 hK1 hw_lo hw1
      have hpoly_le :
          ‖poleClearedBilinearDirichletPoly U U K w‖ ≤
            ‖poleClearedAnalyticGen U U w‖ + poleClearedBilinearTailBound U U K w := by
        have htri :
            ‖poleClearedBilinearDirichletPoly U U K w‖ ≤
              ‖poleClearedAnalyticGen U U w‖ +
                ‖poleClearedAnalyticGen U U w - poleClearedBilinearDirichletPoly U U K w‖ := by
          calc ‖poleClearedBilinearDirichletPoly U U K w‖
              = ‖poleClearedAnalyticGen U U w -
                  (poleClearedAnalyticGen U U w - poleClearedBilinearDirichletPoly U U K w)‖ := by
                ring_nf
            _ ≤ ‖poleClearedAnalyticGen U U w‖ +
                  ‖poleClearedAnalyticGen U U w - poleClearedBilinearDirichletPoly U U K w‖ :=
                norm_sub_le _ _
        linarith
      exact ⟨U, U, K, hU1, hU1, hK1, by linarith⟩
    · intro hdom
      refine hclose fun w hw_lo hw_hi him => ?_
      obtain ⟨U, V, K, hU, hV, hK, hlt⟩ := hdom w hw_lo hw_hi him
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hw_hi; norm_num at hw_hi
      exact riemannZeta_ne_zero_of_poleClearedBilinear_lt hU hV hK hw_lo hw1
        (hlt.trans (quarter_lt_norm_one_sub_two_neg_cpow hw_lo))
  · constructor
    · intro hRH w hw_lo hw_hi _him
      have hw0 : zetaZeroWidth = 0 :=
        riemannHypothesis_iff_zetaZeroWidth_eq_zero.mp hRH
      have hw_absc : 1 / 2 + zetaZeroWidth < w.re := by rw [hw0, add_zero]; exact hw_lo
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hw_hi; norm_num at hw_hi
      obtain ⟨_, hmoll_zero, _⟩ :=
        tendsto_poleClearedMoebius_mollifier_zero_of_abscissa_lt hw_absc hw1
      obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp hmoll_zero (1 / 4 : ℝ) (by norm_num)
      set U : ℕ := max 1 U₀
      have hU1 : 1 ≤ U := le_max_left _ _
      have hmoll_lt : ‖1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w‖ < 1 / 4 := by
        simpa [dist_zero_right] using hU₀ U (le_max_right _ _)
      set K : ℕ := Nat.ceil (64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2)
      have hK_quad : 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 ≤ (K : ℝ) + 1 := by
        have hceil : 64 * (4 * (U : ℝ) + 1) ^ 2 * (1 + 2 * ‖w‖) ^ 2 ≤ (K : ℝ) :=
          Nat.le_ceil _
        linarith
      have htail_q : poleClearedShortTailBound U K w ≤ 1 / 4 :=
        poleClearedShortTailBound_le_quarter_of_quadratic_cutoff hU1 hw_lo.le hK_quad
      have hdiff_q := norm_one_sub_zeta_mul_poleClearedMoebius_sub_le hU1 K (by linarith) hw1
      have hpoly_lt : ‖poleClearedShortDirichletPoly U K w‖ < 3 / 4 := by
        have htri :
            ‖poleClearedShortDirichletPoly U K w‖ ≤
              ‖1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w‖ +
                ‖(1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) -
                  poleClearedShortDirichletPoly U K w‖ := by
          calc ‖poleClearedShortDirichletPoly U K w‖
              = ‖(1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) -
                  ((1 - riemannZeta w * poleClearedMoebiusDirichletPoly U w) -
                    poleClearedShortDirichletPoly U K w)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      exact ⟨U, K, hU1, hK_quad, hpoly_lt⟩
    · intro hdom
      refine hclose fun w hw_lo hw_hi him => ?_
      obtain ⟨U, K, hU, hK, hlt⟩ := hdom w hw_lo hw_hi him
      have hw1 : w ≠ 1 := by
        intro h1; rw [h1, Complex.one_re] at hw_hi; norm_num at hw_hi
      exact riemannZeta_ne_zero_of_poleClearedShort_quadratic_lt hU hw_lo.le hw1 hK hlt

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.moebiusHarmonicSum_ne_zero
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.tendsto_balancedBilinearDirichletPoly_one_sub_div
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.tendsto_norm_balancedBilinearDirichletPoly_one_sub_atTop
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.norm_poleClearedAnalyticGen_sub_dirichletPoly_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.norm_one_sub_zeta_mul_poleClearedMoebius_sub_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.hasStrictPrimeGasWitness_of_poleClearedBilinear_domination
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.hasStrictPrimeGasWitness_of_poleClearedShort_quadratic_domination
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.rh_iff_poleClearedBilinear_and_short_quadratic_domination_sub_69993

end
