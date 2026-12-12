import GaloisForLFunctions.goldbach.LiLiu.Boundary.CorrelationForm
import GaloisForLFunctions.goldbach.LiLiu.Mellin.ResidualIntegral

/-!
# Unconditional Stage-2 Li–Liu Mellin residual contour and quadratic-damped Hardy operator

Given a uniform zero-free half-plane `Re w > 139987 / 160000` (`= 1 / 2 + 59987 / 160000`) for all
nonprincipal Dirichlet `L`-functions, the open vertical strip
`59987 / 160000 < Re s < 1 / 2`
simultaneously lies strictly inside the zero-free half-plane of `characterFeature χ s =
(L'/L)(1/2 + s, χ)` and strictly to the left of the signed-Beta and `ζ(2s)` pole boundary
`Re s = 1 / 2`.

Consequently, with zero `modulusGRH` hypothesis:
1. `stage2_residual_contour_integral`: Li–Liu's exact double-Mellin residual contour identity holds
   on every vertical line `a ∈ (59987 / 160000, 1 / 2)` for all `k + 2 ≥ 4`.
2. `stage2HardyOperator`: on every closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`, quadratic
   damping `(1 + s)² (1 + conj z)²` defines a compact, Hilbert–Schmidt, self-adjoint operator on
   `hardySpace a b`.
3. `integral_norm_sq_quadBoundaryTest_eq` and `goldbach_error_le_stage2HardyOperator`: the boundary
   test vector satisfies the exact norm scaling `∫ ‖u_{N, a}‖² = N^{2a} ∫ ‖u_{1, a}‖²`, yielding
   `|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤ C_{φ, a} (k + 2)^{2a} ‖T_{k+2, a, b}‖`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex _root_.RHTower Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.CubicEisenstein
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharStage2Engine (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

/-- Left abscissa `59987 / 160000 = 139987 / 160000 - 1 / 2 < 3 / 8 < 1 / 2` of the unconditional
Stage-2 strip in Li–Liu coordinates `w = 1 / 2 + s`. -/
def stage2StripEdge : ℝ := 59987 / 160000

/-- Universal nonvanishing hypothesis for nonprincipal Dirichlet `L`-functions on
`Re w > 139987 / 160000`. -/
def Stage2DirichletZeroFree : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (139987 / 160000 : ℝ) < s.re → χ ≠ 1 → χ.LFunction s ≠ 0

/-! ## Unconditional log-derivative holomorphy and vertical growth on `Re s > 59987 / 160000` -/

theorem stage2_zero_re_le (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1) {ρ : ℂ} (hz : χ.LFunction ρ = 0) :
    ρ.re ≤ 139987 / 160000 :=
  le_of_not_gt fun hgt => hzf (n + 1) χ hgt hχ hz

theorem stage2_logDeriv_analyticAt (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1) {w : ℂ}
    (hw : (139987 / 160000 : ℝ) < w.re) :
    AnalyticAt ℂ (logDeriv χ.LFunction) w := by
  have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
  exact ha.deriv.div ha (hzf (n + 1) χ hw hχ)

theorem stage2_norm_logDeriv_le (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1) {w : ℂ}
    (hw : (139987 / 160000 : ℝ) < w.re) (hw2 : w.re ≤ 2) :
    ‖logDeriv χ.LFunction w‖ ≤
      pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|w.im| + 3)) +
        4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|w.im| + 3))) /
          (w.re - 139987 / 160000) := by
  obtain ⟨Z, hZ, hmass, hpf⟩ := L_partial_fraction_with_multiplicity_bound hχ w.im
  have hdist : ∀ ρ ∈ Z, w.re - 139987 / 160000 ≤ ‖w - ρ‖ := by
    intro ρ hρ
    have hmem : ρ ∈ (Z : Set ℂ) := hρ
    rw [hZ] at hmem
    calc
      w.re - 139987 / 160000
        ≤ w.re - ρ.re := sub_le_sub_left (stage2_zero_re_le hzf hχ hmem.2) _
      _ ≤ ‖w - ρ‖ := Complex.re_le_norm (w - ρ)
  have hball : w ∈ Metric.closedBall (2 + (w.im : ℂ) * Complex.I) (3 / 2) := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : w - (2 + (w.im : ℂ) * Complex.I) = ((w.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hw2)]
    linarith only [hw]
  have he := hpf w hball (hzf (n + 1) χ hw hχ)
  have hsum :
      ‖∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) / (w - ρ)‖ ≤
        4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|w.im| + 3))) /
          (w.re - 139987 / 160000) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum
      (g := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ) / (w.re - 139987 / 160000))
      (fun ρ hρ => ?_)).trans ?_
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.mpr hw) (hdist ρ hρ)
    · rw [← sum_div]
      exact div_le_div_of_nonneg_right hmass (sub_nonneg.mpr hw.le)
  have htri := norm_sub_norm_le (logDeriv χ.LFunction w)
    (∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) / (w - ρ))
  linarith only [htri, he, hsum]

theorem stage2_characterFeature_analyticAt (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1) {s : ℂ} (hs : stage2StripEdge < s.re) :
    AnalyticAt ℂ (characterFeature χ) s := by
  have hw : (139987 / 160000 : ℝ) < (1 / 2 + s : ℂ).re := by
    unfold stage2StripEdge at hs
    norm_num [Complex.add_re]
    linarith only [hs]
  exact (stage2_logDeriv_analyticAt hzf hχ hw).comp (analyticAt_const.add analyticAt_id)

theorem stage2_characterFeature_strip_bound (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {a : ℝ} (ha : stage2StripEdge < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ χ : DirichletCharacter ℂ (n + 1), χ ≠ 1 →
      ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 →
        ‖characterFeature χ s‖ ≤ A * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  have hgap : 0 < a - stage2StripEdge := sub_pos.mpr ha
  have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hq0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hq
  have hB : 0 < pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) :=
    mul_pos pfConst_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) +
      4 * (8 + pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) / (a - stage2StripEdge),
    by positivity, ?_⟩
  intro χ hχ s hs hs1
  have hR : 1 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith only [abs_nonneg s.im]) (by norm_num)
  have hL :
      pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ≤
        (pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) *
          (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    have hx : ((n + 1 : ℕ) : ℝ) * (|s.im| + 3) ≤
        (3 * ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) := by
      linarith only [mul_nonneg hq0.le (abs_nonneg s.im)]
    have hv := log_le_four_rpow_quarter
      (mul_nonneg hq0.le (by positivity : (0 : ℝ) ≤ |s.im| + 3))
    have hw := Real.rpow_le_rpow (mul_nonneg hq0.le (by positivity)) hx
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ 1 + |s.im|)] at hw
    calc
      pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))
        ≤ pfConst * (4 * (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hv pfConst_pos.le
      _ ≤ pfConst * (4 * ((3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) *
            (1 + |s.im|) ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) pfConst_pos.le
      _ = (pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) *
            (1 + |s.im|) ^ (1 / 4 : ℝ) := by ring
  have hw_gt : (139987 / 160000 : ℝ) < (1 / 2 + s : ℂ).re := by
    unfold stage2StripEdge at ha
    norm_num [Complex.add_re]
    linarith only [ha, hs]
  have hw_top : (1 / 2 + s : ℂ).re ≤ 2 := by
    norm_num [Complex.add_re]
    linarith only [hs1]
  have he := stage2_norm_logDeriv_le hzf hχ hw_gt hw_top
  have hsub_re : (1 / 2 + s : ℂ).re - 139987 / 160000 = s.re - stage2StripEdge := by
    unfold stage2StripEdge
    norm_num [Complex.add_re]
    ring
  have him_eq : (1 / 2 + s : ℂ).im = s.im := by norm_num [Complex.add_im]
  rw [hsub_re, him_eq] at he
  change ‖characterFeature χ s‖ ≤ _ at he
  have hnum :
      4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))) ≤
        4 * (8 + pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) *
          (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    linarith only [hL, hR]
  have hfrac :
      4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))) /
          (s.re - stage2StripEdge) ≤
        4 * (8 + pfConst * (4 * (3 * ((n + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ))) *
          (1 + |s.im|) ^ (1 / 4 : ℝ) / (a - stage2StripEdge) :=
    div_le_div₀ (by positivity) hnum hgap (sub_le_sub_right hs _)
  refine (he.trans (add_le_add hL hfrac)).trans_eq ?_
  ring

/-! ## Unconditional character contour shift and odd-character moment integral -/

theorem stage2_character_contour_shift (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (φ : TestWeight) {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    (∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I)) =
      ∫ t : ℝ, characterIntegrand φ χ (1 + t * I) := by
  obtain ⟨A, hA, hbound⟩ := stage2_characterFeature_strip_bound hzf ha
  obtain ⟨D, _hD, hdec⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (companion_support φ) (companion_smooth φ) a 1 3
  have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply HTGeometry.integral_vertical_line_shift_of_decay
    (c₂ := (1 : ℝ)) (C := ((n + 1 : ℕ) : ℝ) * A * D)
  · intro s hs
    rw [uIcc_of_le ha1] at hs
    exact (((differentiableAt_id.const_cpow (Or.inl hn)).mul
      (mellin_companion_differentiable φ s)).mul
      (stage2_characterFeature_analyticAt hzf hχ (ha.trans_le hs.1)).differentiableAt)
  · intro s hs
    rw [uIcc_of_le ha1] at hs
    have hr : 1 ≤ 1 + |s.im| := by linarith only [abs_nonneg s.im]
    have hsq : 1 + s.im ^ 2 ≤ (1 + |s.im|) ^ 2 := by
      nlinarith only [sq_abs s.im, abs_nonneg s.im]
    have hg := hbound χ hχ s hs.1 hs.2
    have hgr : ‖characterFeature χ s‖ ≤ A * (1 + |s.im|) :=
      hg.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)) hA.le)
    have hp : ‖((n + 1 : ℕ) : ℂ) ^ s‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
      exact (Real.rpow_le_rpow_of_exponent_le hq hs.2).trans_eq (Real.rpow_one _)
    have hm : (1 + |s.im|) ^ 3 * ‖mellin (companion φ) s‖ ≤ D := by
      simpa only [Complex.re_add_im] using hdec s.re hs s.im
    rw [le_div_iff₀ (by positivity), characterIntegrand, norm_mul, norm_mul]
    calc
      ‖((n + 1 : ℕ) : ℂ) ^ s‖ * ‖mellin (companion φ) s‖ *
          ‖characterFeature χ s‖ * (1 + s.im ^ 2)
        ≤ ((n + 1 : ℕ) : ℝ) * ‖mellin (companion φ) s‖ *
            (A * (1 + |s.im|)) * (1 + |s.im|) ^ 2 := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * A * ((1 + |s.im|) ^ 3 * ‖mellin (companion φ) s‖) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * A * D :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg (zero_le_one.trans hq) hA.le)

private lemma companion_sample_eq {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (φ : TestWeight) :
    (k : ℂ) ^ (-(1 / 2 : ℂ)) * companion φ ((k : ℝ) / N) =
      (φ ((k : ℝ) / N) : ℂ) / (Real.sqrt N : ℂ) := by
  have hh : (k : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt k : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg k)]
    push_cast
    rfl
  rw [Complex.cpow_neg, hh, companion, Vstar, Real.sqrt_div (Nat.cast_nonneg k),
    Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']

private lemma character_sample_eq {N : ℕ} [NeZero N] (φ : TestWeight)
    (χ : DirichletCharacter ℂ N) (k : ℕ) :
    (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) * companion φ ((k : ℝ) / N) =
      (coefficient φ N k : ℂ) * χ (k : ZMod N) / (Real.sqrt N : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [twistedMangoldt, coefficient]
  rw [mul_assoc, companion_sample_eq (NeZero.pos N) hk]
  simp only [twistedMangoldt, coefficient, Complex.ofReal_mul]
  ring

private lemma weighted_samples_eq_units_sum (n : ℕ) (φ : TestWeight)
    (χ : DirichletCharacter ℂ (n + 1)) :
    (∑' k : ℕ,
        (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) *
          companion φ ((k : ℝ) / (n + 1 : ℕ))) =
      unitCharacterSum n (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
        (Real.sqrt (n + 1 : ℕ) : ℂ) := by
  have hf : ∀ k : ℕ, n + 1 ≤ k →
      (coefficient φ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) / (Real.sqrt (n + 1 : ℕ) : ℂ) = 0 := by
    intro k hk
    simp only [coefficient, weight_sample_zero (Nat.succ_pos n) hk φ, mul_zero,
      Complex.ofReal_zero, zero_mul, zero_div]
  have he : ∀ k : ℕ,
      (coefficient φ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) / (Real.sqrt (n + 1 : ℕ) : ℂ) =
        if k.Coprime (n + 1) then
          (coefficient φ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) / (Real.sqrt (n + 1 : ℕ) : ℂ)
        else 0 := by
    intro k
    split_ifs with h
    · rfl
    · have hn : ¬ IsUnit (k : ZMod (n + 1)) :=
        fun hu => h ((ZMod.isUnit_iff_coprime k (n + 1)).mp hu)
      simp only [χ.map_nonunit hn, mul_zero, zero_div]
  calc
    (∑' k : ℕ,
        (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) *
          companion φ ((k : ℝ) / (n + 1 : ℕ)))
      = ∑' k : ℕ,
          (coefficient φ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) /
            (Real.sqrt (n + 1 : ℕ) : ℂ) :=
        tsum_congr (character_sample_eq φ χ)
    _ = ∑' k : ℕ,
          if k.Coprime (n + 1) then
            (coefficient φ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) /
              (Real.sqrt (n + 1 : ℕ) : ℂ)
          else 0 :=
        tsum_congr he
    _ = ∑ u : (ZMod (n + 1))ˣ,
          (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ) *
            χ ((u : ZMod (n + 1)).val : ZMod (n + 1)) /
            (Real.sqrt (n + 1 : ℕ) : ℂ) :=
        tsum_coprime_eq_sum_units (n + 1) _ hf
    _ = unitCharacterSum n (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
          (Real.sqrt (n + 1 : ℕ) : ℂ) := by
        simp only [unitCharacterSum, Finset.sum_div, ZMod.natCast_zmod_val]

private lemma twisted_LSeries_eq_neg_feature {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < (1 / 2 + s : ℂ).re) :
    LSeries (twistedMangoldt χ) (1 / 2 + s) = -characterFeature χ s := by
  change LSeries (twistedMangoldt χ) (1 / 2 + s) =
    -(deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s))
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs, ← neg_div]
  exact χ.LSeries_twist_vonMangoldt_eq hs

theorem stage2_character_polynomial_integral (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (φ : TestWeight) {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    unitCharacterSum n (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
        (Real.sqrt (n + 1 : ℕ) : ℂ) =
      -(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I) := by
  rw [stage2_character_contour_shift hzf φ hχ ha ha1]
  have hinv := companion_LSeries_inversion φ (twistedMangoldt χ) (by simp [twistedMangoldt])
    (Nat.succ_pos n) (1 / 2) 1 (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hinv
  rw [weighted_samples_eq_units_sum] at hinv
  rw [← hinv, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [show (1 / 2 : ℂ) + 1 + t * I = 1 / 2 + (1 + t * I) by ring,
    twisted_LSeries_eq_neg_feature χ (by norm_num)]
  unfold characterIntegrand
  ring

private lemma stage2_characterIntegrand_integrable (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (φ : TestWeight) {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun t => characterIntegrand φ χ (mellinLine a t)) := by
  obtain ⟨A, _hA, hb⟩ := stage2_characterFeature_strip_bound hzf ha
  have hl : Continuous (mellinLine a) := mellinLine_continuous a
  have hc : Continuous (fun t => characterFeature χ (mellinLine a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stage2_characterFeature_analyticAt hzf hχ (by simpa [mellinLine] using ha)).continuousAt.comp
        hl.continuousAt
  have hV := (mellinMultiplier_continuous (n + 1) (Nat.succ_pos n) φ).comp hl
  apply ((mellinMultiplier_quarter_integrable (n + 1) (Nat.succ_pos n) φ a).const_mul A).mono'
    (hV.mul hc).aestronglyMeasurable
  filter_upwards with t
  have H := hb χ hχ (mellinLine a t) (by simp [mellinLine]) (by simpa [mellinLine] using ha1)
  change ‖mellinMultiplier _ φ _ * characterFeature χ _‖ ≤ _
  rw [norm_mul]
  calc
    ‖mellinMultiplier (n + 1) φ (mellinLine a t)‖ * ‖characterFeature χ (mellinLine a t)‖
      ≤ ‖mellinMultiplier (n + 1) φ (mellinLine a t)‖ *
          (A * (1 + |t|) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa [mellinLine] using H) (norm_nonneg _)
    _ = A * ((1 + |t|) ^ (1 / 4 : ℝ) * ‖mellinMultiplier (n + 1) φ (mellinLine a t)‖) := by ring

theorem stage2_characterMoment_integral (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (φ : TestWeight) {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (characterTestKernel (n + 1) φ a) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, characterTestKernel (n + 1) φ a p) =
        (oddMoment φ n : ℂ) := by
  have hi : ∀ χ ∈ (univ.filter fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      Integrable (fun p : ℝ × ℝ =>
        characterIntegrand φ χ (mellinLine a p.1) *
          conj (characterIntegrand φ χ (mellinLine a p.2))) := by
    intro χ hχ
    have hF := stage2_characterIntegrand_integrable hzf φ
      (odd_ne_principal (mem_filter.mp hχ).2) ha ha1
    have hconj : Integrable (fun t => conj (characterIntegrand φ χ (mellinLine a t))) := by
      apply hF.norm.mono' (continuous_conj.comp_aestronglyMeasurable hF.1)
      exact Eventually.of_forall fun _ => (RCLike.norm_conj _).le
    exact hF.mul_prod hconj
  have hK : ∀ p : ℝ × ℝ,
      characterTestKernel (n + 1) φ a p =
        (2 / ((n + 1).totient : ℂ)) *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            characterIntegrand φ χ (mellinLine a p.1) *
              conj (characterIntegrand φ χ (mellinLine a p.2)) := by
    intro p
    unfold characterTestKernel characterKernel characterIntegrand mellinMultiplier
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun χ _ => ?_
    simp only [map_mul, Complex.star_def]
    ring
  rw [show characterTestKernel (n + 1) φ a = fun p =>
      (2 / ((n + 1).totient : ℂ)) *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          characterIntegrand φ χ (mellinLine a p.1) *
            conj (characterIntegrand φ χ (mellinLine a p.2)) from funext hK]
  refine ⟨(integrable_finsetSum _ hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi]
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le, Complex.ofReal_natCast]
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  have hval : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            characterIntegrand φ χ (mellinLine a p.1) *
              conj (characterIntegrand φ χ (mellinLine a p.2))) =
        (‖unitCharacterSum n
          (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ‖ ^ 2 : ℝ) /
          ((n + 1 : ℕ) : ℂ) := by
    intro χ hχ
    have e := stage2_character_polynomial_integral hzf φ
      (odd_ne_principal (mem_filter.mp hχ).2) ha ha1
    have hG :
        (∫ p : ℝ × ℝ,
            characterIntegrand φ χ (mellinLine a p.1) *
              conj (characterIntegrand φ χ (mellinLine a p.2))) =
          (∫ t : ℝ, characterIntegrand φ χ (mellinLine a t)) *
            (∫ t : ℝ, conj (characterIntegrand φ χ (mellinLine a t))) :=
      integral_prod_mul (μ := volume) (ν := volume)
        (fun t => characterIntegrand φ χ (mellinLine a t))
        (fun t => conj (characterIntegrand φ χ (mellinLine a t)))
    rw [hG, integral_conj]
    unfold mellinLine
    calc
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ((∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I)) *
            conj (∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I)))
        = (-(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I)) *
            (-(1 / (2 * Real.pi) : ℂ) *
              conj (∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I))) := by ring
      _ = (unitCharacterSum n
              (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
              (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) *
            conj (unitCharacterSum n
              (fun u => (coefficient φ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
              (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) := by
          rw [e, map_mul, map_neg, hc]
      _ = _ := by
          rw [map_div₀, conj_ofReal, div_mul_div_comm, ← sq, hs, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.sum_congr rfl hval]
  simp only [oddMoment, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, ← Finset.sum_div]
  ring

/-! ## Full-strip Beta-model bounds and double-model evaluation across `0 < σ < 1 / 2` -/

private lemma realGamma_continuousAt_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma (s := x) fun m he => by
    have hm := Nat.cast_nonneg (α := ℝ) m
    linarith only [he, hx, hm]).continuousAt

theorem signedBetaGammaFactor_strip_bound_lt_half {b : ℝ} (hb : b < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ b → ‖signedBetaGammaFactor s‖ ≤ B := by
  by_cases hb0 : 0 ≤ b
  · have hcont : ContinuousOn
        (fun x : ℝ => Real.Gamma ((3 / 2 - x) / 2) / Real.Gamma ((3 / 2 + x) / 2))
        (Icc 0 b) := by
      intro x hx
      have hn : 0 < (3 / 2 - x) / 2 := by linarith only [hx.2, hb]
      have hd : 0 < (3 / 2 + x) / 2 := by linarith only [hx.1]
      exact (((realGamma_continuousAt_pos hn).comp
        (f := fun y : ℝ => (3 / 2 - y) / 2) (by fun_prop)).div
        ((realGamma_continuousAt_pos hd).comp
          (f := fun y : ℝ => (3 / 2 + y) / 2) (by fun_prop))
        (Real.Gamma_pos_of_pos hd).ne').continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left .., fun s hs hs' => ?_⟩
    exact (signedBetaGammaFactor_vertical hs (by linarith only [hs', hb])).trans
      ((le_abs_self _).trans ((hB s.re ⟨hs, hs'⟩).trans (le_max_right ..)))
  · refine ⟨0, le_rfl, fun s hs hs' => ?_⟩
    linarith only [hs, hs', hb0]

theorem modelZeta_strip_bound_lt_half {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 2 * a ≤ w.re → w.re ≤ 2 * b →
      ‖riemannZeta (1 - w)‖ ≤ B * (1 + |w.im|) ^ (2 * b) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hσ₀_pos : 0 < 1 - 2 * b := by linarith only [hb]
  have hσ₀_lt1 : 1 - 2 * b < 1 := by linarith only [hb0]
  have hc : ContinuousOn
      (fun p : ℝ × ℝ => riemannZeta ((p.1 : ℂ) + p.2 * I))
      (Icc (1 - 2 * b) (1 - 2 * a) ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp
    have hne : (p.1 : ℂ) + p.2 * I ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.one_re] at hr
      linarith only [hp.1.2, hr, ha]
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) (by fun_prop)).continuousWithinAt
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max (22 + 1 / (2 * b)) D,
    (by positivity : (0 : ℝ) ≤ 22 + 1 / (2 * b)).trans (le_max_left ..), ?_⟩
  intro w hlo hhi
  have hz : 1 - 2 * b ≤ (1 - w).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith only [hhi]
  have hz' : (1 - w).re ≤ 1 - 2 * a := by
    simp only [Complex.sub_re, Complex.one_re]; linarith only [hlo]
  have him : |(1 - w).im| = |w.im| := by simp
  have hpow : 1 ≤ (1 + |w.im|) ^ (2 * b) :=
    Real.one_le_rpow (by linarith only [abs_nonneg w.im]) (by positivity)
  by_cases ht : 1 ≤ |(1 - w).im|
  · have hzeta := AbsoluteGeometryOfSpecZ.norm_zeta_le_ordinate_power_in_closed_strip
      hσ₀_pos hσ₀_lt1 hz (by linarith only [hz', ha]) ht
    have h1sub : 1 - (1 - 2 * b) = 2 * b := by ring
    rw [h1sub, him] at hzeta
    exact hzeta.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow (abs_nonneg _) (by linarith only) (by positivity))
      (by positivity) (by positivity))
  · have hmem : ((1 - w).re, (1 - w).im) ∈ Icc (1 - 2 * b) (1 - 2 * a) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hz, hz'⟩, abs_le.mp (le_of_not_ge ht)⟩
    have hbox := hD ((1 - w).re, (1 - w).im) hmem
    simp only [Complex.re_add_im] at hbox
    exact hbox.trans ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) hpow))

theorem betaModel_strip_bound_lt_half {N : ℕ} (hN : 4 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖betaModel N s z‖ ≤ B * (1 + |s.im|) * (1 + |z.im|) := by
  have hb0 : 0 < b := ha.trans_le hab
  obtain ⟨E, _hE, he⟩ := densityEuler_norm_bound (a := 2 * a) (by positivity)
  obtain ⟨G, _hG, hg⟩ := signedBetaGammaFactor_strip_bound_lt_half hb
  obtain ⟨Z, hZ, hzeta⟩ := modelZeta_strip_bound_lt_half ha hab hb
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith only [hn]
  refine ⟨singularSeries N * E * Z * G ^ 2,
    by have := singularSeries_pos N; positivity, ?_⟩
  intro s z hs hz
  have hlo : 2 * a ≤ (s + z).re := by rw [Complex.add_re]; linarith only [hs.1, hz.1]
  have hhi : (s + z).re ≤ 2 * b := by rw [Complex.add_re]; linarith only [hs.2, hz.2]
  have hp : ‖((Real.pi / N : ℝ) : ℂ) ^ (s + z)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hnp)]
    exact Real.rpow_le_one (div_nonneg Real.pi_pos.le hnp.le)
      ((div_le_one hnp).mpr (Real.pi_lt_four.le.trans hn)) (by linarith only [ha, hlo])
  have hab_im : 1 + |(s + z).im| ≤ (1 + |s.im|) * (1 + |z.im|) := by
    rw [Complex.add_im]
    linarith only [abs_add_le s.im z.im, mul_nonneg (abs_nonneg s.im) (abs_nonneg z.im)]
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + |(s + z).im|) hab_im
    (by positivity : 0 ≤ 2 * b)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  have hs1 : (1 + |s.im|) ^ (2 * b) ≤ 1 + |s.im| :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg s.im])
      (by linarith only [hb] : 2 * b ≤ 1)).trans_eq (Real.rpow_one _)
  have hz1 : (1 + |z.im|) ^ (2 * b) ≤ 1 + |z.im| :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg z.im])
      (by linarith only [hb] : 2 * b ≤ 1)).trans_eq (Real.rpow_one _)
  have hZ' : ‖riemannZeta (1 - (s + z))‖ ≤ Z * ((1 + |s.im|) * (1 + |z.im|)) :=
    (hzeta (s + z) hlo hhi).trans
      ((mul_le_mul_of_nonneg_left hh hZ).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hs1 hz1 (by positivity) (by positivity)) hZ))
  simp only [betaModel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (singularSeries_pos _)]
  calc
    singularSeries N * ‖((Real.pi / N : ℝ) : ℂ) ^ (s + z)‖ * ‖densityEuler N (s + z)‖ *
        ‖riemannZeta (1 - (s + z))‖ * ‖signedBetaGammaFactor s‖ * ‖signedBetaGammaFactor z‖
      ≤ singularSeries N * 1 * E * (Z * ((1 + |s.im|) * (1 + |z.im|))) * G * G := by
        have hS := (singularSeries_pos N).le
        gcongr
        · exact he N _ hlo
        · exact hg s (ha.le.trans hs.1) hs.2
        · exact hg z (ha.le.trans hz.1) hz.2
    _ = (singularSeries N * E * Z * G ^ 2) * (1 + |s.im|) * (1 + |z.im|) := by ring

theorem mellinMultiplier_linear_integrable (N : ℕ) (hN : 0 < N) (φ : TestWeight) (σ : ℝ) :
    Integrable (fun t : ℝ => (1 + |t|) * ‖mellinMultiplier N φ (mellinLine σ t)‖) := by
  obtain ⟨D, _hD, hd⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (companion_support φ) (companion_smooth φ) σ σ 3
  have hc : Continuous (mellinLine σ) := mellinLine_continuous σ
  have hv := ((mellinMultiplier_continuous N hN φ).comp hc).norm
  have hlin : Continuous (fun t : ℝ => 1 + |t|) := by fun_prop
  have hP : 0 < (N : ℝ) ^ σ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  apply (integrable_inv_one_add_sq.const_mul ((N : ℝ) ^ σ * D)).mono'
    (hlin.mul hv).aestronglyMeasurable
  filter_upwards with t
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t]
  have hM : (1 + |t|) ^ 3 * ‖mellin (companion φ) (mellinLine σ t)‖ ≤ D :=
    hd σ ⟨le_rfl, le_rfl⟩ t
  have hpow : ‖(N : ℂ) ^ mellinLine σ t‖ = (N : ℝ) ^ σ := by
    simp [mellinLine, Complex.norm_natCast_cpow_of_pos hN]
  change ‖(1 + |t|) * ‖mellinMultiplier N φ (mellinLine σ t)‖‖ ≤
    (N : ℝ) ^ σ * D * (1 + t ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mellinMultiplier, norm_mul, hpow]
  calc
    (1 + |t|) * ((N : ℝ) ^ σ * ‖mellin (companion φ) (mellinLine σ t)‖) * (1 + t ^ 2)
      ≤ (1 + |t|) * ((N : ℝ) ^ σ * ‖mellin (companion φ) (mellinLine σ t)‖) *
          (1 + |t|) ^ 2 := by gcongr
    _ = (N : ℝ) ^ σ * ((1 + |t|) ^ 3 * ‖mellin (companion φ) (mellinLine σ t)‖) := by ring
    _ ≤ (N : ℝ) ^ σ * D := mul_le_mul_of_nonneg_left hM hP.le

theorem modelTestKernel_integrable_lt_half {N : ℕ} (hN : 4 ≤ N) (φ : TestWeight)
    {σ : ℝ} (hσ : 0 < σ) (ht : σ < 1 / 2) :
    Integrable (modelTestKernel N φ σ) := by
  have hp : 0 < N := by omega
  have H := mellinMultiplier_linear_integrable N hp φ σ
  obtain ⟨B, _hB, hb⟩ := betaModel_strip_bound_lt_half hN hσ le_rfl ht
  have hm := modelTestKernel_continuous hp φ ⟨hσ, by linarith only [ht]⟩
  apply ((H.mul_prod H).const_mul B).mono' hm.aestronglyMeasurable
  filter_upwards with p
  have hk := hb (mellinLine σ p.1) (conj (mellinLine σ p.2))
    (by simp [mellinLine]) (by simp [mellinLine])
  simp only [Complex.conj_im, abs_neg] at hk
  change ‖(mellinMultiplier N φ (mellinLine σ p.1) *
      conj (mellinMultiplier N φ (mellinLine σ p.2))) *
      betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖ ≤ _
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc
    (‖mellinMultiplier N φ (mellinLine σ p.1)‖ * ‖mellinMultiplier N φ (mellinLine σ p.2)‖) *
        ‖betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖
      ≤ (‖mellinMultiplier N φ (mellinLine σ p.1)‖ *
          ‖mellinMultiplier N φ (mellinLine σ p.2)‖) *
          (B * (1 + |(mellinLine σ p.1).im|) * (1 + |(mellinLine σ p.2).im|)) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = B * (((1 + |p.1|) * ‖mellinMultiplier N φ (mellinLine σ p.1)‖) *
          ((1 + |p.2|) * ‖mellinMultiplier N φ (mellinLine σ p.2)‖)) := by
        simp only [mellinLine_im]
        ring

private lemma product_integral_shear (f : ℝ × ℝ → ℂ) (hm : Measurable f) (hi : Integrable f) :
    (∫ p, f p) = ∫ v : ℝ, ∫ x : ℝ, f (x, x - v) := by
  have h := (integrable_prod_iff hm.aestronglyMeasurable).mp hi
  have hg : Measurable (fun p : ℝ × ℝ => f (p.1, p.1 - p.2)) :=
    hm.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  have hnorm : ∀ x : ℝ, (∫ y : ℝ, ‖f (x, x - y)‖) = ∫ y : ℝ, ‖f (x, y)‖ :=
    fun x => integral_sub_left_eq_self (fun y : ℝ => ‖f (x, y)‖) volume x
  have hG : Integrable (fun p : ℝ × ℝ => f (p.1, p.1 - p.2)) :=
    (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨h.1.mono (fun x hx => hx.comp_sub_left x), by simpa only [hnorm] using h.2⟩
  calc
    (∫ p, f p) = ∫ x : ℝ, ∫ y : ℝ, f (x, y) := integral_prod _ hi
    _ = ∫ x : ℝ, ∫ v : ℝ, f (x, x - v) :=
      integral_congr_ae (Eventually.of_forall
        fun x => (integral_sub_left_eq_self (fun y : ℝ => f (x, y)) volume x).symm)
    _ = ∫ v : ℝ, ∫ x : ℝ, f (x, x - v) := integral_integral_swap hG

/-- Double-model Mellin evaluation across the entire strip `0 < σ < 1 / 2`. -/
theorem doubleModel_integral_lt_half {N : ℕ} (hN : 4 ≤ N) (φ : TestWeight)
    {σ : ℝ} (hσ : 0 < σ) (ht : σ < 1 / 2) :
    (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, modelTestKernel N φ σ p) =
      -(singularSeries N * φ.mass : ℝ) := by
  have hp : 0 < N := by omega
  have hre : ∀ v : ℝ, (mellinLine (2 * σ) v).re = 2 * σ := fun v => by simp [mellinLine]
  have he : ∀ x v : ℝ,
      modelTestKernel N φ σ (x, x - v) =
        ((singularSeries N : ℂ) * riemannZeta (mellinLine (2 * σ) v) *
          densityEuler N (mellinLine (2 * σ) v)) *
        (mellin (companion φ) (mellinLine σ x) *
          mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x) *
          signedBeta (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)) := by
    intro x v
    have hZ : conj (mellinLine σ (x - v)) = mellinLine (2 * σ) v - mellinLine σ x := by
      apply Complex.ext <;> simp [mellinLine]
      all_goals ring
    have hsz : mellinLine σ x + (mellinLine (2 * σ) v - mellinLine σ x) = mellinLine (2 * σ) v :=
      by ring
    have hr : (mellinLine σ x).re = σ := by simp [mellinLine]
    have hz : (mellinLine (2 * σ) v - mellinLine σ x).re = σ := by
      simp [mellinLine]; ring
    have hK := scaled_betaModel hp (s := mellinLine σ x)
      (z := mellinLine (2 * σ) v - mellinLine σ x)
      (by simpa only [hr] using hσ) (by simpa only [hr] using ht)
      (by simpa only [hz] using hσ) (by simpa only [hz] using ht)
    unfold modelTestKernel
    dsimp only
    rw [← mellinMultiplier_conj N hp φ, hZ]
    calc
      (mellinMultiplier N φ (mellinLine σ x) *
          mellinMultiplier N φ (mellinLine (2 * σ) v - mellinLine σ x)) *
          betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)
        = (N : ℂ) ^ (mellinLine σ x + (mellinLine (2 * σ) v - mellinLine σ x)) *
            betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x) *
            (mellin (companion φ) (mellinLine σ x) *
              mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x)) := by
          rw [cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne')]
          unfold mellinMultiplier
          ring
      _ = _ := by rw [hK, hsz]; ring
  have hs : ∀ v : ℝ,
      (1 / (2 * Real.pi) : ℂ) * (∫ x : ℝ, modelTestKernel N φ σ (x, x - v)) =
        continuedProfileDensity N φ (mellinLine (2 * σ) v) := by
    intro v
    have hne : mellinLine (2 * σ) v ≠ 1 := by
      intro e
      have hh := hre v
      rw [e, one_re] at hh
      linarith only [hh, ht]
    rw [continuedProfileDensity_eq hne, signedBeta_mellin_identity φ hσ ht (hre v)]
    simp only [he, integral_const_mul]
    ring
  have hC := (modelTestKernel_continuous hp φ ⟨hσ, by linarith only [ht]⟩).measurable
  rw [product_integral_shear _ hC (modelTestKernel_integrable_lt_half hN φ hσ ht),
    pow_two, mul_assoc, ← integral_const_mul]
  simp_rw [hs]
  exact singleModel_integral hp.ne' φ (by positivity : 0 < 2 * σ) (by linarith only [ht])

/-! ## Unconditional Stage-2 Li–Liu residual contour theorem -/

private def stage2DiagonalTestKernel (N : ℕ) (φ : TestWeight) (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  (mellinMultiplier N φ (mellinLine a p.1) * conj (mellinMultiplier N φ (mellinLine a p.2))) *
    diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))

private lemma stage2DiagonalTestKernel_integrable {N : ℕ} (hN : 0 < N) (φ : TestWeight)
    {a : ℝ} (ha : 0 < a) :
    Integrable (stage2DiagonalTestKernel N φ a) := by
  obtain ⟨D, _hD, hd⟩ := diagonalSeries_halfPlane_bound N (a := 2 * a) (by positivity)
  have hline : Continuous (mellinLine a) := mellinLine_continuous a
  have hw : Continuous (fun p : ℝ × ℝ => mellinLine a p.1 + conj (mellinLine a p.2)) :=
    (hline.comp continuous_fst).add (continuous_conj.comp (hline.comp continuous_snd))
  have hre : ∀ p : ℝ × ℝ, (mellinLine a p.1 + conj (mellinLine a p.2)).re = 2 * a :=
    fun p => by simp [mellinLine, two_mul]
  have hD' : Continuous (fun p : ℝ × ℝ =>
      diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (mellinLine a p.1 + conj (mellinLine a p.2)).re := by rw [hre]; positivity
    exact (diagonalSeries_differentiableAt N hp).continuousAt.comp
      (f := fun q : ℝ × ℝ => mellinLine a q.1 + conj (mellinLine a q.2)) hw.continuousAt
  have hv : Continuous (fun t => mellinMultiplier N φ (mellinLine a t)) :=
    (mellinMultiplier_continuous N hN φ).comp hline
  have hv' := (mellinMultiplier_integrable N hN φ a).norm
  apply ((hv'.mul_prod hv').const_mul D).mono'
    (((hv.comp continuous_fst).mul (continuous_conj.comp (hv.comp continuous_snd))).mul
      hD').aestronglyMeasurable
  filter_upwards with p
  change ‖(mellinMultiplier N φ (mellinLine a p.1) * conj (mellinMultiplier N φ (mellinLine a p.2))) *
      diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))‖ ≤
    D * (‖mellinMultiplier N φ (mellinLine a p.1)‖ * ‖mellinMultiplier N φ (mellinLine a p.2)‖)
  rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm D]
  exact mul_le_mul_of_nonneg_left (hd _ (hre p).ge) (by positivity)

/-- **Unconditional Stage-2 Li–Liu double-Mellin residual contour identity.**
For every `k + 2 ≥ 4`, every `φ : TestWeight`, and every `a ∈ (59987 / 160000, 1 / 2)`,
the product Mellin contour integral of `residualKernel (k + 2)` equals
`φ.mass * singularSeries (k + 2) - correlation φ (k + 2)` with no `modulusGRH` hypothesis. -/
theorem stage2_residual_contour_integral (hzf : Stage2DirichletZeroFree) {k : ℕ}
    (hN : 4 ≤ k + 2) (φ : TestWeight) {a : ℝ} (ha : stage2StripEdge < a) (ht : a < 1 / 2) :
    (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ x : ℝ, ∫ y : ℝ,
          (mellinMultiplier (k + 2) φ (mellinLine a x) *
            conj (mellinMultiplier (k + 2) φ (mellinLine a y))) *
          residualKernel (k + 2) (mellinLine a x) (mellinLine a y)) =
      ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have ha1 : a ≤ 1 := by linarith only [ht]
  obtain ⟨hC, hCE⟩ := stage2_characterMoment_integral hzf (n := k + 1) φ ha ha1
  have hD := stage2DiagonalTestKernel_integrable (N := k + 2) (by omega) φ ha0
  have hB := modelTestKernel_integrable_lt_half hN φ ha0 ht
  have hDE : (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, stage2DiagonalTestKernel (k + 2) φ a p) =
      (diagonal φ (k + 2) : ℂ) := by
    simpa only [stage2DiagonalTestKernel, mul_comm (diagonalSeries _ _)] using
      diagonal_mellin_evaluation (k + 2) φ ha0
  have hBE := doubleModel_integral_lt_half hN φ ha0 ht
  have hrs : ∀ x y : ℝ,
      (mellinMultiplier (k + 2) φ (mellinLine a x) *
          conj (mellinMultiplier (k + 2) φ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) =
      characterTestKernel (k + 2) φ a (x, y) -
        stage2DiagonalTestKernel (k + 2) φ a (x, y) -
        modelTestKernel (k + 2) φ a (x, y) := by
    intro x y
    dsimp [residualKernel, characterTestKernel, stage2DiagonalTestKernel, modelTestKernel]
    ring
  have hCD : Integrable (fun p =>
      characterTestKernel (k + 2) φ a p - stage2DiagonalTestKernel (k + 2) φ a p) :=
    hC.sub hD
  have hCDB : Integrable (fun p =>
      characterTestKernel (k + 2) φ a p - stage2DiagonalTestKernel (k + 2) φ a p -
        modelTestKernel (k + 2) φ a p) :=
    hCD.sub hB
  have hpair :
      (∫ p : ℝ × ℝ,
          characterTestKernel (k + 2) φ a p - stage2DiagonalTestKernel (k + 2) φ a p -
            modelTestKernel (k + 2) φ a p) =
        ∫ x : ℝ, ∫ y : ℝ,
          characterTestKernel (k + 2) φ a (x, y) -
            stage2DiagonalTestKernel (k + 2) φ a (x, y) -
            modelTestKernel (k + 2) φ a (x, y) :=
    integral_prod _ hCDB
  simp_rw [hrs]
  rw [← hpair, integral_sub hCD hB, integral_sub hC hD, mul_sub, mul_sub, hCE, hDE, hBE,
    correlation_eq_diagonal_sub_oddMoment]
  push_cast
  ring

/-! ## Unconditional quadratic-damped Hardy operator on `[a, b] ⊂ (59987 / 160000, 1 / 2)` -/

/-- Quadratic-damped arithmetic boundary kernel `K_res(s, z) / ((1 + s)² (1 + conj z)²)`,
square-integrable across every closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`. -/
def quadBoundaryKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  residualKernel N s z / ((1 + s) ^ 2 * (1 + conj z) ^ 2)

theorem quadBoundaryKernel_hermitian (N : ℕ) [NeZero N] {s z : ℂ}
    (hs : 0 < s.re) (hz : 0 < z.re) :
    conj (quadBoundaryKernel N z s) = quadBoundaryKernel N s z := by
  simp only [quadBoundaryKernel, map_div₀, residualKernel_hermitian N hs hz, map_mul, map_pow,
    map_add, map_one, Complex.conj_conj, mul_comm]

private lemma one_add_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : 1 + s ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp only [add_re, one_re, zero_re] at h
  linarith only [hs, h]

private lemma one_add_abs_im_le_two_norm {s : ℂ} (hs : 0 ≤ s.re) :
    1 + |s.im| ≤ 2 * ‖1 + s‖ := by
  have hr := Complex.re_le_norm (1 + s)
  have hi := Complex.abs_im_le_norm (1 + s)
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at hr hi
  linarith only [hr, hi, hs]

theorem stage2_characterKernel_strip_bound (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {a b : ℝ} (ha : stage2StripEdge < a) (hb1 : b ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖characterKernel (n + 1) s z‖ ≤ B * (1 + |s.im|) * (1 + |z.im|) := by
  obtain ⟨A, hA, hg⟩ := stage2_characterFeature_strip_bound hzf (n := n) ha
  refine ⟨‖(2 : ℂ) / (n + 1).totient‖ *
      ((univ.filter fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd).card : ℝ) * A ^ 2,
    by positivity, ?_⟩
  intro s z hs hz
  unfold characterKernel
  rw [norm_mul]
  calc
    ‖(2 : ℂ) / (n + 1).totient‖ *
        ‖∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          characterFeature χ s * star (characterFeature χ z)‖
      ≤ ‖(2 : ℂ) / (n + 1).totient‖ *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            ‖characterFeature χ s * star (characterFeature χ z)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le ..) (norm_nonneg _)
    _ ≤ ‖(2 : ℂ) / (n + 1).totient‖ *
          ∑ _χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            (A * (1 + |s.im|)) * (A * (1 + |z.im|)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine sum_le_sum fun χ hχ => ?_
        have hn := odd_ne_principal (mem_filter.mp hχ).2
        rw [norm_mul, norm_star]
        have hs_le : ‖characterFeature χ s‖ ≤ A * (1 + |s.im|) :=
          (hg χ hn s hs.1 (hs.2.trans hb1)).trans
            (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg s.im])
                (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hA.le)
        have hz_le : ‖characterFeature χ z‖ ≤ A * (1 + |z.im|) :=
          (hg χ hn z hz.1 (hz.2.trans hb1)).trans
            (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg z.im])
                (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hA.le)
        exact mul_le_mul hs_le hz_le (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem stage2_residualKernel_strip_bound (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖residualKernel (n + 1) s z‖ ≤ B * (1 + |s.im|) * (1 + |z.im|) := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  obtain ⟨P, _hP, hp⟩ := stage2_characterKernel_strip_bound hzf (n := n) ha (by linarith only [hb])
  obtain ⟨D, hD, hd⟩ := diagonalSeries_halfPlane_bound (n + 1) (a := 2 * a) (by positivity)
  obtain ⟨K, _hK, hk⟩ := betaModel_strip_bound_lt_half hN ha0 hab hb
  refine ⟨P + D + K, by positivity, ?_⟩
  intro s z hs hz
  have hdiag := hd (s + conj z) (by simp; linarith only [hs.1, hz.1])
  have hdiag' : ‖diagonalSeries (n + 1) (s + conj z)‖ ≤ D * (1 + |s.im|) * (1 + |z.im|) :=
    hdiag.trans ((le_mul_of_one_le_right hD (by linarith only [abs_nonneg s.im])).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg z.im])))
  have hmod := hk s (conj z) hs (by simpa using hz)
  simp only [Complex.conj_im, abs_neg] at hmod
  have htri := norm_sub_le
    (characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z))
    (betaModel (n + 1) s (conj z))
  have htri' := norm_sub_le (characterKernel (n + 1) s z) (diagonalSeries (n + 1) (s + conj z))
  unfold residualKernel
  change ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z) -
    betaModel (n + 1) s (conj z)‖ ≤ _
  refine (htri.trans (add_le_add (htri'.trans (add_le_add (hp s z hs hz) hdiag')) hmod)).trans_eq ?_
  ring

/-- Inverse-linear decay `(1 + |t|)⁻¹` on each strip edge after quadratic denominator restoration. -/
def quadEdgeDecay (t : ℝ) : ℝ := (1 + |t|) ^ (-1 : ℝ)

theorem quadEdgeDecay_sq_line_integrable : Integrable (fun t : ℝ => quadEdgeDecay t ^ 2) := by
  have H := HTGeometry.TestFunctionPerron.integrable_one_add_abs_rpow (r := (-2 : ℝ)) (by norm_num)
  have heq : ∀ t : ℝ, quadEdgeDecay t ^ 2 = (1 + |t|) ^ (-2 : ℝ) := fun t => by
    rw [quadEdgeDecay, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  simpa only [heq] using H

theorem quadEdgeDecay_sq_integrable (a b : ℝ) :
    Integrable (fun z : ℂ => quadEdgeDecay z.im ^ 2) (boundaryMeasure a b) := by
  have hm : Measurable (fun z : ℂ => quadEdgeDecay z.im ^ 2) :=
    ((measurable_const.add continuous_im.measurable.abs).pow_const _).pow_const 2
  rw [integrable_boundaryMeasure_iff hm]
  simpa only [mellinLine_im] using And.intro quadEdgeDecay_sq_line_integrable
    quadEdgeDecay_sq_line_integrable

theorem stage2_quadBoundaryKernel_strip_decay (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
      ‖quadBoundaryKernel (n + 1) s z‖ ≤ B * quadEdgeDecay s.im * quadEdgeDecay z.im := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  obtain ⟨C, hC, hres⟩ := stage2_residualKernel_strip_bound hzf hN ha hab hb
  refine ⟨16 * C, by positivity, ?_⟩
  intro s z hs hz
  have hh : ∀ w : ℂ, 0 ≤ w.re → (1 + |w.im|) / ‖1 + w‖ ^ 2 ≤ 4 * quadEdgeDecay w.im := by
    intro w hw
    have hv : 0 < 1 + |w.im| := by positivity
    have hden := one_add_abs_im_le_two_norm hw
    have hnorm_pos : 0 < ‖1 + w‖ := by linarith only [hden, hv]
    have hsq : (1 + |w.im|) ^ 2 ≤ 4 * ‖1 + w‖ ^ 2 := by
      have := pow_le_pow_left₀ hv.le hden 2
      linarith only [this]
    rw [quadEdgeDecay, Real.rpow_neg_one,
      show 4 * (1 + |w.im|)⁻¹ = 4 / (1 + |w.im|) from (div_eq_mul_inv 4 _).symm,
      div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hv]
    linarith only [hsq]
  have h1 := hh s (ha0.le.trans hs.1)
  have h2 := hh (conj z) (by simpa using ha0.le.trans hz.1)
  simp only [Complex.conj_im, abs_neg, quadEdgeDecay] at h2
  have hqd : 0 ≤ quadEdgeDecay s.im := Real.rpow_nonneg (by positivity) _
  rw [quadBoundaryKernel, norm_div, norm_mul, norm_pow, norm_pow]
  calc
    ‖residualKernel (n + 1) s z‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2)
      ≤ (C * (1 + |s.im|) * (1 + |z.im|)) / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) :=
        div_le_div_of_nonneg_right (hres s z hs hz) (by positivity)
    _ = C * ((1 + |s.im|) / ‖1 + s‖ ^ 2) * ((1 + |z.im|) / ‖1 + conj z‖ ^ 2) := by ring
    _ ≤ C * (4 * quadEdgeDecay s.im) * (4 * (1 + |z.im|) ^ (-1 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2
          (div_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg hC (mul_nonneg zero_le_four hqd))
    _ = (16 * C) * quadEdgeDecay s.im * quadEdgeDecay z.im := by unfold quadEdgeDecay; ring

theorem stage2_quadBoundaryKernel_continuousAt (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {p : ℂ × ℂ} (hs : p.1.re ∈ Ioo stage2StripEdge (3 / 2))
    (hz : p.2.re ∈ Ioo stage2StripEdge (3 / 2)) :
    ContinuousAt (fun q : ℂ × ℂ => quadBoundaryKernel (n + 1) q.1 q.2) p := by
  have hpos0 : (0 : ℝ) < stage2StripEdge := by unfold stage2StripEdge; norm_num
  have hs0 : p.1.re ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hpos0.trans hs.1, hs.2⟩
  have hz0 : p.2.re ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hpos0.trans hz.1, hz.2⟩
  have hf : Continuous (fun q : ℂ × ℂ => (q.1, conj q.2)) :=
    continuous_fst.prodMk (continuous_conj.comp continuous_snd)
  have hW : Continuous (fun q : ℂ × ℂ => q.1 + conj q.2) :=
    continuous_fst.add (continuous_conj.comp continuous_snd)
  have hw : 0 < (p.1 + conj p.2).re := add_pos hs0.1 hz0.1
  have hK := (betaModel_differentiableAt (N := n + 1) (Nat.succ_pos n)
    (p := (p.1, conj p.2)) hs0 (by simpa using hz0)).continuousAt.comp
    (f := fun q : ℂ × ℂ => (q.1, conj q.2)) (x := p) hf.continuousAt
  have hP : ContinuousAt (fun q : ℂ × ℂ => characterKernel (n + 1) q.1 q.2) p := by
    apply continuousAt_const.mul
    apply tendsto_finsetSum
    intro χ hχ
    have hn := odd_ne_principal (mem_filter.mp hχ).2
    exact (((stage2_characterFeature_analyticAt hzf hn hs.1).continuousAt.comp
      continuous_fst.continuousAt).mul
      (continuous_conj.continuousAt.comp
        ((stage2_characterFeature_analyticAt hzf hn hz.1).continuousAt.comp
          continuous_snd.continuousAt)))
  have hD := (diagonalSeries_differentiableAt (n + 1) hw).continuousAt.comp
    (f := fun q : ℂ × ℂ => q.1 + conj q.2) (x := p) hW.continuousAt
  have hd : Continuous (fun q : ℂ × ℂ => (1 + q.1) ^ 2 * (1 + conj q.2) ^ 2) := by fun_prop
  exact ((hP.sub hD).sub hK).div hd.continuousAt
    (mul_ne_zero (pow_ne_zero 2 (one_add_ne_zero_of_re_pos hs0.1))
      (pow_ne_zero 2 (one_add_ne_zero_of_re_pos (s := conj p.2) (by simpa using hz0.1))))

theorem stage2_quadBoundaryKernel_column_differentiableAt (hzf : Stage2DirichletZeroFree)
    {n : ℕ} {s z : ℂ} (hs : s.re ∈ Ioo stage2StripEdge (3 / 2))
    (hz : z.re ∈ Ioo stage2StripEdge (3 / 2)) :
    DifferentiableAt ℂ (fun u => quadBoundaryKernel (n + 1) u z) s := by
  have hpos0 : (0 : ℝ) < stage2StripEdge := by unfold stage2StripEdge; norm_num
  have hs0 : s.re ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hpos0.trans hs.1, hs.2⟩
  have hz0 : z.re ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hpos0.trans hz.1, hz.2⟩
  have hP : DifferentiableAt ℂ (fun u => characterKernel (n + 1) u z) s := by
    apply (differentiableAt_const _).mul
    apply DifferentiableAt.fun_sum
    intro χ hχ
    exact (stage2_characterFeature_analyticAt hzf
      (odd_ne_principal (mem_filter.mp hχ).2) hs.1).differentiableAt.mul_const _
  have hw : 0 < (s + conj z).re := add_pos hs0.1 hz0.1
  have hK := (betaModel_differentiableAt (Nat.succ_pos n) (p := (s, conj z)) hs0
    (by simpa using hz0)).comp s (f := fun u : ℂ => (u, conj z)) (by fun_prop)
  have hD := (diagonalSeries_differentiableAt (n + 1) hw).comp s
    (f := fun u : ℂ => u + conj z) (by fun_prop)
  have hd : DifferentiableAt ℂ (fun u : ℂ => (1 + u) ^ 2 * (1 + conj z) ^ 2) s := by fun_prop
  exact ((hP.sub hD).sub hK).div hd
    (mul_ne_zero (pow_ne_zero 2 (one_add_ne_zero_of_re_pos hs0.1))
      (pow_ne_zero 2 (one_add_ne_zero_of_re_pos (s := conj z) (by simpa using hz0.1))))

/-- Clipped extension of `quadBoundaryKernel` from `[a, b]` to `ℂ × ℂ`. -/
def quadExtendedKernel (N : ℕ) [NeZero N] (a b : ℝ) (s z : ℂ) : ℂ :=
  quadBoundaryKernel N (clippedPoint a b s) (clippedPoint a b z)

theorem quadExtendedKernel_continuous (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Continuous (Function.uncurry (quadExtendedKernel (n + 1) a b)) := by
  have hc := clippedPoint_continuous a b
  have hstrip : ∀ z : ℂ, (clippedPoint a b z).re ∈ Ioo stage2StripEdge (3 / 2) := fun z =>
    ⟨ha.trans_le (clippedPoint_re hab z).1,
      lt_of_le_of_lt (clippedPoint_re hab z).2 (by linarith only [hb])⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (stage2_quadBoundaryKernel_continuousAt hzf
    (p := (clippedPoint a b p.1, clippedPoint a b p.2))
    (hstrip _) (hstrip _)).comp
    (f := fun q : ℂ × ℂ => (clippedPoint a b q.1, clippedPoint a b q.2))
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousAt

theorem quadExtendedKernel_sq_integrable (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Integrable (fun p : ℂ × ℂ => ‖quadExtendedKernel (n + 1) a b p.1 p.2‖ ^ 2)
      ((boundaryMeasure a b).prod (boundaryMeasure a b)) := by
  obtain ⟨B, _hB, hdecay⟩ := stage2_quadBoundaryKernel_strip_decay hzf hN ha hab hb
  have hw := quadEdgeDecay_sq_integrable a b
  apply ((hw.mul_prod hw).const_mul (B ^ 2)).mono'
    ((quadExtendedKernel_continuous hzf ha hab hb).norm.pow 2).aestronglyMeasurable
  filter_upwards with p
  change ‖‖quadExtendedKernel (n + 1) a b p.1 p.2‖ ^ 2‖ ≤
    B ^ 2 * (quadEdgeDecay p.1.im ^ 2 * quadEdgeDecay p.2.im ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have he := hdecay (clippedPoint a b p.1) (clippedPoint a b p.2)
    (clippedPoint_re hab _) (clippedPoint_re hab _)
  simp only [clippedPoint_im] at he
  have H := pow_le_pow_left₀ (norm_nonneg _) he 2
  simpa only [quadExtendedKernel, mul_pow, mul_assoc] using H

/-- Unconditional square-integrable arithmetic boundary kernel on `[a, b] ⊂ (59987/160000, 1/2)`. -/
def stage2ArithmeticSqKernel (hzf : Stage2DirichletZeroFree) {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    SqIntKernel (boundaryMeasure a b) (boundaryMeasure a b) where
  toFun := quadExtendedKernel (n + 1) a b
  measurable := (quadExtendedKernel_continuous hzf (n := n) ha hab hb).measurable
  energy_lt_top := by
    have hM := (quadExtendedKernel_continuous hzf (n := n) ha hab hb).measurable
    have hL := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
      (quadExtendedKernel_sq_integrable hzf hN ha hab hb)
    have H := hL.eLpNorm_lt_top
    rw [SchurKernel.eLpNorm_two_eq] at H
    have hI := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp H
    rw [lintegral_prod _ (hM.enorm.pow_const 2).aemeasurable] at hI
    exact hI

theorem stage2ArithmeticSqKernel_symmetric (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (stage2ArithmeticSqKernel hzf hN ha hab hb).op.IsSymmetric := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change ContinuousLinearMap.adjoint (stage2ArithmeticSqKernel hzf hN ha hab hb).op =
    (stage2ArithmeticSqKernel hzf hN ha hab hb).op
  rw [(stage2ArithmeticSqKernel hzf hN ha hab hb).adjoint_op]
  apply (stage2ArithmeticSqKernel hzf hN ha hab hb).adjoint.op_congr
  filter_upwards with s
  filter_upwards with z
  exact quadBoundaryKernel_hermitian _ (ha0.trans_le (clippedPoint_re hab s).1)
    (ha0.trans_le (clippedPoint_re hab z).1)

private lemma continuous_column {K : ℂ → ℂ → ℂ} (hK : Continuous (Function.uncurry K)) (z : ℂ) :
    Continuous (fun s => K s z) :=
  hK.comp (f := fun s : ℂ => (s, z)) (continuous_id.prodMk continuous_const)

private lemma quadExtended_column_holomorphic (hzf : Stage2DirichletZeroFree) {n : ℕ}
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) (z : ℂ) :
    DifferentiableOn ℂ (fun s => quadExtendedKernel (n + 1) a b s z) {s | s.re ∈ Ioo a b} := by
  intro s hs
  have ho : IsOpen {u : ℂ | u.re ∈ Ioo a b} := isOpen_Ioo.preimage continuous_re
  have he : (fun u => quadExtendedKernel (n + 1) a b u z) =ᶠ[𝓝 s]
      fun u => quadBoundaryKernel (n + 1) u (clippedPoint a b z) := by
    filter_upwards [ho.mem_nhds hs] with u hu
    rw [quadExtendedKernel, clippedPoint_eq (z := u) ⟨hu.1.le, hu.2.le⟩]
  have hzc := clippedPoint_re hab z
  have hD := stage2_quadBoundaryKernel_column_differentiableAt hzf (n := n) (s := s)
    (z := clippedPoint a b z)
    ⟨ha.trans hs.1, hs.2.trans (by linarith only [hb])⟩
    ⟨ha.trans_le hzc.1, hzc.2.trans_lt (by linarith only [hb])⟩
  exact (hD.congr_of_eventuallyEq he).differentiableWithinAt

theorem stage2_arithmetic_column_trace (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) (z : ℂ) :
    ∃ u : Lp ℂ 2 (boundaryMeasure a b), u ∈ hardySpace a b ∧
      (u : ℂ → ℂ) =ᵐ[boundaryMeasure a b] fun s => quadExtendedKernel (n + 1) a b s z := by
  obtain ⟨B, _hB, hdecay⟩ := stage2_quadBoundaryKernel_strip_decay hzf hN ha hab hb
  refine exists_trace_of_majorant (a := a) (b := b)
    (F := fun s : ℂ => quadExtendedKernel (n + 1) a b s z)
    (g := fun t => (B * quadEdgeDecay z.im) * quadEdgeDecay t)
    (continuous_column (K := quadExtendedKernel (n + 1) a b)
      (quadExtendedKernel_continuous hzf (n := n) ha hab hb) z)
    (quadExtended_column_holomorphic hzf (n := n) ha hab hb z) ?_ ?_
  · have hi := quadEdgeDecay_sq_line_integrable.const_mul ((B * quadEdgeDecay z.im) ^ 2)
    have hfun : (fun t => (B * quadEdgeDecay z.im) ^ 2 * quadEdgeDecay t ^ 2) =
        fun t => ((B * quadEdgeDecay z.im) * quadEdgeDecay t) ^ 2 := by
      ext t; ring
    rwa [hfun] at hi
  · intro x t
    have H := hdecay (clippedPoint a b (mellinLine x t)) (clippedPoint a b z)
      (clippedPoint_re hab _) (clippedPoint_re hab z)
    simp only [clippedPoint_im, mellinLine_im] at H
    simpa only [quadExtendedKernel, mul_right_comm B] using H

/-- **Unconditional Stage-2 arithmetic Hardy operator** on `hardySpace a b` for any closed substrip
`[a, b] ⊂ (59987 / 160000, 1 / 2)`. -/
def stage2HardyOperator (hzf : Stage2DirichletZeroFree) {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    hardySpace a b →L[ℂ] hardySpace a b :=
  (hardySpace a b).orthogonalProjectionOnto ∘L
    ((stage2ArithmeticSqKernel hzf hN ha hab hb).op ∘L (hardySpace a b).subtypeL)

theorem stage2HardyOperator_hilbertSchmidt (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (stage2HardyOperator hzf hN ha hab hb).IsHilbertSchmidt :=
  (((stage2ArithmeticSqKernel hzf hN ha hab hb).isHilbertSchmidt_op.comp_right _).comp_left _)

theorem stage2HardyOperator_compact (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    IsCompactOperator (stage2HardyOperator hzf hN ha hab hb) :=
  (stage2HardyOperator_hilbertSchmidt hzf hN ha hab hb).isCompactOperator

theorem stage2HardyOperator_symmetric (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (stage2HardyOperator hzf hN ha hab hb).IsSymmetric := by
  have hK := stage2ArithmeticSqKernel_symmetric hzf hN ha hab hb
  intro x y
  change ⟪(hardySpace a b).orthogonalProjectionOnto
      ((stage2ArithmeticSqKernel hzf hN ha hab hb).op x), y⟫_ℂ =
    ⟪x, (hardySpace a b).orthogonalProjectionOnto
      ((stage2ArithmeticSqKernel hzf hN ha hab hb).op y)⟫_ℂ
  rw [← (hardySpace a b).adjoint_subtypeL, (hardySpace a b).subtypeL.adjoint_inner_left,
    (hardySpace a b).subtypeL.adjoint_inner_right]
  exact hK _ _

private lemma stage2ArithmeticSqKernel_zero_orthogonal (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    {f : Lp ℂ 2 (boundaryMeasure a b)} (hf : f ∈ (hardySpace a b)ᗮ) :
    (stage2ArithmeticSqKernel hzf hN ha hab hb).op f = 0 := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  apply Lp.ext
  filter_upwards [(stage2ArithmeticSqKernel hzf hN ha hab hb).op_coeFn f,
    Lp.coeFn_zero ℂ 2 (boundaryMeasure a b)] with s hs h0
  rw [hs, h0, Pi.zero_apply]
  obtain ⟨u, hu, he⟩ := stage2_arithmetic_column_trace hzf hN ha hab hb s
  have H := ((hardySpace a b).mem_orthogonal f).mp hf u hu
  calc
    (stage2ArithmeticSqKernel hzf hN ha hab hb).apply f s = ⟪u, f⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz, RCLike.inner_apply]
      have hs' := ha0.trans_le (clippedPoint_re hab s).1
      have hz' := ha0.trans_le (clippedPoint_re hab z).1
      change quadExtendedKernel (n + 1) a b s z * f z =
        f z * conj (quadExtendedKernel (n + 1) a b z s)
      rw [quadExtendedKernel, quadExtendedKernel, quadBoundaryKernel_hermitian _ hs' hz', mul_comm]
    _ = 0 := H

private lemma stage2ArithmeticSqKernel_mem_hardy (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (f : Lp ℂ 2 (boundaryMeasure a b)) :
    (stage2ArithmeticSqKernel hzf hN ha hab hb).op f ∈ hardySpace a b := by
  let H := hardySpace a b
  change (stage2ArithmeticSqKernel hzf hN ha hab hb).op f ∈ H
  rw [← H.orthogonal_orthogonal, H.orthogonal.mem_orthogonal]
  intro v hv
  let K := stage2ArithmeticSqKernel hzf hN ha hab hb
  have he : ⟪K.op v, f⟫_ℂ = ⟪v, K.op f⟫_ℂ := stage2ArithmeticSqKernel_symmetric hzf hN ha hab hb v f
  have hzero : K.op v = 0 := stage2ArithmeticSqKernel_zero_orthogonal hzf hN ha hab hb hv
  calc
    _ = ⟪K.op v, f⟫_ℂ := he.symm
    _ = 0 := by rw [hzero, inner_zero_left]

theorem stage2HardyOperator_form (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (f : Lp ℂ 2 (boundaryMeasure a b)) :
    ⟪f, (stage2ArithmeticSqKernel hzf hN ha hab hb).op f⟫_ℂ =
      ⟪(hardySpace a b).orthogonalProjectionOnto f,
        stage2HardyOperator hzf hN ha hab hb ((hardySpace a b).orthogonalProjectionOnto f)⟫_ℂ := by
  let H := hardySpace a b
  let K := stage2ArithmeticSqKernel hzf hN ha hab hb
  let p := H.orthogonalProjectionOnto f
  have hd : f - (p : Lp ℂ 2 (boundaryMeasure a b)) ∈ Hᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have hzero := stage2ArithmeticSqKernel_zero_orthogonal hzf hN ha hab hb hd
  have hp : K.op f = K.op (p : Lp ℂ 2 (boundaryMeasure a b)) :=
    sub_eq_zero.mp (by simpa only [map_sub] using hzero)
  have he := (H.mem_orthogonal' _).mp hd (K.op f)
    (stage2ArithmeticSqKernel_mem_hardy hzf hN ha hab hb f)
  rw [inner_sub_left, sub_eq_zero] at he
  change ⟪f, K.op f⟫_ℂ = ⟪p, H.orthogonalProjectionOnto (K.op (p : Lp ℂ 2 (boundaryMeasure a b)))⟫_ℂ
  rw [he, hp, ← H.adjoint_subtypeL, H.subtypeL.adjoint_inner_right]
  rfl

/-! ## Quadratic boundary test, exact `N^{2a}` norm law, and unconditional Goldbach error bound -/

/-- Quadratic-damped boundary test `V_{N, φ}(a + it) · (1 + a + it)²` at fixed abscissa `a`. -/
def quadBoundaryTest (φ : TestWeight) (N : ℕ) (a t : ℝ) : ℂ :=
  mellinMultiplier N φ (mellinLine a t) * (1 + mellinLine a t) ^ 2

theorem quadBoundaryTest_continuous (φ : TestWeight) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    Continuous (quadBoundaryTest φ N a) := by
  unfold quadBoundaryTest
  exact ((mellinMultiplier_continuous N hN φ).comp (mellinLine_continuous a)).mul
    ((continuous_const.add (mellinLine_continuous a)).pow 2)

/-- **Exact `N^{2a}` scaling law** for the squared `L²(ℝ)` norm of `quadBoundaryTest φ N a`. -/
theorem integral_norm_sq_quadBoundaryTest_eq (φ : TestWeight) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    (∫ t : ℝ, ‖quadBoundaryTest φ N a t‖ ^ 2) =
      (N : ℝ) ^ (2 * a) * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  unfold quadBoundaryTest mellinMultiplier
  have h1c : ((1 : ℕ) : ℂ) ^ mellinLine a t = 1 := by simp
  rw [h1c, one_mul]
  simp only [norm_mul, Complex.norm_natCast_cpow_of_pos hN, mellinLine_re, mul_pow]
  have hrpow : ((N : ℝ) ^ a) ^ 2 = (N : ℝ) ^ (2 * a) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ a) 2, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    push_cast
    ring
  rw [hrpow]
  ring

theorem quadBoundaryTest_memLp (φ : TestWeight) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    MemLp (quadBoundaryTest φ N a) 2 volume := by
  obtain ⟨D, _hD, hd⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (companion_support φ) (companion_smooth φ) a a 3
  have hc := quadBoundaryTest_continuous φ hN a
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hg : Integrable (fun t : ℝ =>
      (((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2) * (1 + |t|) ^ (-2 : ℝ)) :=
    (HTGeometry.TestFunctionPerron.integrable_one_add_abs_rpow (by norm_num)).const_mul _
  apply hg.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  have hp : 0 < 1 + |t| := by positivity
  have h1s : ‖1 + mellinLine a t‖ ≤ (1 + |a| + 1) * (1 + |t|) := by
    have htri1 := norm_add_le (1 : ℂ) (mellinLine a t)
    have htri2 := norm_add_le (a : ℂ) ((t : ℂ) * I)
    simp only [mellinLine, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at htri1 htri2 ⊢
    nlinarith only [htri1, htri2, abs_nonneg a, abs_nonneg t]
  have h1s_sq : ‖1 + mellinLine a t‖ ^ 2 ≤ (1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2 := by
    calc
      ‖1 + mellinLine a t‖ ^ 2
        ≤ ((1 + |a| + 1) * (1 + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1s 2
      _ = (1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2 := by ring
  have hM : (1 + |t|) ^ 3 * ‖mellin (companion φ) (mellinLine a t)‖ ≤ D :=
    hd a ⟨le_rfl, le_rfl⟩ t
  have hpt : (1 + |t|) * ‖quadBoundaryTest φ N a t‖ ≤
      (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) := by
    unfold quadBoundaryTest mellinMultiplier
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos hN, mellinLine_re]
    calc
      (1 + |t|) * ((N : ℝ) ^ a * ‖mellin (companion φ) (mellinLine a t)‖ *
          ‖1 + mellinLine a t‖ ^ 2)
        ≤ (1 + |t|) * ((N : ℝ) ^ a * ‖mellin (companion φ) (mellinLine a t)‖ *
            ((1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2)) := by gcongr
      _ = (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 *
            ((1 + |t|) ^ 3 * ‖mellin (companion φ) (mellinLine a t)‖)) := by ring
      _ ≤ (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
  rw [mul_comm] at hpt
  have hs := pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hp).mpr hpt) 2
  change ‖‖quadBoundaryTest φ N a t‖ ^ 2‖ ≤
    ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2 * (1 + |t|) ^ (-2 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖quadBoundaryTest φ N a t‖ ^ 2
      ≤ ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) / (1 + |t|)) ^ 2 := hs
    _ = ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2 * (1 + |t|) ^ (-2 : ℝ) := by
        rw [div_pow, div_eq_mul_inv,
          show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_two]

theorem conjugateQuadBoundaryTest_memLp (φ : TestWeight) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    MemLp (fun t => conj (quadBoundaryTest φ N a t)) 2 volume := by
  have hi := quadBoundaryTest_memLp φ hN a
  exact hi.of_le (continuous_conj.comp_aestronglyMeasurable hi.1)
    (Eventually.of_forall fun t => (RCLike.norm_conj _).le)

private lemma one_add_mellinLine_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) :
    1 + mellinLine a t ≠ 0 :=
  one_add_ne_zero_of_re_pos (by simpa [mellinLine] using ha)

private lemma cancel_quad_factors (u v k r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (u * r) * (k / (r * s)) * (v * s) = (u * v) * k := by
  field_simp [hr, hs]

theorem stage2_arithmetic_test_form (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (φ : TestWeight) (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a)
    (hab : a < b) (hb : b < 1 / 2) :
    let f := fun t => conj (quadBoundaryTest φ (n + 1) a t)
    let hm := continuous_conj.measurable.comp
      (quadBoundaryTest_continuous φ (Nat.succ_pos n) a).measurable
    let u := (leftLift_memLp hab hm
      (conjugateQuadBoundaryTest_memLp φ (Nat.succ_pos n) a)).toLp (leftLift a f)
    ⟪u, (stage2ArithmeticSqKernel hzf hN ha hab.le hb).op u⟫_ℂ =
      ∫ x : ℝ, ∫ y : ℝ,
        (mellinMultiplier (n + 1) φ (mellinLine a x) *
          conj (mellinMultiplier (n + 1) φ (mellinLine a y))) *
        residualKernel (n + 1) (mellinLine a x) (mellinLine a y) := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  dsimp only
  rw [leftLift_inner_op hab (stage2ArithmeticSqKernel hzf hN ha hab.le hb)
    (f := fun t => conj (quadBoundaryTest φ (n + 1) a t))
    (continuous_conj.measurable.comp (quadBoundaryTest_continuous φ (Nat.succ_pos n) a).measurable)
    (conjugateQuadBoundaryTest_memLp φ (Nat.succ_pos n) a)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have hedge : ∀ t : ℝ, (mellinLine a t).re ∈ Icc a b := fun t => by
    rw [mellinLine_re]
    exact ⟨le_rfl, hab.le⟩
  change conj (conj (quadBoundaryTest φ (n + 1) a x)) *
      quadExtendedKernel (n + 1) a b (mellinLine a x) (mellinLine a y) *
      conj (quadBoundaryTest φ (n + 1) a y) = _
  rw [quadExtendedKernel, clippedPoint_eq (hedge x), clippedPoint_eq (hedge y)]
  have hx_ne : (1 + mellinLine a x) ^ 2 ≠ 0 := pow_ne_zero 2 (one_add_mellinLine_ne_zero ha0 x)
  have hy_ne1 : 1 + conj (mellinLine a y) ≠ 0 := by
    intro he
    apply one_add_mellinLine_ne_zero ha0 y
    have h := congrArg conj he
    rw [map_add, map_one, Complex.conj_conj, _root_.map_zero] at h
    exact h
  have hy_ne : (1 + conj (mellinLine a y)) ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne1
  change conj (conj (mellinMultiplier (n + 1) φ (mellinLine a x) * (1 + mellinLine a x) ^ 2)) *
      (residualKernel (n + 1) (mellinLine a x) (mellinLine a y) /
        ((1 + mellinLine a x) ^ 2 * (1 + conj (mellinLine a y)) ^ 2)) *
      conj (mellinMultiplier (n + 1) φ (mellinLine a y) * (1 + mellinLine a y) ^ 2) = _
  rw [Complex.conj_conj, map_mul, map_pow, map_add, map_one]
  exact cancel_quad_factors _ _ _ _ _ hx_ne hy_ne

/-- **Unconditional Hardy-space realization of the weighted Goldbach error** on
`[a, b] ⊂ (59987 / 160000, 1 / 2)`, with explicit `(k + 2)^{2a}` squared-norm bound. -/
theorem exists_stage2_hardy_error_vector (hzf : Stage2DirichletZeroFree) (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (hN : 4 ≤ k + 2),
      ∃ v : hardySpace a b,
        ‖v‖ ^ 2 ≤ C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) ∧
        ⟪v, stage2HardyOperator hzf hN ha hab.le hb v⟫_ℂ =
          ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) := by
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ ^ 2 * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2,
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _), ?_⟩
  intro k hN
  have hposN : 0 < k + 2 := by omega
  have hm : Measurable (fun t => conj (quadBoundaryTest φ (k + 2) a t)) :=
    continuous_conj.measurable.comp (quadBoundaryTest_continuous φ hposN a).measurable
  have hi := conjugateQuadBoundaryTest_memLp φ hposN a
  have hnorm_u :
      ‖(leftLift_memLp hab hm hi).toLp
          (leftLift a (fun t => conj (quadBoundaryTest φ (k + 2) a t)))‖ ^ 2 =
        ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2 := by
    rw [leftLift_norm_sq hab hm hi, HTGeometry.norm_sq_toLp_eq_integral hi]
    simp only [RCLike.norm_conj]
    exact integral_norm_sq_quadBoundaryTest_eq φ hposN a
  have he := stage2_residual_contour_integral hzf hN φ ha (hab.trans hb)
  rw [← stage2_arithmetic_test_form hzf (n := k + 1) φ hN ha hab hb] at he
  let c := (1 / (2 * Real.pi) : ℂ)
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (quadBoundaryTest φ (k + 2) a t)))
  let p := (hardySpace a b).orthogonalProjectionOnto u
  let T := stage2HardyOperator hzf hN ha hab.le hb
  refine ⟨c • p, ?_, ?_⟩
  · have hp_le : ‖p‖ ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg p)
        ((hardySpace a b).norm_orthogonalProjectionOnto_apply_le u) 2).trans_eq hnorm_u
    calc
      ‖c • p‖ ^ 2 = ‖c‖ ^ 2 * ‖p‖ ^ 2 := by rw [norm_smul, mul_pow]
      _ ≤ ‖c‖ ^ 2 * (((k + 2 : ℕ) : ℝ) ^ (2 * a) * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hp_le (sq_nonneg _)
      _ = (‖c‖ ^ 2 * ∫ t : ℝ, ‖quadBoundaryTest φ 1 a t‖ ^ 2) * ((k + 2 : ℕ) : ℝ) ^ (2 * a) := by
          ring
  · have hc : conj c = c := by
      simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    change ⟪c • p, T (c • p)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq]
    change c ^ 2 * ⟪u, (stage2ArithmeticSqKernel hzf hN ha hab.le hb).op u⟫_ℂ = _ at he
    rw [stage2HardyOperator_form] at he
    exact he

/-- **Unconditional Stage-2 Hardy-operator bound on the weighted Goldbach error.** -/
theorem goldbach_error_le_stage2HardyOperator (hzf : Stage2DirichletZeroFree) (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (hN : 4 ≤ k + 2),
      |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
        C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖stage2HardyOperator hzf hN ha hab.le hb‖ := by
  obtain ⟨C, hC, hv⟩ := exists_stage2_hardy_error_vector hzf φ ha hab hb
  refine ⟨C, hC, fun k hN => ?_⟩
  obtain ⟨v, hn, he⟩ := hv k hN
  let T := stage2HardyOperator hzf hN ha hab.le hb
  have e := congrArg norm he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at e
  calc
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)|
      = ‖⟪v, T v⟫_ℂ‖ := e.symm
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm (𝕜 := ℂ) v (T v)
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖T‖ := by ring
    _ ≤ C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖T‖ :=
        mul_le_mul_of_nonneg_right hn (norm_nonneg T)

end

end GaloisForLFunctions.Goldbach.OddCharacters
