import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage3LeverArmZeroFreeHalfPlane
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.FixedClockWavepacketRigidityAndPolynomialExcessDichotomy
import GaloisForLFunctions.RHTower.RiemannGaussian.RiemannXiSuzukiPositiveCriticalStripEtaCompletedSymmetry

/-!
# Propagation of the `69993 / 80000` Zero-Free Half-Plane and Degree-`d` Coherent Trace-Jet Theory on `AdjacentEnergyFilter`

This module establishes two unconditional blocks of theorems:

1. **Global Propagation of `zeroReSup ≤ 69993 / 80000` (`< 561033928895242 / 641243591037825 < 139987 / 160000`)
   Through Route CBH, Route PGS, and De Bruijn–Newman:**
   - `_root_.RHTower.zeroReSup ≤ 69993 / 80000` (`zeroReSup_le_69993_div_80000`),
     `zetaZeroWidth ≤ 29993 / 80000 < 59987 / 160000` (`zetaZeroWidth_le_29993_div_80000`),
     `newmanConstant ≤ 899580049 / 12800000000` (`newmanConstant_le_sub_69993`),
     `wdHeatThreshold ≤ 899580049 / 19200000000` (`wdHeatThreshold_le_sub_69993`).
   - **Route CBH:** `smoothWavepacketClockWidthReading_sub_69993`,
     `distributionalClockWidthReading_sub_69993`, `boundedClockL1WidthReading_sub_69993`, and
     `bornModeWidthReading_sub_69993` at `β = 29993 / 80000` (`∀ 0 < α < 10007 / 80000`), together
     with extended single-mode power decay across `0 < σ < 1 / 2` (`unconditional_sub_69993_renormSmoothBornCoefficient_power_upper_bound`)
     and tightened RH equivalence on `[10007 / 80000, 1 / 2) × {|Im ρ| > 184}`.
   - **Route PGS:** `hasStrictPrimeGasWitness_and_excess_discharge_sub_69993_and_height184` across
     `s.re < 10007 / 80000 ∨ 69993 / 80000 < s.re ∨ |s.im| ≤ 184`.

2. **Degree-`d` Coherent Trace-Jet Identity, Simple-Zero Obstructions, and Coalesced-Node
   Higher-Derivative Survivor on `AdjacentEnergyFilter`:**
   - **Master degree-`d` Taylor–eta trace formula (`adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift`):**
     for every `P : Polynomial ℝ` with `P.natDegree ≤ d` and every `s` with `0 < s.re`,
     `trace P s = ∑_{j=0}^d (-1)^j · (P.comp (X - C (log 2))).coeff j · iteratedDeriv j pairedEtaCore s + oddPolyShiftSeries P s`,
     with `Summable (oddPolyShiftTerm P s)`.
   - **Arbitrary-multiplicity zero isolation (`adjacentEnergy_trace_shiftedLogTwoPow_at_multiplicity`):**
     at any nontrivial zero `ρ : NontrivialZetaZero` of analytic multiplicity `m ≥ 1`, the shifted
     monomial `P_m(X) = (X + log 2)^m` annihilates all lower jet orders `0 ≤ j < m` and isolates
     `(-1)^m · iteratedDeriv m pairedEtaCore ρ.1 + oddPolyShiftSeries P_m ρ.1`.
   - **No-go obstructions for simple-zero exclusion (`trace_jet_annihilation_iff_constant_polynomial`,
     `trace_jet_functional_surjective_of_nonconstant`, `pure_shifted_square_tail_exceeds_lead_on_strip`):**
     no nonconstant polynomial annihilates the simple-zero derivative jet `ζ'(ρ)`, every nonconstant
     jet combination is surjective onto `ℂ`, and even for the pure coalesced node `(X + log 2)^2`
     the `k = 1, 2` Dirichlet harmonics strictly exceed the `k = 0` head `(log 2)^2` across all
     `σ ∈ [1 / 2, 3 / 4]`.
   - **Positive higher-order damped coalesced-node survivor (`dampedQuadraticFilter`,
     `re_oddPolyShiftSeries_dampedQuadratic_gt_one_fortieth`,
     `dampedQuadratic_trace_nonpos_forces_higher_eta_jet_floor`):**
     the pure rational shifted degree-`5` filter `P_{(2)}(X) = (X + log 2)^2 (1 - (3 / 20)(X + log 2))^3`
     satisfies `P_{(2)}(-log 2) = P_{(2)}'(-log 2) = 0` — eliminating **both** `ζ(ρ)` and `ζ'(ρ)` at
     every simple or multiple strip zero — while achieving height-uniform strict positivity
     `1 / 40 < (oddPolyShiftSeries dampedQuadraticFilter s).re` across **all** `3 / 4 ≤ s.re` and
     `Im s ∈ ℝ`. Consequently, at **every** strip zero `ρ` in `3 / 4 ≤ Re ρ < 1` (including every
     simple zero, with no assumption on `ζ'(ρ)`), `(trace dampedQuadraticFilter ρ).re ≤ 0` forces an
     unconditional height-uniform floor on the higher `pairedEtaCore` jet `(η_2''(ρ), ..., η_2^{(5)}(ρ))`.
-/

set_option autoImplicit false

noncomputable section

/-! ### Part 1: Global Propagation of `zeroReSup ≤ 69993 / 80000` Across Route CBH, Route PGS, and De Bruijn–Newman -/

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

open Filter Finset MeasureTheory Real Set
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-- **Unconditional Stage-3 lever-arm global zero-abscissa bound:**
`_root_.RHTower.zeroReSup ≤ 69993 / 80000` (`= 139986 / 160000 = 0.8749125`). -/
theorem zeroReSup_le_69993_div_80000 :
    _root_.RHTower.zeroReSup ≤ 69993 / 80000 := by
  refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
  by_contra hgt
  exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
    (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)

/-- `_root_.RHTower.zeroReSup` lies strictly below the unleveraged `c_w = 9 / 40` Stage-3 Farkas
barrier `561033928895242 / 641243591037825` as well as `139987 / 160000`. -/
theorem zeroReSup_lt_stage3_farkas_barrier :
    _root_.RHTower.zeroReSup < 561033928895242 / 641243591037825 ∧
      (561033928895242 / 641243591037825 : ℝ) < 139987 / 160000 :=
  ⟨zeroReSup_le_69993_div_80000.trans_lt (by norm_num), by norm_num⟩

/-- **Unconditional left-hand zero-free width `10007 / 80000 ≤ 1 - zeroReSup`**
(`= 20014 / 160000 = 0.1250875 > 20013 / 160000`). -/
theorem one_sub_zeroReSup_ge_10007_div_80000 :
    (10007 / 80000 : ℝ) ≤ 1 - _root_.RHTower.zeroReSup := by
  have h := zeroReSup_le_69993_div_80000
  linarith only [h]

/-- **Unconditional Stage-3 lever-arm zero-width bound (`zetaZeroWidth ≤ 29993 / 80000`):**
strictly sharpens `zetaZeroWidth_le_stage2_vertex` (`59987 / 160000 = 29993.5 / 80000`). -/
theorem zetaZeroWidth_le_29993_div_80000 :
    GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ 29993 / 80000 := by
  have h1 : _root_.RHTower.zetaZeroAbscissa ≤ 69993 / 80000 :=
    (GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le
      (by norm_num : (1 / 2 : ℝ) ≤ 69993 / 80000)).mp zeroReSup_le_69993_div_80000
  refine (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
    (by norm_num : (0 : ℝ) ≤ 29993 / 80000)).mpr ?_
  linarith only [h1]

/-- **Unconditional sharpening of the de Bruijn–Newman constant:**
`Λ ≤ 899580049 / 12800000000` (`< 3598440169 / 51200000000 < 9 / 128`). -/
theorem newmanConstant_le_sub_69993 :
    _root_.RHTower.DeBruijn.newmanConstant ≤ 899580049 / 12800000000 ∧
      (899580049 / 12800000000 : ℝ) < 3598440169 / 51200000000 := by
  have hsq : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ^ 2 ≤ (29993 / 80000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      zetaZeroWidth_le_29993_div_80000 2
  have h := GaloisForLFunctions.SquareRootThreshold.newmanConstant_le_half_sq_zetaZeroWidth
  exact ⟨by linarith only [h, hsq], by norm_num⟩

/-- **Unconditional sharpening of the slice heat threshold:**
`wdHeatThreshold ≤ 899580049 / 19200000000` (`< 3598440169 / 76800000000 < 3 / 64`). -/
theorem wdHeatThreshold_le_sub_69993 :
    _root_.RHTower.DeBruijn.wdHeatThreshold ≤ 899580049 / 19200000000 ∧
      (899580049 / 19200000000 : ℝ) < 3598440169 / 76800000000 := by
  have hsq : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ^ 2 ≤ (29993 / 80000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      zetaZeroWidth_le_29993_div_80000 2
  have h := _root_.RHTower.DeBruijn.wdHeatThreshold_le_third_sq_zetaZeroWidth
  exact ⟨by linarith only [h, hsq], by norm_num⟩

/-- **Route CBH propagation (`SmoothWavepacketClockWidthReading` at `β = 29993 / 80000`):**
fixed-interval smooth wavepacket power decay holds unconditionally across all `0 < α < 10007 / 80000`. -/
theorem smoothWavepacketClockWidthReading_sub_69993
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    SmoothWavepacketClockWidthReading σ t₁ t₂ k₀ (29993 / 80000) :=
  (isRuler_smoothWavepacketClockWidthReading hσ0 hσ1 ht h0 hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_29993_div_80000

/-- **Route CBH propagation (`DistributionalClockWidthReading` at `β = 29993 / 80000`):**
propagates `zetaZeroWidth ≤ 29993 / 80000` directly through `isRuler_distributionalClockWidthReading`. -/
theorem distributionalClockWidthReading_sub_69993
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    DistributionalClockWidthReading σ t₁ t₂ k₀ (29993 / 80000) :=
  (isRuler_distributionalClockWidthReading hσ0 hσ1 ht h0 hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_29993_div_80000

/-- **Route CBH propagation (`BoundedClockL1WidthReading` at `β = 29993 / 80000`):**
fixed-interval mean absolute (`L¹`) clock decay holds unconditionally across all `0 < α < 10007 / 80000`. -/
theorem boundedClockL1WidthReading_sub_69993
    {σ t₁ t₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (ht : t₁ < t₂) (h0 : (0 : ℝ) ∉ Set.Icc t₁ t₂) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BoundedClockL1WidthReading σ t₁ t₂ k₀ (29993 / 80000) :=
  (isRuler_boundedClockL1WidthReading hσ0 hσ1 ht h0 hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_29993_div_80000

/-- **Single-mode ruler propagation (`BornModeWidthReading` at `β = 29993 / 80000`):**
pointwise single-mode power decay holds unconditionally across all `0 < α < 10007 / 80000`. -/
theorem bornModeWidthReading_sub_69993
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BornModeWidthReading σ t k₀ (29993 / 80000) :=
  (isRuler_bornModeWidthReading hσ0 hσ1 ht hk₀
    (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp zetaZeroWidth_le_29993_div_80000

/-- **Unshifted single-mode power decay below `1 / 3` up to `min (10007 / 80000) (1 - 2σ)`.** -/
theorem unshifted_bornCoefficient_power_tendsto_zero_below_one_third_sub_69993
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_third : σ < 1 / 3) (t : ℝ) (k : ℤ)
    {α : ℝ} (hα : α < min (10007 / 80000) (1 - 2 * σ)) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - smoothBornCoefficient σ t k N‖) atTop (𝓝 0) := by
  have h1Θ := one_sub_zeroReSup_ge_10007_div_80000
  refine bornCoefficient_sub_smooth_power_tendsto_zero_of_lt_min hσ0
    (by linarith only [hσ_third]) t k ?_
  exact lt_min
    ((lt_of_lt_of_le hα (min_le_left _ _)).trans_le h1Θ)
    (lt_of_lt_of_le hα (min_le_right _ _))

/-- **Renormalized single-mode power decay across all `0 < σ < 1 / 2` up to `10007 / 80000`.** -/
theorem unconditional_sub_69993_renormSmoothBornCoefficient_power_upper_bound
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ) :
    ∃ (c₁ : ℂ) (c₀ : ℝ),
      ∀ {α : ℝ}, α < 10007 / 80000 →
        Tendsto (fun N : ℕ =>
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖)
          atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ N : ℕ,
            ((N + 2 : ℕ) : ℝ) ^ α *
              ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ ≤ C := by
  have h1Θ := one_sub_zeroReSup_ge_10007_div_80000
  obtain ⟨c₁, c₀, hlim_all⟩ := exists_renormSmoothBornCoefficient_power_tendsto_zero hσ0 hσ1 t k
  refine ⟨c₁, c₀, fun {α} hα => ?_⟩
  have hlim := hlim_all (lt_of_lt_of_le hα h1Θ)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set B : ℝ := ∑ n ∈ Finset.range N₀, |((n + 2 : ℕ) : ℝ) ^ α *
    ‖bornCoefficient σ t k n - renormSmoothBornCoefficient c₁ c₀ σ t k n‖|
  refine ⟨hlim, B + 1, by dsimp only [B]; positivity, fun N => ?_⟩
  by_cases hlt : N < N₀
  · have hle : |((N + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖| ≤ B :=
      Finset.single_le_sum (f := fun n : ℕ => |((n + 2 : ℕ) : ℝ) ^ α *
        ‖bornCoefficient σ t k n - renormSmoothBornCoefficient c₁ c₀ σ t k n‖|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hlt)
    linarith only [le_abs_self (((N + 2 : ℕ) : ℝ) ^ α *
      ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖), hle]
  · have hd := hN₀ N (not_lt.mp hlt)
    rw [Real.dist_eq, sub_zero] at hd
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [le_abs_self (((N + 2 : ℕ) : ℝ) ^ α *
      ‖bornCoefficient σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖), hd.le, hB0]

/-- **Tightened RH equivalence on `[10007 / 80000, 1 / 2)` and `|Im ρ| > 184`.** -/
theorem rh_iff_sub_69993_matching_renormSmoothBornCoefficient_upper_bound_above_184
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    RiemannHypothesis ↔
      ∀ ρ : ℂ, 10007 / 80000 ≤ ρ.re → ρ.re < 1 / 2 → 184 < |ρ.im| →
        ∃ α : ℝ, ρ.re < α ∧ α < 1 / 2 ∧
          ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
            ∀ N : ℕ,
              ((N + 2 : ℕ) : ℝ) ^ α *
                ‖bornCoefficient ρ.re ρ.im k₀ N -
                  renormSmoothBornCoefficient c₁ c₀ ρ.re ρ.im k₀ N‖ ≤ C := by
  constructor
  · intro hRH ρ hρ_lo hρ_hi him
    exact (rh_iff_matching_renormSmoothBornCoefficient_upper_bound_above_184 hk₀).mp hRH
      ρ (by linarith only [hρ_lo]) hρ_hi him
  · intro hmatch
    rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
    intro w hgt hw_lt1 hζw
    set ρ : ℂ := 1 - w
    have hρ_re : ρ.re = 1 - w.re := by simp [ρ]
    have hρ0 : 0 < ρ.re := by rw [hρ_re]; linarith only [hw_lt1]
    have hρ1 : ρ.re < 1 / 2 := by rw [hρ_re]; linarith only [hgt]
    have hζρ : riemannZeta ρ = 0 :=
      _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζw
        (by linarith only [hgt]) hw_lt1
    by_cases hreg : ρ.re < 10007 / 80000 ∨ |ρ.im| ≤ 184
    · rcases hreg with hlt | hlow
      · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
          hρ0 hlt hζρ
      · exact (GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          hρ0 (by linarith only [hρ1]) hρ1.ne hlow).1 hζρ
    · rw [not_or, not_lt, not_le] at hreg
      obtain ⟨hρ_ge, him_gt⟩ := hreg
      obtain ⟨α, hα_lo, hα_hi, c₁, c₀, C, hC_pos, hC_le⟩ :=
        hmatch ρ hρ_ge hρ1 him_gt
      obtain ⟨φ, _, hφ_gt⟩ :=
        zeta_zero_forces_renormSmoothBornCoefficient_power_excess
          hρ0 hρ1 hζρ c₁ c₀ hk₀ hα_lo hα_hi hC_pos
      exact (lt_irrefl C) ((hφ_gt 0).trans_le (hC_le (φ 0)))

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

section RoutePGSPropagation

open OccupationRefinement
open OccupationRefinement.EnergyTomography
open OccupationRefinement.ModeCapacities
open OccupationRefinement.PacketCalibration

/-- **Route PGS propagation (`hasStrictPrimeGasWitness_iff_zeta_ne_zero` + `excess`):**
across the widened union `s.re < 10007 / 80000 ∨ 69993 / 80000 < s.re ∨ |s.im| ≤ 184`
(`0 < s.re < 1`, `s.re ≠ 1 / 2`), `riemannZeta s ≠ 0`, `HasStrictPrimeGasWitness s hs0 Λ` holds for
every `Λ > 0`, and `riemannZeta s = 0 → PolynomialReadout.excess b t P s = 0` holds unconditionally. -/
theorem hasStrictPrimeGasWitness_and_excess_discharge_sub_69993_and_height184
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hne_half : s.re ≠ 1 / 2)
    (hreg : s.re < 10007 / 80000 ∨ 69993 / 80000 < s.re ∨ |s.im| ≤ 184) :
    riemannZeta s ≠ 0 ∧
      (∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ) ∧
      ∀ (b : TraceTemperature) (t : Duration) (P : Polynomial ℝ),
        riemannZeta s = 0 → PolynomialReadout.excess b t P s = 0 := by
  have hζ : riemannZeta s ≠ 0 := by
    rcases hreg with hleft | hright | him
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
        hs0 hleft
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        hright
    · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour hs0 hs1 hne_half him).1
  exact ⟨hζ,
    fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mpr hζ,
    fun _ _ _ hz => absurd hz hζ⟩

end RoutePGSPropagation

/-! ### Part 2: Degree-`d` Coherent Trace-Jet Theory, Obstructions, and Higher-Order Damped Survivor -/

section DegreeDCoherentTraceJet

open Filter Finset MeasureTheory Real Set
open scoped Topology BigOperators
open OccupationRefinement.NormalizedTrace

/-- `j`-th derivative summand of `RiemannGaussian.pairedEtaCore` (`k ≥ 0`):
`(-1)^j (log(2k + 1))^j (2k + 1)^{-s} - (-1)^j (log(2k + 2))^j (2k + 2)^{-s}`. -/
def pairedEtaIterSummand (j : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * (((Real.log ((2 * k + 1 : ℕ) : ℝ)) ^ j : ℝ) : ℂ) *
      (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) -
    (-1 : ℂ) ^ j * (((Real.log ((2 * k + 2 : ℕ) : ℝ)) ^ j : ℝ) : ℂ) *
      (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s)

private theorem pairedEtaIterSummand_zero (s : ℂ) (k : ℕ) :
    pairedEtaIterSummand 0 s k = RiemannGaussian.pairedEtaCoreSummand s k := by
  unfold pairedEtaIterSummand RiemannGaussian.pairedEtaCoreSummand
  simp

private theorem hasDerivAt_pairedEtaIterSummand (j : ℕ) (s : ℂ) (k : ℕ) :
    HasDerivAt (fun w : ℂ => pairedEtaIterSummand j w k)
      (pairedEtaIterSummand (j + 1) s k) s := by
  unfold pairedEtaIterSummand
  have h2k1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2k2_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by positivity
  have hleft := ((hasDerivAt_neg' s).const_cpow
    (c := (((2 * k + 1 : ℕ) : ℝ) : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr h2k1_pos.ne'))).const_mul
    ((-1 : ℂ) ^ j * (((Real.log ((2 * k + 1 : ℕ) : ℝ)) ^ j : ℝ) : ℂ))
  have hright := ((hasDerivAt_neg' s).const_cpow
    (c := (((2 * k + 2 : ℕ) : ℝ) : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr h2k2_pos.ne'))).const_mul
    ((-1 : ℂ) ^ j * (((Real.log ((2 * k + 2 : ℕ) : ℝ)) ^ j : ℝ) : ℂ))
  refine (hleft.sub hright).congr_deriv ?_
  rw [← Complex.ofReal_log h2k1_pos.le, ← Complex.ofReal_log h2k2_pos.le]
  simp only [pow_succ, Complex.ofReal_mul]
  ring

/-- Mean-value bound on `pairedEtaIterSummand j w k` for `w.re > δ > 0`: writing
`(log u)^j u^{-w}` as the integral of its derivative across `[2k + 1, 2k + 2]` and bounding
`log u` by `Real.log_le_rpow_div` yields uniform `O_{j, δ}((1 + ‖w‖) · (2k + 1)^{-(1 + δ / 2)})`
decay across all `k : ℕ`. -/
private theorem norm_pairedEtaIterSummand_le (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_j : ℝ, 0 < C_j ∧ ∀ {w : ℂ}, δ ≤ w.re → ∀ k : ℕ,
      ‖pairedEtaIterSummand j w k‖ ≤
        C_j * (1 + ‖w‖) * (((2 * k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2))) := by
  set η : ℝ := δ / (2 * ((j + 1 : ℕ) : ℝ))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  set A_j : ℝ := ((j : ℝ) * (1 / η) ^ (j - 1) + (1 / η) ^ j) + 1
  refine ⟨A_j, by dsimp only [A_j]; positivity, fun {w} hw k => ?_⟩
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha1 : 1 ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hab : a ≤ b := by dsimp only [a, b]; exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hb_eq : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  let g : ℝ → ℂ := fun u => (((Real.log u) ^ j : ℝ) : ℂ) * (u : ℂ) ^ (-w)
  let g' : ℝ → ℂ := fun u =>
    (((j : ℝ) * (Real.log u) ^ (j - 1) : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) -
      w * (((Real.log u) ^ j : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1)
  have hg_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt g (g' u) u := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hd_cpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-w)) ((-w) * (u : ℂ) ^ (-w - 1)) u := by
      have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have hmem : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hu_pos)
      have hout := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -w) hmem).comp u hb
      dsimp only [id] at hout
      have hfun : (fun x : ℝ => (x : ℂ) ^ (-w)) = (fun z : ℂ => z ^ (-w)) ∘ Complex.ofReal := rfl
      rw [hfun]
      exact hout.congr_deriv (by ring)
    rcases j with _ | m
    · dsimp only [g, g']
      simp only [pow_zero, Complex.ofReal_one, one_mul, Nat.cast_zero, zero_mul,
        Complex.ofReal_zero, zero_sub]
      exact hd_cpow.congr_deriv (by ring)
    · have hd_lg : HasDerivAt (fun x : ℝ => (((Real.log x) ^ (m + 1) : ℝ) : ℂ))
          ((((((m + 1 : ℕ) : ℝ) * (Real.log u) ^ m / u : ℝ) : ℂ))) u := by
        have h1 := ((Real.hasDerivAt_log hu_pos.ne').pow (m + 1)).ofReal_comp
        refine h1.congr_deriv ?_
        push_cast; ring
      have hprod := hd_lg.mul hd_cpow
      refine hprod.congr_deriv ?_
      dsimp only [g']
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hpow_u : (u : ℂ) ^ (-w) / (u : ℂ) = (u : ℂ) ^ (-w - 1) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hu_ne, sub_eq_add_neg]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
        Complex.ofReal_pow]
      calc (((m : ℂ) + 1) * (Real.log u : ℂ) ^ m / (u : ℂ) * (u : ℂ) ^ (-w) +
              (Real.log u : ℂ) ^ (m + 1) * (-w * (u : ℂ) ^ (-w - 1)))
          = ((m : ℂ) + 1) * (Real.log u : ℂ) ^ m * ((u : ℂ) ^ (-w) / (u : ℂ)) -
              w * (Real.log u : ℂ) ^ (m + 1) * (u : ℂ) ^ (-w - 1) := by ring
        _ = _ := by rw [hpow_u]
  have hg'_int : IntervalIntegrable g' volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    have hc_rlg : ContinuousAt Real.log u := Real.continuousAt_log hu_pos.ne'
    have hc_cp : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-w - 1)) u :=
      Complex.continuousAt_ofReal_cpow_const u (-w - 1) (Or.inr hu_pos.ne')
    dsimp only [g']
    have h1 : ContinuousAt (fun x : ℝ => (((j : ℝ) * (Real.log x) ^ (j - 1) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (hc_rlg.pow (j - 1)))
    have h2 : ContinuousAt (fun x : ℝ => (((Real.log x) ^ j : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (hc_rlg.pow j)
    exact ((h1.mul hc_cp).sub ((continuousAt_const.mul h2).mul hc_cp)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
  have hpt : ∀ u ∈ Set.uIoc a b,
      ‖g' u‖ ≤ A_j * (1 + ‖w‖) * a ^ (-(1 + δ / 2)) := by
    intro u hu; rw [Set.uIoc_of_le hab] at hu
    have hu1 : 1 ≤ u := le_trans ha1 hu.1.le
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hlg_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlg_ub : Real.log u ≤ (1 / η) * u ^ η := by
      have hb := Real.log_le_rpow_div hu_pos.le hη_pos
      linarith only [hb, one_div_mul_eq_div η (u ^ η)]
    have hlg_pow : ∀ m ≤ j, (Real.log u) ^ m ≤ (1 / η) ^ m * u ^ (δ / 2) := by
      intro m hm
      have hm_le : (m : ℝ) * η ≤ δ / 2 := by
        dsimp only [η]
        have hm_lt : (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ j + 1)
        have hdiv : (m : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hm_lt
        nlinarith only [hδ, hdiv,
          show (m : ℝ) * (δ / (2 * ((j + 1 : ℕ) : ℝ))) = (δ / 2) * ((m : ℝ) / ((j + 1 : ℕ) : ℝ)) by ring]
      calc (Real.log u) ^ m
          ≤ ((1 / η) * u ^ η) ^ m := pow_le_pow_left₀ hlg_nn hlg_ub m
        _ = (1 / η) ^ m * (u ^ η) ^ m := mul_pow _ _ _
        _ = (1 / η) ^ m * u ^ ((m : ℝ) * η) := by
            rw [← Real.rpow_natCast (u ^ η) m, ← Real.rpow_mul hu_pos.le, mul_comm η (m : ℝ)]
        _ ≤ (1 / η) ^ m * u ^ (δ / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 hm_le) (by positivity)
    have hcp_norm : ‖(u : ℂ) ^ (-w - 1)‖ = u ^ (-w.re - 1) := by
      simpa only [Complex.sub_re, Complex.neg_re, Complex.one_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos (-w - 1)
    have htri : ‖g' u‖ ≤
        ((j : ℝ) * (Real.log u) ^ (j - 1) + ‖w‖ * (Real.log u) ^ j) * u ^ (-w.re - 1) := by
      dsimp only [g']
      have h1 := norm_sub_le
        ((((j : ℝ) * (Real.log u) ^ (j - 1) : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
        (w * (((Real.log u) ^ j : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1))
      rw [norm_mul, norm_mul, norm_mul, hcp_norm, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hlg_nn _)),
        Real.norm_of_nonneg (pow_nonneg hlg_nn _)] at h1
      linarith only [h1,
        show (j : ℝ) * (Real.log u) ^ (j - 1) * u ^ (-w.re - 1) +
            ‖w‖ * (Real.log u) ^ j * u ^ (-w.re - 1) =
          ((j : ℝ) * (Real.log u) ^ (j - 1) + ‖w‖ * (Real.log u) ^ j) * u ^ (-w.re - 1) by ring]
    have hp1 := hlg_pow (j - 1) (Nat.sub_le j 1)
    have hp2 := hlg_pow j le_rfl
    have hcoef_ub : (j : ℝ) * (Real.log u) ^ (j - 1) + ‖w‖ * (Real.log u) ^ j ≤
        A_j * (1 + ‖w‖) * u ^ (δ / 2) := by
      have h1 : (j : ℝ) * (Real.log u) ^ (j - 1) ≤
          (j : ℝ) * (1 / η) ^ (j - 1) * (1 + ‖w‖) * u ^ (δ / 2) := by
        have hm := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg j)
        have hw1 : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
        have hpos_c : 0 ≤ (j : ℝ) * (1 / η) ^ (j - 1) * u ^ (δ / 2) := by positivity
        nlinarith only [hm, hw1, hpos_c]
      have h2 : ‖w‖ * (Real.log u) ^ j ≤
          (1 / η) ^ j * (1 + ‖w‖) * u ^ (δ / 2) := by
        have hm := mul_le_mul_of_nonneg_left hp2 (norm_nonneg w)
        have hw_le : ‖w‖ ≤ 1 + ‖w‖ := le_add_of_nonneg_left zero_le_one
        have hpos_c : 0 ≤ (1 / η) ^ j * u ^ (δ / 2) := by positivity
        nlinarith only [hm, hw_le, hpos_c]
      have hextra : 0 ≤ (1 + ‖w‖) * u ^ (δ / 2) := by positivity
      dsimp only [A_j]
      linarith only [h1, h2, hextra,
        show (((j : ℝ) * (1 / η) ^ (j - 1) + (1 / η) ^ j) + 1) * (1 + ‖w‖) * u ^ (δ / 2) =
          (j : ℝ) * (1 / η) ^ (j - 1) * (1 + ‖w‖) * u ^ (δ / 2) +
            (1 / η) ^ j * (1 + ‖w‖) * u ^ (δ / 2) + (1 + ‖w‖) * u ^ (δ / 2) by ring]
    have hu_exp : u ^ (δ / 2) * u ^ (-w.re - 1) ≤ a ^ (-(1 + δ / 2)) := by
      rw [← Real.rpow_add hu_pos]
      have hexp_le : u ^ (δ / 2 + (-w.re - 1)) ≤ u ^ (-(1 + δ / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by linarith only [hw])
      exact hexp_le.trans
        (Real.rpow_le_rpow_of_nonpos ha_pos hu.1.le (by linarith only [hδ]))
    calc ‖g' u‖
        ≤ (A_j * (1 + ‖w‖) * u ^ (δ / 2)) * u ^ (-w.re - 1) :=
          htri.trans (mul_le_mul_of_nonneg_right hcoef_ub (Real.rpow_nonneg hu_pos.le _))
      _ = A_j * (1 + ‖w‖) * (u ^ (δ / 2) * u ^ (-w.re - 1)) := by ring
      _ ≤ A_j * (1 + ‖w‖) * a ^ (-(1 + δ / 2)) :=
          mul_le_mul_of_nonneg_left hu_exp (by dsimp only [A_j]; positivity)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [hftc, abs_of_pos (by linarith only [hb_eq] : 0 < b - a), hb_eq, mul_one] at hint_norm
  have hrel : pairedEtaIterSummand j w k = (-1 : ℂ) ^ j * -(g b - g a) := by
    unfold pairedEtaIterSummand; dsimp only [g, a, b]; ring
  rw [hrel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg]
  exact hint_norm

/-- **Termwise `j`-th derivative series of `RiemannGaussian.pairedEtaCore` on `Re s > 0`:**
for every `j : ℕ` and every `s : ℂ` with `0 < s.re`, `pairedEtaIterSummand j s` is summable and
sums to `iteratedDeriv j RiemannGaussian.pairedEtaCore s`. -/
theorem hasSum_pairedEtaIterSummand_iteratedDeriv (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (pairedEtaIterSummand j s) (iteratedDeriv j RiemannGaussian.pairedEtaCore s) := by
  induction j generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (RiemannGaussian.summable_pairedEtaCoreSummand hs).hasSum.congr_fun
      fun k => pairedEtaIterSummand_zero s k
  | succ j ih =>
    rw [iteratedDeriv_succ]
    set δ : ℝ := s.re / 2
    have hδ : 0 < δ := half_pos hs
    obtain ⟨C_j, hCj_pos, hbnd_j⟩ := norm_pairedEtaIterSummand_le j hδ
    set K_s : ℝ := C_j * (1 + ‖s‖ + δ)
    have hKs_nn : 0 ≤ K_s := by dsimp only [K_s]; positivity
    have hbase : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ (1 + δ / 2))⁻¹) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 (1 + δ / 2)).mpr (by linarith only [hδ])
      refine h.congr fun m => ?_
      rw [abs_of_nonneg (by positivity), one_div]
    have hodd : Summable (fun k : ℕ => ((((2 * k + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹) := by
      simpa [Function.comp_def] using
        hbase.comp_injective (i := fun k : ℕ => 2 * k)
          (fun n m h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two h)
    have hmajor : Summable (fun k : ℕ => K_s * ((((2 * k + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹) :=
      hodd.mul_left K_s
    have hterms (k : ℕ) :
        DifferentiableOn ℂ (fun w : ℂ => pairedEtaIterSummand j w k) (Metric.ball s δ) :=
      fun w _ => (hasDerivAt_pairedEtaIterSummand j w k).differentiableAt.differentiableWithinAt
    have hbound (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball s δ) :
        ‖pairedEtaIterSummand j w k‖ ≤ K_s * ((((2 * k + 1 : ℕ) : ℝ) ^ (1 + δ / 2)))⁻¹ := by
      have hdist : dist w s < δ := Metric.mem_ball.mp hw
      have hre_diff : |w.re - s.re| ≤ dist w s := by
        rw [dist_eq_norm, show w.re - s.re = (w - s).re by simp]
        exact Complex.abs_re_le_norm _
      have hw_re : δ ≤ w.re := by
        dsimp only [δ] at hdist ⊢
        linarith only [hdist, hre_diff, neg_le_abs (w.re - s.re)]
      have hw_norm : 1 + ‖w‖ ≤ 1 + ‖s‖ + δ := by
        have htri : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by simpa only [sub_add_cancel] using norm_add_le (w - s) s
        rw [← dist_eq_norm] at htri
        linarith only [htri, hdist]
      have hb := hbnd_j hw_re k
      rw [Real.rpow_neg (by positivity)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [K_s]; exact mul_le_mul_of_nonneg_left hw_norm hCj_pos.le)
        (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)))
    have hsum := Complex.hasSum_deriv_of_summable_norm
      (F := fun k w => pairedEtaIterSummand j w k)
      hmajor hterms Metric.isOpen_ball hbound (Metric.mem_ball_self hδ)
    have hball_eq :
        (fun w : ℂ => ∑' k : ℕ, pairedEtaIterSummand j w k) =ᶠ[𝓝 s]
          iteratedDeriv j RiemannGaussian.pairedEtaCore := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      exact (ih hw).tsum_eq
    rw [hball_eq.deriv_eq] at hsum
    exact hsum.congr_fun fun k => ((hasDerivAt_pairedEtaIterSummand j s k).deriv).symm

/-- Odd-harmonic polynomial shift summand associated to `P : Polynomial ℝ`:
`(P(log(k + 1)) - P(log(2k + 1) - log 2)) · (2k + 1)^{-s}` (`k ≥ 0`), where all even Dirichlet
harmonics `(2k + 2)^{-s}` have cancelled identically against the `pairedEtaCore` jet. -/
def oddPolyShiftTerm (P : Polynomial ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  ((P.eval (Real.log ((2 * k + 2 : ℕ) : ℝ) - Real.log 2) -
      P.eval (Real.log ((2 * k + 1 : ℕ) : ℝ) - Real.log 2) : ℝ) : ℂ) *
    (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- Convergent odd-harmonic polynomial shift series `R_P(s) = ∑'_{k=0}^∞ oddPolyShiftTerm P s k`. -/
def oddPolyShiftSeries (P : Polynomial ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, oddPolyShiftTerm P s k

/-- Shifted polynomial `Q_P(u) = P(u - log 2)` (`P.comp (X - C (log 2))`), whose coefficients
`Q_P.coeff j` are the Taylor coefficients `P^{(j)}(-log 2) / j!` around `-log 2`. -/
def shiftedTaylorPoly (P : Polynomial ℝ) : Polynomial ℝ :=
  P.comp (Polynomial.X - Polynomial.C (Real.log 2))

theorem shiftedTaylorPoly_eval (P : Polynomial ℝ) (u : ℝ) :
    (shiftedTaylorPoly P).eval u = P.eval (u - Real.log 2) := by
  unfold shiftedTaylorPoly
  simp [Polynomial.eval_comp]

theorem shiftedTaylorPoly_natDegree_le (P : Polynomial ℝ) :
    (shiftedTaylorPoly P).natDegree ≤ P.natDegree := by
  unfold shiftedTaylorPoly
  have hd : (Polynomial.X - Polynomial.C (Real.log 2)).natDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le
      ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1))
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left P.natDegree hd).trans_eq (Nat.mul_one P.natDegree))

private theorem poly_eval_eq_sum_range_of_le (Q : Polynomial ℝ) {d : ℕ} (hd : Q.natDegree ≤ d)
    (u : ℝ) :
    Q.eval u = ∑ j ∈ Finset.range (d + 1), Q.coeff j * u ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => ?_
  have hgt : Q.natDegree < j := by have := Finset.mem_range.not.mp hj; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

private theorem entry_eq_taylor_pairedEtaIter_add_oddPolyShiftTerm
    (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree ≤ d) (s : ℂ) (k : ℕ) :
    AdjacentEnergyFilter.entry P s (Equiv.pnatEquivNat.symm k) =
      (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) * pairedEtaIterSummand j s k) +
      oddPolyShiftTerm P s k := by
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hpnat_coe : (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  have henergy : energy (Equiv.pnatEquivNat.symm k) =
      Real.log ((2 * k + 2 : ℕ) : ℝ) - Real.log 2 := by
    rw [energy, hpnat_coe,
      show ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.log_mul two_ne_zero hk1_pos.ne']
    ring
  have hpair : AdjacentEnergyFilter.pair s (Equiv.pnatEquivNat.symm k) =
      (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [AdjacentEnergyFilter.pair, Equiv.apply_symm_apply, adjacentDifference_eq]
    rfl
  set u₁ : ℝ := Real.log ((2 * k + 1 : ℕ) : ℝ)
  set u₂ : ℝ := Real.log ((2 * k + 2 : ℕ) : ℝ)
  have hdQ : (shiftedTaylorPoly P).natDegree ≤ d := (shiftedTaylorPoly_natDegree_le P).trans hd
  have hQ1 := poly_eval_eq_sum_range_of_le (shiftedTaylorPoly P) hdQ u₁
  have hQ2 := poly_eval_eq_sum_range_of_le (shiftedTaylorPoly P) hdQ u₂
  rw [AdjacentEnergyFilter.entry, henergy, hpair]
  unfold oddPolyShiftTerm
  rw [← shiftedTaylorPoly_eval P u₂, ← shiftedTaylorPoly_eval P u₁]
  have hsum_split :
      (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) * pairedEtaIterSummand j s k) =
      (((shiftedTaylorPoly P).eval u₁ : ℝ) : ℂ) * (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) -
        (((shiftedTaylorPoly P).eval u₂ : ℝ) : ℂ) * (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [hQ1, hQ2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pairedEtaIterSummand
    have hneg_sq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    dsimp only [u₁, u₂]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    calc ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
            ((-1 : ℂ) ^ j * (Real.log ((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ j *
                (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) -
              (-1 : ℂ) ^ j * (Real.log ((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ j *
                (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s))
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
            (((shiftedTaylorPoly P).coeff j : ℂ) * (Real.log ((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ j *
                (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) -
              ((shiftedTaylorPoly P).coeff j : ℂ) * (Real.log ((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ j *
                (((2 * k + 2 : ℕ) : ℝ) : ℂ) ^ (-s)) := by ring
      _ = _ := by rw [hneg_sq, one_mul]
  rw [hsum_split]
  simp only [Complex.ofReal_sub]
  ring

/-- **Master Degree-`d` Coherent Taylor–Eta Trace Identity (`adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift`):**
for every polynomial `P : Polynomial ℝ` with `P.natDegree ≤ d` and every `s : AdjacentEnergyFilter.Positive`
(`0 < s.val.re`), `oddPolyShiftTerm P s.val` is summable and
`trace P s = ∑_{j=0}^d (-1)^j · (shiftedTaylorPoly P).coeff j · iteratedDeriv j pairedEtaCore s.val + oddPolyShiftSeries P s.val`. -/
theorem adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift
    (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree ≤ d) (s : AdjacentEnergyFilter.Positive) :
    Summable (oddPolyShiftTerm P s.val) ∧
      AdjacentEnergyFilter.trace P s =
        (∑ j ∈ Finset.range (d + 1),
          ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
            iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) +
        oddPolyShiftSeries P s.val := by
  have hs_entry : HasSum
      (fun k : ℕ => AdjacentEnergyFilter.entry P s.val (Equiv.pnatEquivNat.symm k))
      (AdjacentEnergyFilter.trace P s) := by
    rw [AdjacentEnergyFilter.trace_eq]
    exact Equiv.pnatEquivNat.symm.hasSum_iff.mpr
      (AdjacentEnergyFilter.entry_summable P s).hasSum
  have hs_jet : HasSum
      (fun k : ℕ => ∑ j ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) * pairedEtaIterSummand j s.val k)
      (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
          iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) :=
    hasSum_sum fun j _ =>
      (hasSum_pairedEtaIterSummand_iteratedDeriv j s.property).mul_left _
  have hs_shift : HasSum (oddPolyShiftTerm P s.val)
      (AdjacentEnergyFilter.trace P s -
        ∑ j ∈ Finset.range (d + 1),
          ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) *
            iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) := by
    refine (hs_entry.sub hs_jet).congr_fun fun k => ?_
    have hid := entry_eq_taylor_pairedEtaIter_add_oddPolyShiftTerm P hd s.val k
    linear_combination -hid
  refine ⟨hs_shift.summable, ?_⟩
  unfold oddPolyShiftSeries
  rw [hs_shift.tsum_eq]
  ring

/-- Shifted monomial `(X + log 2)^m`, whose `shiftedTaylorPoly` is the pure monomial `X^m`. -/
def shiftedLogTwoPow (m : ℕ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C (Real.log 2)) ^ m

theorem shiftedTaylorPoly_shiftedLogTwoPow (m : ℕ) :
    shiftedTaylorPoly (shiftedLogTwoPow m) = Polynomial.X ^ m := by
  unfold shiftedTaylorPoly shiftedLogTwoPow
  rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]

/-- **Shifted monomial trace formula (`adjacentEnergy_trace_shiftedLogTwoPow_eq`):**
for every `m : ℕ` and `s : AdjacentEnergyFilter.Positive`,
`trace ((X + log 2)^m) s = (-1)^m · iteratedDeriv m pairedEtaCore s.val + oddPolyShiftSeries ((X + log 2)^m) s.val`. -/
theorem adjacentEnergy_trace_shiftedLogTwoPow_eq (m : ℕ) (s : AdjacentEnergyFilter.Positive) :
    AdjacentEnergyFilter.trace (shiftedLogTwoPow m) s =
      (-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore s.val +
        oddPolyShiftSeries (shiftedLogTwoPow m) s.val := by
  have hd : (shiftedLogTwoPow m).natDegree ≤ m := by
    unfold shiftedLogTwoPow
    calc ((Polynomial.X + Polynomial.C (Real.log 2)) ^ m).natDegree
        ≤ m * (Polynomial.X + Polynomial.C (Real.log 2)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m
          (Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le
            ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))
      _ = m := Nat.mul_one m
  have htr := (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift (shiftedLogTwoPow m) hd s).2
  rw [htr, shiftedTaylorPoly_shiftedLogTwoPow m]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp [Polynomial.coeff_X_pow]
  · intro j _ hne
    rw [Polynomial.coeff_X_pow, if_neg hne]
    simp
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- **Arbitrary-Multiplicity Zero Isolation (`adjacentEnergy_trace_shiftedLogTwoPow_at_multiplicity`):**
at every nontrivial zero `ρ : RiemannGaussian.NontrivialZetaZero` of analytic multiplicity
`m = analyticZetaZeroMultiplicity ρ`, `shiftedLogTwoPow k` vanishes on the `pairedEtaCore` jet for all
`k < m` (`trace (shiftedLogTwoPow k) ρ = oddPolyShiftSeries (shiftedLogTwoPow k) ρ.1`), while at `k = m`
the surviving jet term `(-1)^m · iteratedDeriv m pairedEtaCore ρ.1` is strictly nonzero. -/
theorem adjacentEnergy_trace_shiftedLogTwoPow_at_multiplicity
    (ρ : RiemannGaussian.NontrivialZetaZero) :
    let m : ℕ := RiemannGaussian.analyticZetaZeroMultiplicity ρ
    let s_ρ : AdjacentEnergyFilter.Positive :=
      ⟨ρ.1, RiemannGaussian.NontrivialZetaZero.zero_lt_re ρ⟩
    (∀ k < m,
      AdjacentEnergyFilter.trace (shiftedLogTwoPow k) s_ρ =
        oddPolyShiftSeries (shiftedLogTwoPow k) ρ.1) ∧
    AdjacentEnergyFilter.trace (shiftedLogTwoPow m) s_ρ =
      (-1 : ℂ) ^ m * iteratedDeriv m RiemannGaussian.pairedEtaCore ρ.1 +
        oddPolyShiftSeries (shiftedLogTwoPow m) ρ.1 ∧
    iteratedDeriv m RiemannGaussian.pairedEtaCore ρ.1 ≠ 0 := by
  intro m s_ρ
  refine ⟨fun k hk => ?_, adjacentEnergy_trace_shiftedLogTwoPow_eq m s_ρ,
    RiemannGaussian.iteratedDeriv_pairedEtaCore_multiplicity_ne_zero ρ⟩
  rw [adjacentEnergy_trace_shiftedLogTwoPow_eq k s_ρ,
    RiemannGaussian.iteratedDeriv_pairedEtaCore_eq_zero_of_lt_multiplicity ρ hk,
    mul_zero, zero_add]

/-! ### Simple-Zero Jet Obstruction Theorems (No-Go Analysis) -/

/-- **Jet-annihilation triviality obstruction (`trace_jet_annihilation_iff_constant_polynomial`):**
a polynomial `P : Polynomial ℝ` annihilates all derivative orders `j ≥ 1` in the `pairedEtaCore`
Taylor–eta trace expansion (`∀ j ≥ 1, (shiftedTaylorPoly P).coeff j = 0`) if and only if `P` is a
constant polynomial (`P = Polynomial.C (P.eval (-Real.log 2))`). Thus no nonconstant polynomial can
eliminate the entire nonvanishing derivative jet at a simple zero `ρ` where only `pairedEtaCore ρ = 0`. -/
theorem trace_jet_annihilation_iff_constant_polynomial (P : Polynomial ℝ) :
    (∀ j : ℕ, 1 ≤ j → (shiftedTaylorPoly P).coeff j = 0) ↔
      P = Polynomial.C (P.eval (-Real.log 2)) := by
  constructor
  · intro hall
    have hQ_const : shiftedTaylorPoly P = Polynomial.C ((shiftedTaylorPoly P).coeff 0) := by
      ext j
      rcases j with _ | j
      · simp
      · rw [hall (j + 1) (by omega), Polynomial.coeff_C_succ]
    have hrecover : P = (shiftedTaylorPoly P).comp (Polynomial.X + Polynomial.C (Real.log 2)) := by
      have hcomp_id :
          (Polynomial.X - Polynomial.C (Real.log 2)).comp
              (Polynomial.X + Polynomial.C (Real.log 2)) =
            (Polynomial.X : Polynomial ℝ) := by
        rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      unfold shiftedTaylorPoly
      rw [Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X]
    have hc0 : (shiftedTaylorPoly P).coeff 0 = P.eval (-Real.log 2) := by
      have he := shiftedTaylorPoly_eval P 0
      rw [zero_sub, hQ_const, Polynomial.eval_C] at he
      exact he
    conv_lhs => rw [hrecover, hQ_const, Polynomial.C_comp, hc0]
  · intro hP j hj
    rw [hP]
    unfold shiftedTaylorPoly
    rw [Polynomial.C_comp]
    rcases j with _ | j
    · omega
    · exact Polynomial.coeff_C_succ

/-- **Jet-surjectivity obstruction (`trace_jet_functional_surjective_of_nonconstant`):**
for every nonconstant polynomial `P : Polynomial ℝ` (`P ≠ C (P.eval (-log 2))`) with `P.natDegree ≤ d`,
the linear functional `v ↦ ∑_{j=1}^d (-1)^j · (shiftedTaylorPoly P).coeff j · v j` on unconstrained
higher jets `v : ℕ → ℂ` is surjective onto `ℂ`; hence without an independent analytic bound on
`(η_2'(ρ), ..., η_2^{(d)}(ρ))`, `Re(trace P ρ)` takes arbitrarily negative values on unconstrained jets. -/
theorem trace_jet_functional_surjective_of_nonconstant
    (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree ≤ d)
    (hnonconst : P ≠ Polynomial.C (P.eval (-Real.log 2))) :
    ∀ w : ℂ, ∃ v : ℕ → ℂ, v 0 = 0 ∧
      (∑ j ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ j * ((shiftedTaylorPoly P).coeff j : ℂ)) * v j) = w := by
  have hex : ∃ j₀ : ℕ, 1 ≤ j₀ ∧ (shiftedTaylorPoly P).coeff j₀ ≠ 0 := by
    by_contra hnone
    simp only [not_exists, not_and, Classical.not_not] at hnone
    exact hnonconst ((trace_jet_annihilation_iff_constant_polynomial P).mp hnone)
  obtain ⟨j₀, hj₀_ge1, hj₀_ne⟩ := hex
  have hj₀_le : j₀ ≤ d := by
    by_contra hgt
    have hdQ := (shiftedTaylorPoly_natDegree_le P).trans hd
    exact hj₀_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  intro w
  have hc_ne : (-1 : ℂ) ^ j₀ * ((shiftedTaylorPoly P).coeff j₀ : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j₀ (by norm_num)) (Complex.ofReal_ne_zero.mpr hj₀_ne)
  refine ⟨fun j => if j = j₀ then w / ((-1 : ℂ) ^ j₀ * ((shiftedTaylorPoly P).coeff j₀ : ℂ)) else 0,
    if_neg (by omega), ?_⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [ ↓reduceIte, mul_div_cancel₀ _ hc_ne]
  · intro j _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-! ### Elementary Rational Logarithm Brackets for `2, 3, 4, 5, 6, 7, 14, 15` -/

private theorem log_one_add_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x ∧
    x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 ∧
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  have hI_inv : IntervalIntegrable (fun u : ℝ => 1 / (1 + u)) volume 0 x := by
    refine (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_).intervalIntegrable_of_Icc hx0
    intro u hu; dsimp only [Pi.add_apply, id]; linarith only [hu.1]
  have hd_log : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
    intro u hu; rw [Set.uIcc_of_le hx0] at hu
    have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (((hasDerivAt_id' u).const_add (1 : ℝ)).log h1u.ne').congr_deriv (by field_simp [h1u.ne'])
  have hv_log := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hI_inv
  rw [add_zero, Real.log_one, sub_zero] at hv_log
  have poly_int : ∀ (P P' : ℝ → ℝ), Continuous P' →
      (∀ u : ℝ, HasDerivAt P (P' u) u) → P 0 = 0 →
      ((∀ u ∈ Set.Icc 0 x, P' u ≤ 1 / (1 + u)) → P x ≤ Real.log (1 + x)) ∧
      ((∀ u ∈ Set.Icc 0 x, 1 / (1 + u) ≤ P' u) → Real.log (1 + x) ≤ P x) := by
    intro P P' hcont hderiv hP0
    have hI_P : IntervalIntegrable P' volume 0 x := hcont.intervalIntegrable 0 x
    have hv_P := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hI_P
    rw [hP0, sub_zero] at hv_P
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · rw [← hv_log, ← hv_P]; exact intervalIntegral.integral_mono_on hx0 hI_P hI_inv hle
    · rw [← hv_log, ← hv_P]; exact intervalIntegral.integral_mono_on hx0 hI_inv hI_P hge
  have hb2 := poly_int (fun t => t - t ^ 2 / 2) (fun t => 1 - t) (by fun_prop)
    (fun u => (((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2))).congr_deriv (by ring))
    (by ring)
  have hb1 := poly_int (fun t => t) (fun _ => 1) (by fun_prop)
    (fun u => hasDerivAt_id' u) rfl
  have hb4 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
    (fun t => 1 - t + t ^ 2 - t ^ 3) (by fun_prop)
    (fun u => (((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3)).sub
      (((hasDerivAt_id' u).pow 4).div_const 4))).congr_deriv (by ring))
    (by ring)
  have hb3 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3)
    (fun t => 1 - t + t ^ 2) (by fun_prop)
    (fun u => ((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3))).congr_deriv (by ring))
    (by ring)
  have hb5 := poly_int (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5)
    (fun t => 1 - t + t ^ 2 - t ^ 3 + t ^ 4) (by fun_prop)
    (fun u => ((((((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const 2)).add
      (((hasDerivAt_id' u).pow 3).div_const 3)).sub
      (((hasDerivAt_id' u).pow 4).div_const 4)).add
      (((hasDerivAt_id' u).pow 5).div_const 5))).congr_deriv (by ring))
    (by ring)
  refine ⟨hb2.1 fun u hu => ?_, hb1.2 fun u hu => ?_, hb4.1 fun u hu => ?_,
    hb3.2 fun u hu => ?_, hb5.2 fun u hu => ?_⟩
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (le_div_iff₀ h1u).mpr (by nlinarith only [sq_nonneg u])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (div_le_iff₀ h1u).mpr (by linarith only [hu.1])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (le_div_iff₀ h1u).mpr (by nlinarith only [sq_nonneg (u ^ 2)])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    exact (div_le_iff₀ h1u).mpr (by nlinarith only [hu.1, sq_nonneg u])
  · have h1u : 0 < 1 + u := by linarith only [hu.1]
    have hu4 : 0 ≤ u ^ 5 := pow_nonneg hu.1 5
    exact (div_le_iff₀ h1u).mpr (by linarith only [hu4,
      show (1 - u + u ^ 2 - u ^ 3 + u ^ 4) * (1 + u) = 1 + u ^ 5 by ring])

private theorem small_log_rational_brackets :
    (69314 / 100000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69315 / 100000 : ℝ) ∧
    (10941 / 10000 : ℝ) < Real.log 3 ∧ Real.log 3 < (11005 / 10000 : ℝ) ∧
    (138628 / 100000 : ℝ) < Real.log 4 ∧ Real.log 4 < (138630 / 100000 : ℝ) ∧
    (16050 / 10000 : ℝ) < Real.log 5 ∧ Real.log 5 < (16103 / 10000 : ℝ) ∧
    (178724 / 100000 : ℝ) < Real.log 6 ∧ Real.log 6 < (179365 / 100000 : ℝ) ∧
    (19365 / 10000 : ℝ) < Real.log 7 ∧ Real.log 7 < (19468 / 10000 : ℝ) ∧
    Real.log 14 < (8 / 3 : ℝ) ∧
    (8 / 3 : ℝ) < Real.log 15 ∧ Real.log 15 < (27108 / 10000 : ℝ) := by
  have h2_lo := Real.log_two_gt_d9
  have h2_hi := Real.log_two_lt_d9
  have ht_half := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have ht_qtr := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have ht_sev := log_one_add_taylor_bounds (by norm_num : (0 : ℝ) ≤ 1 / 7)
  have hlg4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
  have hlg3 : Real.log 3 = Real.log 2 + Real.log (1 + 1 / 2) := by
    rw [← Real.log_mul two_ne_zero (by norm_num)]; norm_num
  have hlg5 : Real.log 5 = 2 * Real.log 2 + Real.log (1 + 1 / 4) := by
    rw [← hlg4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlg6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlg7 : Real.log 7 = 3 * Real.log 2 - Real.log (1 + 1 / 7) := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul two_ne_zero (by norm_num), hlg4]; ring
    have h87 : Real.log 8 = Real.log 7 + Real.log (1 + 1 / 7) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [h8, h87]
  have hlg14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlg15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  refine ⟨by linarith only [h2_lo], by linarith only [h2_hi],
    by linarith only [hlg3, h2_lo, ht_half.2.2.1],
    by linarith only [hlg3, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg4, h2_lo], by linarith only [hlg4, h2_hi],
    by linarith only [hlg5, h2_lo, ht_qtr.1],
    by linarith only [hlg5, h2_hi, ht_qtr.2.2.2.1],
    by linarith only [hlg6, hlg3, h2_lo, ht_half.2.2.1],
    by linarith only [hlg6, hlg3, h2_hi, ht_half.2.2.2.2],
    by linarith only [hlg7, h2_lo, ht_sev.2.1],
    by linarith only [hlg7, h2_hi, ht_sev.1],
    by linarith only [hlg14, hlg7, h2_hi, ht_sev.1],
    by linarith only [hlg15, hlg3, hlg5, h2_lo, ht_half.2.2.1, ht_qtr.1],
    by linarith only [hlg15, hlg3, hlg5, h2_hi, ht_half.2.2.2.2, ht_qtr.2.2.2.1]⟩

private theorem rpow_neg_three_quarters_bounds :
    (438 / 1000 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
    (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 439 / 1000 ∧
    (299 / 1000 : ℝ) ≤ (5 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
    (5 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 10 ∧
    (7 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 233 / 1000 ∧
    ((16 / 15 : ℝ) ^ (3 / 4 : ℝ)) * ((15 : ℝ) ^ (-(3 / 4 : ℝ))) ≤ 138 / 1000 := by
  have pow4_cmp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ^ 4 ≤ b ^ 4 ↔ a ≤ b) := fun {a b} ha hb => by
    constructor
    · intro h; by_contra hgt; exact not_lt_of_ge h (pow_lt_pow_left₀ (not_le.mp hgt) hb (by decide))
    · intro h; exact pow_le_pow_left₀ ha h 4
  have hrp4 : ∀ (x : ℝ), 0 < x → (x ^ (-(3 / 4 : ℝ))) ^ 4 = x⁻¹ ^ 3 := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ (-(3 / 4 : ℝ))) 4, ← Real.rpow_mul hx.le,
      show -(3 / 4 : ℝ) * (4 : ℕ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow4_cmp (by norm_num) (Real.rpow_nonneg (by norm_num) _), hrp4 3 (by norm_num)]; norm_num
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 3 (by norm_num)]; norm_num
  · rw [← pow4_cmp (by norm_num) (Real.rpow_nonneg (by norm_num) _), hrp4 5 (by norm_num)]; norm_num
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 5 (by norm_num)]; norm_num
  · rw [← pow4_cmp (Real.rpow_nonneg (by norm_num) _) (by norm_num), hrp4 7 (by norm_num)]; norm_num
  · rw [← pow4_cmp (by positivity) (by norm_num), mul_pow,
      ← Real.rpow_natCast ((16 / 15 : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16 / 15),
      show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      hrp4 15 (by norm_num)]
    norm_num

/-- **Pure shifted-square `k = 1, 2` dominance obstruction (`pure_shifted_square_tail_exceeds_lead_on_strip`):**
for the pure coalesced-node filter `shiftedLogTwoPow 2 = (X + log 2)^2`, throughout the entire
lower strip `[1 / 2, 3 / 4]` (`σ ≤ 3 / 4`), the first two odd-harmonic amplitudes `k = 1, 2`
alone strictly exceed the `k = 0` head `(log 2)^2` by more than `1 / 100`. Thus pure `(X + log 2)^2`
cannot achieve phase-worst-case positivity on `[1 / 2, 3 / 4]` without higher-degree damping. -/
theorem pure_shifted_square_tail_exceeds_lead_on_strip
    {σ : ℝ} (hσ : σ ≤ 3 / 4) :
    (Real.log 2) ^ 2 + 1 / 100 <
      ((Real.log 4) ^ 2 - (Real.log 3) ^ 2) * (3 : ℝ) ^ (-σ) +
        ((Real.log 6) ^ 2 - (Real.log 5) ^ 2) * (5 : ℝ) ^ (-σ) := by
  obtain ⟨h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, _, h5_lo, h5_hi, h6_lo, _, _, _, _, _, _⟩ :=
    small_log_rational_brackets
  obtain ⟨hc3_lo, _, hc5_lo, _, _, _⟩ := rpow_neg_three_quarters_bounds
  have h3_rp : (438 / 1000 : ℝ) ≤ (3 : ℝ) ^ (-σ) :=
    hc3_lo.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hσ]))
  have h5_rp : (299 / 1000 : ℝ) ≤ (5 : ℝ) ^ (-σ) :=
    hc5_lo.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hσ]))
  have h2_sq : (Real.log 2) ^ 2 < (69315 / 100000 : ℝ) ^ 2 := by nlinarith only [h2_lo, h2_hi]
  have h43_sq : (138628 / 100000 : ℝ) ^ 2 - (11005 / 10000 : ℝ) ^ 2 <
      (Real.log 4) ^ 2 - (Real.log 3) ^ 2 := by
    have h4s : (138628 / 100000 : ℝ) ^ 2 < (Real.log 4) ^ 2 := by nlinarith only [h4_lo]
    have h3s : (Real.log 3) ^ 2 < (11005 / 10000 : ℝ) ^ 2 := by nlinarith only [h3_lo, h3_hi]
    linarith only [h4s, h3s]
  have h65_sq : (178724 / 100000 : ℝ) ^ 2 - (16103 / 10000 : ℝ) ^ 2 <
      (Real.log 6) ^ 2 - (Real.log 5) ^ 2 := by
    have h6s : (178724 / 100000 : ℝ) ^ 2 < (Real.log 6) ^ 2 := by nlinarith only [h6_lo]
    have h5s : (Real.log 5) ^ 2 < (16103 / 10000 : ℝ) ^ 2 := by nlinarith only [h5_lo, h5_hi]
    linarith only [h6s, h5s]
  have hp1 : ((138628 / 100000 : ℝ) ^ 2 - (11005 / 10000 : ℝ) ^ 2) * (438 / 1000) ≤
      ((Real.log 4) ^ 2 - (Real.log 3) ^ 2) * (3 : ℝ) ^ (-σ) :=
    mul_le_mul h43_sq.le h3_rp (by norm_num) (by linarith only [h43_sq])
  have hp2 : ((178724 / 100000 : ℝ) ^ 2 - (16103 / 10000 : ℝ) ^ 2) * (299 / 1000) ≤
      ((Real.log 6) ^ 2 - (Real.log 5) ^ 2) * (5 : ℝ) ^ (-σ) :=
    mul_le_mul h65_sq.le h5_rp (by norm_num) (by linarith only [h65_sq])
  linarith only [h2_sq, hp1, hp2]

/-! ### Positive Survivor: Higher-Order Damped Coalesced-Node Filter `P_{(2)}(X)` on `Re s ≥ 3 / 4` -/

/-- Pure rational shifted degree-`5` polynomial `Q_{(2)}(u) = u^2 (1 - (3 / 20) u)^3`. -/
def dampedQuadraticShiftedPoly : Polynomial ℝ :=
  Polynomial.X ^ 2 * (1 - Polynomial.C (3 / 20 : ℝ) * Polynomial.X) ^ 3

/-- Coalesced-node higher-order damped filter
`P_{(2)}(X) = (X + log 2)^2 · (1 - (3 / 20) (X + log 2))^3`, which annihilates both `ζ(ρ)` and
`ζ'(ρ)` at every strip zero while damping the intermediate logarithmic growth of `u^2`. -/
def dampedQuadraticFilter : Polynomial ℝ :=
  dampedQuadraticShiftedPoly.comp (Polynomial.X + Polynomial.C (Real.log 2))

theorem shiftedTaylorPoly_dampedQuadraticFilter :
    shiftedTaylorPoly dampedQuadraticFilter = dampedQuadraticShiftedPoly := by
  have hcomp_id :
      (Polynomial.X + Polynomial.C (Real.log 2)).comp
          (Polynomial.X - Polynomial.C (Real.log 2)) =
        (Polynomial.X : Polynomial ℝ) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel]
  unfold shiftedTaylorPoly dampedQuadraticFilter
  rw [Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X]

theorem dampedQuadraticFilter_natDegree :
    dampedQuadraticFilter.natDegree ≤ 5 := by
  have hdQ : dampedQuadraticShiftedPoly.natDegree ≤ 5 := by
    unfold dampedQuadraticShiftedPoly
    have hd1 : (1 - Polynomial.C (3 / 20 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_one.le.trans (Nat.zero_le 1)) ?_
      rw [Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    calc (Polynomial.X ^ 2 * (1 - Polynomial.C (3 / 20 : ℝ) * Polynomial.X) ^ 3).natDegree
        ≤ (Polynomial.X ^ 2).natDegree +
            ((1 - Polynomial.C (3 / 20 : ℝ) * Polynomial.X) ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 2 + 3 * (1 - Polynomial.C (3 / 20 : ℝ) * Polynomial.X).natDegree :=
          Nat.add_le_add (Polynomial.natDegree_X_pow_le 2) Polynomial.natDegree_pow_le
      _ ≤ 2 + 3 * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left 3 hd1) 2
      _ = 5 := by norm_num
  unfold dampedQuadraticFilter
  calc (dampedQuadraticShiftedPoly.comp (Polynomial.X + Polynomial.C (Real.log 2))).natDegree
      ≤ dampedQuadraticShiftedPoly.natDegree *
          (Polynomial.X + Polynomial.C (Real.log 2)).natDegree := Polynomial.natDegree_comp_le
    _ ≤ 5 * 1 := Nat.mul_le_mul hdQ
        (Polynomial.natDegree_add_le_of_degree_le Polynomial.natDegree_X_le
          ((Polynomial.natDegree_C _).le.trans (Nat.zero_le 1)))
    _ = 5 := Nat.mul_one 5

/-- Explicit rational Taylor coefficients of `shiftedTaylorPoly dampedQuadraticFilter`:
`c₀ = 0`, `c₁ = 0` (coalesced double root at `-log 2` annihilating both `pairedEtaCore` and
`deriv pairedEtaCore`!), `c₂ = 1`, `c₃ = -9 / 20`, `c₄ = 27 / 400`, `c₅ = -27 / 8000`. -/
theorem dampedQuadraticFilter_taylor_coeffs :
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 0 = 0 ∧
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 1 = 0 ∧
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 2 = 1 ∧
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 3 = -(9 / 20 : ℝ) ∧
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 4 = 27 / 400 ∧
    (shiftedTaylorPoly dampedQuadraticFilter).coeff 5 = -(27 / 8000 : ℝ) ∧
    dampedQuadraticFilter.eval (-Real.log 2) = 0 ∧
    (Polynomial.derivative dampedQuadraticFilter).eval (-Real.log 2) = 0 := by
  rw [shiftedTaylorPoly_dampedQuadraticFilter]
  have hexp : dampedQuadraticShiftedPoly =
      Polynomial.X ^ 2 - Polynomial.C (9 / 20 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (27 / 400 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (27 / 8000 : ℝ) * Polynomial.X ^ 5 := by
    have hc3 : Polynomial.C (9 / 20 : ℝ) = (3 : Polynomial ℝ) * Polynomial.C (3 / 20 : ℝ) := by
      ext k; simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_C]; split_ifs <;> norm_num
    have hc4 : Polynomial.C (27 / 400 : ℝ) = (3 : Polynomial ℝ) * Polynomial.C (3 / 20 : ℝ) ^ 2 := by
      rw [sq, ← Polynomial.C_mul]; ext k; simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_C]
      split_ifs <;> norm_num
    have hc5 : Polynomial.C (27 / 8000 : ℝ) = Polynomial.C (3 / 20 : ℝ) ^ 3 := by
      rw [pow_succ, sq, ← Polynomial.C_mul, ← Polynomial.C_mul]; congr 1; norm_num
    rw [hc3, hc4, hc5]
    unfold dampedQuadraticShiftedPoly
    ring
  have hev0 : dampedQuadraticFilter.eval (-Real.log 2) = 0 := by
    unfold dampedQuadraticFilter dampedQuadraticShiftedPoly
    simp
  have hd0 : (Polynomial.derivative dampedQuadraticFilter).eval (-Real.log 2) = 0 := by
    have hlin0 : Polynomial.eval (-Real.log 2) (Polynomial.X + Polynomial.C (Real.log 2)) = 0 := by
      simp
    unfold dampedQuadraticFilter
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, hlin0, hexp]
    simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C]
  rw [hexp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hev0, hd0⟩ <;>
    simp [Polynomial.coeff_X_pow]

private def qDamped (u : ℝ) : ℝ := u ^ 2 * (1 - (3 / 20 : ℝ) * u) ^ 3

private def qDampedDeriv (u : ℝ) : ℝ :=
  u * (1 - (3 / 20 : ℝ) * u) ^ 2 * (2 - (3 / 4 : ℝ) * u)

private def gLaplace (u : ℝ) : ℝ :=
  -(128 / 225 : ℝ) - (32 / 75 : ℝ) * u + (21 / 25 : ℝ) * u ^ 2 -
    (6 / 25 : ℝ) * u ^ 3 + (9 / 400 : ℝ) * u ^ 4

private def gLaplaceDeriv (u : ℝ) : ℝ :=
  -(32 / 75 : ℝ) + (42 / 25 : ℝ) * u - (18 / 25 : ℝ) * u ^ 2 + (9 / 100 : ℝ) * u ^ 3

private theorem qDamped_eq_eval (u : ℝ) :
    (shiftedTaylorPoly dampedQuadraticFilter).eval u = qDamped u := by
  rw [shiftedTaylorPoly_dampedQuadraticFilter]
  unfold dampedQuadraticShiftedPoly qDamped
  simp

private theorem hasDerivAt_qDamped (u : ℝ) :
    HasDerivAt qDamped (qDampedDeriv u) u := by
  have hpoly : qDamped = fun x =>
      x ^ 2 - (9 / 20 : ℝ) * x ^ 3 + (27 / 400 : ℝ) * x ^ 4 - (27 / 8000 : ℝ) * x ^ 5 := by
    ext x; unfold qDamped; ring
  rw [hpoly]
  have hd := (((((hasDerivAt_id' u).pow 2).sub
    (((hasDerivAt_id' u).pow 3).const_mul (9 / 20 : ℝ))).add
    (((hasDerivAt_id' u).pow 4).const_mul (27 / 400 : ℝ))).sub
    (((hasDerivAt_id' u).pow 5).const_mul (27 / 8000 : ℝ)))
  exact hd.congr_deriv (by unfold qDampedDeriv; ring)

private theorem qDamped_monotone_on_zero_eight_thirds {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 8 / 3) :
    qDamped a ≤ qDamped b := by
  have hI : IntervalIntegrable qDampedDeriv volume a b := by
    unfold qDampedDeriv; exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_qDamped u) hI
  have hnn : 0 ≤ ∫ u in a..b, qDampedDeriv u :=
    intervalIntegral.integral_nonneg hab fun u hu => by
      unfold qDampedDeriv
      exact mul_nonneg (mul_nonneg (ha.trans hu.1) (sq_nonneg _)) (by linarith only [hu.2, hb])
  linarith only [hftc, hnn]

private theorem qDamped_antitone_above_eight_thirds {a b : ℝ}
    (ha : 8 / 3 ≤ a) (hab : a ≤ b) :
    qDamped b ≤ qDamped a := by
  have hI : IntervalIntegrable (fun u => -qDampedDeriv u) volume a b := by
    unfold qDampedDeriv; exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => (hasDerivAt_qDamped u).neg) hI
  have hnn : 0 ≤ ∫ u in a..b, -qDampedDeriv u :=
    intervalIntegral.integral_nonneg hab fun u hu => by
      have hu0 : 0 ≤ u := by linarith only [ha, hu.1]
      have h23 : 2 - (3 / 4 : ℝ) * u ≤ 0 := by linarith only [ha, hu.1]
      unfold qDampedDeriv
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0 (sq_nonneg (1 - (3 / 20 : ℝ) * u))) h23]
  simp only [Pi.neg_apply] at hftc
  linarith only [hftc, hnn]

private theorem gLaplace_ode_and_pos {u : ℝ} (hu : 8 / 3 ≤ u) :
    HasDerivAt (fun x => -gLaplace x * Real.exp (-(3 / 4 : ℝ) * x))
      ((-qDampedDeriv u) * Real.exp (-(3 / 4 : ℝ) * u)) u ∧
    0 < gLaplace u ∧ 0 < gLaplaceDeriv u := by
  have hdG : HasDerivAt gLaplace (gLaplaceDeriv u) u := by
    unfold gLaplace gLaplaceDeriv
    exact (((((hasDerivAt_const u (-(128 / 225 : ℝ))).sub
      ((hasDerivAt_id' u).const_mul (32 / 75 : ℝ))).add
      (((hasDerivAt_id' u).pow 2).const_mul (21 / 25 : ℝ))).sub
      (((hasDerivAt_id' u).pow 3).const_mul (6 / 25 : ℝ))).add
      (((hasDerivAt_id' u).pow 4).const_mul (9 / 400 : ℝ))).congr_deriv (by ring)
  have hdE : HasDerivAt (fun x => Real.exp (-(3 / 4 : ℝ) * x))
      (-(3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * u)) u := by
    simpa only [mul_one] using (((hasDerivAt_id' u).const_mul (-(3 / 4 : ℝ))).exp).congr_deriv (by ring)
  have hode : (3 / 4 : ℝ) * gLaplace u - gLaplaceDeriv u = -qDampedDeriv u := by
    unfold gLaplace gLaplaceDeriv qDampedDeriv; ring
  have hd_prod :
      HasDerivAt (fun x => -gLaplace x * Real.exp (-(3 / 4 : ℝ) * x))
        ((-qDampedDeriv u) * Real.exp (-(3 / 4 : ℝ) * u)) u :=
    (hdG.neg.mul hdE).congr_deriv (by
      calc -gLaplaceDeriv u * Real.exp (-(3 / 4 : ℝ) * u) +
              -gLaplace u * (-(3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * u))
          = ((3 / 4 : ℝ) * gLaplace u - gLaplaceDeriv u) * Real.exp (-(3 / 4 : ℝ) * u) := by ring
        _ = (-qDampedDeriv u) * Real.exp (-(3 / 4 : ℝ) * u) := by rw [hode])
  set t : ℝ := u - 8 / 3
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith only [hu]
  have hGt : gLaplace u = 52 / 75 + (16 / 25 : ℝ) * t + ((3 / 20 : ℝ) * t ^ 2 - 2 / 5) ^ 2 := by
    have hu_eq : u = 8 / 3 + t := by dsimp only [t]; ring
    rw [hu_eq]; unfold gLaplace; ring
  have hG_pos : 0 < gLaplace u := by
    rw [hGt]; nlinarith only [ht0, sq_nonneg ((3 / 20 : ℝ) * t ^ 2 - 2 / 5)]
  have hGp_t : gLaplaceDeriv u = 16 / 25 - (6 / 25 : ℝ) * t + (9 / 100 : ℝ) * t ^ 3 := by
    have hu_eq : u = 8 / 3 + t := by dsimp only [t]; ring
    rw [hu_eq]; unfold gLaplaceDeriv; ring
  have hGp_pos : 0 < gLaplaceDeriv u := by
    rw [hGp_t]
    rcases le_or_gt t 2 with ht2 | ht2
    · have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      linarith only [ht2, ht3]
    · have ht_cub : 0 < t * ((9 / 100 : ℝ) * t ^ 2 - 6 / 25) :=
        mul_pos (by linarith only [ht2]) (by nlinarith only [ht2])
      linarith only [ht_cub,
        show 16 / 25 - (6 / 25 : ℝ) * t + (9 / 100 : ℝ) * t ^ 3 =
          16 / 25 + t * ((9 / 100 : ℝ) * t ^ 2 - 6 / 25) by ring]
  exact ⟨hd_prod, hG_pos, hGp_pos⟩

private theorem gLaplace_monotone_above_eight_thirds {a b : ℝ}
    (ha : 8 / 3 ≤ a) (hab : a ≤ b) :
    gLaplace a ≤ gLaplace b := by
  have hI : IntervalIntegrable gLaplaceDeriv volume a b := by
    unfold gLaplaceDeriv; exact (by fun_prop : Continuous _).intervalIntegrable a b
  have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt gLaplace (gLaplaceDeriv u) u := by
    intro u _
    unfold gLaplace gLaplaceDeriv
    exact (((((hasDerivAt_const u (-(128 / 225 : ℝ))).sub
      ((hasDerivAt_id' u).const_mul (32 / 75 : ℝ))).add
      (((hasDerivAt_id' u).pow 2).const_mul (21 / 25 : ℝ))).sub
      (((hasDerivAt_id' u).pow 3).const_mul (6 / 25 : ℝ))).add
      (((hasDerivAt_id' u).pow 4).const_mul (9 / 400 : ℝ))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI
  have hnn : 0 ≤ ∫ u in a..b, gLaplaceDeriv u :=
    intervalIntegral.integral_nonneg hab fun u hu => (gLaplace_ode_and_pos (ha.trans hu.1)).2.2.le
  linarith only [hftc, hnn]

/-- **Height-Uniform Strict Positivity `(oddPolyShiftSeries dampedQuadraticFilter s).re > 1 / 40`
Across All `Re s ≥ 3 / 4` (`re_oddPolyShiftSeries_dampedQuadratic_gt_one_fortieth`):**
for **every** `s : ℂ` with `3 / 4 ≤ s.re` and **arbitrary** imaginary height `s.im ∈ ℝ`, the
coalesced-node damped shift series `oddPolyShiftSeries dampedQuadraticFilter s` is norm-summable and
satisfies `1 / 40 < (oddPolyShiftSeries dampedQuadraticFilter s).re`. -/
theorem re_oddPolyShiftSeries_dampedQuadratic_gt_one_fortieth {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    Summable (fun k : ℕ => ‖oddPolyShiftTerm dampedQuadraticFilter s k‖) ∧
      (1 / 40 : ℝ) < (oddPolyShiftSeries dampedQuadraticFilter s).re := by
  obtain ⟨h2_lo, h2_hi, h3_lo, _, _, h4_hi, h5_lo, _, _, h6_hi, h7_lo, _, h14_lt,
    h15_gt, h15_hi⟩ := small_log_rational_brackets
  obtain ⟨_, hc3_hi, _, hc5_hi, hc7_hi, hc15_hi⟩ := rpow_neg_three_quarters_bounds
  have hterm_eq : ∀ k : ℕ,
      oddPolyShiftTerm dampedQuadraticFilter s k =
        ((qDamped (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            qDamped (Real.log ((2 * k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((2 * k + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro k
    unfold oddPolyShiftTerm
    rw [← shiftedTaylorPoly_eval, ← shiftedTaylorPoly_eval, qDamped_eq_eval, qDamped_eq_eval]
  have hterm_norm : ∀ k : ℕ,
      ‖oddPolyShiftTerm dampedQuadraticFilter s k‖ =
        |qDamped (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            qDamped (Real.log ((2 * k + 1 : ℕ) : ℝ))| *
          ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro k
    have hpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    rw [hterm_eq k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  -- Head term `k = 0`: `oddPolyShiftTerm dampedQuadraticFilter s 0 = (qDamped (log 2) : ℂ)`.
  have hterm0 : oddPolyShiftTerm dampedQuadraticFilter s 0 = (qDamped (Real.log 2) : ℂ) := by
    rw [hterm_eq 0]
    have hq0 : qDamped 0 = 0 := by unfold qDamped; ring
    norm_num [hq0, Complex.one_cpow]
  have hlead_lo : qDamped (69314 / 100000) ≤ qDamped (Real.log 2) :=
    qDamped_monotone_on_zero_eight_thirds (by norm_num) h2_lo.le (by linarith only [h2_hi])
  -- Bound `k = 1`.
  have hk1_ub : ‖oddPolyShiftTerm dampedQuadraticFilter s 1‖ ≤
      (qDamped (138630 / 100000) - qDamped (10941 / 10000)) * (439 / 1000) := by
    rw [hterm_norm 1]
    have h3 : ((2 * 1 + 1 : ℕ) : ℝ) = 3 := by norm_num
    have h4 : ((2 * 1 + 2 : ℕ) : ℝ) = 4 := by norm_num
    rw [h3, h4]
    have hq34 : qDamped (Real.log 3) ≤ qDamped (Real.log 4) :=
      qDamped_monotone_on_zero_eight_thirds (by linarith only [h3_lo])
        (Real.log_le_log (by norm_num) (by norm_num)) (by linarith only [h4_hi])
    have hq_diff : qDamped (Real.log 4) - qDamped (Real.log 3) ≤
        qDamped (138630 / 100000) - qDamped (10941 / 10000) := by
      have hu4 := qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num)) h4_hi.le (by norm_num)
      have hl3 := qDamped_monotone_on_zero_eight_thirds (by norm_num) h3_lo.le
        ((Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)).trans (by linarith only [h4_hi]))
      linarith only [hu4, hl3]
    have hrp : (3 : ℝ) ^ (-s.re) ≤ 439 / 1000 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])).trans hc3_hi
    rw [abs_of_nonneg (sub_nonneg.mpr hq34)]
    exact mul_le_mul hq_diff hrp (Real.rpow_nonneg (by norm_num) _)
      (sub_nonneg.mpr (qDamped_monotone_on_zero_eight_thirds (by norm_num) (by norm_num) (by norm_num)))
  -- Bound `k = 2`.
  have hk2_ub : ‖oddPolyShiftTerm dampedQuadraticFilter s 2‖ ≤
      (qDamped (179365 / 100000) - qDamped (16050 / 10000)) * (3 / 10) := by
    rw [hterm_norm 2]
    have h5 : ((2 * 2 + 1 : ℕ) : ℝ) = 5 := by norm_num
    have h6 : ((2 * 2 + 2 : ℕ) : ℝ) = 6 := by norm_num
    rw [h5, h6]
    have hq56 : qDamped (Real.log 5) ≤ qDamped (Real.log 6) :=
      qDamped_monotone_on_zero_eight_thirds (by linarith only [h5_lo])
        (Real.log_le_log (by norm_num) (by norm_num)) (by linarith only [h6_hi])
    have hq_diff : qDamped (Real.log 6) - qDamped (Real.log 5) ≤
        qDamped (179365 / 100000) - qDamped (16050 / 10000) := by
      have hu6 := qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num)) h6_hi.le (by norm_num)
      have hl5 := qDamped_monotone_on_zero_eight_thirds (by norm_num) h5_lo.le
        ((Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ≤ 6)).trans (by linarith only [h6_hi]))
      linarith only [hu6, hl5]
    have hrp : (5 : ℝ) ^ (-s.re) ≤ 3 / 10 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])).trans hc5_hi
    rw [abs_of_nonneg (sub_nonneg.mpr hq56)]
    exact mul_le_mul hq_diff hrp (Real.rpow_nonneg (by norm_num) _)
      (sub_nonneg.mpr (qDamped_monotone_on_zero_eight_thirds (by norm_num) (by norm_num) (by norm_num)))
  -- Bound `k ∈ {3, 4, 5, 6}` by monotonicity of `qDamped` on `[log 7, log 14] ⊂ [0, 8 / 3]`.
  have hk36_ub : ∑ m ∈ Finset.range 4, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 3)‖ ≤
      (qDamped (8 / 3) - qDamped (19365 / 10000)) * (233 / 1000) := by
    have hsingle : ∀ k : ℕ, 3 ≤ k → k ≤ 6 →
        ‖oddPolyShiftTerm dampedQuadraticFilter s k‖ ≤
          (qDamped (Real.log ((2 * k + 2 : ℕ) : ℝ)) -
            qDamped (Real.log ((2 * k + 1 : ℕ) : ℝ))) * (233 / 1000) := by
      intro k hk_lo hk_hi
      rw [hterm_norm k]
      have h_odd_ge7 : (7 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 7 ≤ 2 * k + 1)
      have h_ev_le14 : ((2 * k + 2 : ℕ) : ℝ) ≤ 14 := by
        exact_mod_cast (by omega : 2 * k + 2 ≤ 14)
      have hlg_ev_le : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ 8 / 3 :=
        (Real.log_le_log (by positivity) h_ev_le14).trans h14_lt.le
      have hlg_odd_nn : 0 ≤ Real.log ((2 * k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
      have hq_mono : qDamped (Real.log ((2 * k + 1 : ℕ) : ℝ)) ≤
          qDamped (Real.log ((2 * k + 2 : ℕ) : ℝ)) :=
        qDamped_monotone_on_zero_eight_thirds hlg_odd_nn
          (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)))
          hlg_ev_le
      rw [abs_of_nonneg (sub_nonneg.mpr hq_mono)]
      have hrp : ((2 * k + 1 : ℕ) : ℝ) ^ (-s.re) ≤ 233 / 1000 :=
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
          (by linarith only [hs])).trans
          (Real.rpow_le_rpow_of_nonpos (by norm_num) h_odd_ge7 (by norm_num))).trans hc7_hi
      exact mul_le_mul_of_nonneg_left hrp (sub_nonneg.mpr hq_mono)
    have hb3 := hsingle 3 (by omega) (by omega)
    have hb4 := hsingle 4 (by omega) (by omega)
    have hb5 := hsingle 5 (by omega) (by omega)
    have hb6 := hsingle 6 (by omega) (by omega)
    norm_num at hb3 hb4 hb5 hb6
    have hlg_le14 : ∀ n : ℝ, 1 ≤ n → n ≤ 14 → Real.log n ≤ 8 / 3 := fun n hn1 hn14 =>
      (Real.log_le_log (by linarith only [hn1]) hn14).trans h14_lt.le
    have hq7 : qDamped (19365 / 10000) ≤ qDamped (Real.log 7) :=
      qDamped_monotone_on_zero_eight_thirds (by norm_num) h7_lo.le (hlg_le14 7 (by norm_num) (by norm_num))
    have hq89 : qDamped (Real.log 8) ≤ qDamped (Real.log 9) :=
      qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num))
        (Real.log_le_log (by norm_num) (by norm_num)) (hlg_le14 9 (by norm_num) (by norm_num))
    have hq1011 : qDamped (Real.log 10) ≤ qDamped (Real.log 11) :=
      qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num))
        (Real.log_le_log (by norm_num) (by norm_num)) (hlg_le14 11 (by norm_num) (by norm_num))
    have hq1213 : qDamped (Real.log 12) ≤ qDamped (Real.log 13) :=
      qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num))
        (Real.log_le_log (by norm_num) (by norm_num)) (hlg_le14 13 (by norm_num) (by norm_num))
    have hq14 : qDamped (Real.log 14) ≤ qDamped (8 / 3) :=
      qDamped_monotone_on_zero_eight_thirds (Real.log_nonneg (by norm_num)) h14_lt.le (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith only [hb3, hb4, hb5, hb6, hq7, hq89, hq1011, hq1213, hq14]
  -- Bound `k ≥ 7` (`k = m + 7`) via the exact Laplace antiderivative `-gLaplace u * exp (-(3 / 4) u)`.
  let F : ℕ → ℝ := fun m =>
    gLaplace (Real.log ((2 * m + 15 : ℕ) : ℝ)) *
      Real.exp (-(3 / 4 : ℝ) * Real.log ((2 * m + 15 : ℕ) : ℝ))
  have hF_pos : ∀ m : ℕ, 0 < F m := by
    intro m
    have ha_ge : 8 / 3 ≤ Real.log ((2 * m + 15 : ℕ) : ℝ) :=
      h15_gt.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 15 ≤ 2 * m + 15)))
    exact mul_pos (gLaplace_ode_and_pos ha_ge).2.1 (Real.exp_pos _)
  have hk7_step : ∀ m : ℕ,
      ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖ ≤
        (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * (F m - F (m + 1)) := by
    intro m
    have hidx1 : 2 * (m + 7) + 1 = 2 * m + 15 := by omega
    have hidx2 : 2 * (m + 7) + 2 = 2 * m + 16 := by omega
    have hidx3 : 2 * (m + 1) + 15 = 2 * m + 17 := by omega
    rw [hterm_norm (m + 7), hidx1, hidx2]
    set a : ℝ := Real.log ((2 * m + 15 : ℕ) : ℝ)
    set b : ℝ := Real.log ((2 * m + 16 : ℕ) : ℝ)
    set c : ℝ := Real.log ((2 * m + 17 : ℕ) : ℝ)
    have ha83 : 8 / 3 ≤ a :=
      h15_gt.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 15 ≤ 2 * m + 15)))
    have hab : a ≤ b :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 15 ≤ 2 * m + 16))
    have hbc : b ≤ c :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 * m + 16 ≤ 2 * m + 17))
    have hac : a ≤ c := hab.trans hbc
    have hq_anti : qDamped b ≤ qDamped a := qDamped_antitone_above_eight_thirds ha83 hab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_anti)]
    have hrp_s : ((2 * m + 15 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * m + 15)) (by linarith only [hs])
    have hrat_1615 : ((2 * m + 16 : ℕ) : ℝ) ≤ (16 / 15 : ℝ) * ((2 * m + 15 : ℕ) : ℝ) := by
      have hnat : (15 : ℝ) * ((2 * m + 16 : ℕ) : ℝ) ≤ 16 * ((2 * m + 15 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 15 * (2 * m + 16) ≤ 16 * (2 * m + 15))
      linarith only [hnat]
    have hrp_prod : (16 / 15 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
        ((2 * m + 16 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hrat_1615 (by norm_num)
    have hcancel_1615 :
        (16 / 15 : ℝ) ^ (3 / 4 : ℝ) *
            ((16 / 15 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) =
          ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 16 / 15),
        show (3 / 4 : ℝ) + -(3 / 4 : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
    have hexp_b : ((2 * m + 16 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = Real.exp (-(3 / 4 : ℝ) * b) := by
      dsimp only [b]; rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    have hrp_ub : ((2 * m + 15 : ℕ) : ℝ) ^ (-s.re) ≤
        (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b) := by
      calc ((2 * m + 15 : ℕ) : ℝ) ^ (-s.re)
          ≤ ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := hrp_s
        _ = (16 / 15 : ℝ) ^ (3 / 4 : ℝ) *
              ((16 / 15 : ℝ) ^ (-(3 / 4 : ℝ)) * ((2 * m + 15 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
            hcancel_1615.symm
        _ ≤ (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * ((2 * m + 16 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp_prod (by positivity)
        _ = (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b) := by rw [hexp_b]
    let φ : ℝ → ℝ := fun u => (-qDampedDeriv u) * Real.exp (-(3 / 4 : ℝ) * u)
    have hφ_cont : Continuous φ := by unfold φ qDampedDeriv; fun_prop
    have hqd_nn : ∀ {u : ℝ}, 8 / 3 ≤ u → 0 ≤ -qDampedDeriv u := by
      intro u hu
      have hu0 : 0 ≤ u := by linarith only [hu]
      have h23 : 2 - (3 / 4 : ℝ) * u ≤ 0 := by linarith only [hu]
      unfold qDampedDeriv
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu0 (sq_nonneg (1 - (3 / 20 : ℝ) * u))) h23]
    have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := b) (f := fun u => -qDamped u) (f' := fun u => -qDampedDeriv u)
      (fun u _ => (hasDerivAt_qDamped u).neg)
      ((by unfold qDampedDeriv; fun_prop : Continuous (fun u => -qDampedDeriv u)).intervalIntegrable a b)
    have hq_int : (qDamped a - qDamped b) * Real.exp (-(3 / 4 : ℝ) * b) ≤ ∫ u in a..b, φ u := by
      have heq : (qDamped a - qDamped b) * Real.exp (-(3 / 4 : ℝ) * b) =
          ∫ u in a..b, (-qDampedDeriv u) * Real.exp (-(3 / 4 : ℝ) * b) := by
        rw [intervalIntegral.integral_mul_const, hftc_q]; ring
      rw [heq]
      refine intervalIntegral.integral_mono_on hab
        ((by unfold qDampedDeriv; fun_prop : Continuous _).intervalIntegrable a b)
        (hφ_cont.intervalIntegrable a b) fun u hu => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hu.2])) (hqd_nn (ha83.trans hu.1))
    have hbc_nn : 0 ≤ ∫ u in b..c, φ u :=
      intervalIntegral.integral_nonneg hbc fun u hu =>
        mul_nonneg (hqd_nn (ha83.trans (hab.trans hu.1))) (Real.exp_pos _).le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable (μ := volume) a b)
      (hφ_cont.intervalIntegrable (μ := volume) b c)
    have hftc_G := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := c) (f := fun x => -gLaplace x * Real.exp (-(3 / 4 : ℝ) * x)) (f' := φ)
      (fun u hu => by
        rw [Set.uIcc_of_le hac] at hu
        exact (gLaplace_ode_and_pos (ha83.trans hu.1)).1)
      (hφ_cont.intervalIntegrable a c)
    have hac_eq : ∫ u in a..c, φ u = F m - F (m + 1) := by
      rw [hftc_G]; dsimp only [F, a, c]; rw [hidx3]; ring
    have hint_le : (qDamped a - qDamped b) * Real.exp (-(3 / 4 : ℝ) * b) ≤ F m - F (m + 1) := by
      linarith only [hq_int, hbc_nn, hadj, hac_eq]
    calc (qDamped a - qDamped b) * ((2 * m + 15 : ℕ) : ℝ) ^ (-s.re)
        ≤ (qDamped a - qDamped b) * ((16 / 15 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hrp_ub (sub_nonneg.mpr hq_anti)
      _ = (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * ((qDamped a - qDamped b) * Real.exp (-(3 / 4 : ℝ) * b)) := by ring
      _ ≤ (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * (F m - F (m + 1)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hk7_tel : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖ ≤
        (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * (F 0 - F M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hst := hk7_step M
      linarith only [ih, hst]
  have hF0_ub : (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * F 0 ≤ (138 / 1000) * gLaplace (27108 / 10000) := by
    have hF0_eq : F 0 = gLaplace (Real.log 15) * (15 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      dsimp only [F]
      have h15_eq : ((2 * 0 + 15 : ℕ) : ℝ) = 15 := by norm_num
      rw [h15_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 15)]
      congr 2; ring
    have hg_mono : gLaplace (Real.log 15) ≤ gLaplace (27108 / 10000) :=
      gLaplace_monotone_above_eight_thirds h15_gt.le h15_hi.le
    rw [hF0_eq]
    calc (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * (gLaplace (Real.log 15) * (15 : ℝ) ^ (-(3 / 4 : ℝ)))
        = (((16 / 15 : ℝ) ^ (3 / 4 : ℝ)) * ((15 : ℝ) ^ (-(3 / 4 : ℝ)))) * gLaplace (Real.log 15) := by ring
      _ ≤ (138 / 1000) * gLaplace (27108 / 10000) :=
          mul_le_mul hc15_hi hg_mono (gLaplace_ode_and_pos h15_gt.le).2.1.le (by norm_num)
  have hk7_partial : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖ ≤
        (138 / 1000) * gLaplace (27108 / 10000) := by
    intro M
    have hposM : 0 < (16 / 15 : ℝ) ^ (3 / 4 : ℝ) * F M := mul_pos (by positivity) (hF_pos M)
    linarith only [hk7_tel M, hposM, hF0_ub]
  have hsum7 : Summable (fun m : ℕ => ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖) :=
    summable_of_sum_range_le (fun m => norm_nonneg _) hk7_partial
  have hk7_tsum : ∑' m : ℕ, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖ ≤
      (138 / 1000) * gLaplace (27108 / 10000) :=
    le_of_tendsto' hsum7.hasSum.tendsto_sum_nat hk7_partial
  have hsum_norm : Summable (fun k : ℕ => ‖oddPolyShiftTerm dampedQuadraticFilter s k‖) :=
    (summable_nat_add_iff 7).mp hsum7
  refine ⟨hsum_norm, ?_⟩
  have hsum : Summable (oddPolyShiftTerm dampedQuadraticFilter s) := hsum_norm.of_norm
  have hsum_norm1 : Summable (fun m : ℕ => ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsum_norm
  have hsplit_head : oddPolyShiftSeries dampedQuadraticFilter s =
      (qDamped (Real.log 2) : ℂ) + ∑' m : ℕ, oddPolyShiftTerm dampedQuadraticFilter s (m + 1) := by
    unfold oddPolyShiftSeries
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, hterm0]
  have htail_norm : ‖∑' m : ℕ, oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖ ≤
      (qDamped (138630 / 100000) - qDamped (10941 / 10000)) * (439 / 1000) +
        (qDamped (179365 / 100000) - qDamped (16050 / 10000)) * (3 / 10) +
        (qDamped (8 / 3) - qDamped (19365 / 10000)) * (233 / 1000) +
        (138 / 1000) * gLaplace (27108 / 10000) := by
    have htn := norm_tsum_le_tsum_norm hsum_norm1
    have hsp6 : (∑' m : ℕ, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖) =
        (∑ m ∈ Finset.range 6, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖) +
          ∑' m : ℕ, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 7)‖ := by
      simpa only [Nat.add_assoc] using (hsum_norm1.sum_add_tsum_nat_add 6).symm
    have hsp24 : (∑ m ∈ Finset.range 6, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖) =
        ‖oddPolyShiftTerm dampedQuadraticFilter s 1‖ +
          ‖oddPolyShiftTerm dampedQuadraticFilter s 2‖ +
          ∑ m ∈ Finset.range 4, ‖oddPolyShiftTerm dampedQuadraticFilter s (m + 3)‖ := by
      rw [show (6 : ℕ) = 2 + 4 by rfl, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_assoc]
    linarith only [htn, hsp6, hsp24, hk1_ub, hk2_ub, hk36_ub, hk7_tsum]
  have hre_tail : -‖∑' m : ℕ, oddPolyShiftTerm dampedQuadraticFilter s (m + 1)‖ ≤
      (∑' m : ℕ, oddPolyShiftTerm dampedQuadraticFilter s (m + 1)).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hnum_margin : (1 / 40 : ℝ) <
      qDamped (69314 / 100000) -
        ((qDamped (138630 / 100000) - qDamped (10941 / 10000)) * (439 / 1000) +
          (qDamped (179365 / 100000) - qDamped (16050 / 10000)) * (3 / 10) +
          (qDamped (8 / 3) - qDamped (19365 / 10000)) * (233 / 1000) +
          (138 / 1000) * gLaplace (27108 / 10000)) := by
    unfold qDamped gLaplace
    norm_num
  have hre_eq : (oddPolyShiftSeries dampedQuadraticFilter s).re =
      qDamped (Real.log 2) + (∑' m : ℕ, oddPolyShiftTerm dampedQuadraticFilter s (m + 1)).re := by
    rw [hsplit_head, Complex.add_re, Complex.ofReal_re]
  linarith only [hre_eq, hlead_lo, hre_tail, htail_norm, hnum_margin]

/-- **Coalesced-Node Higher-Eta-Jet Trace Formula (`adjacentEnergy_trace_dampedQuadraticFilter_eq`):**
because `dampedQuadraticFilter` has a double root at `-log 2` (`c₀ = c₁ = 0`), its `AdjacentEnergyFilter`
trace annihilates **both** `pairedEtaCore s` (`ζ(s)`) and `deriv pairedEtaCore s` (`ζ'(s)` channel)
identically across the entire open right half-plane `Re s > 0`, leaving only the positive-rational
higher `pairedEtaCore` jet `j ∈ {2, 3, 4, 5}` plus `oddPolyShiftSeries dampedQuadraticFilter s`. -/
theorem adjacentEnergy_trace_dampedQuadraticFilter_eq (s : AdjacentEnergyFilter.Positive) :
    AdjacentEnergyFilter.trace dampedQuadraticFilter s =
      iteratedDeriv 2 RiemannGaussian.pairedEtaCore s.val +
        (9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s.val +
        (27 / 400 : ℂ) * iteratedDeriv 4 RiemannGaussian.pairedEtaCore s.val +
        (27 / 8000 : ℂ) * iteratedDeriv 5 RiemannGaussian.pairedEtaCore s.val +
        oddPolyShiftSeries dampedQuadraticFilter s.val := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, _, _⟩ := dampedQuadraticFilter_taylor_coeffs
  have htr := (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift
    dampedQuadraticFilter dampedQuadraticFilter_natDegree s).2
  rw [htr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    hc0, hc1, hc2, hc3, hc4, hc5]
  push_cast
  ring

/-- **Unconditional Higher-Eta-Jet Floor at Every Strip Point in `Re s ≥ 3 / 4`
(`dampedQuadratic_trace_nonpos_forces_higher_eta_jet_floor`):**
for **every** `s : ℂ` with `3 / 4 ≤ s.re` and **arbitrary** height `Im s ∈ ℝ` — in particular at
**every** hypothetical simple or multiple zero `ρ` of `riemannZeta` in `3 / 4 ≤ Re ρ ≤ 69993 / 80000`,
with **no** hypothesis on `ζ'(ρ)` — nonpositivity `(trace dampedQuadraticFilter ⟨s, _⟩).re ≤ 0` forces
a strict height-uniform lower bound `> 1 / 40` on the higher `pairedEtaCore` derivative jet
`(η_2''(s), η_2'''(s), η_2^{(4)}(s), η_2^{(5)}(s))`; equivalently, whenever that weighted higher-jet
norm is `≤ 1 / 40`, `(trace dampedQuadraticFilter ⟨s, _⟩).re > 0` holds strictly. -/
theorem dampedQuadratic_trace_nonpos_forces_higher_eta_jet_floor
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    let s_pos : AdjacentEnergyFilter.Positive := ⟨s, by linarith only [hs]⟩
    ((AdjacentEnergyFilter.trace dampedQuadraticFilter s_pos).re ≤ 0 →
      (1 / 40 : ℝ) <
        ‖iteratedDeriv 2 RiemannGaussian.pairedEtaCore s‖ +
          (9 / 20 : ℝ) * ‖iteratedDeriv 3 RiemannGaussian.pairedEtaCore s‖ +
          (27 / 400 : ℝ) * ‖iteratedDeriv 4 RiemannGaussian.pairedEtaCore s‖ +
          (27 / 8000 : ℝ) * ‖iteratedDeriv 5 RiemannGaussian.pairedEtaCore s‖) ∧
    (‖iteratedDeriv 2 RiemannGaussian.pairedEtaCore s‖ +
        (9 / 20 : ℝ) * ‖iteratedDeriv 3 RiemannGaussian.pairedEtaCore s‖ +
        (27 / 400 : ℝ) * ‖iteratedDeriv 4 RiemannGaussian.pairedEtaCore s‖ +
        (27 / 8000 : ℝ) * ‖iteratedDeriv 5 RiemannGaussian.pairedEtaCore s‖ ≤ 1 / 40 →
      0 < (AdjacentEnergyFilter.trace dampedQuadraticFilter s_pos).re) := by
  intro s_pos
  have hshift := (re_oddPolyShiftSeries_dampedQuadratic_gt_one_fortieth hs).2
  have htr := adjacentEnergy_trace_dampedQuadraticFilter_eq s_pos
  set J : ℂ :=
    iteratedDeriv 2 RiemannGaussian.pairedEtaCore s +
      (9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s +
      (27 / 400 : ℂ) * iteratedDeriv 4 RiemannGaussian.pairedEtaCore s +
      (27 / 8000 : ℂ) * iteratedDeriv 5 RiemannGaussian.pairedEtaCore s
  have hJ_norm : ‖J‖ ≤
      ‖iteratedDeriv 2 RiemannGaussian.pairedEtaCore s‖ +
        (9 / 20 : ℝ) * ‖iteratedDeriv 3 RiemannGaussian.pairedEtaCore s‖ +
        (27 / 400 : ℝ) * ‖iteratedDeriv 4 RiemannGaussian.pairedEtaCore s‖ +
        (27 / 8000 : ℝ) * ‖iteratedDeriv 5 RiemannGaussian.pairedEtaCore s‖ := by
    dsimp only [J]
    have h1 := norm_add_le
      (iteratedDeriv 2 RiemannGaussian.pairedEtaCore s +
        (9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s +
        (27 / 400 : ℂ) * iteratedDeriv 4 RiemannGaussian.pairedEtaCore s)
      ((27 / 8000 : ℂ) * iteratedDeriv 5 RiemannGaussian.pairedEtaCore s)
    have h2 := norm_add_le
      (iteratedDeriv 2 RiemannGaussian.pairedEtaCore s +
        (9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s)
      ((27 / 400 : ℂ) * iteratedDeriv 4 RiemannGaussian.pairedEtaCore s)
    have h3 := norm_add_le
      (iteratedDeriv 2 RiemannGaussian.pairedEtaCore s)
      ((9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s)
    have hn3 : ‖(9 / 20 : ℂ) * iteratedDeriv 3 RiemannGaussian.pairedEtaCore s‖ =
        (9 / 20 : ℝ) * ‖iteratedDeriv 3 RiemannGaussian.pairedEtaCore s‖ := by
      rw [norm_mul, show ‖(9 / 20 : ℂ)‖ = (9 / 20 : ℝ) by norm_num]
    have hn4 : ‖(27 / 400 : ℂ) * iteratedDeriv 4 RiemannGaussian.pairedEtaCore s‖ =
        (27 / 400 : ℝ) * ‖iteratedDeriv 4 RiemannGaussian.pairedEtaCore s‖ := by
      rw [norm_mul, show ‖(27 / 400 : ℂ)‖ = (27 / 400 : ℝ) by norm_num]
    have hn5 : ‖(27 / 8000 : ℂ) * iteratedDeriv 5 RiemannGaussian.pairedEtaCore s‖ =
        (27 / 8000 : ℝ) * ‖iteratedDeriv 5 RiemannGaussian.pairedEtaCore s‖ := by
      rw [norm_mul, show ‖(27 / 8000 : ℂ)‖ = (27 / 8000 : ℝ) by norm_num]
    linarith only [h1, h2, h3, hn3, hn4, hn5]
  have hre_J : -‖J‖ ≤ J.re := neg_le_of_abs_le (Complex.abs_re_le_norm J)
  have hre_tr : (AdjacentEnergyFilter.trace dampedQuadraticFilter s_pos).re =
      J.re + (oddPolyShiftSeries dampedQuadraticFilter s).re := by
    rw [htr, Complex.add_re]
  exact ⟨fun hle => by linarith only [hle, hre_tr, hre_J, hJ_norm, hshift],
    fun hsmall => by linarith only [hsmall, hre_tr, hre_J, hJ_norm, hshift]⟩

end DegreeDCoherentTraceJet

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zeroReSup_le_69993_div_80000
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.zetaZeroWidth_le_29993_div_80000
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.distributionalClockWidthReading_sub_69993
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn.rh_iff_sub_69993_matching_renormSmoothBornCoefficient_upper_bound_above_184
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.hasStrictPrimeGasWitness_and_excess_discharge_sub_69993_and_height184
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.adjacentEnergy_trace_shiftedLogTwoPow_at_multiplicity
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.trace_jet_annihilation_iff_constant_polynomial
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.trace_jet_functional_surjective_of_nonconstant
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.pure_shifted_square_tail_exceeds_lead_on_strip
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.re_oddPolyShiftSeries_dampedQuadratic_gt_one_fortieth
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.dampedQuadratic_trace_nonpos_forces_higher_eta_jet_floor

end
