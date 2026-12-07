import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Repetition
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.Detection
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.EulerAcceleratedSignedPartialSums

/-!
# Transmission-Tail Zero-Blindness, Full-Transmission Atom Exclusion, and Signed Prime-Gas Witnesses Beyond `20013 / 160000`

This module resolves why critical-line-detecting attenuation laws (`TransmissionTails.tailTest` and
exponent-rescaled `repetitions`) fail to select zeros of `riemannZeta`, establishes full-transmission
atom exclusion and coherent signed-series zero-blindness across `tailTest`, and constructs genuine
`ζ`-selecting signed Prime-Gas witnesses beating their `ζ`-free tails across the Stage-3 zero-free
advance `[20013 / 160000, 10007 / 80000) × {|Im s| > 184}`:

1. **Full-Transmission Atom Exclusion and Closed-Form Dyadic `tailTest` Realization
   (`tailTest_real_singleton_one_eq_zero`, `not_tailTest_single_one`, `not_tailTest_repetitions_zero`,
   `dyadicCriticalMixture`, `tailTest_dyadicCriticalMixture`, `dyadicCriticalLaw_properties`):**
   - Every `μ : Law` satisfying `tailTest μ` assigns measure zero to full transmission:
     `(μ : Measure Level).real {unitLevel} = 0`. Consequently `¬ tailTest (single unitLevel)` and
     `¬ tailTest (repetitions ν 0)`: the unattenuated `ζ`-carrying endpoint never detects `Re s = 1 / 2`
     via `detects` or `adjusted`.
   - Conversely, the closed-form telescoping dyadic family `dyadicCriticalMixture θ` (`0 < θ ≤ 1`)
     has exact dyadic tail `θ / ((m + 1) · 2^m)` at scale `j = m + 1 ≥ 1` and satisfies `tailTest`
     for every `θ ∈ (0, 1]` (including the diffuse, vacuum-free law `θ = 1` with `μ({0}) = μ({1}) = 0`),
     realizing `detects` on one copy, breakdown on two copies, and `adjusted` recovery for all `m ≥ 1`.

2. **Vertical Repetition Indistinguishability and Coherent `tailTest` Signed-Series Zero-Blindness
   (`repeated_outputMass_eq_real_anchor_with_witness`, `attenuatedEtaPartialSum`,
   `attenuatedEtaTailBound`, `norm_attenuatedEta_sub_partialSum_le`,
   `single_one_attenuatedEta_le_tail_at_zeta_zero`,
   `exists_tailTest_law_attenuatedEta_beats_tail_everywhere`):**
   - Every repeated norm observable `outputMass (repetitions μ m) s n` coincides with its value at the
     real anchor `(s.re : ℂ)`, where `riemannZeta (s.re : ℂ) ≠ 0` and `HasStrictPrimeGasWitness` hold
     unconditionally across `0 < s.re < 1`.
   - Even when full complex phase `n^{-s}` is retained in the paired `μ`-attenuated Prime-Gas series
     `S_{μ, K}(s) = ∑_{k < K} (dampedHeat μ s (2k + 1) - dampedHeat μ s (2k + 2))` — which converges
     across `Re s > 0` with universal `μ`-uniform `ζ`-free tail bound
     `attenuatedEtaTailBound K s = (1 + ‖s‖ / Re s) · occupationWeight (2 * K) ^ Re s` —
     at **every** `s : ℂ` with `0 < s.re` (**including every strip zero `ρ` of `riemannZeta`**), there
     exists an explicit `tailTest` law `μ = dyadicCriticalMixture θ` and prefix `K : ℕ` strictly
     beating `attenuatedEtaTailBound K s`. Thus `tailTest` line detection and `ζ`-zero selection are
     strictly disjoint.

3. **Genuine `ζ`-Selecting Signed Prime-Gas Witnesses Across `Re s < 10007 / 80000 ∨ Re s > 69993 / 80000 ∨ |Im s| ≤ 184`
   and Narrowed Residual Strip Laws (`signed_primeGas_witnesses_beat_tail_sub_69993_and_height184`,
   `conquered_stage3_strip_band_all_witnesses_beat_tail`,
   `rh_iff_sub_69993_all_signed_primeGas_witnesses_above_184`,
   `pigeonhole_and_dyadic_parity_on_sub_69993_strip`):**
   - Across `Re s < 10007 / 80000 ∨ 69993 / 80000 < Re s ∨ |Im s| ≤ 184` (`0 < Re s < 1`, `Re s ≠ 1 / 2`)
     — covering 100% of `[20013 / 160000, 10007 / 80000) × {|Im s| > 184}` and
     `(69993 / 80000, 139987 / 160000] × {|Im s| > 184}` — direct `3M`-term Euler–Knopp partial sums,
     reflected `3M`-term Euler–Knopp partial sums at `1 - conj s`, pole-cancelled divisor-signed
     partial sums, and simultaneous UV-capped/uncapped `MissingWave` omissions all beat their `ζ`-free
     tails unconditionally.
   - All four Route PGS `RiemannHypothesis` equivalences, horizontal pigeonhole witness production,
     Hadamard two-point repulsion, and two-step dyadic parity-pole nonvanishing (`69993 / 320000 < Re s < 1 / 2`)
     narrow unconditionally to `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Full-Transmission Atom Exclusion and Closed-Form Dyadic `tailTest` Realization -/

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal
open SpectralEdge

/-- Full-transmission endpoint `1 ∈ Level = [0, 1]`. -/
def unitLevel : Level := ⟨1, zero_le_one, le_rfl⟩

/-- **Full-transmission atom exclusion (`tailTest_real_singleton_one_eq_zero`):**
every attenuation law `μ : Law` satisfying `tailTest μ` assigns measure zero to the full-transmission
singleton `{unitLevel}`. -/
theorem tailTest_real_singleton_one_eq_zero {μ : Law} (h : tailTest μ) :
    (μ : Measure Level).real {unitLevel} = 0 := by
  set c : ℝ := (μ : Measure Level).real {unitLevel}
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hle_tail : ∀ j : ℕ, c ≤ tail μ j := by
    intro j
    have hsub : ({unitLevel} : Set Level) ⊆ {r : Level | (2 : ℝ) ^ j * (1 - r.val) ≤ 1} := by
      intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [unitLevel]
    unfold tail Measure.real
    exact ENNReal.toReal_mono (measure_ne_top (μ : Measure Level) _) (measure_mono hsub)
  have hsq_le : ∀ j : ℕ, c ^ 2 ≤ (2 : ℝ) ^ j * (tail μ j) ^ 2 := by
    intro j
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc c ^ 2 = 1 * c ^ 2 := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ j * c ^ 2 := mul_le_mul_of_nonneg_right hpow1 (sq_nonneg c)
      _ ≤ (2 : ℝ) ^ j * (tail μ j) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 (hle_tail j) 2) (by positivity)
  have hc_sq_le0 : c ^ 2 ≤ 0 := ge_of_tendsto' h.1.tendsto_atTop_zero hsq_le
  nlinarith only [hc0, hc_sq_le0, sq_nonneg c]

/-- The unattenuated full-transmission law `single unitLevel` never satisfies `tailTest`. -/
theorem not_tailTest_single_one : ¬ tailTest (single unitLevel) := by
  intro h
  have h0 := tailTest_real_singleton_one_eq_zero h
  have h1 : ((single unitLevel : Law) : Measure Level).real {unitLevel} = 1 := by
    unfold single Measure.real
    simp only [ProbabilityMeasure.coe_mk, Measure.dirac_apply' unitLevel (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton unitLevel), Pi.one_apply, ENNReal.toReal_one]
  linarith only [h0, h1]

/-- Zero repetitions `repetitions ν 0` (`= single unitLevel`) never satisfy `tailTest`. -/
theorem not_tailTest_repetitions_zero (ν : Law) : ¬ tailTest (repetitions ν 0) :=
  not_tailTest_single_one

/-- Exact rational dyadic tail profile `T(j) = 1 / ((j + 1) · 2^j)`. -/
def dyadicTailProfile (j : ℕ) : ℝ :=
  1 / (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j)

/-- Strictly positive telescoping dyadic step weight `w(k) = T(k) - T(k + 1)`. -/
def dyadicStepWeight (k : ℕ) : ℝ :=
  dyadicTailProfile k - dyadicTailProfile (k + 1)

/-- Dyadic transmission level `r_k = 1 - (1 / 2)^{k + 1} ∈ [0, 1]`. -/
def dyadicLevel (k : ℕ) : Level :=
  ⟨1 - (1 / 2 : ℝ) ^ (k + 1),
    by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [h1],
    by
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith only [h0]⟩

private theorem dyadicTailProfile_pos (j : ℕ) : 0 < dyadicTailProfile j := by
  unfold dyadicTailProfile; positivity

private theorem dyadicStepWeight_pos (k : ℕ) : 0 < dyadicStepWeight k := by
  unfold dyadicStepWeight dyadicTailProfile
  have hden_lt : (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) < (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1)) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk1 : (((k + 1 : ℕ) : ℝ)) < (((k + 2 : ℕ) : ℝ)) := by exact_mod_cast Nat.lt_succ_self (k + 1)
    rw [pow_succ]
    nlinarith only [hpow, hk1]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hden_lt)

private theorem tendsto_dyadicTailProfile_zero :
    Tendsto dyadicTailProfile atTop (𝓝 0) := by
  refine squeeze_zero (fun j => (dyadicTailProfile_pos j).le) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  unfold dyadicTailProfile
  rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  nlinarith only [hj1, pow_pos (zero_lt_two : (0 : ℝ) < 2) j]

private theorem hasSum_dyadicStepWeight_shift (m : ℕ) :
    HasSum (fun n : ℕ => dyadicStepWeight (n + m)) (dyadicTailProfile m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (dyadicStepWeight_pos (n + m)).le)]
  have hsum_eq : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, dyadicStepWeight (n + m)) =
        dyadicTailProfile m - dyadicTailProfile (M + m) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      unfold dyadicStepWeight
      rw [show M + m + 1 = M + 1 + m by omega]
      ring
  simp_rw [hsum_eq]
  have hlim : Tendsto (fun M : ℕ => dyadicTailProfile (M + m)) atTop (𝓝 0) :=
    tendsto_dyadicTailProfile_zero.comp (tendsto_add_atTop_nat m)
  simpa only [sub_zero] using (tendsto_const_nhds (x := dyadicTailProfile m)).sub hlim

private def dyadicAtomWeight (θ : ℝ) : ℕ → ℝ
  | 0 => 1 - θ
  | k + 1 => θ * dyadicStepWeight k

private def dyadicAtomLevel : ℕ → Level
  | 0 => vacuum
  | k + 1 => dyadicLevel k

private theorem dyadicAtomWeight_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    0 ≤ dyadicAtomWeight θ n := by
  cases n with
  | zero => dsimp only [dyadicAtomWeight]; linarith only [hθ1]
  | succ k => dsimp only [dyadicAtomWeight]; exact mul_nonneg hθ0.le (dyadicStepWeight_pos k).le

private theorem hasSum_dyadicAtomWeight {θ : ℝ} :
    HasSum (dyadicAtomWeight θ) 1 := by
  have htail : HasSum (fun k : ℕ => dyadicAtomWeight θ (k + 1)) θ := by
    have h0 := (hasSum_dyadicStepWeight_shift 0).mul_left θ
    have ht0 : dyadicTailProfile 0 = 1 := by unfold dyadicTailProfile; norm_num
    rw [ht0, mul_one] at h0
    exact h0.congr_fun fun k => by simp [dyadicAtomWeight]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  have hsub : 1 - dyadicAtomWeight θ 0 = θ := by dsimp only [dyadicAtomWeight]; ring
  rwa [hsub]

/-- **Closed-form dyadic critical-line detector family (`dyadicCriticalMixture`):**
for `0 < θ ≤ 1`, places mass `1 - θ` at `vacuum` (`r = 0`) and mass
`θ · (1 / ((k + 1) 2^k) - 1 / ((k + 2) 2^{k + 1}))` at `1 - 2^{-(k + 1)}`. -/
def dyadicCriticalMixture (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : Law :=
  ⟨Measure.sum (fun n : ℕ => ENNReal.ofReal (dyadicAtomWeight θ n) • Measure.dirac (dyadicAtomLevel n)),
    ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (dyadicAtomWeight_nonneg hθ0 hθ1)
        hasSum_dyadicAtomWeight.summable, hasSum_dyadicAtomWeight.tsum_eq, ENNReal.ofReal_one]⟩⟩

/-- Diffuse, vacuum-free dyadic critical-line detector `dyadicCriticalMixture 1` (`μ({0}) = μ({1}) = 0`). -/
def dyadicCriticalLaw : Law :=
  dyadicCriticalMixture 1 zero_lt_one le_rfl

/-- Exact closed-form tail identity `tail (dyadicCriticalMixture θ) (m + 1) = θ / ((m + 1) · 2^m)`. -/
theorem tail_dyadicCriticalMixture_succ {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) :
    tail (dyadicCriticalMixture θ hθ0 hθ1) (m + 1) = θ * dyadicTailProfile m := by
  let S : Set Level := {r : Level | (2 : ℝ) ^ (m + 1) * (1 - r.val) ≤ 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_const.mul (measurable_const.sub measurable_subtype_coe))
      measurable_const
  have hvac_not : vacuum ∉ S := by
    dsimp only [S, vacuum]
    rw [Set.mem_setOf_eq, sub_zero, mul_one]
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (by omega)
    linarith only [hge2]
  have hlev_iff : ∀ k : ℕ, dyadicLevel k ∈ S ↔ m ≤ k := by
    intro k
    dsimp only [S, dyadicLevel]
    rw [Set.mem_setOf_eq, show 1 - (1 - (1 / 2 : ℝ) ^ (k + 1)) = ((2 : ℝ) ^ (k + 1))⁻¹ by
      rw [one_div, inv_pow]; ring]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact ⟨fun h => Nat.le_of_succ_le_succ ((pow_le_pow_iff_right₀ one_lt_two).mp h),
      fun h => pow_le_pow_right₀ one_le_two (Nat.succ_le_succ h)⟩
  let indTerm : ℕ → ℝ := fun n => if dyadicAtomLevel n ∈ S then dyadicAtomWeight θ n else 0
  have hind_nn : ∀ n : ℕ, 0 ≤ indTerm n := fun n => by
    dsimp only [indTerm]; split_ifs
    · exact dyadicAtomWeight_nonneg hθ0 hθ1 n
    · exact le_rfl
  have hind_sum : Summable indTerm :=
    Summable.of_nonneg_of_le hind_nn (fun n => by
      dsimp only [indTerm]; split_ifs
      · exact le_rfl
      · exact dyadicAtomWeight_nonneg hθ0 hθ1 n) hasSum_dyadicAtomWeight.summable
  have hterm_eq : ∀ n : ℕ,
      (ENNReal.ofReal (dyadicAtomWeight θ n) • Measure.dirac (dyadicAtomLevel n)) S =
        ENNReal.ofReal (indTerm n) := by
    intro n
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS_meas, smul_eq_mul]
    dsimp only [indTerm]
    by_cases hn : dyadicAtomLevel n ∈ S
    · rw [Set.indicator_of_mem hn, Pi.one_apply, mul_one, if_pos hn]
    · rw [Set.indicator_of_notMem hn, mul_zero, if_neg hn, ENNReal.ofReal_zero]
  unfold tail Measure.real dyadicCriticalMixture
  simp only [ProbabilityMeasure.coe_mk]
  rw [Measure.sum_apply _ hS_meas]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg hind_nn hind_sum,
    ENNReal.toReal_ofReal (tsum_nonneg hind_nn)]
  have hsplit := (hind_sum.sum_add_tsum_nat_add (m + 1)).symm
  have hprefix0 : (∑ n ∈ Finset.range (m + 1), indTerm n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn_lt : n < m + 1 := Finset.mem_range.mp hn
    dsimp only [indTerm]
    cases n with
    | zero =>
      dsimp only [dyadicAtomLevel]
      exact if_neg hvac_not
    | succ k =>
      dsimp only [dyadicAtomLevel]
      rw [if_neg]
      intro hmem
      have hmk := (hlev_iff k).mp hmem
      omega
  have htail_eq : ∀ r : ℕ, indTerm (r + (m + 1)) = θ * dyadicStepWeight (r + m) := by
    intro r
    rw [show r + (m + 1) = (r + m) + 1 by omega]
    dsimp only [indTerm, dyadicAtomLevel, dyadicAtomWeight]
    rw [if_pos ((hlev_iff (r + m)).mpr (Nat.le_add_left m r))]
  rw [hsplit, hprefix0, zero_add]
  simp_rw [htail_eq]
  exact ((hasSum_dyadicStepWeight_shift m).mul_left θ).tsum_eq

/-- **Unconditional `tailTest` certification across the entire family `dyadicCriticalMixture θ` (`0 < θ ≤ 1`):**
every `dyadicCriticalMixture θ` has summable weighted squared tails and nonsummable weighted first tails. -/
theorem tailTest_dyadicCriticalMixture {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    tailTest (dyadicCriticalMixture θ hθ0 hθ1) := by
  constructor
  · rw [← summable_nat_add_iff
      (f := fun j : ℕ => (2 : ℝ) ^ j * (tail (dyadicCriticalMixture θ hθ0 hθ1) j) ^ 2) 1]
    have hgeom : Summable (fun m : ℕ => 2 * θ ^ 2 * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * θ ^ 2)
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hgeom
    rw [tail_dyadicCriticalMixture_succ hθ0 hθ1 m]
    unfold dyadicTailProfile
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith only [h1]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc (2 : ℝ) ^ (m + 1) * (θ * (1 / (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m))) ^ 2
        = (2 * θ ^ 2 * (1 / 2 : ℝ) ^ m) / (((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [pow_succ, one_div_pow]; field_simp [hpow_pos.ne']
      _ ≤ 2 * θ ^ 2 * (1 / 2 : ℝ) ^ m :=
          div_le_self (by positivity) hm1
  · intro hsum
    have hshift : Summable
        (fun m : ℕ => (2 : ℝ) ^ (m + 1) * tail (dyadicCriticalMixture θ hθ0 hθ1) (m + 1)) :=
      (summable_nat_add_iff
        (f := fun j : ℕ => (2 : ℝ) ^ j * tail (dyadicCriticalMixture θ hθ0 hθ1) j) 1).mpr hsum
    have hharm_scaled : Summable (fun m : ℕ => (2 * θ) * (1 / ((m : ℝ) + 1))) := by
      refine hshift.congr fun m => ?_
      rw [tail_dyadicCriticalMixture_succ hθ0 hθ1 m]
      unfold dyadicTailProfile
      have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp [hpow_ne]
    have hharm : Summable (fun m : ℕ => (1 : ℝ) / |(m : ℝ) + 1| ^ (1 : ℝ)) := by
      have h1 := hharm_scaled.mul_left ((2 * θ)⁻¹)
      refine h1.congr fun m => ?_
      have h2θ_ne : 2 * θ ≠ 0 := by linarith only [hθ0]
      rw [Real.rpow_one, abs_of_pos (by positivity)]
      field_simp [h2θ_ne]
    have hlt := (Real.summable_one_div_nat_add_rpow 1 (1 : ℝ)).mp hharm
    exact lt_irrefl (1 : ℝ) hlt

/-- **Diffuse critical-line detector properties (`dyadicCriticalLaw_properties`):**
`dyadicCriticalLaw` has zero mass at both `0` and `1`, detects `Re s = 1 / 2` on every input `p ≥ 2`,
loses `detects` under two independent repetitions, and recovers `Re s = 1 / 2` under `adjusted` across
all repetition counts `m ≥ 1`. -/
theorem dyadicCriticalLaw_properties (p : ℕ+) (hp : 2 ≤ p) :
    tailTest dyadicCriticalLaw ∧
    (dyadicCriticalLaw : Measure Level).real {vacuum} = 0 ∧
    (dyadicCriticalLaw : Measure Level).real {unitLevel} = 0 ∧
    (∀ s : ℂ, detects dyadicCriticalLaw s p ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, ¬ detects (repetitions dyadicCriticalLaw 2) s p ∧
      (adjusted (repetitions dyadicCriticalLaw 2) 2 s p ↔ s.re = 1 / 2)) := by
  have htt : tailTest dyadicCriticalLaw := tailTest_dyadicCriticalMixture zero_lt_one le_rfl
  have hvac0 : (dyadicCriticalLaw : Measure Level).real {vacuum} = 0 := by
    unfold dyadicCriticalLaw dyadicCriticalMixture Measure.real
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.sum_apply _ (measurableSet_singleton vacuum)]
    have h0 : ∀ n : ℕ,
        (ENNReal.ofReal (dyadicAtomWeight 1 n) • Measure.dirac (dyadicAtomLevel n)) {vacuum} = 0 := by
      intro n
      cases n with
      | zero =>
        simp [dyadicAtomWeight]
      | succ k =>
        dsimp only [dyadicAtomLevel]
        rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton vacuum)]
        have hne : dyadicLevel k ≠ vacuum := by
          intro he
          have hv := congrArg Subtype.val he
          dsimp only [dyadicLevel, vacuum] at hv
          have hlt1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
            calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := pow_one _
          linarith only [hv, hlt1]
        rw [Set.indicator_of_notMem (by simpa using hne), smul_zero]
    simp_rw [h0]
    simp
  refine ⟨htt, hvac0, tailTest_real_singleton_one_eq_zero htt, ?_, ?_⟩
  · intro s
    simpa only [split_isometric_iff] using (detects_isometry_iff dyadicCriticalLaw p hp).mpr htt s
  · exact two_measurements dyadicCriticalLaw htt p hp

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails

/-! ### Part 2: Repetition Real-Anchor Indistinguishability and Coherent `tailTest` Zero-Blindness -/

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

section TransmissionTailZeroBlindness

open Complex Filter Finset MeasureTheory Set Topology
open scoped BigOperators
open TemperatureMixtures TemperatureMixtures.SpectralEdge TemperatureMixtures.TransmissionTails
open OccupationRefinement.NormalizedTrace
open InverseSpectrum.ShellMixing

/-- **Real-anchor indistinguishability under arbitrary repeated measurements
(`repeated_outputMass_eq_real_anchor_with_witness`):**
for every off-line strip point `s` (`0 < s.re < 1`), every attenuation law `μ : Law`, every repetition
count `m : ℕ`, and every shell `n : ℕ+`, `outputMass (repetitions μ m) s n` coincides identically with
`outputMass (repetitions μ m) (s.re : ℂ) n`, while at the real anchor `(s.re : ℂ)` both
`riemannZeta (s.re : ℂ) ≠ 0` and `HasStrictPrimeGasWitness (s.re : ℂ)` hold unconditionally. -/
theorem repeated_outputMass_eq_real_anchor_with_witness
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (∀ (μ : Law) (m : ℕ) (n : ℕ+),
      outputMass (repetitions μ m) s n = outputMass (repetitions μ m) (s.re : ℂ) n) ∧
    riemannZeta (s.re : ℂ) ≠ 0 ∧
    ∀ {Λ : ℝ}, 0 < Λ →
      HasStrictPrimeGasWitness (s.re : ℂ) (by simpa only [Complex.ofReal_re] using hs0) Λ := by
  have hreal_nz : riemannZeta (s.re : ℂ) ≠ 0 :=
    _root_.RHTower.riemannZeta_real_strip_ne_zero hs0 hs1
  refine ⟨fun μ m n => ?_, hreal_nz, fun {Λ} hΛ =>
    (hasStrictPrimeGasWitness_iff_zeta_ne_zero
      (by simpa only [Complex.ofReal_re] using hs0)
      (by simpa only [Complex.ofReal_re] using hs1) hΛ).mpr hreal_nz⟩
  simp only [outputMass_eq, gain_eq, Complex.ofReal_re]

/-- Paired coherent `μ`-attenuated signed Prime-Gas summand on shell pair `(2k + 1, 2k + 2)`. -/
def attenuatedEtaTerm (μ : Law) (s : ℂ) (k : ℕ) : ℂ :=
  dampedHeat μ s ⟨2 * k + 1, by omega⟩ - dampedHeat μ s ⟨2 * k + 2, by omega⟩

/-- `K`-pair (`2K`-shell) partial sum of the coherent `μ`-attenuated signed Prime-Gas series. -/
def attenuatedEtaPartialSum (μ : Law) (K : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, attenuatedEtaTerm μ s k

/-- Infinite series of the coherent `μ`-attenuated signed Prime-Gas observable. -/
def attenuatedEtaSeries (μ : Law) (s : ℂ) : ℂ :=
  ∑' k : ℕ, attenuatedEtaTerm μ s k

/-- Universal `μ`-uniform, `ζ`-free Abel/chord tail bound for `attenuatedEtaPartialSum`. -/
def attenuatedEtaTailBound (K : ℕ) (s : ℂ) : ℝ :=
  (1 + ‖s‖ / s.re) * occupationWeight (2 * K) ^ s.re

private theorem heat_pnat_eq_occ_cpow (k : ℕ) (s : ℂ) :
    heat s (⟨k + 1, by omega⟩ : ℕ+) = (occupationWeight k : ℂ) ^ s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have harg : (((k : ℝ) + 1 : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hk_pos.le]; exact Real.pi_pos.ne
  rw [heat_eq_cpow, occupationWeight_eq, Complex.ofReal_inv, Complex.inv_cpow _ s harg,
    ← Complex.cpow_neg]
  simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]

private theorem sum_range_attenuatedEtaTerm_shift_le (μ : Law) {s : ℂ} (hs0 : 0 < s.re)
    (K : ℕ) {B : ℝ} (hB0 : 0 ≤ B) (hB_odd : weight μ ⟨2 * K + 1, by omega⟩ ≤ B)
    (hB_even : ∀ m : ℕ, weight μ ⟨2 * (m + K) + 2, by omega⟩ ≤ B) (M : ℕ) :
    (∑ m ∈ Finset.range M, ‖attenuatedEtaTerm μ s (m + K)‖) ≤
      B * (1 + ‖s‖ / s.re) * occupationWeight (2 * K) ^ s.re := by
  have htel : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ‖attenuatedEtaTerm μ s (m + K)‖) ≤
        (weight μ ⟨2 * K + 1, by omega⟩ - weight μ ⟨2 * (M + K) + 1, by omega⟩) *
            occupationWeight (2 * K) ^ s.re +
          B * (‖s‖ / s.re) *
            (occupationWeight (2 * K) ^ s.re - occupationWeight (2 * (M + K)) ^ s.re) := by
    intro M
    induction M with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hstep : ‖attenuatedEtaTerm μ s (r + K)‖ ≤
          (weight μ ⟨2 * (r + K) + 1, by omega⟩ - weight μ ⟨2 * (r + K + 1) + 1, by omega⟩) *
              occupationWeight (2 * K) ^ s.re +
            B * (‖s‖ / s.re) *
              (occupationWeight (2 * (r + K)) ^ s.re - occupationWeight (2 * (r + K + 1)) ^ s.re) := by
        let n₁ : ℕ+ := ⟨2 * (r + K) + 1, by omega⟩
        let n₂ : ℕ+ := ⟨2 * (r + K) + 2, by omega⟩
        let n₃ : ℕ+ := ⟨2 * (r + K + 1) + 1, by omega⟩
        have hw12 : weight μ n₂ ≤ weight μ n₁ := weight_antitone μ (by change 2 * (r + K) + 1 ≤ 2 * (r + K) + 2; omega)
        have hw23 : weight μ n₃ ≤ weight μ n₂ := weight_antitone μ (by change 2 * (r + K) + 2 ≤ 2 * (r + K + 1) + 1; omega)
        have hw2_nn : 0 ≤ weight μ n₂ := (weight_mem μ n₂).1
        have hh1 : heat s n₁ = (occupationWeight (2 * (r + K)) : ℂ) ^ s := heat_pnat_eq_occ_cpow _ s
        have hh2 : heat s n₂ = (occupationWeight (2 * (r + K) + 1) : ℂ) ^ s := heat_pnat_eq_occ_cpow _ s
        have hsplit : attenuatedEtaTerm μ s (r + K) =
            ((weight μ n₁ - weight μ n₂ : ℝ) : ℂ) * (occupationWeight (2 * (r + K)) : ℂ) ^ s +
              (weight μ n₂ : ℂ) *
                ((occupationWeight (2 * (r + K)) : ℂ) ^ s - (occupationWeight (2 * (r + K) + 1) : ℂ) ^ s) := by
          unfold attenuatedEtaTerm dampedHeat; rw [hh1, hh2]; push_cast; ring
        have hn_occ : ‖(occupationWeight (2 * (r + K)) : ℂ) ^ s‖ = occupationWeight (2 * (r + K)) ^ s.re :=
          Complex.norm_cpow_eq_rpow_re_of_pos (occupationWeight_pos _) s
        have hocc_mono : occupationWeight (2 * (r + K)) ^ s.re ≤ occupationWeight (2 * K) ^ s.re :=
          Real.rpow_le_rpow (occupationWeight_pos _).le (occupationWeight_antitone (by omega)) hs0.le
        have hch : ‖(occupationWeight (2 * (r + K)) : ℂ) ^ s -
              (occupationWeight (2 * (r + K) + 1) : ℂ) ^ s‖ ≤
            (‖s‖ / s.re) *
              (occupationWeight (2 * (r + K)) ^ s.re - occupationWeight (2 * (r + K + 1)) ^ s.re) := by
          have h1 := norm_thermal_chord (occupationWeight_pos (2 * (r + K) + 1))
            (occupationWeight_antitone (by omega : 2 * (r + K) ≤ 2 * (r + K) + 1))
            (occupation_in_unit (2 * (r + K))).2 hs0 le_rfl
          have h2 : occupationWeight (2 * (r + K + 1)) ^ s.re ≤
              occupationWeight (2 * (r + K) + 1) ^ s.re :=
            Real.rpow_le_rpow (occupationWeight_pos _).le
              (occupationWeight_antitone (by omega : 2 * (r + K) + 1 ≤ 2 * (r + K + 1))) hs0.le
          exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [h2])
            (div_nonneg (norm_nonneg s) hs0.le))
        have htri := norm_add_le
          (((weight μ n₁ - weight μ n₂ : ℝ) : ℂ) * (occupationWeight (2 * (r + K)) : ℂ) ^ s)
          ((weight μ n₂ : ℂ) *
            ((occupationWeight (2 * (r + K)) : ℂ) ^ s - (occupationWeight (2 * (r + K) + 1) : ℂ) ^ s))
        rw [← hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hw12), Real.norm_of_nonneg hw2_nn, hn_occ] at htri
        have ht1 : (weight μ n₁ - weight μ n₂) * occupationWeight (2 * (r + K)) ^ s.re ≤
            (weight μ n₁ - weight μ n₃) * occupationWeight (2 * K) ^ s.re :=
          mul_le_mul (by linarith only [hw23]) hocc_mono
            (Real.rpow_nonneg (occupationWeight_pos _).le _) (by linarith only [hw12, hw23])
        have ht2 : weight μ n₂ *
              ‖(occupationWeight (2 * (r + K)) : ℂ) ^ s -
                (occupationWeight (2 * (r + K) + 1) : ℂ) ^ s‖ ≤
            B * ((‖s‖ / s.re) *
              (occupationWeight (2 * (r + K)) ^ s.re - occupationWeight (2 * (r + K + 1)) ^ s.re)) :=
          mul_le_mul (hB_even r) hch (norm_nonneg _) hB0
        linarith only [htri, ht1, ht2]
      have hidx : ⟨2 * (r + 1 + K) + 1, by omega⟩ = (⟨2 * (r + K + 1) + 1, by omega⟩ : ℕ+) := by
        ext; dsimp; omega
      have hidx2 : 2 * (r + 1 + K) = 2 * (r + K + 1) := by omega
      rw [hidx, hidx2]
      linarith only [ih, hstep]
  have hb := htel M
  have hw_nn : 0 ≤ weight μ ⟨2 * (M + K) + 1, by omega⟩ := (weight_mem μ _).1
  have hocc_nn : 0 ≤ occupationWeight (2 * K) ^ s.re :=
    Real.rpow_nonneg (occupationWeight_pos _).le _
  have hocc_M_nn : 0 ≤ occupationWeight (2 * (M + K)) ^ s.re :=
    Real.rpow_nonneg (occupationWeight_pos _).le _
  have h1 : (weight μ ⟨2 * K + 1, by omega⟩ - weight μ ⟨2 * (M + K) + 1, by omega⟩) *
        occupationWeight (2 * K) ^ s.re ≤ B * occupationWeight (2 * K) ^ s.re :=
    mul_le_mul_of_nonneg_right (by linarith only [hB_odd, hw_nn]) hocc_nn
  have h2 : B * (‖s‖ / s.re) *
        (occupationWeight (2 * K) ^ s.re - occupationWeight (2 * (M + K)) ^ s.re) ≤
      B * (‖s‖ / s.re) * occupationWeight (2 * K) ^ s.re :=
    mul_le_mul_of_nonneg_left (by linarith only [hocc_M_nn])
      (mul_nonneg hB0 (div_nonneg (norm_nonneg s) hs0.le))
  linarith only [hb, h1, h2]

/-- **Universal right-half-plane summability and `μ`-uniform `ζ`-free tail bound for coherent
`μ`-attenuated signed Prime-Gas series (`norm_attenuatedEta_sub_partialSum_le`):**
for every `μ : Law`, every `K : ℕ`, and every `s : ℂ` with `0 < s.re`, `attenuatedEtaTerm μ s` is
norm-summable and `‖attenuatedEtaSeries μ s - attenuatedEtaPartialSum μ K s‖ ≤ attenuatedEtaTailBound K s`. -/
theorem norm_attenuatedEta_sub_partialSum_le (μ : Law) {s : ℂ} (hs0 : 0 < s.re) (K : ℕ) :
    Summable (fun k : ℕ => ‖attenuatedEtaTerm μ s k‖) ∧
      ‖attenuatedEtaSeries μ s - attenuatedEtaPartialSum μ K s‖ ≤
        attenuatedEtaTailBound K s := by
  have hpart : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ‖attenuatedEtaTerm μ s (m + K)‖) ≤
        1 * (1 + ‖s‖ / s.re) * occupationWeight (2 * K) ^ s.re :=
    sum_range_attenuatedEtaTerm_shift_le μ hs0 K zero_le_one (weight_mem μ _).2
      (fun _ => (weight_mem μ _).2)
  have hsum_shift : Summable (fun m : ℕ => ‖attenuatedEtaTerm μ s (m + K)‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart
  have hsum_norm : Summable (fun k : ℕ => ‖attenuatedEtaTerm μ s k‖) :=
    (summable_nat_add_iff (f := fun k : ℕ => ‖attenuatedEtaTerm μ s k‖) K).mp hsum_shift
  have hsum : Summable (attenuatedEtaTerm μ s) := hsum_norm.of_norm
  refine ⟨hsum_norm, ?_⟩
  have hdiff : attenuatedEtaSeries μ s - attenuatedEtaPartialSum μ K s =
      ∑' m : ℕ, attenuatedEtaTerm μ s (m + K) := by
    unfold attenuatedEtaSeries attenuatedEtaPartialSum
    rw [← hsum.sum_add_tsum_nat_add K, add_sub_cancel_left]
  rw [hdiff]
  have htsum_le : (∑' m : ℕ, ‖attenuatedEtaTerm μ s (m + K)‖) ≤
      1 * (1 + ‖s‖ / s.re) * occupationWeight (2 * K) ^ s.re :=
    le_of_tendsto' hsum_shift.hasSum.tendsto_sum_nat hpart
  exact (norm_tsum_le_tsum_norm hsum_shift).trans
    (htsum_le.trans_eq (by unfold attenuatedEtaTailBound; ring))

/-- At the unattenuated law `single unitLevel` (which fails `tailTest`), `attenuatedEtaSeries` equals
`(1 - 2^{1 - s}) * riemannZeta s` (`s ≠ 1`), so at any `ζ`-zero `ρ` every partial sum is dominated
by `attenuatedEtaTailBound K ρ`, and beating `attenuatedEtaTailBound K s` certifies `riemannZeta s ≠ 0`. -/
theorem single_one_attenuatedEta_selects_zeta_zeros {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (K : ℕ) :
    attenuatedEtaSeries (single unitLevel) s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s ∧
    (riemannZeta s = 0 →
      ‖attenuatedEtaPartialSum (single unitLevel) K s‖ ≤ attenuatedEtaTailBound K s) ∧
    (attenuatedEtaTailBound K s < ‖attenuatedEtaPartialSum (single unitLevel) K s‖ →
      riemannZeta s ≠ 0) := by
  have hw1 : ∀ n : ℕ+, weight (single unitLevel) n = 1 := by
    intro n
    rw [weight, single_moment]
    exact Real.one_rpow _
  have hterm_eq : ∀ k : ℕ, attenuatedEtaTerm (single unitLevel) s k = _root_.RHTower.etaTerm s k := by
    intro k
    unfold attenuatedEtaTerm dampedHeat _root_.RHTower.etaTerm
    rw [hw1, hw1, Complex.ofReal_one, one_mul, one_mul,
      heat_pnat_eq_occ_cpow (2 * k) s, heat_pnat_eq_occ_cpow (2 * k + 1) s]
    have hoc (m : ℕ) : (occupationWeight m : ℂ) ^ s = (((m : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
      have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have ha : (((m : ℝ) + 1 : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne
      rw [occupationWeight_eq, Complex.ofReal_inv, Complex.inv_cpow _ s ha, ← Complex.cpow_neg]
    rw [hoc (2 * k), hoc (2 * k + 1)]
    push_cast; ring_nf
  have hser_eq : attenuatedEtaSeries (single unitLevel) s =
      (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    unfold attenuatedEtaSeries
    rw [tsum_congr hterm_eq, ← _root_.RHTower.etaPair, _root_.RHTower.etaPair_eq s hs0 hs1]
  have htail := (norm_attenuatedEta_sub_partialSum_le (single unitLevel) hs0 K).2
  refine ⟨hser_eq, fun hz => ?_, fun hbeat hz => ?_⟩
  · rw [hser_eq, hz, mul_zero, zero_sub, norm_neg] at htail
    exact htail
  · rw [hser_eq, hz, mul_zero, zero_sub, norm_neg] at htail
    linarith only [htail, hbeat]

private theorem weight_dyadicCriticalMixture_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {n : ℕ+} (hn : 2 ≤ n) :
    weight (dyadicCriticalMixture θ hθ0 hθ1) n ≤ θ := by
  let μ := dyadicCriticalMixture θ hθ0 hθ1
  have hexp_pos : 0 < exponent n :=
    exponent_one ▸ exponent_mono (lt_of_lt_of_le (by decide : (1 : ℕ+) < 2) hn)
  let Spos : Set Level := {r : Level | 0 < r.val}
  have hSpos_meas : MeasurableSet Spos := measurableSet_lt measurable_const measurable_subtype_coe
  have hle_ind : ∀ r : Level, r.val ^ exponent n ≤ Spos.indicator (1 : Level → ℝ) r := by
    intro r
    by_cases hr : r ∈ Spos
    · rw [Set.indicator_of_mem hr, Pi.one_apply]
      exact Real.rpow_le_one r.property.1 r.property.2 hexp_pos.le
    · have hr0 : r.val = 0 := le_antisymm (not_lt.mp hr) r.property.1
      rw [Set.indicator_of_notMem hr, hr0, Real.zero_rpow hexp_pos.ne']
  have hi_ind : Integrable (Spos.indicator (1 : Level → ℝ)) (μ : Measure Level) :=
    (integrable_const 1).indicator hSpos_meas
  have hint_le := integral_mono
    (integrable_cont μ (continuous_power hexp_pos.le)) hi_ind
    (f := fun r : Level => r.val ^ exponent n) (g := Spos.indicator (1 : Level → ℝ)) hle_ind
  rw [integral_indicator_one hSpos_meas] at hint_le
  have hmeas_eq : (μ : Measure Level).real Spos = θ := by
    dsimp only [μ]
    unfold dyadicCriticalMixture Measure.real
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.sum_apply _ hSpos_meas]
    let posTerm : ℕ → ℝ := fun k => if k = 0 then 0 else dyadicAtomWeight θ k
    have hp_nn : ∀ k : ℕ, 0 ≤ posTerm k := fun k => by
      dsimp only [posTerm]; split_ifs
      · exact le_rfl
      · exact dyadicAtomWeight_nonneg hθ0 hθ1 k
    have hp_sum : HasSum posTerm θ := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
      have hd0 : posTerm 0 = 0 := if_pos rfl
      rw [hd0, sub_zero]
      have h0 := (hasSum_dyadicStepWeight_shift 0).mul_left θ
      have ht0 : dyadicTailProfile 0 = 1 := by unfold dyadicTailProfile; norm_num
      rw [ht0, mul_one] at h0
      exact h0.congr_fun fun m => by simp [posTerm, dyadicAtomWeight]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal (dyadicAtomWeight θ k) • Measure.dirac (dyadicAtomLevel k)) Spos =
          ENNReal.ofReal (posTerm k) := by
      intro k
      rw [Measure.smul_apply, Measure.dirac_apply' _ hSpos_meas, smul_eq_mul]
      cases k with
      | zero =>
        have hnot : dyadicAtomLevel 0 ∉ Spos := by
          dsimp only [dyadicAtomLevel, vacuum, Spos]; simp
        rw [Set.indicator_of_notMem hnot, mul_zero]
        simp [posTerm]
      | succ m =>
        have hmem : dyadicAtomLevel (m + 1) ∈ Spos := by
          dsimp only [dyadicAtomLevel, dyadicLevel, Spos]
          rw [Set.mem_setOf_eq]
          have hlt1 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := by
            calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := pow_one _
          linarith only [hlt1]
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        simp [posTerm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp_nn hp_sum.summable, hp_sum.tsum_eq,
      ENNReal.toReal_ofReal hθ0.le]
  exact hint_le.trans_eq hmeas_eq

/-- **Coherent `tailTest` signed-series zero-blindness (`exists_tailTest_law_attenuatedEta_beats_tail_everywhere`):**
at **every** point `s : ℂ` with `0 < s.re` — **including every hypothetical off-line or critical-line
zero `ρ` of `riemannZeta`** — there exist an explicit attenuation law `μ : Law` satisfying `tailTest μ`
(so `μ` detects `Re z = 1 / 2` on one copy and via `adjusted` on all `m ≥ 1` copies) and a prefix
`K : ℕ` (`1 ≤ K`) such that `attenuatedEtaPartialSum μ K s` strictly beats its `ζ`-free tail bound
`attenuatedEtaTailBound K s`. -/
theorem exists_tailTest_law_attenuatedEta_beats_tail_everywhere
    {s : ℂ} (hs0 : 0 < s.re) :
    ∃ (μ : Law) (K : ℕ),
      tailTest μ ∧ 1 ≤ K ∧
      attenuatedEtaTailBound K s < ‖attenuatedEtaPartialSum μ K s‖ := by
  set C_s : ℝ := 1 + ‖s‖ / s.re
  have hCs_ge1 : 1 ≤ C_s := le_add_of_nonneg_right (div_nonneg (norm_nonneg s) hs0.le)
  have hCs_pos : 0 < C_s := lt_of_lt_of_le zero_lt_one hCs_ge1
  set θ : ℝ := 1 / (4 * C_s)
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp only [θ]
    exact div_le_one_of_le₀ (by linarith only [hCs_ge1]) (by positivity)
  let μ : Law := dyadicCriticalMixture θ hθ0 hθ1
  have htt : tailTest μ := tailTest_dyadicCriticalMixture hθ0 hθ1
  -- Lower bound `‖attenuatedEtaSeries μ s‖ ≥ 1 / 2`.
  have hw_one : weight μ 1 = 1 := by
    rw [weight, exponent_one, moment]
    simp only [Real.rpow_zero, integral_const, probReal_univ, one_smul]
  have hhead_lb : 1 - θ ≤ ‖attenuatedEtaTerm μ s 0‖ := by
    unfold attenuatedEtaTerm dampedHeat
    have hh0 : heat s ⟨1, by omega⟩ = 1 := by
      simpa [occupationWeight_eq] using heat_pnat_eq_occ_cpow 0 s
    have hh1 : heat s ⟨2, by omega⟩ = (occupationWeight 1 : ℂ) ^ s := heat_pnat_eq_occ_cpow 1 s
    change 1 - θ ≤ ‖(weight μ 1 : ℂ) * heat s ⟨1, by omega⟩ -
      (weight μ 2 : ℂ) * heat s ⟨2, by omega⟩‖
    rw [hw_one, hh0, hh1, Complex.ofReal_one, one_mul]
    have hw2_le : weight μ 2 ≤ θ := weight_dyadicCriticalMixture_le hθ0 hθ1 le_rfl
    have hw2_nn : 0 ≤ weight μ 2 := (weight_mem μ 2).1
    have hocc1_le1 : occupationWeight 1 ^ s.re ≤ 1 :=
      Real.rpow_le_one (occupationWeight_pos 1).le
        (by rw [occupationWeight_eq]; norm_num) hs0.le
    have hsub_norm : ‖(weight μ 2 : ℂ) * (occupationWeight 1 : ℂ) ^ s‖ ≤ θ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw2_nn,
        Complex.norm_cpow_eq_rpow_re_of_pos (occupationWeight_pos 1)]
      calc weight μ 2 * occupationWeight 1 ^ s.re
          ≤ θ * 1 := mul_le_mul hw2_le hocc1_le1
            (Real.rpow_nonneg (occupationWeight_pos 1).le _) hθ0.le
        _ = θ := mul_one θ
    have hrev := norm_sub_norm_le (1 : ℂ) ((weight μ 2 : ℂ) * (occupationWeight 1 : ℂ) ^ s)
    rw [norm_one] at hrev
    linarith only [hrev, hsub_norm]
  have htail1_part : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ‖attenuatedEtaTerm μ s (m + 1)‖) ≤
        θ * C_s * occupationWeight 2 ^ s.re :=
    sum_range_attenuatedEtaTerm_shift_le μ hs0 1 hθ0.le
      (weight_dyadicCriticalMixture_le hθ0 hθ1 (by decide : (2 : ℕ+) ≤ 3))
      (fun m => weight_dyadicCriticalMixture_le hθ0 hθ1
        (by change 2 ≤ 2 * (m + 1) + 2; omega))
  have hsum_norm := (norm_attenuatedEta_sub_partialSum_le μ hs0 1).1
  have hsum_shift1 : Summable (fun m : ℕ => ‖attenuatedEtaTerm μ s (m + 1)‖) :=
    (summable_nat_add_iff (f := fun k : ℕ => ‖attenuatedEtaTerm μ s k‖) 1).mpr hsum_norm
  have htail1_norm : ‖attenuatedEtaSeries μ s - attenuatedEtaTerm μ s 0‖ ≤ θ * C_s := by
    have hp1 : attenuatedEtaPartialSum μ 1 s = attenuatedEtaTerm μ s 0 := by
      simp [attenuatedEtaPartialSum]
    have hdiff : attenuatedEtaSeries μ s - attenuatedEtaTerm μ s 0 =
        ∑' m : ℕ, attenuatedEtaTerm μ s (m + 1) := by
      rw [← hp1]
      unfold attenuatedEtaSeries attenuatedEtaPartialSum
      rw [← hsum_norm.of_norm.sum_add_tsum_nat_add 1, add_sub_cancel_left]
    rw [hdiff]
    have hts := (norm_tsum_le_tsum_norm hsum_shift1).trans
      (le_of_tendsto' hsum_shift1.hasSum.tendsto_sum_nat htail1_part)
    have hocc2_le1 : occupationWeight 2 ^ s.re ≤ 1 :=
      Real.rpow_le_one (occupationWeight_pos 2).le
        (by rw [occupationWeight_eq]; norm_num) hs0.le
    exact hts.trans (by
      calc θ * C_s * occupationWeight 2 ^ s.re
          ≤ θ * C_s * 1 := mul_le_mul_of_nonneg_left hocc2_le1 (by positivity)
        _ = θ * C_s := mul_one _)
  have hser_half : (1 / 2 : ℝ) ≤ ‖attenuatedEtaSeries μ s‖ := by
    have hθC : θ * C_s = 1 / 4 := by dsimp only [θ]; field_simp [hCs_pos.ne']
    have hθ_le : θ ≤ 1 / 4 := by
      dsimp only [θ]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hCs_ge1])
    have htri : ‖attenuatedEtaTerm μ s 0‖ ≤
        ‖attenuatedEtaSeries μ s‖ + ‖attenuatedEtaSeries μ s - attenuatedEtaTerm μ s 0‖ := by
      have h := norm_sub_le (attenuatedEtaSeries μ s)
        (attenuatedEtaSeries μ s - attenuatedEtaTerm μ s 0)
      simpa only [sub_sub_cancel] using h
    linarith only [hhead_lb, htail1_norm, hθC, hθ_le, htri]
  -- Choose `K ≥ 1` so `attenuatedEtaTailBound K s < 1 / 4`.
  have htend_tail : Tendsto (fun K : ℕ => attenuatedEtaTailBound K s) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ (-s.re))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heven : Tendsto (fun K : ℕ => occupationWeight (2 * K) ^ s.re) atTop (𝓝 0) := by
      refine (hbase.comp (tendsto_id.const_mul_atTop' (by decide : 0 < 2))).congr fun K => ?_
      dsimp only [Function.comp_def, id]
      rw [occupationWeight_eq, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    simpa only [attenuatedEtaTailBound, mul_zero] using heven.const_mul C_s
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend_tail (1 / 4) (by norm_num)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left 1 K₀
  have htail_lt : attenuatedEtaTailBound K s < 1 / 4 := by
    have hd := hK₀ K (le_max_right 1 K₀)
    have htb_nn : 0 ≤ attenuatedEtaTailBound K s := by
      unfold attenuatedEtaTailBound
      exact mul_nonneg hCs_pos.le (Real.rpow_nonneg (occupationWeight_pos _).le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htb_nn] at hd
    exact hd
  have hrem := (norm_attenuatedEta_sub_partialSum_le μ hs0 K).2
  have htri_K : ‖attenuatedEtaSeries μ s‖ ≤
      ‖attenuatedEtaPartialSum μ K s‖ + ‖attenuatedEtaSeries μ s - attenuatedEtaPartialSum μ K s‖ := by
    have h := norm_add_le (attenuatedEtaPartialSum μ K s)
      (attenuatedEtaSeries μ s - attenuatedEtaPartialSum μ K s)
    simpa only [add_sub_cancel] using h
  exact ⟨μ, K, htt, hK1, by linarith only [hser_half, htail_lt, hrem, htri_K]⟩

end TransmissionTailZeroBlindness

/-! ### Part 3: Genuine `ζ`-Selecting Signed Prime-Gas Witnesses Across `Re s < 10007 / 80000 ∨ Re s > 69993 / 80000 ∨ |Im s| ≤ 184` and Narrowed Residual Strip Laws -/

section Sub69993SignedPrimeGasWitnesses

open Complex Finset
open scoped BigOperators ComplexConjugate
open InverseSpectrum.ShellMixing
open CutoffSeparation

/-- **Unconditional four-witness tail-beating construction across `Re s < 10007 / 80000 ∨ Re s > 69993 / 80000 ∨ |Im s| ≤ 184`
(`signed_primeGas_witnesses_beat_tail_sub_69993_and_height184`):**
at every off-line strip point `s` (`0 < s.re < 1`, `s.re ≠ 1 / 2`) in the Stage-3 + height-`184`
region, **all four** `ζ`-selecting signed Prime-Gas witnesses strictly beat their `ζ`-free tails:
1. Direct `3 M₁`-term Euler–Knopp signed partial sum (`M₁ ≥ max 10 ⌈|Im s|⌉₊`),
2. Reflected `3 M₂`-term Euler–Knopp signed partial sum at `1 - conj s` (`M₂ ≥ max 10 ⌈|Im s|⌉₊`),
3. Pole-cancelled divisor-signed partial sum (`∑_{m=1}^M b(m) / m = 0`),
4. Simultaneous UV-capped & cap-free `MissingWave` omission witness (`HasStrictPrimeGasWitness`). -/
theorem signed_primeGas_witnesses_beat_tail_sub_69993_and_height184
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hne_half : s.re ≠ 1 / 2)
    (hreg : s.re < 10007 / 80000 ∨ 69993 / 80000 < s.re ∨ |s.im| ≤ 184) :
    riemannZeta s ≠ 0 ∧
    (∃ M₁ : ℕ, max 10 (Nat.ceil |s.im|) ≤ M₁ ∧
      eulerEtaTailBound (2 * M₁) M₁ s ≤ 3 / (2 : ℝ) ^ (M₁ / 2) ∧
      3 / (2 : ℝ) ^ (M₁ / 2) < ‖eulerEtaPartialSum (2 * M₁) M₁ s‖) ∧
    (∃ M₂ : ℕ, max 10 (Nat.ceil |s.im|) ≤ M₂ ∧
      eulerEtaTailBound (2 * M₂) M₂ (1 - conj s) ≤ 3 / (2 : ℝ) ^ (M₂ / 2) ∧
      3 / (2 : ℝ) ^ (M₂ / 2) < ‖eulerEtaPartialSum (2 * M₂) M₂ (1 - conj s)‖) ∧
    (∃ (M : ℕ) (b : ℕ → ℝ) (N : ℕ),
      (∑ m ∈ Finset.Icc 1 M, b m / (m : ℝ)) = 0 ∧
      divisorPacketL1 M b * (‖s‖ / s.re) * occupationWeight N ^ s.re <
        ‖divisorSignedPartialSum M b N s‖) ∧
    (∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ) := by
  have hζ_s : riemannZeta s ≠ 0 :=
    (hasStrictPrimeGasWitness_and_excess_discharge_sub_69993_and_height184
      hs0 hs1 hne_half hreg).1
  set w : ℂ := 1 - conj s
  have hw_re : w.re = 1 - s.re := by simp [w]
  have hw_im : |w.im| = |s.im| := by
    have h : w.im = s.im := by simp [w]
    rw [h]
  have hw0 : 0 < w.re := by rw [hw_re]; linarith only [hs1]
  have hw1 : w.re < 1 := by rw [hw_re]; linarith only [hs0]
  have hw_ne_half : w.re ≠ 1 / 2 := fun h => hne_half (by rw [hw_re] at h; linarith only [h])
  have hw_reg : w.re < 10007 / 80000 ∨ 69993 / 80000 < w.re ∨ |w.im| ≤ 184 := by
    rcases hreg with hleft | hright | him
    · exact Or.inr (Or.inl (by rw [hw_re]; linarith only [hleft]))
    · exact Or.inl (by rw [hw_re]; linarith only [hright])
    · exact Or.inr (Or.inr (by rwa [hw_im]))
  have hζ_w : riemannZeta w ≠ 0 :=
    (hasStrictPrimeGasWitness_and_excess_discharge_sub_69993_and_height184
      hw0 hw1 hw_ne_half hw_reg).1
  obtain ⟨M₁, hM₁, hbeat₁⟩ :=
    (exists_linear_eulerEtaPartialSum_beats_tail_iff_zeta_ne_zero hs0 hs1).1.mpr hζ_s
  have him₁ : |s.im| ≤ (M₁ : ℝ) :=
    (Nat.le_ceil |s.im|).trans (by exact_mod_cast (le_max_right 10 _).trans hM₁)
  have hexp₁ := eulerEtaTailBound_two_mul_le_three_div_two_pow_half hs0 hs1.le
    ((le_max_left 10 _).trans hM₁) him₁
  obtain ⟨M₂, hM₂, hbeat₂⟩ :=
    (exists_linear_eulerEtaPartialSum_beats_tail_iff_zeta_ne_zero hw0 hw1).1.mpr hζ_w
  rw [hw_im] at hM₂
  have him₂ : |w.im| ≤ (M₂ : ℝ) := by
    rw [hw_im]
    exact (Nat.le_ceil |s.im|).trans (by exact_mod_cast (le_max_right 10 _).trans hM₂)
  have hexp₂ := eulerEtaTailBound_two_mul_le_three_div_two_pow_half hw0 hw1.le
    ((le_max_left 10 _).trans hM₂) him₂
  have hdiv := (exists_divisorSignedPartialSum_beats_tail_iff_zeta_ne_zero hs0 hs1).mpr hζ_s
  exact ⟨hζ_s, ⟨M₁, hM₁, hexp₁, hbeat₁⟩, ⟨M₂, hM₂, hexp₂, hbeat₂⟩, hdiv,
    fun {_Λ} hΛ => (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mpr hζ_s⟩

/-- **Zero-exception signed-witness coverage across the newly conquered Stage-3 strip bands
`[20013 / 160000, 10007 / 80000) × {|Im s| > 184}` and `(69993 / 80000, 139987 / 160000] × {|Im s| > 184}`.** -/
theorem conquered_stage3_strip_band_all_witnesses_beat_tail
    {s : ℂ}
    (hband : (20013 / 160000 ≤ s.re ∧ s.re < 10007 / 80000) ∨
      (69993 / 80000 < s.re ∧ s.re ≤ 139987 / 160000))
    (_him : 184 < |s.im|) :
    ∃ hs0 : 0 < s.re,
      (∃ M : ℕ, Nat.ceil |s.im| ≤ M ∧
        eulerEtaTailBound (2 * M) M s ≤ 3 / (2 : ℝ) ^ (M / 2) ∧
        3 / (2 : ℝ) ^ (M / 2) < ‖eulerEtaPartialSum (2 * M) M s‖) ∧
      (∃ (M : ℕ) (b : ℕ → ℝ) (N : ℕ),
        (∑ m ∈ Finset.Icc 1 M, b m / (m : ℝ)) = 0 ∧
        divisorPacketL1 M b * (‖s‖ / s.re) * occupationWeight N ^ s.re <
          ‖divisorSignedPartialSum M b N s‖) ∧
      (∀ {Λ : ℝ}, 0 < Λ → HasStrictPrimeGasWitness s hs0 Λ) := by
  have hs0 : 0 < s.re := by rcases hband with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [h1]
  have hs1 : s.re < 1 := by rcases hband with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith only [h2]
  have hne_half : s.re ≠ 1 / 2 := by
    rcases hband with ⟨_, h2⟩ | ⟨h1, _⟩
    · intro he; linarith only [he, h2]
    · intro he; linarith only [he, h1]
  have hreg : s.re < 10007 / 80000 ∨ 69993 / 80000 < s.re ∨ |s.im| ≤ 184 := by
    rcases hband with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h1)
  obtain ⟨_, ⟨M₁, hM₁, hexp₁, hbeat₁⟩, _, hdiv, hwit⟩ :=
    signed_primeGas_witnesses_beat_tail_sub_69993_and_height184 hs0 hs1 hne_half hreg
  exact ⟨hs0, ⟨M₁, (le_max_right 10 _).trans hM₁, hexp₁, hbeat₁⟩, hdiv, hwit⟩

/-- **Narrowed four-way `RiemannHypothesis` equivalence on `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`
(`rh_iff_sub_69993_all_signed_primeGas_witnesses_above_184`):**
tightens the Route PGS signed-witness `RiemannHypothesis` equivalences from `3001 / 24000`
(`20006.67 / 160000`) and `20013 / 160000` to `10007 / 80000` (`= 20014 / 160000`). -/
theorem rh_iff_sub_69993_all_signed_primeGas_witnesses_above_184 {Λ : ℝ} (hΛ : 0 < Λ) :
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ M : ℕ, Nat.ceil |s.im| ≤ M ∧
          3 / (2 : ℝ) ^ (M / 2) < ‖eulerEtaPartialSum (2 * M) M s‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ M : ℕ, Nat.ceil |s.im| ≤ M ∧
          eulerEtaTailBound (2 * M) M s < ‖eulerEtaPartialSum (2 * M) M s‖) ∧
    (RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ∃ (M : ℕ) (b : ℕ → ℝ) (N : ℕ),
          (∑ m ∈ Finset.Icc 1 M, b m / (m : ℝ)) = 0 ∧
          divisorPacketL1 M b * (‖s‖ / s.re) * occupationWeight N ^ s.re <
            ‖divisorSignedPartialSum M b N s‖) ∧
    (RiemannHypothesis ↔
      ∀ (s : ℂ) (hlo : (10007 / 80000 : ℝ) ≤ s.re), s.re < 1 / 2 → 184 < |s.im| →
        HasStrictPrimeGasWitness s (by linarith only [hlo]) Λ) := by
  have heul1 := rh_iff_linear_euler_signedPartialSum_above_oneHundredEightyFour.1
  have heul2 := rh_iff_linear_euler_signedPartialSum_above_oneHundredEightyFour.2
  have hdiv0 := (rh_iff_exists_divisorSigned_partialSum_above_oneHundredEightyFour hΛ).2.1
  have hgap : ∀ {s : ℂ}, 3001 / 24000 ≤ s.re → s.re < 10007 / 80000 → 184 < |s.im| →
      riemannZeta s ≠ 0 := fun hlo hlt _ =>
    GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_re_lt_10007_div_80000
      (by linarith only [hlo]) hlt
  refine ⟨⟨fun hRH s hlo hhi him => heul1.mp hRH s (by linarith only [hlo]) hhi him, fun hsub => ?_⟩,
    ⟨fun hRH s hlo hhi him => heul2.mp hRH s (by linarith only [hlo]) hhi him, fun hsub => ?_⟩,
    ⟨fun hRH s hlo hhi him => hdiv0.mp hRH s (by linarith only [hlo]) hhi him, fun hsub => ?_⟩,
    ⟨fun hRH s hlo hhi him => ?_, fun hsub => ?_⟩⟩
  · refine heul1.mpr fun s hlo hhi him => ?_
    by_cases hge : 10007 / 80000 ≤ s.re
    · exact hsub s hge hhi him
    · obtain ⟨M, hM, hbeat⟩ :=
        (exists_linear_eulerEtaPartialSum_beats_tail_iff_zeta_ne_zero
          (by linarith only [hlo]) (by linarith only [hhi])).1.mpr (hgap hlo (not_le.mp hge) him)
      exact ⟨M, (le_max_right 10 _).trans hM, hbeat⟩
  · refine heul2.mpr fun s hlo hhi him => ?_
    by_cases hge : 10007 / 80000 ≤ s.re
    · exact hsub s hge hhi him
    · obtain ⟨M, hM, hbeat⟩ :=
        (exists_linear_eulerEtaPartialSum_beats_tail_iff_zeta_ne_zero
          (by linarith only [hlo]) (by linarith only [hhi])).2.mpr (hgap hlo (not_le.mp hge) him)
      exact ⟨M, (le_max_right 1 _).trans hM, hbeat⟩
  · refine hdiv0.mpr fun s hlo hhi him => ?_
    by_cases hge : 10007 / 80000 ≤ s.re
    · exact hsub s hge hhi him
    · exact (exists_divisorSignedPartialSum_beats_tail_iff_zeta_ne_zero
        (by linarith only [hlo]) (by linarith only [hhi])).mpr (hgap hlo (not_le.mp hge) him)
  · have hdiv_s := hdiv0.mp hRH s (by linarith only [hlo]) hhi him
    have hζ := (exists_divisorSignedPartialSum_beats_tail_iff_zeta_ne_zero
      (by linarith only [hlo]) (by linarith only [hhi])).mp hdiv_s
    exact (hasStrictPrimeGasWitness_iff_zeta_ne_zero
      (by linarith only [hlo]) (by linarith only [hhi]) hΛ).mpr hζ
  · refine hdiv0.mpr fun s hlo hhi him => ?_
    by_cases hge : 10007 / 80000 ≤ s.re
    · have hw := hsub s hge hhi him
      have hζ := (hasStrictPrimeGasWitness_iff_zeta_ne_zero
        (by linarith only [hge]) (by linarith only [hhi]) hΛ).mp hw
      exact (exists_divisorSignedPartialSum_beats_tail_iff_zeta_ne_zero
        (by linarith only [hlo]) (by linarith only [hhi])).mpr hζ
    · exact (exists_divisorSignedPartialSum_beats_tail_iff_zeta_ne_zero
        (by linarith only [hlo]) (by linarith only [hhi])).mpr (hgap hlo (not_le.mp hge) him)

/-- **Unconditional window pigeonhole witness production and sharpened `69993 / 320000` two-step
dyadic parity-pole law on the narrowed residual strip (`pigeonhole_and_dyadic_parity_on_sub_69993_strip`):**
1. In every ordinate window `[τ - h, τ + h]`, every finite probe set
   `S ⊆ {10007 / 80000 ≤ Re s < 1 / 2 ∧ |Im s - τ| ≤ h}` of cardinality exceeding
   `4 (1 + h^2) (xiLineTwoLogDerivConstant + log(|τ| + 4))` contains at least one point `s ∈ S`
   carrying both `HasStrictPrimeGasWitness` and a tail-beating Euler–Knopp partial sum.
2. Across `69993 / 320000 < Re s < 1 / 2` (`< 20999 / 96000`) with `Im s ≠ 0`, `riemannZeta (4 * s) ≠ 0`
   holds unconditionally, characterizing witness failure via two-step `parityPartition` poles. -/
theorem pigeonhole_and_dyadic_parity_on_sub_69993_strip {Λ : ℝ} (hΛ : 0 < Λ) :
    (∀ {h τ : ℝ} {S : Finset ℂ}
      (hS : ∀ s ∈ S, 10007 / 80000 ≤ s.re ∧ s.re < 1 / 2 ∧ |s.im - τ| ≤ h),
      4 * (1 + h ^ 2) * (_root_.RHTower.xiLineTwoLogDerivConstant + Real.log (|τ| + 4)) <
        (S.card : ℝ) →
      ∃ s : ℂ, ∃ hs : s ∈ S,
        HasStrictPrimeGasWitness s (by linarith only [(hS s hs).1]) Λ ∧
        ∃ M : ℕ, max 10 (Nat.ceil |s.im|) ≤ M ∧
          eulerEtaTailBound (2 * M) M s ≤ 3 / (2 : ℝ) ^ (M / 2) ∧
          3 / (2 : ℝ) ^ (M / 2) < ‖eulerEtaPartialSum (2 * M) M s‖) ∧
    (∀ (s : ℂ) (hlo : (69993 / 320000 : ℝ) < s.re), s.re < 1 / 2 → s.im ≠ 0 →
      riemannZeta (4 * s) ≠ 0 ∧
        (¬ HasStrictPrimeGasWitness s (by linarith only [hlo]) Λ ↔
          meromorphicOrderAt parityPartition s +
            meromorphicOrderAt parityPartition (2 * s) < 0)) := by
  constructor
  · intro h τ S hS hcard
    obtain ⟨s, hs, hwit⟩ := pigeonhole_strict_witness_on_remaining_strip hΛ
      (fun z hz => ⟨by linarith only [(hS z hz).1], (hS z hz).2.1, (hS z hz).2.2⟩) hcard
    have hs0 : 0 < s.re := by linarith only [(hS s hs).1]
    have hs1 : s.re < 1 := by linarith only [(hS s hs).2.1]
    have hζ : riemannZeta s ≠ 0 :=
      (hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ).mp hwit
    obtain ⟨M, hM, hbeat⟩ :=
      (exists_linear_eulerEtaPartialSum_beats_tail_iff_zeta_ne_zero hs0 hs1).1.mpr hζ
    have him : |s.im| ≤ (M : ℝ) :=
      (Nat.le_ceil |s.im|).trans (by exact_mod_cast (le_max_right 10 _).trans hM)
    have hexp := eulerEtaTailBound_two_mul_le_three_div_two_pow_half hs0 hs1.le
      ((le_max_left 10 _).trans hM) him
    exact ⟨s, hs, hwit, ⟨M, hM, hexp, hbeat⟩⟩
  · intro s hlo hhi him
    have hs0 : 0 < s.re := by linarith only [hlo]
    have hs1 : s.re < 1 := by linarith only [hhi]
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; exact lt_irrefl 1 hs1
    have h4re : (69993 / 80000 : ℝ) < (4 * s).re := by
      have hre4 : (4 * s).re = 4 * s.re := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith only [hre4, hlo]
    have h4nz : riemannZeta (4 * s) ≠ 0 :=
      GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re h4re
    have h4_ne1 : 4 * s ≠ 1 := fun h => by
      have him4 := congrArg Complex.im h
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.one_im] at him4
      exact (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) him) him4
    have hord4 : meromorphicOrderAt riemannZeta (4 * s) = 0 :=
      ZeroForcingCalculus.meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        (HTGeometry.analyticAt_riemannZeta h4_ne1) h4nz
    have hdyad := parityPartition_dyadic_orders s 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      show ((2 : ℂ) ^ 2 * s) = 4 * s by ring, hord4, zero_sub] at hdyad
    refine ⟨h4nz, ?_⟩
    rw [hasStrictPrimeGasWitness_iff_zeta_ne_zero hs0 hs1 hΛ, not_not, hdyad]
    constructor
    · intro hzs
      have hpos := ZeroForcingCalculus.meromorphicOrderAt_pos_of_analyticAt_eq_zero
        (HTGeometry.analyticAt_riemannZeta hs_ne1) hzs
      lift meromorphicOrderAt riemannZeta s to ℤ using
        ZeroForcingCalculus.meromorphicOrderAt_riemannZeta_ne_top s with m hm
      have hm_pos : (0 : ℤ) < m := by exact_mod_cast hpos
      exact (WithTop.LinearOrderedAddCommGroup.coe_neg m).symm ▸
        WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr hm_pos)
    · intro hneg
      by_contra hnz
      have ho0 := ZeroForcingCalculus.meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        (HTGeometry.analyticAt_riemannZeta hs_ne1) hnz
      rw [ho0, neg_zero] at hneg
      exact lt_irrefl 0 hneg

end Sub69993SignedPrimeGasWitnesses

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.tailTest_real_singleton_one_eq_zero
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.not_tailTest_single_one
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.tailTest_dyadicCriticalMixture
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.TransmissionTails.dyadicCriticalLaw_properties
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.repeated_outputMass_eq_real_anchor_with_witness
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.norm_attenuatedEta_sub_partialSum_le
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.single_one_attenuatedEta_selects_zeta_zeros
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.exists_tailTest_law_attenuatedEta_beats_tail_everywhere
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.signed_primeGas_witnesses_beat_tail_sub_69993_and_height184
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.conquered_stage3_strip_band_all_witnesses_beat_tail
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.rh_iff_sub_69993_all_signed_primeGas_witnesses_above_184
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.pigeonhole_and_dyadic_parity_on_sub_69993_strip

end
