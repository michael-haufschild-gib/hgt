import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.AllOrderSmoothedHeathBrownAndSubWavepacketDispersion
import GaloisForLFunctions.RHTower.Sieve.GuthMaynardTheoremOneOne
import GaloisForLFunctions.RHTower.ZetaZeroDensityGuthMaynardClassCount

/-!
# Multiplicative Guth–Maynard Smoothed Dyadic Sparse Resonance, Uniform `θ < 3 / 8` Sub-Wavepacket Dispersion, and Scale-Invariant Zero-Capacity Duality

This module resolves both open questions exposed by
`AllOrderSmoothedHeathBrownAndSubWavepacketDispersion`:

1. **Dyadic power-raising simplex dominance, exact Guth–Maynard / `L²` crossover
   `gmMultExponent α`, and global `3 / 8` sub-wavepacket threshold
   (`dyadicPowerRaising_guthMaynard_crossover_dominance`,
   `guthMaynard_subWavepacket_threshold_ge_three_eighths`)**:
   - Raising any sub-bandwidth grouped bin of normalized weight `u ∈ (0, 1 + η]` to a bounded
     dyadic power `g = 2^r ≤ max(1, 2 / u)` places `g u` inside the optimal `L²` or Guth–Maynard
     crossover window, upgrading the sparse-resonance exponent from a non-vanishing fraction of `θ`
     to the bilinear multiplicative laws `l2MultExponent α · θ = (4α / (1 + 2α)) θ` (`ζ`-free `L²`)
     and `gmMultExponent α · θ` (`(5 / 2) α θ` on `0 < α ≤ 1 / 5`,
     `((10α - 1) / (1 + 5α)) θ` on `1 / 5 < α < 1 / 4`, and `(4α / (1 + 2α)) θ` on
     `1 / 4 ≤ α < 1 / 2`).
   - Across **all** `0 < α < 1 / 2`, `α / gmMultExponent α ≥ 3 / 8` (and `= 2 / 5` on
     `0 < α ≤ 1 / 5`).

2. **Unconditional multiplicative smoothed dyadic sparse resonance and uniform `0 < θ < 3 / 8`
   sub-wavepacket vanishing (`tendsto_zero_smoothedDyadic_largeValues_multiplicative_L2`,
   `tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard`,
   `tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_below_three_eighths`)**:
   - Coupling all-order smoothed Heath–Brown stationary-phase annihilation at arbitrarily small
     collar exponent `δ > 0` with bounded dyadic power-raising and
     `_root_.RHTower.GuthMaynard.guthMaynardLargeValuesBound_holds.card_le_of_dyadic_range`
     proves `(S(X).card : ℝ) / X^{gmMultExponent α · θ + ε} → 0` for all `0 < α < 1 / 2`,
     `0 < θ ≤ 1`, and `ε > 0` (together with a purely `ζ`-free `L²` companion at
     `l2MultExponent α · θ + ε`), and breaks the `c_K X^α` bilinear wavepacket barrier
     (`(S(X).card : ℝ) / X^α → 0`) **uniformly across all `0 < θ < 3 / 8` and `0 < α < 1 / 2`**.

3. **Scale-invariant zero-capacity cancellation and low-frequency Mellin collar constancy
   (`scaleInvariant_multiplicative_sparseResonance_floor`,
   `smoothPartKernel_mellin_collar_constancy_and_pos`)**:
   - Keeping a fixed ordinate height `T ≥ 1` inside the high-frequency horizon `T ≤ X^θ` forces
     `X ≥ T^{1 / θ}`, where `(T^{1 / θ})^{E · θ} = T^E` cancels `θ` identically (`X^{E · θ} ≥ T^E > 1`
     for `T > 1`, `E > 0`); conversely, letting `X → ∞` at fixed ordinate `ω` drives `ω` into the
     low-frequency collar, where the normalized single-factor Mellin transform of
     `smoothPartKernel` is strictly `(M, X)`-independent and strictly positive around `ω = 0`.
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

/-! ### Part 1: Multiplicative `L²` and Guth–Maynard Exponent Laws and Dyadic Power-Raising Dominance -/

/-- Pure `L²` Montgomery–Vaughan multiplicative sparse-resonance exponent factor
`ℰ_{L²}(α) = 4α / (1 + 2α)`. -/
def l2MultExponent (α : ℝ) : ℝ :=
  4 * α / (1 + 2 * α)

/-- Hybrid Guth–Maynard / `L²` multiplicative sparse-resonance exponent factor `ℰ_GM(α)`:
`(5 / 2) α` on `α ≤ 1 / 5`, `(10α - 1) / (1 + 5α)` on `1 / 5 < α < 1 / 4`, and
`4α / (1 + 2α)` on `1 / 4 ≤ α`. -/
def gmMultExponent (α : ℝ) : ℝ :=
  if α ≤ 1 / 5 then (5 / 2 : ℝ) * α
  else if α < 1 / 4 then (10 * α - 1) / (1 + 5 * α)
  else 4 * α / (1 + 2 * α)

/-- For any target threshold `λ_star ∈ (1 / 2, 1)`, slack `η ≥ 0`, and normalized bin weight
`u ∈ (0, 1 + η]`, some dyadic power `g = 2^r ≥ 1` bounded by `max 1 (2 / u)` places `g u` in
`[λ_star, 2 λ_star + η]`. -/
private lemma exists_dyadic_pow_in_window
    {λ_star η u : ℝ} (hλ_lo : 1 / 2 < λ_star) (hλ_hi : λ_star < 1)
    (hη0 : 0 ≤ η) (hu_pos : 0 < u) (hu_hi : u ≤ 1 + η) :
    ∃ r : ℕ,
      (((2 ^ r : ℕ) : ℝ) ≤ max 1 (2 / u)) ∧
      λ_star ≤ ((2 ^ r : ℕ) : ℝ) * u ∧
      ((2 ^ r : ℕ) : ℝ) * u ≤ 2 * λ_star + η := by
  by_cases hge : λ_star ≤ u
  · refine ⟨0, ?_, ?_, ?_⟩
    · simp only [pow_zero, Nat.cast_one]
      exact le_max_left 1 (2 / u)
    · simpa using hge
    · simp only [pow_zero, Nat.cast_one, one_mul]
      linarith
  · have hlt : u < λ_star := not_le.mp hge
    have hex : ∃ n : ℕ, λ_star ≤ ((2 ^ n : ℕ) : ℝ) * u := by
      let N : ℕ := ⌈λ_star / u⌉₊
      refine ⟨N, ?_⟩
      have h1 : λ_star / u ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_of_lt Nat.lt_two_pow_self)
      exact (div_le_iff₀ hu_pos).mp (h1.trans h2)
    classical
    let r : ℕ := Nat.find hex
    have hr_spec : λ_star ≤ ((2 ^ r : ℕ) : ℝ) * u := Nat.find_spec hex
    have hr_ne0 : r ≠ 0 := by
      intro h0
      have hs := hr_spec
      rw [h0] at hs
      simp only [pow_zero, Nat.cast_one, one_mul] at hs
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne0
    have hk_lt : ((2 ^ k : ℕ) : ℝ) * u < λ_star := by
      have hmin := Nat.find_min hex (show k < r by omega)
      exact not_le.mp hmin
    have h2k_eq : ((2 ^ (k + 1) : ℕ) : ℝ) * u = 2 * (((2 ^ k : ℕ) : ℝ) * u) := by
      rw [pow_succ']; push_cast; ring
    refine ⟨k + 1, ?_, ?_, ?_⟩
    · have hgu_lt2 : ((2 ^ (k + 1) : ℕ) : ℝ) * u < 2 := by linarith
      have hdiv : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 / u :=
        (le_div_iff₀ hu_pos).mpr hgu_lt2.le
      exact hdiv.trans (le_max_right 1 (2 / u))
    · rwa [← hk]
    · linarith

/-- Monotonicity and global `4`-Lipschitz continuity of `l2MultExponent` on `[0, ∞)`. -/
lemma l2MultExponent_mono_lipschitz {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) :
    l2MultExponent α ≤ l2MultExponent β ∧
    l2MultExponent β ≤ l2MultExponent α + 4 * (β - α) := by
  have h1α : 1 ≤ 1 + 2 * α := by linarith
  have h1β : 1 ≤ 1 + 2 * β := by linarith
  have hden : 1 ≤ (1 + 2 * β) * (1 + 2 * α) := one_le_mul_of_one_le_of_one_le h1β h1α
  have hdiff :
      l2MultExponent β - l2MultExponent α =
        4 * (β - α) / ((1 + 2 * β) * (1 + 2 * α)) := by
    unfold l2MultExponent
    field_simp [show (1 + 2 * β) ≠ 0 by linarith, show (1 + 2 * α) ≠ 0 by linarith] <;> ring
  have hnn : 0 ≤ l2MultExponent β - l2MultExponent α := by
    rw [hdiff]; exact div_nonneg (by linarith) (by positivity)
  have hup : l2MultExponent β - l2MultExponent α ≤ 4 * (β - α) := by
    rw [hdiff]; exact div_le_self (by linarith) hden
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity and global `4`-Lipschitz continuity of `gmMultExponent` on `[0, ∞)`. -/
lemma gmMultExponent_mono_lipschitz {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) :
    gmMultExponent α ≤ gmMultExponent β ∧
    gmMultExponent β ≤ gmMultExponent α + 4 * (β - α) := by
  have hseg1 : ∀ {x y : ℝ}, x ≤ y →
      (5 / 2 : ℝ) * x ≤ (5 / 2 : ℝ) * y ∧
      (5 / 2 : ℝ) * y ≤ (5 / 2 : ℝ) * x + 4 * (y - x) := fun hxy =>
    ⟨by linarith, by linarith⟩
  have hseg2 : ∀ {x y : ℝ}, 1 / 5 ≤ x → x ≤ y →
      (10 * x - 1) / (1 + 5 * x) ≤ (10 * y - 1) / (1 + 5 * y) ∧
      (10 * y - 1) / (1 + 5 * y) ≤ (10 * x - 1) / (1 + 5 * x) + 4 * (y - x) := by
    intro x y hx15 hxy
    have hx_den : 2 ≤ 1 + 5 * x := by linarith
    have hy_den : 2 ≤ 1 + 5 * y := by linarith
    have hprod_ge4 : 4 ≤ (1 + 5 * y) * (1 + 5 * x) := by nlinarith only [hx_den, hy_den]
    have hdiff :
        (10 * y - 1) / (1 + 5 * y) - (10 * x - 1) / (1 + 5 * x) =
          15 * (y - x) / ((1 + 5 * y) * (1 + 5 * x)) := by
      field_simp [show (1 + 5 * y) ≠ 0 by linarith, show (1 + 5 * x) ≠ 0 by linarith] <;> ring
    have hnn : 0 ≤ 15 * (y - x) / ((1 + 5 * y) * (1 + 5 * x)) :=
      div_nonneg (by linarith) (by linarith)
    have hup : 15 * (y - x) / ((1 + 5 * y) * (1 + 5 * x)) ≤ 4 * (y - x) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hxy, hprod_ge4]
    exact ⟨by linarith [hdiff, hnn], by linarith [hdiff, hup]⟩
  have hknot15_1 : (5 / 2 : ℝ) * (1 / 5 : ℝ) = 1 / 2 := by norm_num
  have hknot15_2 : (10 * (1 / 5 : ℝ) - 1) / (1 + 5 * (1 / 5 : ℝ)) = 1 / 2 := by norm_num
  have hknot14_2 : (10 * (1 / 4 : ℝ) - 1) / (1 + 5 * (1 / 4 : ℝ)) = 2 / 3 := by norm_num
  have hknot14_3 : l2MultExponent (1 / 4 : ℝ) = 2 / 3 := by unfold l2MultExponent; norm_num
  by_cases hα15 : α ≤ 1 / 5
  · have hgm_α : gmMultExponent α = (5 / 2 : ℝ) * α := by unfold gmMultExponent; rw [if_pos hα15]
    by_cases hβ15 : β ≤ 1 / 5
    · have hgm_β : gmMultExponent β = (5 / 2 : ℝ) * β := by unfold gmMultExponent; rw [if_pos hβ15]
      rw [hgm_α, hgm_β]; exact hseg1 hαβ
    · have h15_lt_β : 1 / 5 < β := not_le.mp hβ15
      by_cases hβ14 : β < 1 / 4
      · have hgm_β : gmMultExponent β = (10 * β - 1) / (1 + 5 * β) := by
          unfold gmMultExponent; rw [if_neg hβ15, if_pos hβ14]
        rw [hgm_α, hgm_β]
        obtain ⟨ha1, ha2⟩ := hseg1 hα15
        obtain ⟨hb1, hb2⟩ := hseg2 le_rfl h15_lt_β.le
        exact ⟨by linarith, by linarith⟩
      · have h14_le_β : 1 / 4 ≤ β := not_lt.mp hβ14
        have hgm_β : gmMultExponent β = l2MultExponent β := by
          unfold gmMultExponent l2MultExponent; rw [if_neg hβ15, if_neg hβ14]
        rw [hgm_α, hgm_β]
        obtain ⟨ha1, ha2⟩ := hseg1 hα15
        obtain ⟨hb1, hb2⟩ := hseg2 (by norm_num) (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)
        obtain ⟨hc1, hc2⟩ := l2MultExponent_mono_lipschitz (by norm_num : (0 : ℝ) ≤ 1 / 4) h14_le_β
        exact ⟨by linarith, by linarith⟩
  · have h15_lt_α : 1 / 5 < α := not_le.mp hα15
    by_cases hα14 : α < 1 / 4
    · have hgm_α : gmMultExponent α = (10 * α - 1) / (1 + 5 * α) := by
        unfold gmMultExponent; rw [if_neg hα15, if_pos hα14]
      have hβ_not15 : ¬ (β ≤ 1 / 5) := by linarith
      by_cases hβ14 : β < 1 / 4
      · have hgm_β : gmMultExponent β = (10 * β - 1) / (1 + 5 * β) := by
          unfold gmMultExponent; rw [if_neg hβ_not15, if_pos hβ14]
        rw [hgm_α, hgm_β]; exact hseg2 h15_lt_α.le hαβ
      · have h14_le_β : 1 / 4 ≤ β := not_lt.mp hβ14
        have hgm_β : gmMultExponent β = l2MultExponent β := by
          unfold gmMultExponent l2MultExponent; rw [if_neg hβ_not15, if_neg hβ14]
        rw [hgm_α, hgm_β]
        obtain ⟨ha1, ha2⟩ := hseg2 h15_lt_α.le hα14.le
        obtain ⟨hb1, hb2⟩ := l2MultExponent_mono_lipschitz (by norm_num : (0 : ℝ) ≤ 1 / 4) h14_le_β
        exact ⟨by linarith, by linarith⟩
    · have h14_le_α : 1 / 4 ≤ α := not_lt.mp hα14
      have hβ_not15 : ¬ (β ≤ 1 / 5) := by linarith
      have hβ_not14 : ¬ (β < 1 / 4) := by linarith
      have hgm_α : gmMultExponent α = l2MultExponent α := by
        unfold gmMultExponent l2MultExponent; rw [if_neg hα15, if_neg hα14]
      have hgm_β : gmMultExponent β = l2MultExponent β := by
        unfold gmMultExponent l2MultExponent; rw [if_neg hβ_not15, if_neg hβ_not14]
      rw [hgm_α, hgm_β]
      exact l2MultExponent_mono_lipschitz hα0 hαβ

/-- **Theorem 1a (Dyadic Power-Raising Simplex Dominance and Exact Guth–Maynard / `L²` Crossover):**
for every `0 < α < 1 / 2`:
1. `0 < gmMultExponent α ≤ l2MultExponent α < 1`, with strict improvement
   `gmMultExponent α < l2MultExponent α` across the entire sub-quarter strip `0 < α < 1 / 4` and
   linear envelopes `gmMultExponent α ≤ (5 / 2) α` on `0 < α ≤ 1 / 5` and `l2MultExponent α ≤ 4 α`.
2. For every `η ≥ 0` and every `u ∈ (0, 1 + η]`, bounded dyadic powers `g = 2^r ≤ max(1, 2 / u)`
   respectively dominate the pure `L²` Montgomery–Vaughan maximum by `l2MultExponent α + 2 α η` and
   the hybrid Guth–Maynard / `L²` minimum-of-maxima by `gmMultExponent α + 4 α η`. -/
theorem dyadicPowerRaising_guthMaynard_crossover_dominance
    {α : ℝ} (hα0 : 0 < α) (hα12 : α < 1 / 2) :
    0 < gmMultExponent α ∧
    gmMultExponent α ≤ l2MultExponent α ∧
    l2MultExponent α < 1 ∧
    l2MultExponent α ≤ 4 * α ∧
    (α < 1 / 4 → gmMultExponent α < l2MultExponent α) ∧
    (∀ {η u : ℝ}, 0 ≤ η → 0 < u → u ≤ 1 + η →
      (∃ r : ℕ,
        (((2 ^ r : ℕ) : ℝ) ≤ max 1 (2 / u)) ∧
        1 / 2 < ((2 ^ r : ℕ) : ℝ) * u ∧
        ((2 ^ r : ℕ) : ℝ) * u ≤ 2 + η ∧
        max (2 * α * (((2 ^ r : ℕ) : ℝ) * u))
            (1 - (1 - 2 * α) * (((2 ^ r : ℕ) : ℝ) * u)) ≤
          l2MultExponent α + 2 * α * η) ∧
      (∃ r : ℕ,
        (((2 ^ r : ℕ) : ℝ) ≤ max 1 (2 / u)) ∧
        1 / 2 < ((2 ^ r : ℕ) : ℝ) * u ∧
        ((2 ^ r : ℕ) : ℝ) * u ≤ 2 + η ∧
        min
          (max (2 * α * (((2 ^ r : ℕ) : ℝ) * u))
               (1 - (1 - 2 * α) * (((2 ^ r : ℕ) : ℝ) * u)))
          (max (2 * α * (((2 ^ r : ℕ) : ℝ) * u))
               (max ((4 * α - 2 / 5) * (((2 ^ r : ℕ) : ℝ) * u))
                    (1 - (8 / 5 - 4 * α) * (((2 ^ r : ℕ) : ℝ) * u)))) ≤
          gmMultExponent α + 4 * α * η)) := by
  have h1p2α : 1 < 1 + 2 * α := by linarith
  have h1p2α_lt2 : 1 + 2 * α < 2 := by linarith
  have hl2_lt1 : l2MultExponent α < 1 := by
    unfold l2MultExponent
    rw [div_lt_one (by linarith)]
    linarith
  have hl2_le4α : l2MultExponent α ≤ 4 * α := by
    unfold l2MultExponent
    exact div_le_self (by linarith) h1p2α.le
  have hgm_pos_and_le :
      0 < gmMultExponent α ∧ gmMultExponent α ≤ l2MultExponent α ∧
      (α < 1 / 4 → gmMultExponent α < l2MultExponent α) := by
    by_cases h15 : α ≤ 1 / 5
    · have hgm_eq : gmMultExponent α = (5 / 2 : ℝ) * α := by
        unfold gmMultExponent; rw [if_pos h15]
      rw [hgm_eq]
      have hlt : (5 / 2 : ℝ) * α < l2MultExponent α := by
        unfold l2MultExponent
        rw [lt_div_iff₀ (by linarith)]
        nlinarith only [hα0, h15]
      exact ⟨by positivity, hlt.le, fun _ => hlt⟩
    · have h15_lt : 1 / 5 < α := not_le.mp h15
      by_cases h14 : α < 1 / 4
      · have hgm_eq : gmMultExponent α = (10 * α - 1) / (1 + 5 * α) := by
          unfold gmMultExponent; rw [if_neg h15, if_pos h14]
        rw [hgm_eq]
        have hpos : 0 < (10 * α - 1) / (1 + 5 * α) :=
          div_pos (by linarith) (by linarith)
        have hlt : (10 * α - 1) / (1 + 5 * α) < l2MultExponent α := by
          unfold l2MultExponent
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith only [hα0, h15_lt, h14]
        exact ⟨hpos, hlt.le, fun _ => hlt⟩
      · have hgm_eq : gmMultExponent α = l2MultExponent α := by
          unfold gmMultExponent l2MultExponent; rw [if_neg h15, if_neg h14]
        rw [hgm_eq]
        have hl2_pos : 0 < l2MultExponent α := by
          unfold l2MultExponent; exact div_pos (by linarith) (by linarith)
        exact ⟨hl2_pos, le_rfl, fun h => (h14 h).elim⟩
  refine ⟨hgm_pos_and_le.1, hgm_pos_and_le.2.1, hl2_lt1, hl2_le4α, hgm_pos_and_le.2.2, ?_⟩
  intro η u hη0 hu_pos hu_hi
  -- Pure `L²` dyadic power choice at `λ_* = 1 / (1 + 2α) ∈ (1 / 2, 1)`:
  have hl2_choice :
      ∃ r : ℕ,
        (((2 ^ r : ℕ) : ℝ) ≤ max 1 (2 / u)) ∧
        1 / 2 < ((2 ^ r : ℕ) : ℝ) * u ∧
        ((2 ^ r : ℕ) : ℝ) * u ≤ 2 + η ∧
        max (2 * α * (((2 ^ r : ℕ) : ℝ) * u))
            (1 - (1 - 2 * α) * (((2 ^ r : ℕ) : ℝ) * u)) ≤
          l2MultExponent α + 2 * α * η := by
    set λ_l2 : ℝ := 1 / (1 + 2 * α)
    have hλ_lo : 1 / 2 < λ_l2 := by
      dsimp only [λ_l2]; rw [div_lt_div_iff₀ zero_lt_two (by linarith)]; linarith
    have hλ_hi : λ_l2 < 1 := by
      dsimp only [λ_l2]; rw [div_lt_one (by linarith)]; linarith
    obtain ⟨r, hr_cap, hr_lo, hr_hi⟩ :=
      exists_dyadic_pow_in_window hλ_lo hλ_hi hη0 hu_pos hu_hi
    refine ⟨r, hr_cap, lt_of_lt_of_le hλ_lo hr_lo, by linarith, max_le ?_ ?_⟩
    · have h1 : 2 * α * (((2 ^ r : ℕ) : ℝ) * u) ≤ 2 * α * (2 * λ_l2 + η) :=
        mul_le_mul_of_nonneg_left hr_hi (by linarith)
      have h2 : 2 * α * (2 * λ_l2 + η) = l2MultExponent α + 2 * α * η := by
        dsimp only [λ_l2, l2MultExponent]; ring
      linarith
    · have h1 : (1 - 2 * α) * λ_l2 ≤ (1 - 2 * α) * (((2 ^ r : ℕ) : ℝ) * u) :=
        mul_le_mul_of_nonneg_left hr_lo (by linarith)
      have h2 : 1 - (1 - 2 * α) * λ_l2 = l2MultExponent α := by
        dsimp only [λ_l2, l2MultExponent]
        field_simp [show (1 + 2 * α) ≠ 0 by linarith] <;> ring
      have h3 : 0 ≤ 2 * α * η := by positivity
      linarith
  refine ⟨hl2_choice, ?_⟩
  -- Guth–Maynard hybrid dyadic power choice across the three `α` regimes:
  by_cases h15 : α ≤ 1 / 5
  · -- Regime `0 < α ≤ 1 / 5`: `λ_* = 5 / 8`, `gmMultExponent α = (5 / 2) α`.
    have hgm_eq : gmMultExponent α = (5 / 2 : ℝ) * α := by
      unfold gmMultExponent; rw [if_pos h15]
    obtain ⟨r, hr_cap, hr_lo, hr_hi⟩ :=
      exists_dyadic_pow_in_window (λ_star := (5 / 8 : ℝ)) (by norm_num) (by norm_num)
        hη0 hu_pos hu_hi
    set gu : ℝ := ((2 ^ r : ℕ) : ℝ) * u
    refine ⟨r, hr_cap, by linarith, by linarith,
      (min_le_right _ _).trans ?_⟩
    rw [hgm_eq]
    refine max_le ?_ (max_le ?_ ?_)
    · have h1 : 2 * α * gu ≤ 2 * α * (2 * (5 / 8 : ℝ) + η) :=
        mul_le_mul_of_nonneg_left hr_hi (by linarith)
      have h2 : 0 ≤ 2 * α * η := by positivity
      linarith
    · have h1 : (4 * α - 2 / 5) * gu ≤ (2 * α) * gu :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : 2 * α * gu ≤ 2 * α * (2 * (5 / 8 : ℝ) + η) :=
        mul_le_mul_of_nonneg_left hr_hi (by linarith)
      have h3 : 0 ≤ 2 * α * η := by positivity
      linarith
    · have h1 : (8 / 5 - 4 * α) * (5 / 8 : ℝ) ≤ (8 / 5 - 4 * α) * gu :=
        mul_le_mul_of_nonneg_left hr_lo (by linarith)
      have h2 : 0 ≤ 4 * α * η := by positivity
      linarith
  · have h15_lt : 1 / 5 < α := not_le.mp h15
    by_cases h14 : α < 1 / 4
    · -- Crossover regime `1 / 5 < α < 1 / 4`: `λ_* = 5 / (4 (1 + 5α))`.
      have hgm_eq : gmMultExponent α = (10 * α - 1) / (1 + 5 * α) := by
        unfold gmMultExponent; rw [if_neg h15, if_pos h14]
      set λ_gm : ℝ := 5 / (4 * (1 + 5 * α))
      have hλ_lo : 1 / 2 < λ_gm := by
        dsimp only [λ_gm]
        rw [div_lt_div_iff₀ zero_lt_two (by linarith)]
        linarith
      have hλ_hi : λ_gm < 1 := by
        dsimp only [λ_gm]
        rw [div_lt_one (by linarith)]
        linarith
      obtain ⟨r, hr_cap, hr_lo, hr_hi⟩ :=
        exists_dyadic_pow_in_window hλ_lo hλ_hi hη0 hu_pos hu_hi
      set gu : ℝ := ((2 ^ r : ℕ) : ℝ) * u
      have hmid_bound : (4 * α - 2 / 5) * gu ≤ (10 * α - 1) / (1 + 5 * α) + 4 * α * η := by
        have h1 : (4 * α - 2 / 5) * gu ≤ (4 * α - 2 / 5) * (2 * λ_gm + η) :=
          mul_le_mul_of_nonneg_left hr_hi (by linarith)
        have h2 : (4 * α - 2 / 5) * (2 * λ_gm) = (10 * α - 1) / (1 + 5 * α) := by
          dsimp only [λ_gm]
          field_simp [show (1 + 5 * α) ≠ 0 by linarith] <;> ring
        have h3 : (4 * α - 2 / 5) * η ≤ 4 * α * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη0
        linarith
      refine ⟨r, hr_cap, lt_of_lt_of_le hλ_lo hr_lo, by linarith,
        (min_le_right _ _).trans ?_⟩
      rw [hgm_eq]
      refine max_le ?_ (max_le hmid_bound ?_)
      · have h1 : 2 * α * gu ≤ (4 * α - 2 / 5) * gu :=
          mul_le_mul_of_nonneg_right (by linarith) (lt_of_lt_of_le hλ_lo hr_lo).le
        exact h1.trans hmid_bound
      · have h1 : (8 / 5 - 4 * α) * λ_gm ≤ (8 / 5 - 4 * α) * gu :=
          mul_le_mul_of_nonneg_left hr_lo (by linarith)
        have h2 : 1 - (8 / 5 - 4 * α) * λ_gm = (10 * α - 1) / (1 + 5 * α) := by
          dsimp only [λ_gm]
          field_simp [show (1 + 5 * α) ≠ 0 by linarith] <;> ring
        have h3 : 0 ≤ 4 * α * η := by positivity
        linarith
    · -- Upper regime `1 / 4 ≤ α < 1 / 2`: `gmMultExponent α = l2MultExponent α`.
      have hgm_eq : gmMultExponent α = l2MultExponent α := by
        unfold gmMultExponent l2MultExponent; rw [if_neg h15, if_neg h14]
      obtain ⟨r, hr_cap, hr_lo, hr_hi, hr_l2⟩ := hl2_choice
      refine ⟨r, hr_cap, hr_lo, hr_hi, (min_le_left _ _).trans ?_⟩
      rw [hgm_eq]
      have : 0 ≤ 2 * α * η := by positivity
      linarith

/-- **Theorem 1b (Global Uniform `3 / 8` Sub-Wavepacket Threshold):**
for every `0 < α < 1 / 2`:
1. `α / gmMultExponent α = 2 / 5` on `0 < α ≤ 1 / 5` and `α / gmMultExponent α ≥ 3 / 8` across
   **all** `0 < α < 1 / 2` (with `α / l2MultExponent α = 1 / 4 + α / 2 > 1 / 4`).
2. Whenever `0 < θ < α / gmMultExponent α` (in particular for every `0 < θ < 3 / 8`),
   `gmMultExponent α * θ < α`. -/
theorem guthMaynard_subWavepacket_threshold_ge_three_eighths
    {α : ℝ} (hα0 : 0 < α) (hα12 : α < 1 / 2) :
    3 / 8 ≤ α / gmMultExponent α ∧
    (α ≤ 1 / 5 → α / gmMultExponent α = 2 / 5) ∧
    α / l2MultExponent α = 1 / 4 + α / 2 ∧
    (∀ {θ : ℝ}, 0 < θ → θ < α / gmMultExponent α → gmMultExponent α * θ < α) := by
  have hgm_pos : 0 < gmMultExponent α :=
    (dyadicPowerRaising_guthMaynard_crossover_dominance hα0 hα12).1
  have h38 : 3 / 8 ≤ α / gmMultExponent α := by
    rw [le_div_iff₀ hgm_pos]
    by_cases h15 : α ≤ 1 / 5
    · unfold gmMultExponent; rw [if_pos h15]; linarith
    · have h15_lt : 1 / 5 < α := not_le.mp h15
      by_cases h14 : α < 1 / 4
      · unfold gmMultExponent; rw [if_neg h15, if_pos h14]
        rw [show (3 / 8 : ℝ) * ((10 * α - 1) / (1 + 5 * α)) =
            (3 * (10 * α - 1)) / (8 * (1 + 5 * α)) by ring,
          div_le_iff₀ (by linarith)]
        -- `8α(1 + 5α) - 3(10α - 1) = (4α - 1)(10α - 3) > 0` on `(1 / 5, 1 / 4)`:
        have hfac : α * (8 * (1 + 5 * α)) - 3 * (10 * α - 1) =
            (4 * α - 1) * (10 * α - 3) := by ring
        have hpos_prod : 0 ≤ (4 * α - 1) * (10 * α - 3) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        linarith
      · have h14_le : 1 / 4 ≤ α := not_lt.mp h14
        unfold gmMultExponent; rw [if_neg h15, if_neg h14]
        rw [show (3 / 8 : ℝ) * (4 * α / (1 + 2 * α)) = (12 * α) / (8 * (1 + 2 * α)) by ring,
          div_le_iff₀ (by linarith)]
        nlinarith only [hα0, h14_le]
  have h25 : α ≤ 1 / 5 → α / gmMultExponent α = 2 / 5 := by
    intro h15
    unfold gmMultExponent; rw [if_pos h15]
    field_simp [hα0.ne'] <;> ring
  have hl2_ratio : α / l2MultExponent α = 1 / 4 + α / 2 := by
    unfold l2MultExponent
    field_simp [hα0.ne', show (1 + 2 * α) ≠ 0 by linarith] <;> ring
  refine ⟨h38, h25, hl2_ratio, fun {θ} _ hθ_lt => ?_⟩
  rwa [lt_div_iff₀ hgm_pos, mul_comm] at hθ_lt

/-! ### Part 2: Power-Raised Smoothed Heath–Brown Bin-Packing and Multiplicative Sparse Resonance -/

/-- Unmergeable bin-packing with uniform lower floor `δ`: given weights `0 ≤ w q ≤ θ + 2 δ` on `U`
with `1 - δ ≤ ∑_{q ∈ U} w q` (`0 < θ`, `0 < δ < 1 / 2`), dropping at most one residual bin of
weight `< δ` yields a nonempty pairwise-disjoint family `Q` of subsets of `U` in which every bin
has weight in `[δ, θ + 2 δ]` and total weight at least `1 - 2 δ`. -/
private lemma floor_binPacking_pigeonhole
    {ι : Type*} [DecidableEq ι]
    {θ δ : ℝ} (hθ0 : 0 < θ) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (U : Finset ι) (w : ι → ℝ)
    (hw_hi : ∀ q ∈ U, w q ≤ θ + 2 * δ)
    (hw_tot : 1 - δ ≤ ∑ q ∈ U, w q) :
    ∃ Q : Finset (Finset ι),
      Q.Nonempty ∧
      (∀ G ∈ Q, G.Nonempty ∧ G ⊆ U ∧ δ ≤ (∑ q ∈ G, w q) ∧ (∑ q ∈ G, w q) ≤ θ + 2 * δ) ∧
      (Q : Set (Finset ι)).PairwiseDisjoint id ∧
      1 - 2 * δ ≤ ∑ G ∈ Q, ∑ q ∈ G, w q := by
  set B : ℝ := θ + 2 * δ
  obtain ⟨P, ⟨hP_info, hP_disj, hP_cov⟩, hP_unmerge⟩ :=
    exists_unmergeable_bin_partition w B U hw_hi
  have hP_sum : (∑ G ∈ P, ∑ q ∈ G, w q) = ∑ q ∈ U, w q := by
    rw [← Finset.sum_biUnion hP_disj, hP_cov]
  by_cases hlt : ∃ G₀ ∈ P, (∑ q ∈ G₀, w q) < δ
  · obtain ⟨G₀, hG₀P, hG₀_lt⟩ := hlt
    let Q : Finset (Finset ι) := P.erase G₀
    have hQ_disj : (Q : Set (Finset ι)).PairwiseDisjoint id :=
      hP_disj.subset fun _ h =>
        Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp h))
    have hQ_sum : 1 - 2 * δ ≤ ∑ G ∈ Q, ∑ q ∈ G, w q := by
      have hsp := Finset.add_sum_erase P (fun G => ∑ q ∈ G, w q) hG₀P
      change (∑ q ∈ G₀, w q) + (∑ G ∈ Q, ∑ q ∈ G, w q) = ∑ G ∈ P, ∑ q ∈ G, w q at hsp
      rw [hP_sum] at hsp
      linarith
    have hQ_ne : Q.Nonempty := by
      by_contra hQe
      rw [Finset.not_nonempty_iff_eq_empty.mp hQe, Finset.sum_empty] at hQ_sum
      linarith
    refine ⟨Q, hQ_ne, ?_, hQ_disj, hQ_sum⟩
    intro G hGQ
    obtain ⟨hG_ne, hGP⟩ := Finset.mem_erase.mp hGQ
    obtain ⟨hne, hsub, hhi⟩ := hP_info G hGP
    have hun := hP_unmerge G hGP G₀ hG₀P hG_ne
    dsimp only [B] at hun hhi
    exact ⟨hne, hsub, by linarith, hhi⟩
  · have hP_ne : P.Nonempty := by
      by_contra hPe
      rw [Finset.not_nonempty_iff_eq_empty.mp hPe, Finset.sum_empty] at hP_sum
      linarith
    refine ⟨P, hP_ne, ?_, hP_disj, by linarith⟩
    intro G hGP
    obtain ⟨hne, hsub, hhi⟩ := hP_info G hGP
    have hge : δ ≤ ∑ q ∈ G, w q := not_lt.mp fun h => hlt ⟨G, hGP, h⟩
    exact ⟨hne, hsub, hge, hhi⟩

/-- Support, coefficient divisor bound, and `g`-th power Dirichlet-sum identity for the `g`-fold
convolution product `∏_{(i, q) ∈ range g ×ˢ G} F q` of dyadic arithmetic blocks supported in
`[2^{e q}, 4 · 2^{e q}]`. -/
private lemma pow_prod_support_and_dirSum
    {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (e : ι → ℕ) (F : ι → ArithmeticFunction ℝ) (g : ℕ)
    (hlow : ∀ q ∈ G, RHTower.Sieve.VanishesBelow (F q) (2 ^ e q))
    (hhigh : ∀ q ∈ G, RHTower.Sieve.UpperSupported (F q) (4 * 2 ^ e q))
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hF_bd : ∀ q ∈ G, ∀ n, |F q n| ≤ L₀) :
    let H_pow : ArithmeticFunction ℝ := ∏ p ∈ Finset.range g ×ˢ G, F p.2
    let E_bin : ℕ := g * ∑ q ∈ G, e q
    let D_card : ℕ := g * G.card
    (∀ n : ℕ, |H_pow n| ≤ ((n.divisors.card : ℝ) * L₀) ^ D_card) ∧
    (∀ (σ τ : ℝ),
      ∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
          ((H_pow n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        (∏ q ∈ G, ∑ d ∈ Finset.Icc (2 ^ e q) (4 * 2 ^ e q),
          ((F q d : ℝ) : ℂ) *
            (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) ^ g) := by
  intro H_pow E_bin D_card
  let S_g : Finset (ℕ × ι) := Finset.range g ×ˢ G
  have hcard_Sg : S_g.card = D_card := by
    dsimp only [S_g, D_card]; rw [Finset.card_product, Finset.card_range]
  have hdiv_bd : ∀ n : ℕ, |H_pow n| ≤ ((n.divisors.card : ℝ) * L₀) ^ D_card := by
    intro n
    rw [← hcard_Sg]
    exact abs_finset_prod_le_divisors_mul_pow_hb S_g (fun p => F p.2) hL₀
      (fun p hp => hF_bd p.2 (Finset.mem_product.mp hp).2) n
  have hprod_lo : (∏ p ∈ S_g, 2 ^ e p.2) = 2 ^ E_bin := by
    dsimp only [S_g, E_bin]
    rw [Finset.prod_product, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
  have hprod_hi : (∏ p ∈ S_g, (4 * 2 ^ e p.2)) = 4 ^ D_card * 2 ^ E_bin := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_Sg, hprod_lo]
  obtain ⟨hvb, hus, _, hlseries⟩ :=
    finset_prod_support_and_LSeries_hb S_g
      (fun p => 2 ^ e p.2) (fun p => 4 * 2 ^ e p.2) (fun p => F p.2)
      (fun p _ => Nat.one_le_pow _ 2 (by norm_num))
      (fun _ _ => by omega)
      (fun p hp => hlow p.2 (Finset.mem_product.mp hp).2)
      (fun p hp => hhigh p.2 (Finset.mem_product.mp hp).2)
  refine ⟨hdiv_bd, fun σ τ => ?_⟩
  set z_τ : ℂ := ((1 + 2 * σ : ℝ) : ℂ) - (τ : ℂ) * Complex.I
  have hneg : -z_τ = -((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by dsimp only [z_τ]; ring
  have hl := hlseries z_τ
  have hsupp :
      ∀ n : ℕ, RHTower.Sieve.complexCoeff H_pow n ≠ 0 →
        n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin) := by
    intro n hne
    have hGn : H_pow n ≠ 0 := fun h0 => hne (by simp [RHTower.Sieve.complexCoeff_apply, h0])
    have hub : n ≤ 4 ^ D_card * 2 ^ E_bin := by
      rw [← hprod_hi]; exact (Finset.mem_Icc.mp (hus n hGn)).2
    have hlb : 2 ^ E_bin ≤ n := by
      by_contra hlt
      rw [← hprod_lo] at hlt
      exact hGn (hvb n (not_le.mp hlt))
    exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
  change LSeries _ _ = _ at hl
  rw [RHTower.Sieve.LSeries_eq_sum_term_of_support hsupp z_τ] at hl
  have hsum_eq :
      (∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
        LSeries.term (RHTower.Sieve.complexCoeff H_pow) z_τ n) =
      ∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
        ((H_pow n : ℝ) : ℂ) * (n : ℂ) ^ (-z_τ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ 2 (by norm_num)) (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    rw [LSeries.term_def, if_neg hn0, RHTower.Sieve.complexCoeff_apply,
      Complex.cpow_neg, div_eq_mul_inv]
  rw [hsum_eq, hneg] at hl
  rw [hl]
  dsimp only [S_g]
  rw [Finset.prod_product, Finset.prod_const, Finset.card_range]

/-- Shifted-ordinate Guth–Maynard large-values cardinality bound for a power-raised grouped factor
`H_pow` supported on `[2^{E_bin}, 4^{D_card} · 2^{E_bin}]` (`1 ≤ E_bin`), proved via
`_root_.RHTower.GuthMaynard.guthMaynardLargeValuesBound_holds.card_le_of_dyadic_range`. -/
private lemma card_levelSet_groupedFactor_gm_le
    {ε_gm : ℝ} (hε_gm : 0 < ε_gm) :
    ∃ C_GM : ℝ, 0 < C_GM ∧
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {E_bin : ℕ}, 1 ≤ E_bin →
      ∀ (D_card : ℕ) (H_pow : ArithmeticFunction ℝ) {B_max : ℝ},
      1 ≤ B_max →
      (∀ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin), |H_pow n| ≤ B_max) →
      ∀ (W' : Finset ℝ) (η_fn : ℝ → ℝ) {T_max U_pow : ℝ},
      1 ≤ T_max → 0 < U_pow →
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|) →
      (∀ x ∈ W', |x - η_fn x| ≤ T_max) →
      (∀ x ∈ W',
        U_pow ≤
          ‖∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
            ((H_pow n : ℝ) : ℂ) *
              (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      (W'.card : ℝ) ≤
        C_GM * (((2 * D_card + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (4 * D_card)) *
          (2 * T_max) ^ ε_gm * B_max ^ 4 *
          (((2 ^ E_bin : ℕ) : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
            ((2 ^ E_bin : ℕ) : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
            (2 * T_max) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4) := by
  obtain ⟨C₀, hC₀_nn, hGMr⟩ :=
    _root_.RHTower.GuthMaynard.guthMaynardLargeValuesBound_holds.card_le_of_dyadic_range hε_gm
  refine ⟨C₀ + 1, by positivity,
    fun {σ} hσ0 {E_bin} hE1 D_card H_pow {B_max} hBmax1 hH_bd W' η_fn
      {T_max U_pow} hT1 hU_pos hsep' hT_bd hlow => ?_⟩
  classical
  set M_pow : ℕ := 2 ^ E_bin
  set B_pow : ℕ := 4 ^ D_card * M_pow
  set N₀ : ℕ := 2 ^ (E_bin - 1)
  set R_gm : ℕ := 2 * D_card + 1
  have hN₀1 : 1 ≤ N₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hR1 : 1 ≤ R_gm := by dsimp only [R_gm]; omega
  have hMpow_eq : M_pow = 2 * N₀ := by
    dsimp only [M_pow, N₀]
    conv_lhs => rw [show E_bin = (E_bin - 1) + 1 by omega, pow_succ']
  have hBpow_eq : N₀ * 2 ^ R_gm = B_pow := by
    dsimp only [R_gm, B_pow]
    rw [hMpow_eq, pow_succ, show 2 ^ (2 * D_card) = 4 ^ D_card by
      rw [pow_mul]; norm_num]
    ring
  have hsub_dyad : Finset.Icc M_pow B_pow ⊆ Finset.Ioc N₀ (N₀ * 2 ^ R_gm) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    rw [hBpow_eq]
    exact Finset.mem_Ioc.mpr ⟨by omega, hhi⟩
  have hMpow1 : 1 ≤ M_pow := by omega
  have hMpow_pos : (0 : ℝ) < (M_pow : ℝ) := Nat.cast_pos.mpr hMpow1
  let b_coeff : ℕ → ℂ := fun n =>
    if n ∈ Finset.Icc M_pow B_pow then
      ((H_pow n * (n : ℝ) ^ (-(1 + 2 * σ)) : ℝ) : ℂ)
    else 0
  set B_gm : ℝ := B_max * (M_pow : ℝ) ^ (-(1 + 2 * σ))
  have hBgm_pos : 0 < B_gm := by dsimp only [B_gm]; positivity
  have hb_norm : ∀ n : ℕ, ‖b_coeff n‖ ≤ B_gm := by
    intro n
    dsimp only [b_coeff]
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hn_lo : M_pow ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans hMpow1 hn_lo)
      rw [abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      have hr : (n : ℝ) ^ (-(1 + 2 * σ)) ≤ (M_pow : ℝ) ^ (-(1 + 2 * σ)) :=
        Real.rpow_le_rpow_of_nonpos hMpow_pos (Nat.cast_le.mpr hn_lo) (by linarith)
      exact mul_le_mul (hH_bd n hn) hr (Real.rpow_nonneg hn_pos.le _) (by linarith)
    · rw [norm_zero]; exact hBgm_pos.le
  have hsum_ident : ∀ t : ℝ,
      ∑ n ∈ Finset.Ioc N₀ (N₀ * 2 ^ R_gm),
          b_coeff n * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc M_pow B_pow,
          ((H_pow n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    rw [← Finset.sum_subset hsub_dyad]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hMpow1 (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [b_coeff]
      rw [if_pos hn, Complex.ofReal_mul, mul_assoc]
      congr 1
      rw [Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add,
        Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn_pos.le]
      congr 1; push_cast; ring
    · intro n _ hn_not
      dsimp only [b_coeff]
      rw [if_neg hn_not, zero_mul]
  let sh : ℝ → ℝ := fun x => x - η_fn x
  have hinj : Set.InjOn sh (W' : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep' x hx y hy hne
    change 1 ≤ |sh x - sh y| at h1
    rw [hxy, sub_self, abs_zero] at h1
    linarith
  let T_set : Finset ℝ := W'.image sh
  have hcard_eq : T_set.card = W'.card := Finset.card_image_of_injOn hinj
  have hraw := hGMr N₀ R_gm (2 * T_max) (-T_max) U_pow B_gm b_coeff T_set
    hN₀1 hR1 (by linarith) hU_pos hBgm_pos hb_norm
    (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      have hb := abs_le.mp (hT_bd x hx)
      exact ⟨hb.1, by linarith [hb.2]⟩)
    (fun t₁ ht₁ t₂ ht₂ hne => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
      exact hsep' x hx y hy fun h => hne (congrArg sh h))
    (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      rw [hsum_ident (sh x)]
      exact hlow x hx)
  rw [hcard_eq, hBpow_eq] at hraw
  -- Simplify `(B_pow)^2`, `(B_pow)^{18/5}`, `(B_pow)^{12/5}`, `B_gm^2`, `B_gm^4`, and `(U_pow / R_gm)`:
  have hR_ge1 : (1 : ℝ) ≤ (R_gm : ℝ) := Nat.one_le_cast.mpr hR1
  have hR_pos : (0 : ℝ) < (R_gm : ℝ) := Nat.cast_pos.mpr hR1
  have h4D_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ D_card := one_le_pow₀ (by norm_num)
  have hBpow_cast : (B_pow : ℝ) = (4 : ℝ) ^ D_card * (M_pow : ℝ) := by
    dsimp only [B_pow]; push_cast; ring
  have h4D_pow : ∀ {e : ℝ}, 0 ≤ e → e ≤ 4 →
      ((4 : ℝ) ^ D_card) ^ e ≤ (4 : ℝ) ^ (4 * D_card) := by
    intro e he0 he4
    calc ((4 : ℝ) ^ D_card) ^ e
        ≤ ((4 : ℝ) ^ D_card) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4D_ge1 he4
      _ = ((4 : ℝ) ^ D_card) ^ (4 : ℕ) := Real.rpow_natCast _ 4
      _ = (4 : ℝ) ^ (4 * D_card) := by rw [← pow_mul, mul_comm]
  have ht1 :
      B_gm ^ 2 * (B_pow : ℝ) ^ 2 / (U_pow / (R_gm : ℝ)) ^ 2 ≤
        (R_gm : ℝ) ^ 4 * (4 : ℝ) ^ (4 * D_card) * B_max ^ 4 *
          ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2) := by
    have hUR2 : B_gm ^ 2 * (B_pow : ℝ) ^ 2 / (U_pow / (R_gm : ℝ)) ^ 2 =
        (R_gm : ℝ) ^ 2 * B_gm ^ 2 * (B_pow : ℝ) ^ 2 / U_pow ^ 2 := by
      field_simp [hR_pos.ne', hU_pos.ne']
    rw [hUR2, hBpow_cast]
    have h4_sq : ((4 : ℝ) ^ D_card) ^ 2 ≤ (4 : ℝ) ^ (4 * D_card) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hB_sq : B_max ^ 2 ≤ B_max ^ 4 := pow_le_pow_right₀ hBmax1 (by omega)
    have hR_sq : (R_gm : ℝ) ^ 2 ≤ (R_gm : ℝ) ^ 4 := pow_le_pow_right₀ hR_ge1 (by omega)
    have hM_cancel : ((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 2 * (M_pow : ℝ) ^ 2 =
        (M_pow : ℝ) ^ (-4 * σ) := by
      calc ((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 2 * (M_pow : ℝ) ^ 2
          = ((M_pow : ℝ) ^ (-(1 + 2 * σ)) * (M_pow : ℝ) ^ (-(1 + 2 * σ))) *
              ((M_pow : ℝ) ^ (1 : ℝ) * (M_pow : ℝ) ^ (1 : ℝ)) := by
            rw [sq, sq, Real.rpow_one]
        _ = (M_pow : ℝ) ^ (-(1 + 2 * σ) + -(1 + 2 * σ) + 1 + 1) := by
            rw [← Real.rpow_add hMpow_pos, ← Real.rpow_add hMpow_pos,
              ← Real.rpow_add hMpow_pos]
            congr 1; ring
        _ = (M_pow : ℝ) ^ (-4 * σ) := by congr 1; ring
    have hnum_eq :
        (R_gm : ℝ) ^ 2 * B_gm ^ 2 * ((4 : ℝ) ^ D_card * (M_pow : ℝ)) ^ 2 =
          ((R_gm : ℝ) ^ 2 * ((4 : ℝ) ^ D_card) ^ 2 * B_max ^ 2) *
            (M_pow : ℝ) ^ (-4 * σ) := by
      dsimp only [B_gm]
      calc (R_gm : ℝ) ^ 2 * (B_max * (M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 2 *
              ((4 : ℝ) ^ D_card * (M_pow : ℝ)) ^ 2
          = ((R_gm : ℝ) ^ 2 * ((4 : ℝ) ^ D_card) ^ 2 * B_max ^ 2) *
              (((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 2 * (M_pow : ℝ) ^ 2) := by ring
        _ = _ := by rw [hM_cancel]
    rw [hnum_eq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul hR_sq h4_sq (by positivity) (by positivity))
      hB_sq (by positivity) (by positivity)
  have ht2 :
      B_gm ^ 4 * (B_pow : ℝ) ^ (18 / 5 : ℝ) / (U_pow / (R_gm : ℝ)) ^ 4 ≤
        (R_gm : ℝ) ^ 4 * (4 : ℝ) ^ (4 * D_card) * B_max ^ 4 *
          ((M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4) := by
    have hUR4 : B_gm ^ 4 * (B_pow : ℝ) ^ (18 / 5 : ℝ) / (U_pow / (R_gm : ℝ)) ^ 4 =
        (R_gm : ℝ) ^ 4 * B_gm ^ 4 * (B_pow : ℝ) ^ (18 / 5 : ℝ) / U_pow ^ 4 := by
      field_simp [hR_pos.ne', hU_pos.ne']
    rw [hUR4, hBpow_cast, Real.mul_rpow (by positivity) hMpow_pos.le]
    have hM_cancel : ((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ (4 : ℕ) * (M_pow : ℝ) ^ (18 / 5 : ℝ) =
        (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) := by
      rw [← Real.rpow_natCast ((M_pow : ℝ) ^ _), ← Real.rpow_mul hMpow_pos.le,
        ← Real.rpow_add hMpow_pos]
      congr 1; push_cast; ring
    have hnum_eq :
        (R_gm : ℝ) ^ 4 * B_gm ^ 4 * (((4 : ℝ) ^ D_card) ^ (18 / 5 : ℝ) *
            (M_pow : ℝ) ^ (18 / 5 : ℝ)) =
          ((R_gm : ℝ) ^ 4 * ((4 : ℝ) ^ D_card) ^ (18 / 5 : ℝ) * B_max ^ 4) *
            (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) := by
      dsimp only [B_gm]
      calc (R_gm : ℝ) ^ 4 * (B_max * (M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 4 *
              (((4 : ℝ) ^ D_card) ^ (18 / 5 : ℝ) * (M_pow : ℝ) ^ (18 / 5 : ℝ))
          = ((R_gm : ℝ) ^ 4 * ((4 : ℝ) ^ D_card) ^ (18 / 5 : ℝ) * B_max ^ 4) *
              (((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ (4 : ℕ) * (M_pow : ℝ) ^ (18 / 5 : ℝ)) := by ring
        _ = _ := by rw [hM_cancel]
    rw [hnum_eq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h4D_pow (by norm_num) (by norm_num)) (by positivity))
      (by positivity)
  have ht3 :
      (2 * T_max) * B_gm ^ 4 * (B_pow : ℝ) ^ (12 / 5 : ℝ) / (U_pow / (R_gm : ℝ)) ^ 4 ≤
        (R_gm : ℝ) ^ 4 * (4 : ℝ) ^ (4 * D_card) * B_max ^ 4 *
          ((2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4) := by
    have hUR4 : (2 * T_max) * B_gm ^ 4 * (B_pow : ℝ) ^ (12 / 5 : ℝ) / (U_pow / (R_gm : ℝ)) ^ 4 =
        (R_gm : ℝ) ^ 4 * (2 * T_max) * B_gm ^ 4 * (B_pow : ℝ) ^ (12 / 5 : ℝ) / U_pow ^ 4 := by
      field_simp [hR_pos.ne', hU_pos.ne']
    rw [hUR4, hBpow_cast, Real.mul_rpow (by positivity) hMpow_pos.le]
    have hM_cancel : ((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ (4 : ℕ) * (M_pow : ℝ) ^ (12 / 5 : ℝ) =
        (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) := by
      rw [← Real.rpow_natCast ((M_pow : ℝ) ^ _), ← Real.rpow_mul hMpow_pos.le,
        ← Real.rpow_add hMpow_pos]
      congr 1; push_cast; ring
    have hnum_eq :
        (R_gm : ℝ) ^ 4 * (2 * T_max) * B_gm ^ 4 *
            (((4 : ℝ) ^ D_card) ^ (12 / 5 : ℝ) * (M_pow : ℝ) ^ (12 / 5 : ℝ)) =
          ((R_gm : ℝ) ^ 4 * ((4 : ℝ) ^ D_card) ^ (12 / 5 : ℝ) * B_max ^ 4) *
            ((2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ)) := by
      dsimp only [B_gm]
      calc (R_gm : ℝ) ^ 4 * (2 * T_max) * (B_max * (M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ 4 *
              (((4 : ℝ) ^ D_card) ^ (12 / 5 : ℝ) * (M_pow : ℝ) ^ (12 / 5 : ℝ))
          = ((R_gm : ℝ) ^ 4 * ((4 : ℝ) ^ D_card) ^ (12 / 5 : ℝ) * B_max ^ 4) *
              ((2 * T_max) * (((M_pow : ℝ) ^ (-(1 + 2 * σ))) ^ (4 : ℕ) *
                (M_pow : ℝ) ^ (12 / 5 : ℝ))) := by ring
        _ = _ := by rw [hM_cancel]
    rw [hnum_eq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h4D_pow (by norm_num) (by norm_num)) (by positivity))
      (by positivity)
  have hsum_3 := add_le_add (add_le_add ht1 ht2) ht3
  have hC_le : C₀ ≤ C₀ + 1 := by linarith
  calc (W'.card : ℝ)
      ≤ (R_gm : ℝ) * (C₀ * (2 * T_max) ^ ε_gm *
          ((R_gm : ℝ) ^ 4 * (4 : ℝ) ^ (4 * D_card) * B_max ^ 4 *
            ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
              (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
              (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4))) := by
        refine hraw.trans (mul_le_mul_of_nonneg_left ?_ hR_pos.le)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [hsum_3]
    _ ≤ (C₀ + 1) * (R_gm : ℝ) ^ 5 * (4 : ℝ) ^ (4 * D_card) *
          (2 * T_max) ^ ε_gm * B_max ^ 4 *
          ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
            (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
            (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4) := by
        have hpos_rest :
            0 ≤ (R_gm : ℝ) ^ 5 * (4 : ℝ) ^ (4 * D_card) * (2 * T_max) ^ ε_gm * B_max ^ 4 *
              ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
                (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
                (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4) := by
          positivity
        have heq_lhs :
            (R_gm : ℝ) * (C₀ * (2 * T_max) ^ ε_gm *
              ((R_gm : ℝ) ^ 4 * (4 : ℝ) ^ (4 * D_card) * B_max ^ 4 *
                ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
                  (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
                  (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4))) =
            C₀ * ((R_gm : ℝ) ^ 5 * (4 : ℝ) ^ (4 * D_card) * (2 * T_max) ^ ε_gm * B_max ^ 4 *
              ((M_pow : ℝ) ^ (-4 * σ) / U_pow ^ 2 +
                (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_pow ^ 4 +
                (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_pow ^ 4)) := by ring
        rw [heq_lhs]
        have hm := mul_le_mul_of_nonneg_right hC_le hpos_rest
        linarith

/-- Shared `ζ`-free winning-bin extraction, dyadic amplitude pigeonhole, `(2 X^δ + 2)`-thinning, and
power-raised grouped-factor bounds for any sub-bandwidth tuple `(U, e, F)` (`U.card ≤ 2 K`). -/
private lemma extract_winning_bin_for_subbandwidth_tuple
    {σ α θ δ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ min (θ / 16) ((1 - 2 * α) / 16))
    {K G_max : ℕ} (hK1 : 1 ≤ K) (hG1 : 1 ≤ G_max) :
    let D_max : ℕ := 2 * G_max * K
    ∃ C_bin : ℝ, 1 ≤ C_bin ∧
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (e : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      U.card ≤ 2 * K →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (2 ^ e q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * 2 ^ e q)) →
      ∀ {X : ℕ}, 16 ≤ X →
      2 < (X : ℝ) ^ δ →
      (∀ q ∈ U, ((2 ^ e q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ)) →
      (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (X : ℝ) ^ (1 - δ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) →
      ∀ {L₀ : ℝ}, 1 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ (W_tup : Finset ℝ) (η_fn : ℝ → ℝ) {V_th : ℝ},
      0 < V_th →
      (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) →
      (∀ x ∈ W_tup, x ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ x ∈ W_tup, ∀ y ∈ W_tup, x ≠ y → 1 ≤ |x - y|) →
      (∀ x ∈ W_tup, |η_fn x| ≤ (X : ℝ) ^ δ) →
      (∀ x ∈ W_tup,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (2 ^ e q) (4 * 2 ^ e q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      W_tup.Nonempty →
      ∃ (G_star : Finset ι) (W' : Finset ℝ) (a_star : ℝ),
        G_star.Nonempty ∧
        G_star ⊆ U ∧
        G_star.card ≤ 2 * K ∧
        δ ≤ (∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ)) ∧
        (∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ)) ≤ θ + 2 * δ ∧
        0 ≤ a_star ∧
        a_star ≤ ((α + δ) / (1 - 2 * δ)) *
          (∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ)) ∧
        (W_tup.card : ℝ) ≤
          (4 : ℝ) ^ (2 * K + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) *
            (X : ℝ) ^ δ * (W'.card : ℝ) ∧
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|) ∧
        (∀ x ∈ W', |x - η_fn x| ≤ 2 * (X : ℝ) ^ θ) ∧
        (∀ {g : ℕ}, 1 ≤ g → g ≤ G_max →
          let E_bin : ℕ := g * ∑ q ∈ G_star, e q
          let D_card : ℕ := g * G_star.card
          let H_pow : ArithmeticFunction ℝ := ∏ p ∈ Finset.range g ×ˢ G_star, F p.2
          1 ≤ E_bin ∧
          D_card ≤ D_max ∧
          ((2 ^ E_bin : ℕ) : ℝ) =
            (X : ℝ) ^ ((g : ℝ) * (∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ))) ∧
          (((4 ^ D_card * 2 ^ E_bin + 1 : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (3 * G_max * K + 2)) ∧
          (∀ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
            |H_pow n| ≤ C_bin * L₀ ^ D_max * (X : ℝ) ^ (δ / 8)) ∧
          (∀ x ∈ W',
            Real.exp (-(G_max : ℝ)) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) *
                (X : ℝ) ^ (-(g : ℝ) * a_star) ≤
              ‖∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
                ((H_pow n : ℝ) : ℂ) *
                  (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖)) := by
  intro D_max
  set P_deg : ℕ := 3 * G_max * K + 2
  have hDmax1 : 1 ≤ D_max := by
    dsimp only [D_max]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hG1) hK1
  have hPdeg1 : 1 ≤ P_deg := by dsimp only [P_deg]; omega
  set ε_div : ℝ := δ / (8 * (D_max : ℝ) * (P_deg : ℝ))
  have hε_pos : 0 < ε_div := by
    dsimp only [ε_div]
    have : (0 : ℝ) < (D_max : ℝ) := Nat.cast_pos.mpr hDmax1
    have : (0 : ℝ) < (P_deg : ℝ) := Nat.cast_pos.mpr hPdeg1
    positivity
  obtain ⟨C_d, hCd_pos, hCd_bd⟩ := RHTower.card_divisors_le_const_mul_rpow hε_pos
  set C_d1 : ℝ := max C_d 1
  have hCd1_ge1 : 1 ≤ C_d1 := le_max_right C_d 1
  set C_bin : ℝ := (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max + 1
  have hCbin_ge1 : 1 ≤ C_bin := by
    dsimp only [C_bin]
    have : 0 ≤ (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max :=
      pow_nonneg (mul_nonneg (by linarith) (by positivity)) _
    linarith
  refine ⟨C_bin, hCbin_ge1,
    fun {ι} _ U e F hU_card hlow hhigh {X} hX16 hXδ_gt2 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      {L₀} hL₀1 hF_bd W_tup η_fn {V_th} _hV_pos hV_ratio hW_band hW_sep hη_bd hW_large hW_ne => ?_⟩
  classical
  have hδ_θ16 : δ ≤ θ / 16 := hδ_hi.trans (min_le_left _ _)
  have hδ_1m2α : δ ≤ (1 - 2 * α) / 16 := hδ_hi.trans (min_le_right _ _)
  have hδ_lt12 : δ < 1 / 2 := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      nlinarith only [hX16_r, he1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  -- Step 1: Unmergeable bin-packing with floor `δ` on `w_X q = log(2^{e q}) / log X`.
  let M : ι → ℕ := fun q => 2 ^ e q
  have hM1 : ∀ q : ι, 1 ≤ M q := fun q => Nat.one_le_pow _ 2 (by norm_num)
  let w_X : ι → ℝ := fun q => Real.log (M q : ℝ) / Real.log (X : ℝ)
  have hw_hi : ∀ q ∈ U, w_X q ≤ θ + 2 * δ := by
    intro q hq
    dsimp only [w_X, M]
    rw [div_le_iff₀ hlogX_pos]
    have hMq_pos : (0 : ℝ) < ((2 ^ e q : ℕ) : ℝ) := Nat.cast_pos.mpr (hM1 q)
    have hl := Real.log_le_log hMq_pos (hM_sub q hq)
    rwa [Real.log_rpow hX_pos] at hl
  have hw_tot : 1 - δ ≤ ∑ q ∈ U, w_X q := by
    dsimp only [w_X, M]
    rw [← Finset.sum_div, le_div_iff₀ hlogX_pos]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hM_prod_sl
    rw [Real.log_rpow hX_pos,
      Real.log_prod (fun q _ => (Nat.cast_pos.mpr (hM1 q)).ne')] at hl
    exact hl
  obtain ⟨Q, hQ_ne, hQ_info, hQ_disj, hQ_tot⟩ :=
    floor_binPacking_pigeonhole hθ0 hδ0 hδ_lt12 U w_X hw_hi hw_tot
  have hQ_sub_U : Q.biUnion id ⊆ U := by
    intro q hq
    obtain ⟨G, hGQ, hqG⟩ := Finset.mem_biUnion.mp hq
    exact (hQ_info G hGQ).2.1 hqG
  have hQ_card_le : Q.card ≤ 2 * K := by
    have h1 : Q.card ≤ (Q.biUnion id).card := by
      rw [Finset.card_biUnion hQ_disj]
      calc Q.card = ∑ _G ∈ Q, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ G ∈ Q, (id G).card :=
            Finset.sum_le_sum fun G hGQ => Finset.card_pos.mpr (hQ_info G hGQ).1
    exact h1.trans ((Finset.card_le_card hQ_sub_U).trans hU_card)
  -- Step 2: Normalize bin products `r_bin G x ∈ [X^{-1}, 1]` and pigeonhole dyadic amplitude cells.
  let P_single : ι → ℝ → ℂ := fun q τ =>
    ∑ d ∈ Finset.Icc (M q) (4 * M q),
      ((F q d : ℝ) : ℂ) *
        (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
  let P_bin : Finset ι → ℝ → ℂ := fun G τ => ∏ q ∈ G, P_single q τ
  let M_bin : Finset ι → ℕ := fun G => ∏ q ∈ G, M q
  have hMbin1 : ∀ G : Finset ι, 1 ≤ M_bin G := fun G => by
    dsimp only [M_bin]
    have hpos : 0 < ∏ q ∈ G, M q := Finset.prod_pos fun q _ => hM1 q
    omega
  let cap_bin : Finset ι → ℝ := fun G =>
    (4 * L₀) ^ G.card * (M_bin G : ℝ) ^ (-2 * σ)
  have hcap_pos : ∀ G : Finset ι, 0 < cap_bin G := fun G => by
    dsimp only [cap_bin]
    have : (0 : ℝ) < (M_bin G : ℝ) := Nat.cast_pos.mpr (hMbin1 G)
    have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
    positivity
  have hrpow_prod_nat : ∀ (S : Finset ι) (ex : ℝ),
      ((∏ q ∈ S, M q : ℕ) : ℝ) ^ ex = ∏ q ∈ S, (M q : ℝ) ^ ex := by
    intro S ex
    rw [Nat.cast_prod]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
  have hPbin_le_cap : ∀ G ∈ Q, ∀ τ : ℝ, ‖P_bin G τ‖ ≤ cap_bin G := by
    intro G hGQ τ
    dsimp only [P_bin, cap_bin, M_bin]
    rw [norm_prod]
    calc (∏ q ∈ G, ‖P_single q τ‖)
        ≤ ∏ q ∈ G, (4 * L₀ * (M q : ℝ) ^ (-2 * σ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q hq =>
            trivial_factor_dirSum_le_hb (hM1 q) (by linarith)
              (hF_bd q ((hQ_info G hGQ).2.1 hq)) hσ0.le τ
      _ = (4 * L₀) ^ G.card * ∏ q ∈ G, (M q : ℝ) ^ (-2 * σ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (4 * L₀) ^ G.card * ((∏ q ∈ G, M q : ℕ) : ℝ) ^ (-2 * σ) := by
          rw [hrpow_prod_nat G (-2 * σ)]
  let G₀ : Finset ι := U \ Q.biUnion id
  have hU_split : Q.biUnion id ∪ G₀ = U := Finset.union_sdiff_of_subset hQ_sub_U
  have hdisj_UG₀ : Disjoint (Q.biUnion id) G₀ := Finset.disjoint_sdiff
  have hG₀_sub_U : G₀ ⊆ U := Finset.sdiff_subset
  have hprod_U_eq : ∀ τ : ℝ,
      (∏ q ∈ U, P_single q τ) = (∏ G ∈ Q, P_bin G τ) * (∏ q ∈ G₀, P_single q τ) := by
    intro τ
    conv_lhs => rw [← hU_split]
    rw [Finset.prod_union hdisj_UG₀, Finset.prod_biUnion hQ_disj]
    rfl
  have hcap_prod_le :
      (∏ G ∈ Q, cap_bin G) * ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ)) ≤
        ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ) := by
    have hcard_sum : (∑ G ∈ Q, G.card) + G₀.card = U.card := by
      have h1 : (Q.biUnion id).card + G₀.card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj_UG₀, hU_split]
      have h2 : (Q.biUnion id).card = ∑ G ∈ Q, G.card := Finset.card_biUnion hQ_disj
      omega
    have hcap_Q :
        (∏ G ∈ Q, cap_bin G) =
          (4 * L₀) ^ (∑ G ∈ Q, G.card) * ∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ) := by
      dsimp only [cap_bin, M_bin]
      rw [Finset.prod_mul_distrib]
      congr 1
      · induction Q using Finset.induction_on with
        | empty => simp
        | @insert A s hA ih_Q =>
            rw [Finset.prod_insert hA, Finset.sum_insert hA, pow_add, ih_Q]
      · rw [Finset.prod_biUnion hQ_disj]
        refine Finset.prod_congr rfl fun G _ => hrpow_prod_nat G (-2 * σ)
    have hM_tot :
        (∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) * (∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ)) =
          (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) := by
      rw [← Finset.prod_union hdisj_UG₀, hU_split, ← hrpow_prod_nat U (-2 * σ), Nat.cast_prod]
    have h4L_pow : (4 * L₀) ^ U.card ≤ (4 * L₀) ^ (2 * K) :=
      pow_le_pow_right₀ (by linarith) hU_card
    have hM_rpow_le :
        (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
      have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
      have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
      calc (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ)
          ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hX_pos h4_pos) hM_prod_lo (by linarith)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
            rw [Real.div_rpow hX_pos.le h4_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
        _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith [hσ12]))
              (Real.rpow_nonneg hX_pos.le _)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
    rw [hcap_Q]
    calc ((4 * L₀) ^ (∑ G ∈ Q, G.card) * ∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) *
            ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))
        = ((4 * L₀) ^ (∑ G ∈ Q, G.card) * (4 * L₀) ^ G₀.card) *
            ((∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) *
              (∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) := by ring
      _ = (4 * L₀) ^ U.card * (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) := by
            rw [← pow_add, hcard_sum, hM_tot]
      _ ≤ (4 * L₀) ^ (2 * K) * (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) :=
            mul_le_mul h4L_pow hM_rpow_le (by positivity) (by positivity)
      _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ) := by ring
  let r_bin : Finset ι → ℝ → ℝ := fun G x => ‖P_bin G (x - η_fn x)‖ / cap_bin G
  set V'_th : ℝ := V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K))
  have hr_le1 : ∀ G ∈ Q, ∀ x : ℝ, 0 ≤ r_bin G x ∧ r_bin G x ≤ 1 := fun G hGQ x =>
    ⟨div_nonneg (norm_nonneg _) (hcap_pos G).le,
      (div_le_one (hcap_pos G)).mpr (hPbin_le_cap G hGQ (x - η_fn x))⟩
  have hr_prod_ge : ∀ x ∈ W_tup, V'_th * (X : ℝ) ^ (-α) ≤ ∏ G ∈ Q, r_bin G x := by
    intro x hx
    have hlarge_x := hW_large x hx
    change V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤ (X : ℝ) * ‖∏ q ∈ U, P_single q (x - η_fn x)‖ at hlarge_x
    rw [hprod_U_eq (x - η_fn x), norm_mul, norm_prod] at hlarge_x
    have hG₀_le :
        ‖∏ q ∈ G₀, P_single q (x - η_fn x)‖ ≤
          (4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ) := by
      rw [norm_prod]
      calc (∏ q ∈ G₀, ‖P_single q (x - η_fn x)‖)
          ≤ ∏ q ∈ G₀, (4 * L₀ * (M q : ℝ) ^ (-2 * σ)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q hq =>
              trivial_factor_dirSum_le_hb (hM1 q) (by linarith)
                (hF_bd q (hG₀_sub_U hq)) hσ0.le (x - η_fn x)
        _ = (4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hQ_eq :
        (∏ G ∈ Q, ‖P_bin G (x - η_fn x)‖) =
          (∏ G ∈ Q, cap_bin G) * (∏ G ∈ Q, r_bin G x) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun G _ => ?_
      dsimp only [r_bin]
      rw [mul_div_cancel₀ _ (hcap_pos G).ne']
    have hchain :
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) *
            (∏ G ∈ Q, r_bin G x) := by
      calc V_th * (X : ℝ) ^ (1 - 2 * σ - α)
          ≤ (X : ℝ) * ((∏ G ∈ Q, ‖P_bin G (x - η_fn x)‖) *
              ‖∏ q ∈ G₀, P_single q (x - η_fn x)‖) := hlarge_x
        _ ≤ (X : ℝ) * (((∏ G ∈ Q, cap_bin G) * (∏ G ∈ Q, r_bin G x)) *
              ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) := by
            rw [← hQ_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hG₀_le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              hX_pos.le
        _ = (X : ℝ) * ((∏ G ∈ Q, cap_bin G) *
              ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) *
              (∏ G ∈ Q, r_bin G x) := by ring
        _ ≤ (X : ℝ) * (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ)) *
              (∏ G ∈ Q, r_bin G x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcap_prod_le hX_pos.le)
              (Finset.prod_nonneg fun G hGQ => (hr_le1 G hGQ x).1)
        _ = (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * ((X : ℝ) * (X : ℝ) ^ (-2 * σ))) *
              (∏ G ∈ Q, r_bin G x) := by ring
        _ = (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) *
              (∏ G ∈ Q, r_bin G x) := by
            have hX1s : (X : ℝ) * (X : ℝ) ^ (-2 * σ) = (X : ℝ) ^ (1 - 2 * σ) := by
              calc (X : ℝ) * (X : ℝ) ^ (-2 * σ)
                  = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
                _ = (X : ℝ) ^ ((1 : ℝ) + -2 * σ) := (Real.rpow_add hX_pos _ _).symm
                _ = (X : ℝ) ^ (1 - 2 * σ) := by congr 1; ring
            rw [hX1s]
    have hden_pos :
        0 < ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ) := by
      have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
      positivity
    rw [show V'_th * (X : ℝ) ^ (-α) =
        (V_th * (X : ℝ) ^ (1 - 2 * σ - α)) /
          (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) by
      dsimp only [V'_th]
      have hsplit_a : (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [hsplit_a]
      have hX_ne : (X : ℝ) ^ (1 - 2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      have h4_ne : ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) ≠ 0 := by
        have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
        positivity
      field_simp [hX_ne, h4_ne]]
    exact (div_le_iff₀ hden_pos).mpr hchain
  have hr_single_ge : ∀ G ∈ Q, ∀ x ∈ W_tup, (X : ℝ) ^ (-1 : ℝ) ≤ r_bin G x := by
    intro G hGQ x hx
    have h1 : (X : ℝ) ^ (-1 : ℝ) ≤ V'_th * (X : ℝ) ^ (-α) := by
      calc (X : ℝ) ^ (-1 : ℝ)
          ≤ (X : ℝ) ^ (-(δ * α / 4) + -α) :=
            Real.rpow_le_rpow_of_exponent_le hX_gt1.le
              (by nlinarith only [hα0, hα12, hδ0, hδ_lt12])
        _ = (X : ℝ) ^ (-(δ * α / 4)) * (X : ℝ) ^ (-α) := Real.rpow_add hX_pos _ _
        _ ≤ V'_th * (X : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right hV_ratio (Real.rpow_nonneg hX_pos.le _)
    have h2 : (∏ H ∈ Q, r_bin H x) ≤ r_bin G x := by
      rw [← Finset.mul_prod_erase Q (fun H => r_bin H x) hGQ]
      have her_le1 : (∏ H ∈ Q.erase G, r_bin H x) ≤ 1 := by
        calc (∏ H ∈ Q.erase G, r_bin H x)
            ≤ ∏ _H ∈ Q.erase G, (1 : ℝ) :=
              Finset.prod_le_prod (fun H hH => (hr_le1 H (Finset.mem_of_mem_erase hH) x).1)
                (fun H hH => (hr_le1 H (Finset.mem_of_mem_erase hH) x).2)
          _ = 1 := Finset.prod_const_one
      exact mul_le_of_le_one_right (hr_le1 G hGQ x).1 her_le1
    exact h1.trans ((hr_prod_ge x hx).trans h2)
  set J_X : ℕ := ⌊Real.log (X : ℝ)⌋₊ + 1
  have hJX_pos : 0 < J_X := Nat.succ_pos _
  have hJX_le : (J_X : ℝ) ≤ 4 * Real.log (4 * (X : ℝ)) := by
    dsimp only [J_X]; push_cast
    have h1 : (⌊Real.log (X : ℝ)⌋₊ : ℝ) ≤ Real.log (X : ℝ) := Nat.floor_le hlogX_pos.le
    have h2 : Real.log (X : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log hX_pos (by linarith)
    linarith
  let cell_of : ℝ → (Q.attach → Fin J_X) := fun x ⟨G, _⟩ =>
    ⟨min (J_X - 1) ⌊-Real.log (r_bin G x)⌋₊, by omega⟩
  have hcells_ne : (Finset.univ : Finset (Q.attach → Fin J_X)).Nonempty :=
    ⟨fun _ => ⟨0, hJX_pos⟩, Finset.mem_univ _⟩
  obtain ⟨c_star, _, hc_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Q.attach → Fin J_X))
      (fun c => (W_tup.filter (fun x => cell_of x = c)).card) hcells_ne
  let W_cell : Finset ℝ := W_tup.filter (fun x => cell_of x = c_star)
  have hWcell_sub : W_cell ⊆ W_tup := Finset.filter_subset _ _
  have hW_card_le_cells : W_tup.card ≤ J_X ^ (2 * K) * W_cell.card := by
    have hfib :
        W_tup.card =
          ∑ c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)),
            (W_tup.filter (fun x => cell_of x = c)).card :=
      (Finset.card_eq_sum_card_fiberwise (f := cell_of)
        (s := W_tup) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hcard_univ :
        (Finset.univ : Finset (Q.attach → Fin J_X)).card ≤ J_X ^ (2 * K) := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_attach]
      exact Nat.pow_le_pow_right hJX_pos hQ_card_le
    calc W_tup.card
        = ∑ c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)),
            (W_tup.filter (fun x => cell_of x = c)).card := hfib
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)), W_cell.card :=
          Finset.sum_le_sum fun c hc => hc_max c hc
      _ = (Finset.univ : Finset (Q.attach → Fin J_X)).card * W_cell.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ J_X ^ (2 * K) * W_cell.card := Nat.mul_le_mul_right _ hcard_univ
  have hWcell_ne : W_cell.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hzero : W_cell.card = 0 := by omega
    rw [hzero, mul_zero] at hW_card_le_cells
    have := Finset.card_pos.mpr hW_ne
    omega
  have hcell_bounds : ∀ x ∈ W_cell, ∀ (G : Finset ι) (hGQ : G ∈ Q),
      Real.exp (-(((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) + 1)) ≤ r_bin G x ∧
      r_bin G x ≤ Real.exp (-((c_star ⟨G, hGQ⟩ : ℕ) : ℝ)) := by
    intro x hx G hGQ
    obtain ⟨hx_tup, hc_eq⟩ := Finset.mem_filter.mp hx
    have hr_pos : 0 < r_bin G x :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) (hr_single_ge G hGQ x hx_tup)
    have hr_le : r_bin G x ≤ 1 := (hr_le1 G hGQ x).2
    have hneg_log_nn : 0 ≤ -Real.log (r_bin G x) :=
      neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le)
    have hneg_log_hi : -Real.log (r_bin G x) ≤ Real.log (X : ℝ) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos (-1 : ℝ))
        (hr_single_ge G hGQ x hx_tup)
      rw [Real.log_rpow hX_pos] at hl
      linarith
    have hfl_le_JX : ⌊-Real.log (r_bin G x)⌋₊ ≤ J_X - 1 := by
      dsimp only [J_X]; rw [Nat.add_sub_cancel]; exact Nat.floor_mono hneg_log_hi
    have hk_eq : (c_star ⟨G, hGQ⟩ : ℕ) = ⌊-Real.log (r_bin G x)⌋₊ := by
      have hcongr := congrArg (fun f : Q.attach → Fin J_X => (f ⟨G, hGQ⟩ : ℕ)) hc_eq
      dsimp only [cell_of] at hcongr
      rw [← hcongr, min_eq_right hfl_le_JX]
    have hlo_k : ((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) ≤ -Real.log (r_bin G x) := by
      rw [hk_eq]; exact Nat.floor_le hneg_log_nn
    have hhi_k : -Real.log (r_bin G x) < ((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    rw [← Real.exp_log hr_pos]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  -- Step 3: Homogeneous weighted pigeonhole directly on `S_a ≤ α + δ` (zero additive `a_norm` shift!).
  let a_raw : Finset ι → ℝ := fun G =>
    if h : G ∈ Q then ((c_star ⟨G, h⟩ : ℕ) : ℝ) / Real.log (X : ℝ) else 0
  have ha_raw_nn : ∀ G ∈ Q, 0 ≤ a_raw G := fun G hGQ => by
    dsimp only [a_raw]; rw [dif_pos hGQ]; positivity
  set S_a : ℝ := ∑ G ∈ Q, a_raw G
  have hSa_le : S_a ≤ α + δ := by
    obtain ⟨x₀, hx₀⟩ := hWcell_ne
    have hx₀_tup : x₀ ∈ W_tup := hWcell_sub hx₀
    have hprod_le_exp : (∏ G ∈ Q, r_bin G x₀) ≤ (X : ℝ) ^ (-S_a) := by
      calc (∏ G ∈ Q, r_bin G x₀)
          = ∏ g ∈ Q.attach, r_bin g.1 x₀ := (Finset.prod_attach Q (fun G => r_bin G x₀)).symm
        _ ≤ ∏ g ∈ Q.attach, Real.exp (-((c_star g : ℕ) : ℝ)) :=
            Finset.prod_le_prod (fun g _ => (hr_le1 g.1 g.2 x₀).1)
              (fun g _ => (hcell_bounds x₀ hx₀ g.1 g.2).2)
        _ = Real.exp (∑ g ∈ Q.attach, (-((c_star g : ℕ) : ℝ))) := (Real.exp_sum _ _).symm
        _ = (X : ℝ) ^ (-S_a) := by
            rw [Real.rpow_def_of_pos hX_pos]
            congr 1
            have hsum_att :
                (∑ g ∈ Q.attach, (-((c_star g : ℕ) : ℝ))) = -(Real.log (X : ℝ) * S_a) := by
              dsimp only [S_a, a_raw]
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
                ← Finset.sum_attach Q (fun G => if h : G ∈ Q then
                  Real.log (X : ℝ) * (((c_star ⟨G, h⟩ : ℕ) : ℝ) / Real.log (X : ℝ)) else 0)]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [dif_pos g.2, mul_div_cancel₀ _ hlogX_pos.ne']
            rw [hsum_att]; ring
    have hchain_x : (X : ℝ) ^ (-(α + δ)) ≤ (X : ℝ) ^ (-S_a) := by
      calc (X : ℝ) ^ (-(α + δ))
          ≤ (X : ℝ) ^ (-(δ * α / 4) + -α) :=
            Real.rpow_le_rpow_of_exponent_le hX_gt1.le
              (by nlinarith only [hα0, hα12, hδ0])
        _ = (X : ℝ) ^ (-(δ * α / 4)) * (X : ℝ) ^ (-α) := Real.rpow_add hX_pos _ _
        _ ≤ V'_th * (X : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right hV_ratio (Real.rpow_nonneg hX_pos.le _)
        _ ≤ ∏ G ∈ Q, r_bin G x₀ := hr_prod_ge x₀ hx₀_tup
        _ ≤ (X : ℝ) ^ (-S_a) := hprod_le_exp
    have hlog_cmp := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hchain_x
    rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at hlog_cmp
    have hneg_le : -(α + δ) ≤ -S_a := le_of_mul_le_mul_left hlog_cmp hlogX_pos
    linarith
  have hγ_pos : ∀ G ∈ Q, 0 < ∑ q ∈ G, w_X q := fun G hGQ =>
    lt_of_lt_of_le hδ0 (hQ_info G hGQ).2.2.1
  obtain ⟨G_star, hGs_mem, hGs_pig⟩ :=
    exists_weighted_pigeonhole hQ_ne (fun G => ∑ q ∈ G, w_X q) a_raw
      (by positivity : 0 ≤ α + δ) hγ_pos hSa_le
  set γ_star : ℝ := ∑ q ∈ G_star, w_X q
  have hγs_lo : δ ≤ γ_star := (hQ_info G_star hGs_mem).2.2.1
  have hγs_hi : γ_star ≤ θ + 2 * δ := (hQ_info G_star hGs_mem).2.2.2
  have ha_star_le : a_raw G_star ≤ ((α + δ) / (1 - 2 * δ)) * γ_star := by
    have hdiv_le : (α + δ) / (∑ G ∈ Q, ∑ q ∈ G, w_X q) ≤ (α + δ) / (1 - 2 * δ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hQ_tot
    exact hGs_pig.trans (mul_le_mul_of_nonneg_right hdiv_le (by linarith))
  -- Step 4: Thin `W_cell` by `(2 X^δ + 2)` and establish power-raised grouped factor bounds.
  obtain ⟨W', hW'_sub, hWcell_card, hW'_sep⟩ :=
    exists_oneSeparated_shifted_subset_hb W_cell
      (fun x hx y hy => hW_sep x (hWcell_sub hx) y (hWcell_sub hy))
      η_fn (Real.rpow_nonneg hX_pos.le δ)
      (fun x hx => hη_bd x (hWcell_sub hx))
  have hWtup_card :
      (W_tup.card : ℝ) ≤
        (4 : ℝ) ^ (2 * K + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) *
          (X : ℝ) ^ δ * (W'.card : ℝ) := by
    have h1 : (W_tup.card : ℝ) ≤ ((J_X ^ (2 * K) : ℕ) : ℝ) * (W_cell.card : ℝ) := by
      exact_mod_cast hW_card_le_cells
    have h2 : ((J_X ^ (2 * K) : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
      rw [Nat.cast_pow, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg J_X) hJX_le _
    have h3 : 2 * (X : ℝ) ^ δ + 2 ≤ 4 * (X : ℝ) ^ δ := by linarith [hXδ_gt2]
    calc (W_tup.card : ℝ)
        ≤ ((J_X ^ (2 * K) : ℕ) : ℝ) * (W_cell.card : ℝ) := h1
      _ ≤ ((4 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
            ((4 * (X : ℝ) ^ δ) * (W'.card : ℝ)) :=
          mul_le_mul h2
            (hWcell_card.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ (2 * K + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) *
            (X : ℝ) ^ δ * (W'.card : ℝ) := by
          rw [pow_succ]; ring
  have hW'_Tbd : ∀ x ∈ W', |x - η_fn x| ≤ 2 * (X : ℝ) ^ θ := by
    intro x hx'
    have hx_tup : x ∈ W_tup := hWcell_sub (hW'_sub hx')
    have hx_abs : |x| ≤ (X : ℝ) ^ θ := abs_le.mpr (hW_band x hx_tup)
    have hη_x : |η_fn x| ≤ (X : ℝ) ^ δ := hη_bd x hx_tup
    have hδ_le_θ : (X : ℝ) ^ δ ≤ (X : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
    have htri := abs_sub x (η_fn x)
    linarith
  have hGs_sub_U : G_star ⊆ U := (hQ_info G_star hGs_mem).2.1
  have hGs_card_le : G_star.card ≤ 2 * K := (Finset.card_le_card hGs_sub_U).trans hU_card
  have hMG_eq_Xpow : ((2 ^ (∑ q ∈ G_star, e q) : ℕ) : ℝ) = (X : ℝ) ^ γ_star := by
    have hpeq : 2 ^ (∑ q ∈ G_star, e q) = M_bin G_star :=
      (Finset.prod_pow_eq_pow_sum G_star e 2).symm
    rw [hpeq]
    dsimp only [M_bin, M, γ_star, w_X]
    rw [Real.rpow_def_of_pos hX_pos, ← Finset.sum_div,
      mul_div_cancel₀ _ hlogX_pos.ne', Nat.cast_prod,
      ← Real.log_prod (fun q _ => (Nat.cast_pos.mpr (Nat.one_le_pow _ 2 (by norm_num))).ne'),
      Real.exp_log (Finset.prod_pos fun q _ => Nat.cast_pos.mpr (Nat.one_le_pow _ 2 (by norm_num)))]
  have hsum_e_ge1 : 1 ≤ ∑ q ∈ G_star, e q := by
    by_contra h0
    have heq0 : ∑ q ∈ G_star, e q = 0 := by omega
    have h1 : ((2 ^ (∑ q ∈ G_star, e q) : ℕ) : ℝ) = 1 := by rw [heq0]; norm_num
    have h2 : 2 < ((2 ^ (∑ q ∈ G_star, e q) : ℕ) : ℝ) := by
      rw [hMG_eq_Xpow]
      exact lt_of_lt_of_le hXδ_gt2 (Real.rpow_le_rpow_of_exponent_le hX_gt1.le hγs_lo)
    linarith
  have hMG_le_3X : ((2 ^ (∑ q ∈ G_star, e q) : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
    have hpeq : 2 ^ (∑ q ∈ G_star, e q) = ∏ q ∈ G_star, M q :=
      (Finset.prod_pow_eq_pow_sum G_star e 2).symm
    rw [hpeq]
    have hdiv : (∏ q ∈ G_star, M q) ∣ ∏ q ∈ U, M q :=
      Finset.prod_dvd_prod_of_subset G_star U M hGs_sub_U
    have hprod_pos : 0 < ∏ q ∈ U, M q := Finset.prod_pos fun q _ => hM1 q
    have hle_r : ((∏ q ∈ G_star, M q : ℕ) : ℝ) ≤ ((∏ q ∈ U, M q : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hdiv)
    rw [Nat.cast_prod] at hle_r
    exact hle_r.trans hM_prod_hi
  refine ⟨G_star, W', a_raw G_star, (hQ_info G_star hGs_mem).1, hGs_sub_U, hGs_card_le,
    hγs_lo, hγs_hi, ha_raw_nn G_star hGs_mem, ha_star_le, hWtup_card, hW'_sep, hW'_Tbd, ?_⟩
  intro g hg1 hg_max
  set E_bin : ℕ := g * ∑ q ∈ G_star, e q
  set D_card : ℕ := g * G_star.card
  let H_pow : ArithmeticFunction ℝ := ∏ p ∈ Finset.range g ×ˢ G_star, F p.2
  have hEbin1 : 1 ≤ E_bin := Nat.mul_pos hg1 hsum_e_ge1
  have hDcard_le : D_card ≤ D_max := by
    dsimp only [D_card, D_max]
    calc g * G_star.card ≤ G_max * (2 * K) := Nat.mul_le_mul hg_max hGs_card_le
      _ = 2 * G_max * K := by ring
  have h2E_eq : ((2 ^ E_bin : ℕ) : ℝ) = (X : ℝ) ^ ((g : ℝ) * γ_star) := by
    have hpow : (2 ^ E_bin : ℕ) = (2 ^ (∑ q ∈ G_star, e q)) ^ g := by
      dsimp only [E_bin]; rw [mul_comm, pow_mul]
    rw [hpow, Nat.cast_pow, hMG_eq_Xpow, ← Real.rpow_natCast ((X : ℝ) ^ γ_star),
      ← Real.rpow_mul hX_pos.le, mul_comm]
  have hBpow1_le : ((4 ^ D_card * 2 ^ E_bin + 1 : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ P_deg := by
    have h2E_le : ((2 ^ E_bin : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ G_max := by
      have hpow : (2 ^ E_bin : ℕ) = (2 ^ (∑ q ∈ G_star, e q)) ^ g := by
        dsimp only [E_bin]; rw [mul_comm, pow_mul]
      rw [hpow, Nat.cast_pow]
      calc (((2 ^ (∑ q ∈ G_star, e q) : ℕ) : ℝ)) ^ g
          ≤ (4 * (X : ℝ)) ^ g :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [hMG_le_3X, hX_pos]) g
        _ ≤ (4 * (X : ℝ)) ^ G_max :=
            pow_le_pow_right₀ (by linarith) hg_max
    have h4D_le : ((4 ^ D_card : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * G_max * K) := by
      rw [Nat.cast_pow]
      calc (4 : ℝ) ^ D_card
          ≤ (4 : ℝ) ^ (2 * G_max * K) := pow_le_pow_right₀ (by norm_num) hDcard_le
        _ ≤ (4 * (X : ℝ)) ^ (2 * G_max * K) :=
            pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hprod_le :
        ((4 ^ D_card * 2 ^ E_bin : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * G_max * K + G_max) := by
      rw [Nat.cast_mul, pow_add]
      exact mul_le_mul h4D_le h2E_le (Nat.cast_nonneg _) (by positivity)
    have hdeg_le : 2 * G_max * K + G_max + 1 ≤ P_deg := by
      dsimp only [P_deg]
      have : G_max * 1 ≤ G_max * K := Nat.mul_le_mul_left G_max hK1
      nlinarith
    have hstep :
        ((4 ^ D_card * 2 ^ E_bin + 1 : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * G_max * K + G_max + 1) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have h1_le : (1 : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * G_max * K + G_max) :=
        one_le_pow₀ (by linarith)
      have h4X_ge2 : (2 : ℝ) ≤ 4 * (X : ℝ) := by linarith
      nlinarith only [hprod_le, h1_le, h4X_ge2]
    exact hstep.trans (pow_le_pow_right₀ (by linarith) hdeg_le)
  obtain ⟨hHpow_div, hHpow_dir⟩ :=
    pow_prod_support_and_dirSum G_star e F g
      (fun q hq => hlow q (hGs_sub_U hq))
      (fun q hq => hhigh q (hGs_sub_U hq))
      (by linarith : 0 ≤ L₀)
      (fun q hq => hF_bd q (hGs_sub_U hq))
  have hHpow_coeff :
      ∀ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
        |H_pow n| ≤ C_bin * L₀ ^ D_max * (X : ℝ) ^ (δ / 8) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ 2 (by norm_num)) hn_lo
    have hn_r : (n : ℝ) ≤ (4 * (X : ℝ)) ^ P_deg := by
      have h1 : (n : ℝ) ≤ ((4 ^ D_card * 2 ^ E_bin + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      exact h1.trans hBpow1_le
    have hdiv_n :
        (n.divisors.card : ℝ) ≤
          (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) * (X : ℝ) ^ ((P_deg : ℝ) * ε_div) := by
      have hd := hCd_bd n (by omega)
      calc (n.divisors.card : ℝ)
          ≤ C_d * (n : ℝ) ^ ε_div := hd
        _ ≤ C_d1 * (((4 * (X : ℝ)) ^ P_deg) ^ ε_div) :=
            mul_le_mul (le_max_left C_d 1)
              (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_r hε_pos.le)
              (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
        _ = (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) * (X : ℝ) ^ ((P_deg : ℝ) * ε_div) := by
            rw [← Real.rpow_natCast (4 * (X : ℝ)), ← Real.rpow_mul (by positivity),
              Real.mul_rpow (by norm_num) hX_pos.le]
            ring
    have hbase1 : 1 ≤ (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) *
        (X : ℝ) ^ ((P_deg : ℝ) * ε_div) * L₀ := by
      have h1 : 1 ≤ (4 : ℝ) ^ ((P_deg : ℝ) * ε_div) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : 1 ≤ (X : ℝ) ^ ((P_deg : ℝ) * ε_div) :=
        Real.one_le_rpow hX_gt1.le (by positivity)
      have h12 : 1 ≤ C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div) :=
        one_le_mul_of_one_le_of_one_le hCd1_ge1 h1
      have h123 : 1 ≤ C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div) * (X : ℝ) ^ ((P_deg : ℝ) * ε_div) :=
        one_le_mul_of_one_le_of_one_le h12 h2
      exact one_le_mul_of_one_le_of_one_le h123 hL₀1
    have hX_pow_eq : (((X : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max) = (X : ℝ) ^ (δ / 8) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
      congr 1
      dsimp only [ε_div]
      have hD_ne : (D_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hP_ne : (P_deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hD_ne, hP_ne] <;> ring
    calc |H_pow n|
        ≤ ((n.divisors.card : ℝ) * L₀) ^ D_card := hHpow_div n
      _ ≤ (((C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) *
            (X : ℝ) ^ ((P_deg : ℝ) * ε_div)) * L₀) ^ D_card :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdiv_n (by linarith)) _
      _ ≤ (((C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) *
            (X : ℝ) ^ ((P_deg : ℝ) * ε_div)) * L₀) ^ D_max :=
          pow_le_pow_right₀ hbase1 hDcard_le
      _ = ((C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max) * L₀ ^ D_max *
            (((X : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ C_bin * L₀ ^ D_max * (X : ℝ) ^ (δ / 8) := by
          rw [hX_pow_eq]
          have hc : (C_d1 * (4 : ℝ) ^ ((P_deg : ℝ) * ε_div)) ^ D_max ≤ C_bin := by
            dsimp only [C_bin]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (by positivity))
            (Real.rpow_nonneg hX_pos.le _)
  have hHpow_low :
      ∀ x ∈ W',
        Real.exp (-(G_max : ℝ)) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) *
            (X : ℝ) ^ (-(g : ℝ) * a_raw G_star) ≤
          ‖∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
            ((H_pow n : ℝ) : ℂ) *
              (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖ := by
    intro x hx'
    have hx_cell : x ∈ W_cell := hW'_sub hx'
    rw [hHpow_dir σ (x - η_fn x), norm_pow]
    have hcell_lo := (hcell_bounds x hx_cell G_star hGs_mem).1
    have hexp_split :
        Real.exp (-(((c_star ⟨G_star, hGs_mem⟩ : ℕ) : ℝ) + 1)) =
          Real.exp (-1) * (X : ℝ) ^ (-a_raw G_star) := by
      dsimp only [a_raw]
      rw [dif_pos hGs_mem, Real.rpow_def_of_pos hX_pos, ← Real.exp_add]
      congr 1
      field_simp [hlogX_pos.ne'] <;> ring
    rw [hexp_split] at hcell_lo
    dsimp only [r_bin] at hcell_lo
    have h1 : Real.exp (-1) * cap_bin G_star * (X : ℝ) ^ (-a_raw G_star) ≤
        ‖P_bin G_star (x - η_fn x)‖ := by
      have hm := (le_div_iff₀ (hcap_pos G_star)).mp hcell_lo
      linarith
    have hpow_g := pow_le_pow_left₀ (by positivity) h1 g
    -- Simplify `(Real.exp (-1) * cap_bin G_star * X ^ (-a_raw G_star)) ^ g` and lower-bound by
    -- dropping `(4 * L₀) ^ D_card ≥ 1` and replacing `exp(-g)` with `exp(-G_max)`:
    have hcap_g :
        (cap_bin G_star) ^ g = (4 * L₀) ^ D_card * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) := by
      dsimp only [cap_bin, D_card]
      rw [mul_pow, ← pow_mul, mul_comm G_star.card g]
      congr 1
      have hpeq : M_bin G_star = 2 ^ (∑ q ∈ G_star, e q) :=
        Finset.prod_pow_eq_pow_sum G_star e 2
      have hpow_nat : (2 ^ E_bin : ℕ) = (M_bin G_star) ^ g := by
        rw [hpeq]; dsimp only [E_bin]; rw [mul_comm, pow_mul]
      rw [hpow_nat, Nat.cast_pow, ← Real.rpow_natCast ((M_bin G_star : ℝ) ^ (-2 * σ)),
        ← Real.rpow_natCast (M_bin G_star : ℝ) g,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
    have hexp_g : (Real.exp (-1)) ^ g = Real.exp (-(g : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hXa_g : ((X : ℝ) ^ (-a_raw G_star)) ^ g = (X : ℝ) ^ (-(g : ℝ) * a_raw G_star) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
      congr 1; ring
    have hlhs_eq :
        (Real.exp (-1) * cap_bin G_star * (X : ℝ) ^ (-a_raw G_star)) ^ g =
          (Real.exp (-(g : ℝ)) * (4 * L₀) ^ D_card) *
            (((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_raw G_star)) := by
      rw [mul_pow, mul_pow, hexp_g, hcap_g, hXa_g]; ring
    rw [hlhs_eq] at hpow_g
    have hexp_mono : Real.exp (-(G_max : ℝ)) ≤ Real.exp (-(g : ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hg_max))
    have h4L_ge1 : (1 : ℝ) ≤ (4 * L₀) ^ D_card := one_le_pow₀ (by linarith)
    have hfac_ge : Real.exp (-(G_max : ℝ)) ≤ Real.exp (-(g : ℝ)) * (4 * L₀) ^ D_card := by
      calc Real.exp (-(G_max : ℝ)) = Real.exp (-(G_max : ℝ)) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-(g : ℝ)) * (4 * L₀) ^ D_card :=
            mul_le_mul hexp_mono h4L_ge1 zero_le_one (Real.exp_pos _).le
    calc Real.exp (-(G_max : ℝ)) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) *
            (X : ℝ) ^ (-(g : ℝ) * a_raw G_star)
        = Real.exp (-(G_max : ℝ)) *
            (((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_raw G_star)) := by ring
      _ ≤ (Real.exp (-(g : ℝ)) * (4 * L₀) ^ D_card) *
            (((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_raw G_star)) :=
          mul_le_mul_of_nonneg_right hfac_ge (by positivity)
      _ ≤ ‖P_bin G_star (x - η_fn x)‖ ^ g := hpow_g
  exact ⟨hEbin1, hDcard_le, h2E_eq, hBpow1_le, hHpow_coeff, hHpow_low⟩

/-- `ζ`-free discrete Montgomery–Vaughan bound on `W'` for any power-raised grouped bin `H_pow`
produced by `extract_winning_bin_for_subbandwidth_tuple`. -/
private lemma card_W'_grouped_L2_power_le
    {σ α' θ δ : ℝ} (hσ0 : 0 < σ) (hθ0 : 0 < θ)
    {K G_max : ℕ} {C_bin : ℝ} (hCbin1 : 1 ≤ C_bin)
    {X E_bin D_card g : ℕ} (hX16 : 16 ≤ X)
    (hEbin1 : 1 ≤ E_bin) (hDcard_le : D_card ≤ 2 * G_max * K)
    (H_pow : ArithmeticFunction ℝ) {L₀ γ_star a_star : ℝ} (hL₀1 : 1 ≤ L₀)
    (ha_le : a_star ≤ α' * γ_star)
    (h2E_eq : ((2 ^ E_bin : ℕ) : ℝ) = (X : ℝ) ^ ((g : ℝ) * γ_star))
    (hBpow1_le : ((4 ^ D_card * 2 ^ E_bin + 1 : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (3 * G_max * K + 2))
    (hH_coeff : ∀ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
      |H_pow n| ≤ C_bin * L₀ ^ (2 * G_max * K) * (X : ℝ) ^ (δ / 8))
    (W' : Finset ℝ) (η_fn : ℝ → ℝ)
    (hW'_sep : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|)
    (hW'_Tbd : ∀ x ∈ W', |x - η_fn x| ≤ 2 * (X : ℝ) ^ θ)
    (hW'_low : ∀ x ∈ W',
      Real.exp (-(G_max : ℝ)) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) *
          (X : ℝ) ^ (-(g : ℝ) * a_star) ≤
        ‖∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
          ((H_pow n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) :
    (W'.card : ℝ) ≤
      (1024 * ((4 ^ (2 * G_max * K) : ℕ) : ℝ) ^ 2 * ((3 * G_max * K + 4 : ℕ) : ℝ) ^ 2 *
        Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2) *
        L₀ ^ (4 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2 *
        (X : ℝ) ^
          (max (2 * α' * ((g : ℝ) * (γ_star / θ)))
               (1 - (1 - 2 * α') * ((g : ℝ) * (γ_star / θ))) * θ + δ / 4) := by
  set D_max : ℕ := 2 * G_max * K
  set P_deg : ℕ := 3 * G_max * K + 2
  set M_pow : ℕ := 2 ^ E_bin
  set B_pow : ℕ := 4 ^ D_card * M_pow
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hMpow1 : 1 ≤ M_pow := Nat.one_le_pow _ 2 (by norm_num)
  have hMpow_pos : (0 : ℝ) < (M_pow : ℝ) := Nat.cast_pos.mpr hMpow1
  have hMB_pow : M_pow ≤ B_pow := by
    dsimp only [B_pow]
    have : 1 ≤ 4 ^ D_card := Nat.one_le_pow _ 4 (by norm_num)
    nlinarith
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      nlinarith only [hX16_r, he1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  set E_pow : ℝ :=
    ((4 ^ D_max : ℕ) : ℝ) * C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4)
  have hEpow_nn : 0 ≤ E_pow := by dsimp only [E_pow]; positivity
  have hH_l2 : ∑ n ∈ Finset.Icc M_pow B_pow, (H_pow n) ^ 2 ≤ E_pow * (M_pow : ℝ) := by
    have hpt : ∀ n ∈ Finset.Icc M_pow B_pow,
        (H_pow n) ^ 2 ≤ C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4) := by
      intro n hn
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hH_coeff n hn) 2
      rw [sq_abs] at h1
      refine h1.trans_eq ?_
      have hX_sq : ((X : ℝ) ^ (δ / 8)) ^ 2 = (X : ℝ) ^ (δ / 4) := by
        rw [sq, ← Real.rpow_add hX_pos]; congr 1; ring
      have hL_sq : (L₀ ^ D_max) ^ 2 = L₀ ^ (2 * D_max) := by
        rw [← pow_mul, mul_comm D_max 2]
      calc (C_bin * L₀ ^ D_max * (X : ℝ) ^ (δ / 8)) ^ 2
          = C_bin ^ 2 * (L₀ ^ D_max) ^ 2 * ((X : ℝ) ^ (δ / 8)) ^ 2 := by ring
        _ = C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4) := by rw [hL_sq, hX_sq]
    have hcard_icc : ((Finset.Icc M_pow B_pow).card : ℝ) ≤ ((4 ^ D_max : ℕ) : ℝ) * (M_pow : ℝ) := by
      have h1 : (Finset.Icc M_pow B_pow).card ≤ 4 ^ D_max * M_pow := by
        rw [Nat.card_Icc]; dsimp only [B_pow]
        have : 4 ^ D_card ≤ 4 ^ D_max := Nat.pow_le_pow_right (by norm_num) hDcard_le
        have : 4 ^ D_card * M_pow ≤ 4 ^ D_max * M_pow := Nat.mul_le_mul_right M_pow this
        omega
      exact_mod_cast h1
    calc (∑ n ∈ Finset.Icc M_pow B_pow, (H_pow n) ^ 2)
        ≤ ∑ _n ∈ Finset.Icc M_pow B_pow,
            (C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4)) :=
          Finset.sum_le_sum hpt
      _ = ((Finset.Icc M_pow B_pow).card : ℝ) *
            (C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((4 ^ D_max : ℕ) : ℝ) * (M_pow : ℝ)) *
            (C_bin ^ 2 * L₀ ^ (2 * D_max) * (X : ℝ) ^ (δ / 4)) :=
          mul_le_mul_of_nonneg_right hcard_icc (by positivity)
      _ = E_pow * (M_pow : ℝ) := by dsimp only [E_pow]; ring
  set T_max : ℝ := 2 * (X : ℝ) ^ θ
  have hT1 : 1 ≤ T_max := by
    dsimp only [T_max]
    have : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_gt1.le hθ0.le
    linarith
  set U_floor : ℝ :=
    Real.exp (-(G_max : ℝ)) * (M_pow : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_star)
  have hU_pos : 0 < U_floor := by dsimp only [U_floor]; positivity
  have hmv := card_levelSet_groupedFactor_le_hb hσ0.le hMpow1 hMB_pow H_pow hEpow_nn hH_l2
    W' η_fn hT1 hU_pos hW'_sep hW'_Tbd hW'_low
  set C_win : ℝ := 512 * ((4 ^ D_max : ℕ) : ℝ) * ((P_deg + 2 : ℕ) : ℝ) ^ 2
  have hwin_le :
      (2 * T_max + 1 + 4 * ((B_pow + 1 : ℕ) : ℝ) * (1 + Real.log ((B_pow + 1 : ℕ) : ℝ))) *
        (1 + 2 * Real.log ((B_pow + 1 : ℕ) : ℝ)) ≤
      C_win * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_pow : ℝ)) := by
    have hBp1_pos : (0 : ℝ) < ((B_pow + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlog_Bp1 :
        Real.log ((B_pow + 1 : ℕ) : ℝ) ≤ (P_deg : ℝ) * Real.log (4 * (X : ℝ)) := by
      have hl := Real.log_le_log hBp1_pos hBpow1_le
      rwa [Real.log_pow] at hl
    have hBp1_le2 : ((B_pow + 1 : ℕ) : ℝ) ≤ 2 * ((4 ^ D_max : ℕ) : ℝ) * (M_pow : ℝ) := by
      dsimp only [B_pow]; push_cast
      have h4_le : (4 : ℝ) ^ D_card ≤ (4 : ℝ) ^ D_max :=
        pow_le_pow_right₀ (by norm_num) hDcard_le
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ D_max := one_le_pow₀ (by norm_num)
      have hM_ge1 : (1 : ℝ) ≤ (M_pow : ℝ) := Nat.one_le_cast.mpr hMpow1
      nlinarith only [h4_le, h4_ge1, hM_ge1]
    have h4D_ge1 : (1 : ℝ) ≤ ((4 ^ D_max : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
    have hP_nn : (0 : ℝ) ≤ (P_deg : ℝ) := Nat.cast_nonneg _
    have hXθ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_gt1.le hθ0.le
    have hc_P2 : ((P_deg + 2 : ℕ) : ℝ) = (P_deg : ℝ) + 2 := by push_cast; ring
    have hf1 :
        2 * T_max + 1 + 4 * ((B_pow + 1 : ℕ) : ℝ) * (1 + Real.log ((B_pow + 1 : ℕ) : ℝ)) ≤
          16 * ((4 ^ D_max : ℕ) : ℝ) * ((P_deg + 2 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) ^ θ + (M_pow : ℝ)) := by
      rw [hc_P2]; dsimp only [T_max]
      have hprod_log :
          ((B_pow + 1 : ℕ) : ℝ) * (1 + Real.log ((B_pow + 1 : ℕ) : ℝ)) ≤
            (2 * ((4 ^ D_max : ℕ) : ℝ) * (M_pow : ℝ)) *
              (((P_deg : ℝ) + 2) * Real.log (4 * (X : ℝ))) :=
        mul_le_mul hBp1_le2 (by linarith [hlog4X_ge2, hlog_Bp1]) (by positivity) (by positivity)
      have hbig : (5 : ℝ) ≤
          8 * ((4 ^ D_max : ℕ) : ℝ) * ((P_deg : ℝ) + 2) * Real.log (4 * (X : ℝ)) := by
        nlinarith only [h4D_ge1, hP_nn, hlog4X_ge2]
      have haux :
          4 * (X : ℝ) ^ θ + 1 ≤
            8 * ((4 ^ D_max : ℕ) : ℝ) * ((P_deg : ℝ) + 2) *
              Real.log (4 * (X : ℝ)) * (X : ℝ) ^ θ := by
        nlinarith only [hbig, hXθ_ge1]
      nlinarith only [hprod_log, haux]
    have hf2 :
        1 + 2 * Real.log ((B_pow + 1 : ℕ) : ℝ) ≤
          32 * ((P_deg + 2 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
      rw [hc_P2]; nlinarith only [hlog4X_ge2, hlog_Bp1, hP_nn]
    calc (2 * T_max + 1 + 4 * ((B_pow + 1 : ℕ) : ℝ) * (1 + Real.log ((B_pow + 1 : ℕ) : ℝ))) *
            (1 + 2 * Real.log ((B_pow + 1 : ℕ) : ℝ))
        ≤ (16 * ((4 ^ D_max : ℕ) : ℝ) * ((P_deg + 2 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) ^ θ + (M_pow : ℝ))) *
            (32 * ((P_deg + 2 : ℕ) : ℝ) * Real.log (4 * (X : ℝ))) :=
          mul_le_mul hf1 hf2 (by positivity) (by positivity)
      _ = C_win * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_pow : ℝ)) := by
          dsimp only [C_win]; ring
  have hratio_eq :
      (M_pow : ℝ) ^ (-1 - 4 * σ) / U_floor ^ 2 =
        Real.exp (2 * (G_max : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) * (X : ℝ) ^ (2 * (g : ℝ) * a_star) := by
    dsimp only [U_floor]
    have hM_split : (M_pow : ℝ) ^ (-1 - 4 * σ) = (M_pow : ℝ) ^ (-1 : ℝ) * (M_pow : ℝ) ^ (-4 * σ) := by
      rw [← Real.rpow_add hMpow_pos]; congr 1; ring
    have hM_sq : ((M_pow : ℝ) ^ (-2 * σ)) ^ 2 = (M_pow : ℝ) ^ (-4 * σ) := by
      rw [sq, ← Real.rpow_add hMpow_pos]; congr 1; ring
    have hX_sq : ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2 = (X : ℝ) ^ (-(2 * (g : ℝ) * a_star)) := by
      rw [sq, ← Real.rpow_add hX_pos]; congr 1; ring
    have hexp_sq : (Real.exp (-(G_max : ℝ))) ^ 2 = (Real.exp (2 * (G_max : ℝ)))⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have hM_ne : (M_pow : ℝ) ^ (-4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hMpow_pos _).ne'
    have hX_ne : (X : ℝ) ^ (-(2 * (g : ℝ) * a_star)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have he_ne : Real.exp (2 * (G_max : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    calc (M_pow : ℝ) ^ (-1 - 4 * σ) /
            (Real.exp (-(G_max : ℝ)) * (M_pow : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2
        = ((M_pow : ℝ) ^ (-1 : ℝ) * (M_pow : ℝ) ^ (-4 * σ)) /
            ((Real.exp (-(G_max : ℝ))) ^ 2 * ((M_pow : ℝ) ^ (-2 * σ)) ^ 2 *
              ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2) := by
          rw [hM_split]; ring
      _ = Real.exp (2 * (G_max : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
            ((X : ℝ) ^ (-(2 * (g : ℝ) * a_star)))⁻¹ := by
          rw [hM_sq, hX_sq, hexp_sq]
          field_simp [hM_ne, hX_ne, he_ne]
      _ = Real.exp (2 * (G_max : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
            (X : ℝ) ^ (2 * (g : ℝ) * a_star) := by
          rw [← Real.rpow_neg hX_pos.le, neg_neg]
  set u : ℝ := γ_star / θ
  have hgu_eq : (g : ℝ) * γ_star = ((g : ℝ) * u) * θ := by
    dsimp only [u]; field_simp [hθ0.ne']
  have h2ga_le : 2 * (g : ℝ) * a_star ≤ (2 * α' * ((g : ℝ) * u)) * θ := by
    have hg_nn : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    have h1 : 2 * (g : ℝ) * a_star ≤ 2 * (g : ℝ) * (α' * γ_star) :=
      mul_le_mul_of_nonneg_left ha_le (by positivity)
    have h2 : 2 * (g : ℝ) * (α' * γ_star) = (2 * α' * ((g : ℝ) * u)) * θ := by
      calc 2 * (g : ℝ) * (α' * γ_star) = 2 * α' * ((g : ℝ) * γ_star) := by ring
        _ = (2 * α' * ((g : ℝ) * u)) * θ := by rw [hgu_eq]; ring
    linarith
  set E_dom : ℝ :=
    max (2 * α' * ((g : ℝ) * u)) (1 - (1 - 2 * α') * ((g : ℝ) * u))
  have hdom_sum :
      ((X : ℝ) ^ θ + (M_pow : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
        (X : ℝ) ^ (2 * (g : ℝ) * a_star) ≤
      2 * (X : ℝ) ^ (E_dom * θ) := by
    have hdist :
        ((X : ℝ) ^ θ + (M_pow : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
          (X : ℝ) ^ (2 * (g : ℝ) * a_star) =
        (X : ℝ) ^ (θ - ((g : ℝ) * u) * θ + 2 * (g : ℝ) * a_star) +
          (X : ℝ) ^ (2 * (g : ℝ) * a_star) := by
      rw [add_mul, add_mul, Real.rpow_neg_one, mul_inv_cancel₀ hMpow_pos.ne', one_mul]
      congr 1
      dsimp only [M_pow]
      rw [h2E_eq, hgu_eq, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos,
        ← Real.rpow_add hX_pos]
      congr 1; ring
    have hd_diag : (2 * α' * ((g : ℝ) * u)) * θ ≤ E_dom * θ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hθ0.le
    have hd_off : (1 - (1 - 2 * α') * ((g : ℝ) * u)) * θ ≤ E_dom * θ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hθ0.le
    have ht1 : (X : ℝ) ^ (θ - ((g : ℝ) * u) * θ + 2 * (g : ℝ) * a_star) ≤ (X : ℝ) ^ (E_dom * θ) :=
      Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
    have ht2 : (X : ℝ) ^ (2 * (g : ℝ) * a_star) ≤ (X : ℝ) ^ (E_dom * θ) :=
      Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
    rw [hdist]; linarith
  have h1 :
      (W'.card : ℝ) ≤
        C_win * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_pow : ℝ)) *
          E_pow * ((M_pow : ℝ) ^ (-1 - 4 * σ) / U_floor ^ 2) := by
    refine hmv.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_le hEpow_nn)
        (Real.rpow_nonneg hMpow_pos.le _))
      (sq_nonneg U_floor)
  rw [hratio_eq] at h1
  have h2 :
      C_win * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_pow : ℝ)) *
          E_pow * (Real.exp (2 * (G_max : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
            (X : ℝ) ^ (2 * (g : ℝ) * a_star)) =
        (C_win * ((4 ^ D_max : ℕ) : ℝ) * Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2 *
          L₀ ^ (2 * D_max) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (δ / 4)) *
          (((X : ℝ) ^ θ + (M_pow : ℝ)) * (M_pow : ℝ) ^ (-1 : ℝ) *
            (X : ℝ) ^ (2 * (g : ℝ) * a_star)) := by
    dsimp only [E_pow]; ring
  rw [h2] at h1
  calc (W'.card : ℝ)
      ≤ (C_win * ((4 ^ D_max : ℕ) : ℝ) * Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2 *
          L₀ ^ (2 * D_max) * (Real.log (4 * (X : ℝ))) ^ 2 * (X : ℝ) ^ (δ / 4)) *
          (2 * (X : ℝ) ^ (E_dom * θ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hdom_sum (by dsimp only [C_win]; positivity))
    _ = (1024 * ((4 ^ (2 * G_max * K) : ℕ) : ℝ) ^ 2 * ((3 * G_max * K + 4 : ℕ) : ℝ) ^ 2 *
          Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2) *
          L₀ ^ (4 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2 *
          (X : ℝ) ^ (E_dom * θ + δ / 4) := by
        have hrpow_join :
            (X : ℝ) ^ (δ / 4) * (X : ℝ) ^ (E_dom * θ) = (X : ℝ) ^ (E_dom * θ + δ / 4) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        have h2D : 2 * (2 * G_max * K) = 4 * G_max * K := by ring
        have hP2 : 3 * G_max * K + 2 + 2 = 3 * G_max * K + 4 := by omega
        rw [← hrpow_join]
        dsimp only [C_win, D_max, P_deg]
        rw [h2D, hP2]
        ring

/-- Guth–Maynard large-values bound on `W'` for any power-raised grouped bin `H_pow` produced by
`extract_winning_bin_for_subbandwidth_tuple`. -/
private lemma card_W'_grouped_GM_power_le
    {σ α' θ δ : ℝ} (hσ0 : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {K G_max : ℕ} {C_bin C_GM : ℝ} (hCbin1 : 1 ≤ C_bin) (hCGM_pos : 0 < C_GM)
    (hGM_card : ∀ {σ₀ : ℝ}, 0 ≤ σ₀ →
      ∀ {E_b : ℕ}, 1 ≤ E_b →
      ∀ (D_c : ℕ) (H_p : ArithmeticFunction ℝ) {B_m : ℝ},
      1 ≤ B_m →
      (∀ n ∈ Finset.Icc (2 ^ E_b) (4 ^ D_c * 2 ^ E_b), |H_p n| ≤ B_m) →
      ∀ (W₀ : Finset ℝ) (η₀ : ℝ → ℝ) {T_m U_p : ℝ},
      1 ≤ T_m → 0 < U_p →
      (∀ x ∈ W₀, ∀ y ∈ W₀, x ≠ y → 1 ≤ |(x - η₀ x) - (y - η₀ y)|) →
      (∀ x ∈ W₀, |x - η₀ x| ≤ T_m) →
      (∀ x ∈ W₀,
        U_p ≤
          ‖∑ n ∈ Finset.Icc (2 ^ E_b) (4 ^ D_c * 2 ^ E_b),
            ((H_p n : ℝ) : ℂ) *
              (n : ℂ) ^ (-((1 + 2 * σ₀ : ℝ) : ℂ) + ((x - η₀ x : ℝ) : ℂ) * Complex.I)‖) →
      (W₀.card : ℝ) ≤
        C_GM * (((2 * D_c + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (4 * D_c)) *
          (2 * T_m) ^ δ * B_m ^ 4 *
          (((2 ^ E_b : ℕ) : ℝ) ^ (-4 * σ₀) / U_p ^ 2 +
            ((2 ^ E_b : ℕ) : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ₀) / U_p ^ 4 +
            (2 * T_m) * ((2 ^ E_b : ℕ) : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ₀) / U_p ^ 4))
    {X E_bin D_card g : ℕ} (hX16 : 16 ≤ X)
    (hEbin1 : 1 ≤ E_bin) (hDcard_le : D_card ≤ 2 * G_max * K)
    (H_pow : ArithmeticFunction ℝ) {L₀ γ_star a_star : ℝ} (hL₀1 : 1 ≤ L₀)
    (ha_le : a_star ≤ α' * γ_star)
    (h2E_eq : ((2 ^ E_bin : ℕ) : ℝ) = (X : ℝ) ^ ((g : ℝ) * γ_star))
    (hH_coeff : ∀ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
      |H_pow n| ≤ C_bin * L₀ ^ (2 * G_max * K) * (X : ℝ) ^ (δ / 8))
    (W' : Finset ℝ) (η_fn : ℝ → ℝ)
    (hW'_sep : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|)
    (hW'_Tbd : ∀ x ∈ W', |x - η_fn x| ≤ 2 * (X : ℝ) ^ θ)
    (hW'_low : ∀ x ∈ W',
      Real.exp (-(G_max : ℝ)) * ((2 ^ E_bin : ℕ) : ℝ) ^ (-2 * σ) *
          (X : ℝ) ^ (-(g : ℝ) * a_star) ≤
        ‖∑ n ∈ Finset.Icc (2 ^ E_bin) (4 ^ D_card * 2 ^ E_bin),
          ((H_pow n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) :
    (W'.card : ℝ) ≤
      (24 * C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
        Real.exp (4 * (G_max : ℝ)) * C_bin ^ 4) *
        L₀ ^ (8 * G_max * K) *
        (X : ℝ) ^
          (max (2 * α' * ((g : ℝ) * (γ_star / θ)))
               (max ((4 * α' - 2 / 5) * ((g : ℝ) * (γ_star / θ)))
                    (1 - (8 / 5 - 4 * α') * ((g : ℝ) * (γ_star / θ)))) * θ +
            (3 / 2 : ℝ) * δ) := by
  set D_max : ℕ := 2 * G_max * K
  set M_pow : ℕ := 2 ^ E_bin
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hMpow_pos : (0 : ℝ) < (M_pow : ℝ) := Nat.cast_pos.mpr (Nat.one_le_pow _ 2 (by norm_num))
  set B_max : ℝ := C_bin * L₀ ^ D_max * (X : ℝ) ^ (δ / 8)
  have hBmax1 : 1 ≤ B_max := by
    dsimp only [B_max]
    have h1 : 1 ≤ L₀ ^ D_max := one_le_pow₀ hL₀1
    have h2 : 1 ≤ (X : ℝ) ^ (δ / 8) := Real.one_le_rpow hX_gt1.le (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCbin1 h1) h2
  set T_max : ℝ := 2 * (X : ℝ) ^ θ
  have hT1 : 1 ≤ T_max := by
    dsimp only [T_max]
    have : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_gt1.le hθ0.le
    linarith
  set U_floor : ℝ :=
    Real.exp (-(G_max : ℝ)) * (M_pow : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_star)
  have hU_pos : 0 < U_floor := by dsimp only [U_floor]; positivity
  have hgm := hGM_card hσ0.le hEbin1 D_card H_pow hBmax1 hH_coeff
    W' η_fn hT1 hU_pos hW'_sep hW'_Tbd hW'_low
  -- Bound the prefactors `(2 D_card + 1)^5`, `4^{4 D_card}`, `(2 T_max)^δ`, and `B_max^4`:
  have hR5_le : (((2 * D_card + 1 : ℕ) : ℝ) ^ 5) ≤ (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by dsimp only [D_max] at hDcard_le; omega)) 5
  have h4D_le : (4 : ℝ) ^ (4 * D_card) ≤ (4 : ℝ) ^ (8 * G_max * K) :=
    pow_le_pow_right₀ (by norm_num) (by dsimp only [D_max] at hDcard_le; omega)
  have h2T_pow : (2 * T_max) ^ δ ≤ 4 * (X : ℝ) ^ δ := by
    dsimp only [T_max]
    rw [show 2 * (2 * (X : ℝ) ^ θ) = (4 : ℝ) * (X : ℝ) ^ θ by ring,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _),
      ← Real.rpow_mul hX_pos.le]
    have h4_le : (4 : ℝ) ^ δ ≤ 4 := by
      calc (4 : ℝ) ^ δ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 4 := Real.rpow_one 4
    have hX_le : (X : ℝ) ^ (θ * δ) ≤ (X : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by nlinarith only [hθ1, hδ0])
    exact mul_le_mul h4_le hX_le (Real.rpow_nonneg hX_pos.le _) (by norm_num)
  have hBmax4 : B_max ^ 4 = C_bin ^ 4 * L₀ ^ (8 * G_max * K) * (X : ℝ) ^ (δ / 2) := by
    dsimp only [B_max, D_max]
    have hL4 : (L₀ ^ (2 * G_max * K)) ^ 4 = L₀ ^ (8 * G_max * K) := by
      rw [← pow_mul]; congr 1; ring
    have hX4 : ((X : ℝ) ^ (δ / 8)) ^ 4 = (X : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
    calc (C_bin * L₀ ^ (2 * G_max * K) * (X : ℝ) ^ (δ / 8)) ^ 4
        = C_bin ^ 4 * (L₀ ^ (2 * G_max * K)) ^ 4 * ((X : ℝ) ^ (δ / 8)) ^ 4 := by ring
      _ = C_bin ^ 4 * L₀ ^ (8 * G_max * K) * (X : ℝ) ^ (δ / 2) := by rw [hL4, hX4]
  -- Evaluate the three bracket ratios against `U_floor^2` and `U_floor^4`:
  set u : ℝ := γ_star / θ
  have hgu_eq : (g : ℝ) * γ_star = ((g : ℝ) * u) * θ := by
    dsimp only [u]; field_simp [hθ0.ne']
  have hga_le : (g : ℝ) * a_star ≤ α' * (((g : ℝ) * u) * θ) := by
    have h1 : (g : ℝ) * a_star ≤ (g : ℝ) * (α' * γ_star) :=
      mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg g)
    have h2 : (g : ℝ) * (α' * γ_star) = α' * (((g : ℝ) * u) * θ) := by
      calc (g : ℝ) * (α' * γ_star) = α' * ((g : ℝ) * γ_star) := by ring
        _ = α' * (((g : ℝ) * u) * θ) := by rw [hgu_eq]
    linarith
  set E_gm_dom : ℝ :=
    max (2 * α' * ((g : ℝ) * u))
      (max ((4 * α' - 2 / 5) * ((g : ℝ) * u))
           (1 - (8 / 5 - 4 * α') * ((g : ℝ) * u)))
  have hbr1 :
      (M_pow : ℝ) ^ (-4 * σ) / U_floor ^ 2 ≤
        Real.exp (4 * (G_max : ℝ)) * (X : ℝ) ^ (E_gm_dom * θ) := by
    dsimp only [U_floor]
    have hM_sq : ((M_pow : ℝ) ^ (-2 * σ)) ^ 2 = (M_pow : ℝ) ^ (-4 * σ) := by
      rw [sq, ← Real.rpow_add hMpow_pos]; congr 1; ring
    have hX_sq : ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2 = (X : ℝ) ^ (-(2 * (g : ℝ) * a_star)) := by
      rw [sq, ← Real.rpow_add hX_pos]; congr 1; ring
    have hexp_sq : (Real.exp (-(G_max : ℝ))) ^ 2 = (Real.exp (2 * (G_max : ℝ)))⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have hM_ne : (M_pow : ℝ) ^ (-4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hMpow_pos _).ne'
    have hX_ne : (X : ℝ) ^ (-(2 * (g : ℝ) * a_star)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have he_ne : Real.exp (2 * (G_max : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    have heq1 :
        (M_pow : ℝ) ^ (-4 * σ) /
            (Real.exp (-(G_max : ℝ)) * (M_pow : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2 =
          Real.exp (2 * (G_max : ℝ)) * (X : ℝ) ^ (2 * (g : ℝ) * a_star) := by
      calc _ = (M_pow : ℝ) ^ (-4 * σ) /
                ((Real.exp (-(G_max : ℝ))) ^ 2 * ((M_pow : ℝ) ^ (-2 * σ)) ^ 2 *
                  ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 2) := by ring
        _ = Real.exp (2 * (G_max : ℝ)) * ((X : ℝ) ^ (-(2 * (g : ℝ) * a_star)))⁻¹ := by
            rw [hM_sq, hX_sq, hexp_sq]; field_simp [hM_ne, hX_ne, he_ne]
        _ = Real.exp (2 * (G_max : ℝ)) * (X : ℝ) ^ (2 * (g : ℝ) * a_star) := by
            rw [← Real.rpow_neg hX_pos.le, neg_neg]
    rw [heq1]
    have hexp_le : Real.exp (2 * (G_max : ℝ)) ≤ Real.exp (4 * (G_max : ℝ)) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (G_max : ℝ) := Nat.cast_nonneg _; linarith)
    have hdom1 : (2 * α' * ((g : ℝ) * u)) * θ ≤ E_gm_dom * θ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hθ0.le
    exact mul_le_mul hexp_le
      (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith))
      (Real.rpow_nonneg hX_pos.le _) (Real.exp_pos _).le
  have hU4_eq :
      ∀ (c_m : ℝ),
        (M_pow : ℝ) ^ (c_m - 8 * σ) / U_floor ^ 4 =
          Real.exp (4 * (G_max : ℝ)) * (M_pow : ℝ) ^ c_m * (X : ℝ) ^ (4 * (g : ℝ) * a_star) := by
    intro c_m
    dsimp only [U_floor]
    have hM_sp : (M_pow : ℝ) ^ (c_m - 8 * σ) = (M_pow : ℝ) ^ c_m * (M_pow : ℝ) ^ (-8 * σ) := by
      rw [← Real.rpow_add hMpow_pos]; congr 1; ring
    have hM_4 : ((M_pow : ℝ) ^ (-2 * σ)) ^ 4 = (M_pow : ℝ) ^ (-8 * σ) := by
      rw [← Real.rpow_natCast ((M_pow : ℝ) ^ _), ← Real.rpow_mul hMpow_pos.le]; congr 1; push_cast; ring
    have hX_4 : ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 4 = (X : ℝ) ^ (-(4 * (g : ℝ) * a_star)) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]; congr 1; push_cast; ring
    have hexp_4 : (Real.exp (-(G_max : ℝ))) ^ 4 = (Real.exp (4 * (G_max : ℝ)))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    have hM_ne : (M_pow : ℝ) ^ (-8 * σ) ≠ 0 := (Real.rpow_pos_of_pos hMpow_pos _).ne'
    have hX_ne : (X : ℝ) ^ (-(4 * (g : ℝ) * a_star)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have he_ne : Real.exp (4 * (G_max : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    calc _ = ((M_pow : ℝ) ^ c_m * (M_pow : ℝ) ^ (-8 * σ)) /
              ((Real.exp (-(G_max : ℝ))) ^ 4 * ((M_pow : ℝ) ^ (-2 * σ)) ^ 4 *
                ((X : ℝ) ^ (-(g : ℝ) * a_star)) ^ 4) := by
            rw [hM_sp]; ring
      _ = Real.exp (4 * (G_max : ℝ)) * (M_pow : ℝ) ^ c_m *
            ((X : ℝ) ^ (-(4 * (g : ℝ) * a_star)))⁻¹ := by
          rw [hM_4, hX_4, hexp_4]; field_simp [hM_ne, hX_ne, he_ne]
      _ = Real.exp (4 * (G_max : ℝ)) * (M_pow : ℝ) ^ c_m *
            (X : ℝ) ^ (4 * (g : ℝ) * a_star) := by
          rw [← Real.rpow_neg hX_pos.le, neg_neg]
  have hbr2 :
      (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_floor ^ 4 ≤
        Real.exp (4 * (G_max : ℝ)) * (X : ℝ) ^ (E_gm_dom * θ) := by
    rw [hU4_eq (-(2 / 5 : ℝ))]
    have hM_pow_c :
        (M_pow : ℝ) ^ (-(2 / 5 : ℝ)) * (X : ℝ) ^ (4 * (g : ℝ) * a_star) =
          (X : ℝ) ^ (-(2 / 5 : ℝ) * (((g : ℝ) * u) * θ) + 4 * (g : ℝ) * a_star) := by
      dsimp only [M_pow]
      rw [h2E_eq, hgu_eq, ← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
      congr 1; ring
    rw [mul_assoc, hM_pow_c]
    have hdom2 : ((4 * α' - 2 / 5) * ((g : ℝ) * u)) * θ ≤ E_gm_dom * θ :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hθ0.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith))
      (Real.exp_pos _).le
  have hbr3 :
      (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_floor ^ 4 ≤
        4 * Real.exp (4 * (G_max : ℝ)) * (X : ℝ) ^ (E_gm_dom * θ) := by
    rw [mul_div_assoc, hU4_eq (-(8 / 5 : ℝ))]
    have hTM :
        (2 * T_max) * (Real.exp (4 * (G_max : ℝ)) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ)) *
            (X : ℝ) ^ (4 * (g : ℝ) * a_star)) =
          4 * Real.exp (4 * (G_max : ℝ)) *
            (X : ℝ) ^ (θ - (8 / 5 : ℝ) * (((g : ℝ) * u) * θ) + 4 * (g : ℝ) * a_star) := by
      dsimp only [T_max, M_pow]
      rw [h2E_eq, hgu_eq, ← Real.rpow_mul hX_pos.le]
      have hr_join :
          (X : ℝ) ^ θ * ((X : ℝ) ^ ((((g : ℝ) * u) * θ) * -(8 / 5 : ℝ)) *
              (X : ℝ) ^ (4 * (g : ℝ) * a_star)) =
            (X : ℝ) ^ (θ - (8 / 5 : ℝ) * (((g : ℝ) * u) * θ) + 4 * (g : ℝ) * a_star) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
      rw [← hr_join]; ring
    rw [hTM]
    have hdom3 : (1 - (8 / 5 - 4 * α') * ((g : ℝ) * u)) * θ ≤ E_gm_dom * θ :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hθ0.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith))
      (by positivity)
  have hbr_sum :
      (M_pow : ℝ) ^ (-4 * σ) / U_floor ^ 2 +
          (M_pow : ℝ) ^ (-(2 / 5 : ℝ) - 8 * σ) / U_floor ^ 4 +
          (2 * T_max) * (M_pow : ℝ) ^ (-(8 / 5 : ℝ) - 8 * σ) / U_floor ^ 4 ≤
        6 * Real.exp (4 * (G_max : ℝ)) * (X : ℝ) ^ (E_gm_dom * θ) := by
    linarith [hbr1, hbr2, hbr3]
  have hpref_le :
      C_GM * (((2 * D_card + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (4 * D_card)) *
          (2 * T_max) ^ δ * B_max ^ 4 ≤
        (4 * C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
          C_bin ^ 4 * L₀ ^ (8 * G_max * K)) * (X : ℝ) ^ ((3 / 2 : ℝ) * δ) := by
    rw [hBmax4]
    have hm1 :
        C_GM * (((2 * D_card + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (4 * D_card)) * (2 * T_max) ^ δ ≤
          C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
            (4 * (X : ℝ) ^ δ) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hR5_le hCGM_pos.le) h4D_le (by positivity) (by positivity))
        h2T_pow (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1
      (by positivity : 0 ≤ C_bin ^ 4 * L₀ ^ (8 * G_max * K) * (X : ℝ) ^ (δ / 2))
    refine hm2.trans_eq ?_
    have hr_join : (X : ℝ) ^ δ * (X : ℝ) ^ (δ / 2) = (X : ℝ) ^ ((3 / 2 : ℝ) * δ) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    rw [← hr_join]; ring
  calc (W'.card : ℝ)
      ≤ ((4 * C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
          C_bin ^ 4 * L₀ ^ (8 * G_max * K)) * (X : ℝ) ^ ((3 / 2 : ℝ) * δ)) *
          (6 * Real.exp (4 * (G_max : ℝ)) * (X : ℝ) ^ (E_gm_dom * θ)) :=
        hgm.trans (mul_le_mul hpref_le hbr_sum (by positivity) (by positivity))
    _ = (24 * C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
          Real.exp (4 * (G_max : ℝ)) * C_bin ^ 4) *
          L₀ ^ (8 * G_max * K) *
          (X : ℝ) ^ (E_gm_dom * θ + (3 / 2 : ℝ) * δ) := by
        have hr_join :
            (X : ℝ) ^ ((3 / 2 : ℝ) * δ) * (X : ℝ) ^ (E_gm_dom * θ) =
              (X : ℝ) ^ (E_gm_dom * θ + (3 / 2 : ℝ) * δ) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
        rw [← hr_join]; ring

/-- `ζ`-free power-raised sub-bandwidth tuple level-set bound achieving the multiplicative `L²`
exponent `l2MultExponent α' * θ + 4 * δ` (`α' = (α + δ) / (1 - 2 * δ)`). -/
private lemma card_powerRaised_tuple_levelSet_L2_le
    {σ α θ δ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ min (θ / 16) ((1 - 2 * α) / 16))
    {K : ℕ} (hK1 : 1 ≤ K) :
    let G_max : ℕ := ⌈2 * θ / δ⌉₊ + 2
    let α' : ℝ := (α + δ) / (1 - 2 * δ)
    ∃ C_tup : ℝ, 0 < C_tup ∧
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (e : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      U.card ≤ 2 * K →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (2 ^ e q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * 2 ^ e q)) →
      ∀ {X : ℕ}, 16 ≤ X →
      2 < (X : ℝ) ^ δ →
      (∀ q ∈ U, ((2 ^ e q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ)) →
      (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (X : ℝ) ^ (1 - δ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) →
      ∀ {L₀ : ℝ}, 1 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ (W_tup : Finset ℝ) (η_fn : ℝ → ℝ) {V_th : ℝ},
      0 < V_th →
      (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) →
      (∀ x ∈ W_tup, x ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ x ∈ W_tup, ∀ y ∈ W_tup, x ≠ y → 1 ≤ |x - y|) →
      (∀ x ∈ W_tup, |η_fn x| ≤ (X : ℝ) ^ δ) →
      (∀ x ∈ W_tup,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (2 ^ e q) (4 * 2 ^ e q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      (W_tup.card : ℝ) ≤
        C_tup * L₀ ^ (4 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          (X : ℝ) ^ (l2MultExponent α' * θ + 4 * δ) := by
  intro G_max α'
  have hG1 : 1 ≤ G_max := by dsimp only [G_max]; omega
  have hδ_1m2α : δ ≤ (1 - 2 * α) / 16 := hδ_hi.trans (min_le_right _ _)
  have hα'_pos : 0 < α' := by
    dsimp only [α']; exact div_pos (by linarith) (by linarith)
  have hα'_lt12 : α' < 1 / 2 := by
    dsimp only [α']
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  obtain ⟨C_bin, hCbin1, hextract⟩ :=
    extract_winning_bin_for_subbandwidth_tuple hσ0 hσ12 hα0 hα12 hθ0 hθ1 hδ0 hδ_hi hK1 hG1
  set C_l2 : ℝ :=
    1024 * ((4 ^ (2 * G_max * K) : ℕ) : ℝ) ^ 2 * ((3 * G_max * K + 4 : ℕ) : ℝ) ^ 2 *
      Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2
  set C_tup : ℝ := (4 : ℝ) ^ (2 * K + 1) * C_l2 + 1
  refine ⟨C_tup, by dsimp only [C_tup, C_l2]; positivity,
    fun {ι} _ U e F hU_card hlow hhigh {X} hX16 hXδ_gt2 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      {L₀} hL₀1 hF_bd W_tup η_fn {V_th} hV_pos hV_ratio hW_band hW_sep hη_bd hW_large => ?_⟩
  classical
  rcases W_tup.eq_empty_or_nonempty with rfl | hW_ne
  · simp; dsimp only [C_tup, C_l2]; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  obtain ⟨G_star, W', a_star, _, _, _, hγs_lo, hγs_hi, _, ha_star_le, hWtup_card,
      hW'_sep, hW'_Tbd, hpow_props⟩ :=
    hextract U e F hU_card hlow hhigh hX16 hXδ_gt2 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      hL₀1 hF_bd W_tup η_fn hV_pos hV_ratio hW_band hW_sep hη_bd hW_large hW_ne
  set γ_star : ℝ := ∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ)
  set η_u : ℝ := 2 * δ / θ
  set u : ℝ := γ_star / θ
  have hu_pos : 0 < u := div_pos (lt_of_lt_of_le hδ0 hγs_lo) hθ0
  have hu_hi : u ≤ 1 + η_u := by
    dsimp only [u, η_u]
    rw [div_le_iff₀ hθ0]
    have : (1 + 2 * δ / θ) * θ = θ + 2 * δ := by field_simp [hθ0.ne']
    linarith
  obtain ⟨r, hr_cap, _, _, hr_dom⟩ :=
    ((dyadicPowerRaising_guthMaynard_crossover_dominance hα'_pos hα'_lt12).2.2.2.2.2
      (by dsimp only [η_u]; positivity) hu_pos hu_hi).1
  set g : ℕ := 2 ^ r
  have hg1 : 1 ≤ g := Nat.one_le_pow _ 2 (by norm_num)
  have hg_max : g ≤ G_max := by
    have h2u : 2 / u ≤ 2 * θ / δ := by
      dsimp only [u]
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hδ0 hγs_lo
    have hG_ge : max 1 (2 / u) ≤ (G_max : ℝ) := by
      refine max_le ?_ ?_
      · exact Nat.one_le_cast.mpr hG1
      · refine h2u.trans ?_
        dsimp only [G_max]; push_cast; linarith [Nat.le_ceil (2 * θ / δ)]
    exact Nat.cast_le.mp (hr_cap.trans hG_ge)
  obtain ⟨hEbin1, hDcard_le, h2E_eq, hBpow1_le, hH_coeff, hW'_low⟩ := hpow_props hg1 hg_max
  have hW'_bd := card_W'_grouped_L2_power_le hσ0 hθ0 hCbin1 hX16 hEbin1 hDcard_le
    (∏ p ∈ Finset.range g ×ˢ G_star, F p.2) hL₀1 ha_star_le h2E_eq hBpow1_le hH_coeff
    W' η_fn hW'_sep hW'_Tbd hW'_low
  set E_dom : ℝ := max (2 * α' * ((g : ℝ) * u)) (1 - (1 - 2 * α') * ((g : ℝ) * u))
  have hexp_le : δ + (E_dom * θ + δ / 4) ≤ l2MultExponent α' * θ + 4 * δ := by
    have h1 : E_dom * θ ≤ (l2MultExponent α' + 2 * α' * η_u) * θ :=
      mul_le_mul_of_nonneg_right hr_dom hθ0.le
    have h2 : (l2MultExponent α' + 2 * α' * η_u) * θ =
        l2MultExponent α' * θ + 4 * α' * δ := by
      dsimp only [η_u]; field_simp [hθ0.ne'] <;> ring
    have h3 : 4 * α' * δ ≤ 2 * δ := by nlinarith only [hα'_lt12, hδ0]
    linarith
  calc (W_tup.card : ℝ)
      ≤ (4 : ℝ) ^ (2 * K + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) *
          (X : ℝ) ^ δ *
          (C_l2 * L₀ ^ (4 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2 *
            (X : ℝ) ^ (E_dom * θ + δ / 4)) :=
        hWtup_card.trans (mul_le_mul_of_nonneg_left hW'_bd (by positivity))
    _ = ((4 : ℝ) ^ (2 * K + 1) * C_l2) * L₀ ^ (4 * G_max * K) *
          (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          ((X : ℝ) ^ δ * (X : ℝ) ^ (E_dom * θ + δ / 4)) := by
        rw [pow_add (Real.log (4 * (X : ℝ))) (2 * K) 2]; ring
    _ ≤ C_tup * L₀ ^ (4 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          (X : ℝ) ^ (l2MultExponent α' * θ + 4 * δ) := by
        rw [← Real.rpow_add hX_pos]
        have hc : (4 : ℝ) ^ (2 * K + 1) * C_l2 ≤ C_tup := by dsimp only [C_tup]; linarith
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hX_gt1.le hexp_le)
          (Real.rpow_nonneg hX_pos.le _)
          (by dsimp only [C_tup, C_l2]; positivity)

/-- Hybrid Guth–Maynard / `L²` power-raised sub-bandwidth tuple level-set bound achieving the
multiplicative exponent `gmMultExponent α' * θ + 7 * δ` (`α' = (α + δ) / (1 - 2 * δ)`). -/
private lemma card_powerRaised_tuple_levelSet_GM_le
    {σ α θ δ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ min (θ / 16) ((1 - 2 * α) / 16))
    {K : ℕ} (hK1 : 1 ≤ K) :
    let G_max : ℕ := ⌈2 * θ / δ⌉₊ + 2
    let α' : ℝ := (α + δ) / (1 - 2 * δ)
    ∃ C_tup : ℝ, 0 < C_tup ∧
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (e : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      U.card ≤ 2 * K →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (2 ^ e q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * 2 ^ e q)) →
      ∀ {X : ℕ}, 16 ≤ X →
      2 < (X : ℝ) ^ δ →
      (∀ q ∈ U, ((2 ^ e q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ)) →
      (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (X : ℝ) ^ (1 - δ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) →
      ∀ {L₀ : ℝ}, 1 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ (W_tup : Finset ℝ) (η_fn : ℝ → ℝ) {V_th : ℝ},
      0 < V_th →
      (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) →
      (∀ x ∈ W_tup, x ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ x ∈ W_tup, ∀ y ∈ W_tup, x ≠ y → 1 ≤ |x - y|) →
      (∀ x ∈ W_tup, |η_fn x| ≤ (X : ℝ) ^ δ) →
      (∀ x ∈ W_tup,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (2 ^ e q) (4 * 2 ^ e q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      (W_tup.card : ℝ) ≤
        C_tup * L₀ ^ (8 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          (X : ℝ) ^ (gmMultExponent α' * θ + 7 * δ) := by
  intro G_max α'
  have hG1 : 1 ≤ G_max := by dsimp only [G_max]; omega
  have hδ_1m2α : δ ≤ (1 - 2 * α) / 16 := hδ_hi.trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := by linarith
  have hα'_pos : 0 < α' := by
    dsimp only [α']; exact div_pos (by linarith) (by linarith)
  have hα'_lt12 : α' < 1 / 2 := by
    dsimp only [α']
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  obtain ⟨C_bin, hCbin1, hextract⟩ :=
    extract_winning_bin_for_subbandwidth_tuple hσ0 hσ12 hα0 hα12 hθ0 hθ1 hδ0 hδ_hi hK1 hG1
  obtain ⟨C_GM, hCGM_pos, hGM_card⟩ := card_levelSet_groupedFactor_gm_le hδ0
  set C_l2 : ℝ :=
    1024 * ((4 ^ (2 * G_max * K) : ℕ) : ℝ) ^ 2 * ((3 * G_max * K + 4 : ℕ) : ℝ) ^ 2 *
      Real.exp (2 * (G_max : ℝ)) * C_bin ^ 2
  set C_gm : ℝ :=
    24 * C_GM * (((4 * G_max * K + 1 : ℕ) : ℝ) ^ 5) * ((4 : ℝ) ^ (8 * G_max * K)) *
      Real.exp (4 * (G_max : ℝ)) * C_bin ^ 4
  set C_tup : ℝ := (4 : ℝ) ^ (2 * K + 1) * (C_l2 + C_gm) + 1
  refine ⟨C_tup, by dsimp only [C_tup, C_l2, C_gm]; positivity,
    fun {ι} _ U e F hU_card hlow hhigh {X} hX16 hXδ_gt2 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      {L₀} hL₀1 hF_bd W_tup η_fn {V_th} hV_pos hV_ratio hW_band hW_sep hη_bd hW_large => ?_⟩
  classical
  rcases W_tup.eq_empty_or_nonempty with rfl | hW_ne
  · simp; dsimp only [C_tup, C_l2, C_gm]; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlog4X_ge1 : 1 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he1 := Real.exp_one_lt_d9
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 4 * (X : ℝ))
    rwa [Real.log_exp] at h
  obtain ⟨G_star, W', a_star, _, _, _, hγs_lo, hγs_hi, _, ha_star_le, hWtup_card,
      hW'_sep, hW'_Tbd, hpow_props⟩ :=
    hextract U e F hU_card hlow hhigh hX16 hXδ_gt2 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      hL₀1 hF_bd W_tup η_fn hV_pos hV_ratio hW_band hW_sep hη_bd hW_large hW_ne
  set γ_star : ℝ := ∑ q ∈ G_star, Real.log ((2 ^ e q : ℕ) : ℝ) / Real.log (X : ℝ)
  set η_u : ℝ := 2 * δ / θ
  set u : ℝ := γ_star / θ
  have hu_pos : 0 < u := div_pos (lt_of_lt_of_le hδ0 hγs_lo) hθ0
  have hu_hi : u ≤ 1 + η_u := by
    dsimp only [u, η_u]
    rw [div_le_iff₀ hθ0]
    have : (1 + 2 * δ / θ) * θ = θ + 2 * δ := by field_simp [hθ0.ne']
    linarith
  obtain ⟨r, hr_cap, _, _, hr_dom⟩ :=
    ((dyadicPowerRaising_guthMaynard_crossover_dominance hα'_pos hα'_lt12).2.2.2.2.2
      (by dsimp only [η_u]; positivity) hu_pos hu_hi).2
  set g : ℕ := 2 ^ r
  have hg1 : 1 ≤ g := Nat.one_le_pow _ 2 (by norm_num)
  have hg_max : g ≤ G_max := by
    have h2u : 2 / u ≤ 2 * θ / δ := by
      dsimp only [u]
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hδ0 hγs_lo
    have hG_ge : max 1 (2 / u) ≤ (G_max : ℝ) := by
      refine max_le (Nat.one_le_cast.mpr hG1) ?_
      refine h2u.trans ?_
      dsimp only [G_max]; push_cast; linarith [Nat.le_ceil (2 * θ / δ)]
    exact Nat.cast_le.mp (hr_cap.trans hG_ge)
  obtain ⟨hEbin1, hDcard_le, h2E_eq, hBpow1_le, hH_coeff, hW'_low⟩ := hpow_props hg1 hg_max
  have hW'_l2 := card_W'_grouped_L2_power_le hσ0 hθ0 hCbin1 hX16 hEbin1 hDcard_le
    (∏ p ∈ Finset.range g ×ˢ G_star, F p.2) hL₀1 ha_star_le h2E_eq hBpow1_le hH_coeff
    W' η_fn hW'_sep hW'_Tbd hW'_low
  have hW'_gm := card_W'_grouped_GM_power_le hσ0 hθ0 hθ1 hδ0 hδ_le1 hCbin1 hCGM_pos hGM_card
    hX16 hEbin1 hDcard_le (∏ p ∈ Finset.range g ×ˢ G_star, F p.2) hL₀1 ha_star_le h2E_eq
    hH_coeff W' η_fn hW'_sep hW'_Tbd hW'_low
  set E_l2_g : ℝ := max (2 * α' * ((g : ℝ) * u)) (1 - (1 - 2 * α') * ((g : ℝ) * u))
  set E_gm_g : ℝ :=
    max (2 * α' * ((g : ℝ) * u))
      (max ((4 * α' - 2 / 5) * ((g : ℝ) * u))
           (1 - (8 / 5 - 4 * α') * ((g : ℝ) * u)))
  -- Combine `hW'_l2` and `hW'_gm` into `(W'.card : ℝ) ≤ (C_l2 + C_gm) * L₀^(8 G_max K) * log^2 * X^(min E_l2_g E_gm_g * θ + (3/2) δ)`:
  have hW'_min :
      (W'.card : ℝ) ≤
        (C_l2 + C_gm) * L₀ ^ (8 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2 *
          (X : ℝ) ^ (min E_l2_g E_gm_g * θ + (3 / 2 : ℝ) * δ) := by
    rcases le_total E_l2_g E_gm_g with hle | hge
    · rw [min_eq_left hle]
      have hL_up : L₀ ^ (4 * G_max * K) ≤ L₀ ^ (8 * G_max * K) :=
        pow_le_pow_right₀ hL₀1 (by omega)
      have hX_up : (X : ℝ) ^ (E_l2_g * θ + δ / 4) ≤ (X : ℝ) ^ (E_l2_g * θ + (3 / 2 : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
      have hc_up : C_l2 ≤ C_l2 + C_gm := by dsimp only [C_gm]; linarith [show 0 ≤ C_gm by dsimp only [C_gm]; positivity]
      refine hW'_l2.trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hc_up hL_up (by positivity) (by dsimp only [C_l2, C_gm]; positivity))
          (by positivity))
        hX_up (Real.rpow_nonneg hX_pos.le _)
        (by dsimp only [C_l2, C_gm]; positivity)
    · rw [min_eq_right hge]
      have hlog_ge1 : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ 2 := one_le_pow₀ hlog4X_ge1
      have hc_up : C_gm ≤ C_l2 + C_gm := by linarith [show 0 ≤ C_l2 by dsimp only [C_l2]; positivity]
      refine hW'_gm.trans ?_
      calc C_gm * L₀ ^ (8 * G_max * K) * (X : ℝ) ^ (E_gm_g * θ + (3 / 2 : ℝ) * δ)
          = (C_gm * L₀ ^ (8 * G_max * K) * 1) * (X : ℝ) ^ (E_gm_g * θ + (3 / 2 : ℝ) * δ) := by ring
        _ ≤ ((C_l2 + C_gm) * L₀ ^ (8 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2) *
              (X : ℝ) ^ (E_gm_g * θ + (3 / 2 : ℝ) * δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_right hc_up (by positivity)) hlog_ge1
                zero_le_one (by dsimp only [C_l2, C_gm]; positivity))
              (Real.rpow_nonneg hX_pos.le _)
  have hexp_le :
      δ + (min E_l2_g E_gm_g * θ + (3 / 2 : ℝ) * δ) ≤ gmMultExponent α' * θ + 7 * δ := by
    have h1 : min E_l2_g E_gm_g * θ ≤ (gmMultExponent α' + 4 * α' * η_u) * θ :=
      mul_le_mul_of_nonneg_right hr_dom hθ0.le
    have h2 : (gmMultExponent α' + 4 * α' * η_u) * θ =
        gmMultExponent α' * θ + 8 * α' * δ := by
      dsimp only [η_u]; field_simp [hθ0.ne'] <;> ring
    have h3 : 8 * α' * δ ≤ 4 * δ := by nlinarith only [hα'_lt12, hδ0]
    linarith
  calc (W_tup.card : ℝ)
      ≤ (4 : ℝ) ^ (2 * K + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) *
          (X : ℝ) ^ δ *
          ((C_l2 + C_gm) * L₀ ^ (8 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ 2 *
            (X : ℝ) ^ (min E_l2_g E_gm_g * θ + (3 / 2 : ℝ) * δ)) :=
        hWtup_card.trans (mul_le_mul_of_nonneg_left hW'_min (by positivity))
    _ = ((4 : ℝ) ^ (2 * K + 1) * (C_l2 + C_gm)) * L₀ ^ (8 * G_max * K) *
          (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          ((X : ℝ) ^ δ * (X : ℝ) ^ (min E_l2_g E_gm_g * θ + (3 / 2 : ℝ) * δ)) := by
        rw [pow_add (Real.log (4 * (X : ℝ))) (2 * K) 2]; ring
    _ ≤ C_tup * L₀ ^ (8 * G_max * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          (X : ℝ) ^ (gmMultExponent α' * θ + 7 * δ) := by
        rw [← Real.rpow_add hX_pos]
        have hc : (4 : ℝ) ^ (2 * K + 1) * (C_l2 + C_gm) ≤ C_tup := by dsimp only [C_tup]; linarith
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hX_gt1.le hexp_le)
          (Real.rpow_nonneg hX_pos.le _)
          (by dsimp only [C_tup, C_l2, C_gm]; positivity)

/-- Unified `ζ`-free outer smoothed Heath–Brown reduction: given any sub-bandwidth tuple level-set
bound of exponent `E_tup` at collar/slack `0 < δ ≤ θ / 16` (`K = ⌈2 / θ⌉₊ + 2`), every `1`-separated
large-value set `S(X) ⊆ [-X^θ, X^θ]` satisfies `(S(X).card : ℝ) / X^{E_out} → 0` for any
`E_out > max δ E_tup`. -/
private lemma smoothedDyadic_largeValues_reduces_to_subbandwidth_tuples
    {σ α θ K₀ δ E_tup E_out : ℝ}
    (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (_hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK₀ : 0 < K₀)
    (hδ0 : 0 < δ) (hδ_θ16 : δ ≤ θ / 16)
    (hδ_lt_out : δ < E_out) (hEtup_lt_out : E_tup < E_out)
    {C_tup : ℝ} (hCtup_pos : 0 < C_tup) {d_L d_log : ℕ}
    (hcard_tup :
      let K : ℕ := ⌈2 / θ⌉₊ + 2
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (e : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      U.card ≤ 2 * K →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (2 ^ e q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * 2 ^ e q)) →
      ∀ {X : ℕ}, 16 ≤ X →
      2 < (X : ℝ) ^ δ →
      (∀ q ∈ U, ((2 ^ e q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ)) →
      (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (X : ℝ) ^ (1 - δ) ≤ (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) →
      (∏ q ∈ U, ((2 ^ e q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) →
      ∀ {L₀ : ℝ}, 1 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ (W_tup : Finset ℝ) (η_fn : ℝ → ℝ) {V_th : ℝ},
      0 < V_th →
      (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) →
      (∀ x ∈ W_tup, x ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ x ∈ W_tup, ∀ y ∈ W_tup, x ≠ y → 1 ≤ |x - y|) →
      (∀ x ∈ W_tup, |η_fn x| ≤ (X : ℝ) ^ δ) →
      (∀ x ∈ W_tup,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (2 ^ e q) (4 * 2 ^ e q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      (W_tup.card : ℝ) ≤
        C_tup * L₀ ^ d_L * (Real.log (4 * (X : ℝ))) ^ d_log * (X : ℝ) ^ E_tup)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ E_out) atTop (𝓝 0) := by
  classical
  set K : ℕ := ⌈2 / θ⌉₊ + 2
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_inv_lt : 1 / (K : ℝ) < θ / 2 := by
    have hK_gt : 2 / θ < (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 / θ)]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    rw [div_lt_div_iff₀ hK_pos zero_lt_two]
    have hm := (div_lt_iff₀ hθ0).mp hK_gt
    linarith
  set m_sp : ℕ := ⌈1 / δ⌉₊ + 1
  set A_sp : ℕ := 2 * m_sp + 2
  have hδ_Asp_ge2 : 2 ≤ δ * (A_sp : ℝ) := by
    have hm_ge : 1 / δ ≤ (m_sp : ℝ) := by
      dsimp only [m_sp]; push_cast; linarith [Nat.le_ceil (1 / δ)]
    have h1 : 1 ≤ δ * (m_sp : ℝ) := by have := (div_le_iff₀ hδ0).mp hm_ge; linarith
    have hA_cast : (A_sp : ℝ) = 2 * (m_sp : ℝ) + 2 := by dsimp only [A_sp]; push_cast; ring
    rw [hA_cast]; nlinarith only [h1, hδ0]
  obtain ⟨C_sp0, hCsp0_pos, hsp0⟩ :=
    allOrder_stationaryPhase_smoothDyadicFactor_le m_sp (ℓ := 0) (by omega)
  obtain ⟨C_sp1, hCsp1_pos, hsp1⟩ :=
    allOrder_stationaryPhase_smoothDyadicFactor_le m_sp (ℓ := 1) (by omega)
  set C_sp : ℝ := C_sp0 + C_sp1 + 1
  obtain ⟨C_mel, C_tail, hCmel_pos, hCtail_pos, hmellin_tr⟩ :=
    mellin_trunc_finset_prod_le_hb A_sp
  obtain ⟨C_sm, hCsm_pos, hsm_decay⟩ :=
    exists_bound_smoothDyadicMellinSymbol_strip (A_sp - 1)
      (c₀ := 1 - 2 * σ) (c₁ := 1 - 2 * σ) (by linarith) le_rfl
  set C_maj_hi : ℝ :=
    (K : ℝ) * (4 : ℝ) ^ (2 * K) * C_tup * (3 : ℝ) ^ d_L
  have hmaj_low :
      Tendsto (fun X : ℕ => (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ E_out) atTop (𝓝 0) := by
    have hexp_pos : 0 < E_out - δ := by linarith
    have h := ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul 8
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, mul_assoc, ← Real.rpow_add hX_pos]
    congr 2; ring
  have hmaj_hi :
      Tendsto (fun X : ℕ =>
        C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) /
          (X : ℝ) ^ (E_out - E_tup)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (2 * K + d_L + d_log)
        (by linarith : 0 < E_out - E_tup)).const_mul C_maj_hi
  have hmaj_tot :
      Tendsto (fun X : ℕ =>
        (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ E_out +
          C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) /
            (X : ℝ) ^ (E_out - E_tup)))
        atTop (𝓝 0) := by
    simpa using hmaj_low.add hmaj_hi
  have hlim_Xδ : Tendsto (fun X : ℕ => (X : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have hlim_Z : Tendsto (fun X : ℕ => (X : ℝ) ^ (θ - 1 / (K : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_sm : Tendsto (fun X : ℕ => (X : ℝ) ^ (2 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  set C_abs_over : ℝ :=
    ((2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1)) *
      (2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)
  have hlim_over :
      Tendsto (fun X : ℕ =>
        C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (4 * K + 2) (by linarith : 0 < 2 - α)).const_mul C_abs_over
  set C_vratio : ℝ :=
    (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀ + 1) *
      ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)
  have hlim_vratio :
      Tendsto (fun X : ℕ =>
        C_vratio * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (δ * α / 4)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (4 * K + 2) (by positivity : 0 < δ * α / 4)).const_mul C_vratio
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hmaj_tot
  filter_upwards [eventually_ge_atTop 16,
      hS_band, hS_sep, hS_large,
      hlim_Xδ.eventually_ge_atTop 3,
      hlim_Xδ.eventually_ge_atTop (((4 ^ (2 * K) : ℕ) : ℝ)),
      hlim_Z.eventually_ge_atTop ((3 : ℝ) ^ (1 / (K : ℝ)) + 2),
      hlim_sm.eventually_ge_atTop (2 * C_sm / K₀ + 1),
      hlim_over.eventually (Iic_mem_nhds (by positivity : 0 < K₀ / 8)),
      hlim_vratio.eventually (Iic_mem_nhds zero_lt_one)]
    with X hX16 hband hsep hlarge hXδ3 hXδ_4K hXZ hXsm hXover hXvrat
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      nlinarith only [hX16_r, he1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  let S_low : Finset ℝ := (S X).filter (fun ω => |ω| < 2 * (X : ℝ) ^ δ)
  let S_high : Finset ℝ := (S X).filter (fun ω => 2 * (X : ℝ) ^ δ ≤ |ω|)
  have hcard_split : ((S X).card : ℝ) ≤ (S_low.card : ℝ) + (S_high.card : ℝ) := by
    have hcov : S X ⊆ S_low ∪ S_high := fun ω hω => by
      by_cases hlt : |ω| < 2 * (X : ℝ) ^ δ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, not_lt.mp hlt⟩)
    exact_mod_cast ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _))
  have hSlow_card : (S_low.card : ℝ) ≤ 8 * (X : ℝ) ^ δ := by
    have h1 := card_oneSeparated_interval_le_hb S_low (by positivity : 0 ≤ 2 * (X : ℝ) ^ δ)
      (fun ω hω => abs_le.mp (le_of_lt (Finset.mem_filter.mp hω).2))
      (fun x hx y hy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    linarith [hXδ3]
  have hShigh_D_ge : ∀ ω ∈ S_high,
      (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ := by
    intro ω hω
    obtain ⟨hωS, hω_ge⟩ := Finset.mem_filter.mp hω
    set s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    have hsm_eq := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.2.2 X hX1 s_ω
    have h1ms : 1 - s_ω = ((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
      dsimp only [s_ω]; push_cast; ring
    have hsm_bd := hsm_decay (1 - 2 * σ) ⟨le_rfl, le_rfl⟩ ω
    rw [Nat.sub_add_cancel (by dsimp only [A_sp]; omega : 1 ≤ A_sp)] at hsm_bd
    have hω_pow : (X : ℝ) ^ 2 ≤ (1 + |ω|) ^ A_sp := by
      calc (X : ℝ) ^ 2 = (X : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ (X : ℝ) ^ (δ * (A_sp : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
        _ = ((X : ℝ) ^ δ) ^ A_sp := by rw [Real.rpow_mul hX_pos.le, Real.rpow_natCast]
        _ ≤ (1 + |ω|) ^ A_sp := pow_le_pow_left₀ (by positivity) (by linarith [hω_ge, hXδ3]) _
    have hS_norm :
        ‖smoothedDyadicSmoothMode s_ω X‖ ≤ (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [hsm_eq, h1ms, norm_mul, ← Complex.ofReal_natCast X,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I).re = 1 - 2 * σ := by simp
      rw [hre]
      have hsym_le :
          ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ ≤
            (K₀ / 2) * (X : ℝ) ^ (-α) := by
        calc ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖
            ≤ C_sm / (1 + |ω|) ^ A_sp := hsm_bd
          _ ≤ C_sm / (X : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left hCsm_pos.le (by positivity) hω_pow
          _ = (C_sm / (X : ℝ) ^ (2 - α)) * (X : ℝ) ^ (-α) := by
              rw [← Real.rpow_two, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                ← Real.rpow_neg hX_pos.le, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
              congr 2; ring
          _ ≤ (K₀ / 2) * (X : ℝ) ^ (-α) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
              rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]
              have hm := (div_le_iff₀ hK₀).mp (by linarith [hXsm] : 2 * C_sm / K₀ ≤ (X : ℝ) ^ (2 - α))
              linarith
      calc (X : ℝ) ^ (1 - 2 * σ) *
              ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖
          ≤ (X : ℝ) ^ (1 - 2 * σ) * ((K₀ / 2) * (X : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hsym_le (Real.rpow_nonneg hX_pos.le _)
        _ = (K₀ / 2) * ((X : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (-α)) := by ring
        _ = (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
    have htri := norm_sub_le
      (smoothedDyadicVonMangoldtMode s_ω X) (smoothedDyadicSmoothMode s_ω X)
    have hbig := hlarge ω hωS
    linarith
  set Z : ℕ := ⌊((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ))⌋₊ + 1
  set R : ℕ := Nat.log 2 (3 * X) + 1
  have hZ_lt_Xθ : (Z : ℝ) ≤ (X : ℝ) ^ θ := by
    have h1 : (Z : ℝ) ≤ ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)) + 1 := by
      dsimp only [Z]; push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)))]
    have h2 : ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)) + 1 ≤
        ((3 : ℝ) ^ (1 / (K : ℝ)) + 2) * (X : ℝ) ^ (1 / (K : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hX_pos.le]
      have : (1 : ℝ) ≤ (X : ℝ) ^ (1 / (K : ℝ)) :=
        Real.one_le_rpow hX_gt1.le (by positivity)
      linarith
    calc (Z : ℝ)
        ≤ ((3 : ℝ) ^ (1 / (K : ℝ)) + 2) * (X : ℝ) ^ (1 / (K : ℝ)) := h1.trans h2
      _ ≤ (X : ℝ) ^ (θ - 1 / (K : ℝ)) * (X : ℝ) ^ (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hXZ (Real.rpow_nonneg hX_pos.le _)
      _ = (X : ℝ) ^ θ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hZ_le_3X : Z ≤ 3 * X := by
    have hr : (Z : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ θ ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX_gt1.le hθ1).trans_eq (Real.rpow_one _)
      push_cast; linarith [hZ_lt_Xθ, h1]
    exact Nat.cast_le.mp hr
  have hR1_le : ((R + 1 : ℕ) : ℝ) ≤ 4 * Real.log (4 * (X : ℝ)) := by
    have hpow : 2 ^ (R - 1) ≤ 3 * X := by
      dsimp only [R]; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ (R - 1) ≤ 4 * (X : ℝ) := by
      have : ((2 ^ (R - 1) : ℕ) : ℝ) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hpow
      push_cast at this; linarith
    have hl := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hRm1 : ((R - 1 : ℕ) : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by
      have : (0 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hl, hlog2, this]
    have hR_ge1 : 1 ≤ R := by dsimp only [R]; omega
    rw [Nat.cast_sub hR_ge1, Nat.cast_one] at hRm1
    push_cast; linarith [hRm1, hlog4X_ge2]
  have hNtup_le :
      ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) ≤
        (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) := by
    have hlogZ_le : Nat.log 2 Z + 1 ≤ R + 1 :=
      Nat.add_le_add_right ((Nat.log_mono_right hZ_le_3X).trans (Nat.le_succ _)) 1
    have hcard_nat : Fintype.card (SmoothedHBTuple K Z R) ≤ K * (R + 1) ^ (2 * K) := by
      rw [Fintype.card_sigma]
      calc (∑ m : Fin K, Fintype.card
              ((Fin (K - (m : ℕ)) → Fin (Nat.log 2 Z + 1)) ×
                (Fin (K - (m : ℕ) - 1) → Fin (R + 1)) × Fin (R + 1)))
          ≤ ∑ _m : Fin K, (R + 1) ^ (2 * K) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hm_lt : (m : ℕ) < K := m.isLt
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_fin]
            have h1 : (Nat.log 2 Z + 1) ^ (K - (m : ℕ)) ≤ (R + 1) ^ (K - (m : ℕ)) :=
              Nat.pow_le_pow_left hlogZ_le _
            have h2 : (R + 1) ^ (K - (m : ℕ) - 1) * (R + 1) = (R + 1) ^ (K - (m : ℕ)) := by
              rw [← pow_succ, show K - (m : ℕ) - 1 + 1 = K - (m : ℕ) by omega]
            rw [mul_assoc, h2]
            calc (Nat.log 2 Z + 1) ^ (K - (m : ℕ)) * (R + 1) ^ (K - (m : ℕ))
                ≤ (R + 1) ^ (K - (m : ℕ)) * (R + 1) ^ (K - (m : ℕ)) :=
                  Nat.mul_le_mul_right _ h1
              _ = (R + 1) ^ (2 * (K - (m : ℕ))) := by rw [← pow_add]; congr 1; omega
              _ ≤ (R + 1) ^ (2 * K) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = K * (R + 1) ^ (2 * K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ)
        ≤ ((K * (R + 1) ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ = (K : ℝ) * (((R + 1 : ℕ) : ℝ) ^ (2 * K)) := by push_cast; ring
      _ ≤ (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR1_le _) (Nat.cast_nonneg K)
  set L₀ : ℝ := 3 * Real.log (4 * (X : ℝ))
  have hL₀1 : 1 ≤ L₀ := by dsimp only [L₀]; linarith
  let tupMode : SmoothedHBTuple K Z R → ℝ → ℂ := fun t ω =>
    ∑ n ∈ Finset.Icc X (3 * X),
      (((∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          smoothedHBTupleFactor t q) n : ℝ) : ℂ) *
        ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
  have hD_decomp : ∀ ω : ℝ,
      smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X =
        ∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω := by
    intro ω
    unfold smoothedDyadicVonMangoldtMode
    have hneg_s : -(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
        -((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by ring
    simp_rw [hneg_s]
    trans (∑ n ∈ Finset.Icc X (3 * X),
      ∑ t : SmoothedHBTuple K Z R,
        ((smoothedHBTupleSign t : ℝ) : ℂ) *
          ((((∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              smoothedHBTupleFactor t q) n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)))
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [vonMangoldt_eq_sum_smoothedHBTuples hK1 hX1 n (Finset.mem_Icc.mp hn).2]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have htup_fac_props : ∀ (t : SmoothedHBTuple K Z R)
      (q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)),
      1 ≤ 2 ^ smoothedHBTupleExp t q ∧
      RHTower.Sieve.VanishesBelow (smoothedHBTupleFactor t q) (2 ^ smoothedHBTupleExp t q) ∧
      RHTower.Sieve.UpperSupported (smoothedHBTupleFactor t q) (4 * 2 ^ smoothedHBTupleExp t q) ∧
      (∀ d : ℕ, |smoothedHBTupleFactor t q d| ≤ L₀) := by
    intro t q
    refine ⟨Nat.one_le_pow _ 2 (by norm_num), ?_, ?_, ?_⟩
    · rcases q with i | (i | _)
      · exact RHTower.Sieve.vanishesBelow_arithmeticDyadicBlock _ _
      · exact vanishesBelow_smoothPartArithBlock 0 _
      · exact vanishesBelow_smoothPartArithBlock 1 _
    · rcases q with i | (i | _)
      · intro d hd
        have hmem := RHTower.Sieve.upperSupported_arithmeticDyadicBlock
          (RHTower.Sieve.truncatedMoebius Z) (t.2.1 i : ℕ) d hd
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
        refine Finset.mem_Icc.mpr ⟨h1, h2.trans ?_⟩
        dsimp only [smoothedHBTupleExp]; rw [pow_succ]; omega
      · exact upperSupported_smoothPartArithBlock 0 _
      · exact upperSupported_smoothPartArithBlock 1 _
    · intro d
      rcases q with i | (i | _)
      · have h1 := RHTower.Sieve.norm_arithmeticDyadicBlock_le_one
          (RHTower.Sieve.norm_truncatedMoebius_le_one Z) (t.2.1 i : ℕ) d
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hL₀1
      · dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply]
        split_ifs with hd0
        · rw [abs_zero]; positivity
        · rw [pow_zero, one_mul, abs_of_nonneg (smoothPartWindow_nonneg_le_one _ _).1]
          exact (smoothPartWindow_nonneg_le_one _ _).2.trans hL₀1
      · dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply]
        split_ifs with hd0
        · rw [abs_zero]; positivity
        · by_cases hsupp : smoothPartArithBlock 1 (t.2.2.2 : ℕ) d = 0
          · simp only [smoothPartArithBlock_apply, if_neg hd0] at hsupp
            rw [hsupp, abs_zero]; positivity
          · have hd_le : d ≤ 4 * 2 ^ (t.2.2.2 : ℕ) :=
              (Finset.mem_Icc.mp (upperSupported_smoothPartArithBlock 1 (t.2.2.2 : ℕ) d hsupp)).2
            have h2_le : 2 ^ (t.2.2.2 : ℕ) ≤ 2 ^ R :=
              Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ t.2.2.2.isLt)
            have h2R_le : 2 ^ R ≤ 4 * (3 * X) := by
              dsimp only [R]
              have : 2 ^ Nat.log 2 (3 * X) ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
              rw [pow_succ]; omega
            have hd_pow3 : (d : ℝ) ≤ (4 * (X : ℝ)) ^ 3 := by
              have hdr : (d : ℝ) ≤ 48 * (X : ℝ) := by
                have : d ≤ 48 * X := by nlinarith [hd_le, h2_le, h2R_le]
                exact_mod_cast this
              have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
              nlinarith only [hdr, hX16_r]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
            have hlog_d : Real.log (d : ℝ) ≤ L₀ := by
              have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hd1) hd_pow3
              rw [Real.log_pow] at hl
              dsimp only [L₀]; push_cast at hl; linarith
            rw [pow_one, abs_mul, abs_of_nonneg (Real.log_nonneg hd1),
              abs_of_nonneg (smoothPartWindow_nonneg_le_one _ _).1]
            calc Real.log (d : ℝ) * smoothPartWindow (t.2.2.2 : ℕ) (d : ℝ)
                ≤ L₀ * 1 := mul_le_mul hlog_d (smoothPartWindow_nonneg_le_one _ _).2
                  (smoothPartWindow_nonneg_le_one _ _).1 (by positivity)
              _ = L₀ := mul_one _
  let tupLower : SmoothedHBTuple K Z R → ℕ := fun t =>
    ∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ), 2 ^ smoothedHBTupleExp t q
  let ActiveTups : Finset (SmoothedHBTuple K Z R) :=
    Finset.univ.filter (fun t => X < 4 ^ (2 * K) * tupLower t ∧ tupLower t < 3 * X)
  have hinactive_zero : ∀ t ∉ ActiveTups, ∀ ω : ℝ, tupMode t ω = 0 := by
    intro t ht_not ω
    dsimp only [tupMode]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨_, hw_le1, hw_ge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
    rcases eq_or_lt_of_le hn_lo with rfl | hn_gtX
    · rw [div_self hX_pos.ne', hw_le1 1 le_rfl, Complex.ofReal_zero, mul_zero, zero_mul]
    · rcases eq_or_lt_of_le hn_hi with h3X | hn_lt3X
      · rw [← h3X]
        have h3div : ((3 * X : ℕ) : ℝ) / (X : ℝ) = 3 := by push_cast; field_simp [hX_pos.ne']
        rw [h3div, hw_ge3 3 le_rfl, Complex.ofReal_zero, mul_zero, zero_mul]
      · obtain ⟨hvb_t, hus_t, _, _⟩ :=
          finset_prod_support_and_LSeries_hb
            (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
            (fun q => 2 ^ smoothedHBTupleExp t q)
            (fun q => 4 * 2 ^ smoothedHBTupleExp t q)
            (smoothedHBTupleFactor t)
            (fun q _ => (htup_fac_props t q).1)
            (fun _ _ => by omega)
            (fun q _ => (htup_fac_props t q).2.1)
            (fun q _ => (htup_fac_props t q).2.2.1)
        have hcard_t : Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤ 2 * K := by
          rw [RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]; omega
        have hup_le :
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              (4 * 2 ^ smoothedHBTupleExp t q)) ≤ 4 ^ (2 * K) * tupLower t := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard_t)
        have hzero :
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              smoothedHBTupleFactor t q) n = 0 := by
          by_contra hne
          have hub : n ≤ 4 ^ (2 * K) * tupLower t :=
            (Finset.mem_Icc.mp (hus_t n hne)).2.trans hup_le
          have hlb : tupLower t ≤ n := by
            by_contra hlt; exact hne (hvb_t n (not_le.mp hlt))
          exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hn_gtX hub,
            lt_of_le_of_lt hlb hn_lt3X⟩)
        rw [hzero, Complex.ofReal_zero, zero_mul, zero_mul]
  let OverTups : Finset (SmoothedHBTuple K Z R) :=
    ActiveTups.filter (fun t =>
      ∃ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
        (X : ℝ) ^ (θ + 2 * δ) < ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ))
  let SubTups : Finset (SmoothedHBTuple K Z R) :=
    ActiveTups.filter (fun t =>
      ∀ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
        ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ))
  have hsign_le : ∀ t : SmoothedHBTuple K Z R, |smoothedHBTupleSign t| ≤ (2 ^ K : ℝ) := by
    intro t
    dsimp only [smoothedHBTupleSign]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.choose_le_two_pow K (t.1 : ℕ)
  have hover_single_le : ∀ t ∈ OverTups, ∀ ω ∈ S_high,
      ‖tupMode t ω‖ ≤
        (2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
    intro t ht_over ω hω_hi
    obtain ⟨ht_act, q_long, hq_long⟩ := Finset.mem_filter.mp ht_over
    obtain ⟨_, hact_lo, _⟩ := Finset.mem_filter.mp ht_act
    obtain ⟨hωS, hω_ge⟩ := Finset.mem_filter.mp hω_hi
    have hω_le : |ω| ≤ (X : ℝ) ^ θ := abs_le.mpr (hband ω hωS)
    obtain ⟨η_ω, hη_mem, hmel_bd⟩ :=
      hmellin_tr (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
        (fun q => 2 ^ smoothedHBTupleExp t q)
        (smoothedHBTupleFactor t)
        (fun q _ => (htup_fac_props t q).1)
        (fun q _ => (htup_fac_props t q).2.1)
        (fun q _ => (htup_fac_props t q).2.2.1)
        (by linarith : 0 ≤ L₀)
        (fun q _ => (htup_fac_props t q).2.2.2)
        hσ0.le hX1 (T_P := (X : ℝ) ^ δ) (by linarith [hXδ3]) ω
    have hη_abs : |η_ω| ≤ (X : ℝ) ^ δ := abs_le.mpr hη_mem
    set τ : ℝ := ω - η_ω
    have hτ_lo : (X : ℝ) ^ δ ≤ |τ| := by
      have htri := abs_add_le (ω - η_ω) η_ω
      rw [sub_add_cancel] at htri; linarith
    have hτ_hi : 1 + |τ| ≤ (X : ℝ) ^ (θ + δ) := by
      have htri := abs_sub ω η_ω
      have hδ_le_θ : (X : ℝ) ^ δ ≤ (X : ℝ) ^ θ :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
      calc 1 + |τ| ≤ 1 + ((X : ℝ) ^ θ + (X : ℝ) ^ δ) := by dsimp only [τ]; linarith
        _ ≤ 3 * (X : ℝ) ^ θ := by linarith [hδ_le_θ, hXδ3]
        _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right hXδ3 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (θ + δ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    set M_long : ℕ := 2 ^ smoothedHBTupleExp t q_long
    have hMlong2 : 2 ≤ M_long := by
      have hr : (2 : ℝ) < (M_long : ℝ) := by
        have h1 : (2 : ℝ) < (X : ℝ) ^ (θ + 2 * δ) := by
          calc (2 : ℝ) < 3 := by norm_num
            _ ≤ (X : ℝ) ^ δ := hXδ3
            _ ≤ (X : ℝ) ^ (θ + 2 * δ) :=
                Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        exact lt_trans h1 hq_long
      exact_mod_cast hr.le
    have hsp_q :
        ‖∑ d ∈ Finset.Icc M_long (4 * M_long),
          ((smoothedHBTupleFactor t q_long d : ℝ) : ℂ) *
            (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
      have hdecay_terms :
          (|τ| ^ A_sp)⁻¹ + ((1 + |τ|) / (M_long : ℝ)) ^ A_sp ≤ 2 * (X : ℝ) ^ (-2 : ℝ) := by
        have ht1 : (|τ| ^ A_sp)⁻¹ ≤ (X : ℝ) ^ (-2 : ℝ) := by
          have hp : (X : ℝ) ^ (2 : ℝ) ≤ |τ| ^ A_sp := by
            calc (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (δ * (A_sp : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
              _ = ((X : ℝ) ^ δ) ^ A_sp := by rw [Real.rpow_mul hX_pos.le, Real.rpow_natCast]
              _ ≤ |τ| ^ A_sp := pow_le_pow_left₀ (by positivity) hτ_lo _
          rw [Real.rpow_neg hX_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) hp
        have ht2 : ((1 + |τ|) / (M_long : ℝ)) ^ A_sp ≤ (X : ℝ) ^ (-2 : ℝ) := by
          have hM_pos : (0 : ℝ) < (M_long : ℝ) := Nat.cast_pos.mpr (by omega)
          have hquo : (1 + |τ|) / (M_long : ℝ) ≤ (X : ℝ) ^ (-δ) := by
            rw [div_le_iff₀ hM_pos]
            calc 1 + |τ| ≤ (X : ℝ) ^ (θ + δ) := hτ_hi
              _ = (X : ℝ) ^ (-δ) * (X : ℝ) ^ (θ + 2 * δ) := by
                  rw [← Real.rpow_add hX_pos]; congr 1; ring
              _ ≤ (X : ℝ) ^ (-δ) * (M_long : ℝ) :=
                  mul_le_mul_of_nonneg_left hq_long.le (Real.rpow_nonneg hX_pos.le _)
          calc ((1 + |τ|) / (M_long : ℝ)) ^ A_sp
              ≤ ((X : ℝ) ^ (-δ)) ^ A_sp := pow_le_pow_left₀ (by positivity) hquo _
            _ = (X : ℝ) ^ (-(δ * (A_sp : ℝ))) := by
                rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
                congr 1; ring
            _ ≤ (X : ℝ) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        linarith
      rcases q_long with i | (i | _)
      · exfalso
        have hi_le : (t.2.1 i : ℕ) ≤ Nat.log 2 Z := Nat.le_of_lt_succ (t.2.1 i).isLt
        have hpowZ : 2 ^ (t.2.1 i : ℕ) ≤ Z :=
          (Nat.pow_le_pow_right (by norm_num) hi_le).trans (Nat.pow_log_le_self 2 (by omega))
        have hZr : (M_long : ℝ) ≤ (X : ℝ) ^ θ := (Nat.cast_le.mpr hpowZ).trans hZ_lt_Xθ
        have hθ_lt : (X : ℝ) ^ θ ≤ (X : ℝ) ^ (θ + 2 * δ) :=
          Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        linarith [hq_long]
      · set r_idx : ℕ := (t.2.2.1 i : ℕ)
        have hr_pos : 0 < r_idx := by
          rcases Nat.eq_zero_or_pos r_idx with h0 | hp
          · exfalso; dsimp only [M_long, smoothedHBTupleExp] at hMlong2; rw [h0] at hMlong2; omega
          · exact hp
        obtain ⟨k_r, hk_r⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        have heq_sum :
            (∑ d ∈ Finset.Icc M_long (4 * M_long),
              ((smoothedHBTupleFactor t (.inr (.inl i)) d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
            ∑ d ∈ Finset.Icc M_long (4 * M_long),
              (((Real.log (d : ℝ)) ^ 0 *
                smoothPartKernel ((d : ℝ) / (M_long : ℝ)) : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply, M_long, smoothedHBTupleExp]
          rw [if_neg hd0]; change _ = _; rw [hk_r]; dsimp only [smoothPartWindow]; rfl
        rw [heq_sum]
        have hb0 := hsp0 hσ0 hσ12 hMlong2 (by linarith [hXδ3, hτ_lo] : 1 ≤ |τ|)
        rw [pow_zero, mul_one] at hb0
        calc _ ≤ C_sp0 * (M_long : ℝ) ^ (-2 * σ) * (2 * (X : ℝ) ^ (-2 : ℝ)) :=
              hb0.trans (mul_le_mul_of_nonneg_left hdecay_terms (by positivity))
          _ ≤ 2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
              have h1 : C_sp0 ≤ C_sp * (4 * L₀) := by
                dsimp only [C_sp]; nlinarith only [hCsp0_pos, hCsp1_pos, hL₀1]
              have h2 : 0 ≤ 2 * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by positivity
              nlinarith only [h1, h2]
      · set r_idx : ℕ := (t.2.2.2 : ℕ)
        have hr_pos : 0 < r_idx := by
          rcases Nat.eq_zero_or_pos r_idx with h0 | hp
          · exfalso; dsimp only [M_long, smoothedHBTupleExp] at hMlong2; rw [h0] at hMlong2; omega
          · exact hp
        obtain ⟨k_r, hk_r⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        have heq_sum :
            (∑ d ∈ Finset.Icc M_long (4 * M_long),
              ((smoothedHBTupleFactor t (.inr (.inr ())) d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
            ∑ d ∈ Finset.Icc M_long (4 * M_long),
              (((Real.log (d : ℝ)) ^ 1 *
                smoothPartKernel ((d : ℝ) / (M_long : ℝ)) : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply, M_long, smoothedHBTupleExp]
          rw [if_neg hd0]; change _ = _; rw [hk_r]; dsimp only [smoothPartWindow]; rfl
        rw [heq_sum]
        have hb1 := hsp1 hσ0 hσ12 hMlong2 (by linarith [hXδ3, hτ_lo] : 1 ≤ |τ|)
        rw [pow_one] at hb1
        have hlog4M_le : Real.log (4 * (M_long : ℝ)) ≤ 4 * L₀ := by
          have h2_le : M_long ≤ 2 ^ R :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ t.2.2.2.isLt)
          have h2R_le : 2 ^ R ≤ 4 * (3 * X) := by
            dsimp only [R]
            have : 2 ^ Nat.log 2 (3 * X) ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
            rw [pow_succ]; omega
          have h4M_pow : 4 * (M_long : ℝ) ≤ (4 * (X : ℝ)) ^ 3 := by
            have hm_r : 4 * (M_long : ℝ) ≤ 48 * (X : ℝ) := by
              have : 4 * M_long ≤ 48 * X := by nlinarith [h2_le, h2R_le]
              exact_mod_cast this
            have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
            nlinarith only [hm_r, hX16_r]
          have hl := Real.log_le_log (by positivity) h4M_pow
          rw [Real.log_pow] at hl
          dsimp only [L₀]; push_cast at hl; linarith
        calc _ ≤ C_sp1 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (2 * (X : ℝ) ^ (-2 : ℝ)) := by
              refine hb1.trans ?_
              have hm1 : C_sp1 * Real.log (4 * (M_long : ℝ)) * (M_long : ℝ) ^ (-2 * σ) ≤
                  C_sp1 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4M_le hCsp1_pos.le)
                  (by positivity)
              exact mul_le_mul hm1 hdecay_terms (by positivity) (by positivity)
          _ ≤ 2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
              have h1 : C_sp1 ≤ C_sp := by dsimp only [C_sp]; linarith
              have h2 : 0 ≤ 2 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
                positivity
              nlinarith only [h1, h2]
    have hcard_u : Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤ 2 * K := by
      rw [RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]; omega
    have hprod_M_rpow :
        (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) ≤
        ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
      have hprod_eq :
          (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
          (tupLower t : ℝ) ^ (-2 * σ) := by
        dsimp only [tupLower]; rw [Nat.cast_prod]; symm
        induction (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
            using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
      rw [hprod_eq]
      have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
      have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
      have hlo_r : (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (tupLower t : ℝ) := by
        rw [div_le_iff₀ h4_pos]
        have : (X : ℝ) ≤ ((4 ^ (2 * K) * tupLower t : ℕ) : ℝ) := Nat.cast_le.mpr hact_lo.le
        push_cast at this; linarith
      calc (tupLower t : ℝ) ^ (-2 * σ)
          ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hX_pos h4_pos) hlo_r (by linarith)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
            rw [Real.div_rpow hX_pos.le h4_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
        _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith))
              (Real.rpow_nonneg hX_pos.le _)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
    have hcore_prod :
        ‖∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
            ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
              (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-2 - 2 * σ) := by
      rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q_long)]
      have her_le :
          (∏ q ∈ Finset.univ.erase q_long,
            ‖∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖) ≤
          (4 * L₀) ^ (Finset.univ.erase q_long).card *
            ∏ q ∈ Finset.univ.erase q_long, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ) := by
        calc _ ≤ ∏ q ∈ Finset.univ.erase q_long,
                (4 * L₀ * ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ =>
                trivial_factor_dirSum_le_hb (htup_fac_props t q).1 (by linarith)
                  (htup_fac_props t q).2.2.2 hσ0.le τ
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_er : 1 + (Finset.univ.erase q_long).card =
          Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) := by
        rw [add_comm, Finset.card_erase_add_one (Finset.mem_univ q_long), Finset.card_univ]
      have h4L_le :
          (4 * L₀) * (4 * L₀) ^ (Finset.univ.erase q_long).card ≤ (4 * L₀) ^ (2 * K) := by
        rw [← pow_succ', hcard_er]
        exact pow_le_pow_right₀ (by linarith) hcard_u
      have hM_comb :
          (M_long : ℝ) ^ (-2 * σ) *
            (∏ q ∈ Finset.univ.erase q_long, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
          ∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ) :=
        Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q_long)
      calc _ ≤ (2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ)) *
              ((4 * L₀) ^ (Finset.univ.erase q_long).card *
                ∏ q ∈ Finset.univ.erase q_long,
                  ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) :=
            mul_le_mul hsp_q her_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = 2 * C_sp * ((4 * L₀) * (4 * L₀) ^ (Finset.univ.erase q_long).card) *
              ((M_long : ℝ) ^ (-2 * σ) *
                ∏ q ∈ Finset.univ.erase q_long,
                  ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
              (X : ℝ) ^ (-2 : ℝ) := by ring
        _ ≤ 2 * C_sp * (4 * L₀) ^ (2 * K) *
              (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) ^ (-2 : ℝ) := by
            rw [hM_comb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h4L_le (by dsimp only [C_sp]; positivity))
                hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity)
                (by dsimp only [C_sp]; positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ)) := by ring
        _ = 2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              (X : ℝ) ^ (-2 - 2 * σ) := by
            rw [← Real.rpow_add hX_pos]; congr 2; ring
    have htail_le :
        C_tail * (4 * L₀) ^ (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ))).card *
          (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
          (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
        C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ) := by
      rw [Finset.card_univ]
      have h4L_u : (4 * L₀) ^ Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤
          (4 * L₀) ^ (2 * K) := pow_le_pow_right₀ (by linarith) hcard_u
      have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ ((X : ℝ) ^ δ) ^ A_sp := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ δ), ← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
      calc _ ≤ C_tail * (4 * L₀) ^ (2 * K) *
              (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) / (X : ℝ) ^ (2 : ℝ) := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hX_pos _) hTP_pow
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h4L_u hCtail_pos.le)
                hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
              hX_pos.le
        _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (1 : ℝ) * ((X : ℝ) ^ (2 : ℝ))⁻¹) := by
            rw [Real.rpow_one, div_eq_mul_inv]; ring
        _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ) := by
            rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            congr 2; ring
    refine hmel_bd.trans ?_
    have hcore_X :
        C_mel * (X : ℝ) * (2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-2 - 2 * σ)) =
        2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
      have : (X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ) = (X : ℝ) ^ (-1 - 2 * σ) := by
        calc (X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ)
            = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 - 2 * σ) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ (1 + (-2 - 2 * σ)) := (Real.rpow_add hX_pos _ _).symm
          _ = (X : ℝ) ^ (-1 - 2 * σ) := by congr 1; ring
      calc _ = 2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ)) := by ring
        _ = _ := by rw [this]
    have hm_core :
        C_mel * (X : ℝ) *
          ‖∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
      rw [← hcore_X]; exact mul_le_mul_of_nonneg_left hcore_prod (by positivity)
    linarith
  set N_cap : ℝ := (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) + 1
  have hNcap_pos : 0 < N_cap := by dsimp only [N_cap]; positivity
  have hSub_card_le : (SubTups.card : ℝ) ≤ N_cap := by
    have h1 : (SubTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ SubTups)
    dsimp only [N_cap]; linarith [h1, hNtup_le]
  have hOver_sum_le : ∀ ω ∈ S_high,
      ‖∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖ ≤
        (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro ω hω
    have hOver_card : (OverTups.card : ℝ) ≤ N_cap := by
      have h1 : (OverTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ OverTups)
      dsimp only [N_cap]; linarith [h1, hNtup_le]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ t ∈ OverTups, ‖((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖)
        ≤ ∑ _t ∈ OverTups,
            ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
              (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hsign_le t) (hover_single_le t ht ω hω) (norm_nonneg _) (by positivity)
      _ = (OverTups.card : ℝ) *
            ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
              (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N_cap * ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
            (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) :=
          mul_le_mul_of_nonneg_right hOver_card (by dsimp only [C_sp]; positivity)
      _ ≤ (C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α))) *
            (X : ℝ) ^ (1 - 2 * σ - α) := by
          have hNcap_le :
              N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
            dsimp only [N_cap]; rw [mul_pow, add_mul, one_mul]
            have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
              one_le_pow₀ (by linarith [hlog4X_ge2])
            linarith
          have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
            dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
          have hlog_4K2 :
              (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
                (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
            rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
            exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
          have hX_split :
              (X : ℝ) ^ (-1 - 2 * σ) = (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
            congr 1; ring
          rw [h4L_eq, hX_split]
          have hc_le : 2 * C_mel * C_sp + C_tail ≤ 2 * C_mel * C_sp + C_tail + 1 := by linarith
          calc N_cap * ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α))))
              ≤ (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                  ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                    ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                    ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)))) := by
                refine mul_le_mul hNcap_le ?_ (by dsimp only [C_sp]; positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hc_le (by positivity))
                      (by positivity))
                    (by positivity))
                  (by positivity)
            _ = C_abs_over *
                  (((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                    (X : ℝ) ^ (2 - α)) *
                  (X : ℝ) ^ (1 - 2 * σ - α) := by dsimp only [C_abs_over]; ring
            _ ≤ (C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α))) *
                  (X : ℝ) ^ (1 - 2 * σ - α) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hlog_4K2 (Real.rpow_nonneg hX_pos.le _))
                  (by dsimp only [C_abs_over, C_sp]; positivity)
      _ ≤ (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right (by linarith [hXover]) (Real.rpow_nonneg hX_pos.le _)
  set V_mode : ℝ := K₀ / (4 * (2 ^ K : ℝ) * N_cap)
  let W_sub : SmoothedHBTuple K Z R → Finset ℝ := fun t =>
    S_high.filter (fun ω => V_mode * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖tupMode t ω‖)
  have hShigh_cov : S_high ⊆ SubTups.biUnion W_sub := by
    intro ω hω
    have hD_ge := hShigh_D_ge ω hω
    rw [hD_decomp ω] at hD_ge
    have huniv_eq :
        (∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) =
          (∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) +
            (∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) := by
      have h1 :
          (∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) =
            ∑ t ∈ ActiveTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht_not => ?_
        rw [hinactive_zero t ht_not ω, mul_zero]
      rw [h1]
      have hdisj : Disjoint OverTups SubTups := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp ht1
        have hle := (Finset.mem_filter.mp ht2).2 q
        linarith
      have hun : OverTups ∪ SubTups = ActiveTups := by
        ext t
        simp only [OverTups, SubTups, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · intro ha
          by_cases hex :
              ∃ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
                (X : ℝ) ^ (θ + 2 * δ) < ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)
          · exact Or.inl ⟨ha, hex⟩
          · push Not at hex; exact Or.inr ⟨ha, hex⟩
      rw [← Finset.sum_union hdisj, hun]
    rw [huniv_eq] at hD_ge
    have htri := norm_add_le
      (∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω)
      (∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω)
    have hover_bd := hOver_sum_le ω hω
    have hsub_ge :
        (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖ := by
      have h1 : (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖ := by linarith
      refine h1.trans ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hsign_le t) (norm_nonneg _)
    by_contra hnot_bi
    rw [Finset.mem_biUnion, not_exists] at hnot_bi
    have hall_lt : ∀ t ∈ SubTups, ‖tupMode t ω‖ < V_mode * (X : ℝ) ^ (1 - 2 * σ - α) := by
      intro t ht
      have hnot_t := hnot_bi t
      by_contra hge
      exact hnot_t ⟨ht, Finset.mem_filter.mpr ⟨hω, not_lt.mp hge⟩⟩
    have hsum_le :
        (∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖) < (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rcases SubTups.eq_empty_or_nonempty with hse | hs_ne
      · rw [hse, Finset.sum_empty]; positivity
      · calc (∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖)
            < ∑ _t ∈ SubTups, ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) :=
              Finset.sum_lt_sum_of_nonempty hs_ne fun t ht =>
                mul_lt_mul_of_pos_left (hall_lt t ht) (by positivity)
          _ = (SubTups.card : ℝ) * ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N_cap * ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) :=
              mul_le_mul_of_nonneg_right hSub_card_le (by dsimp only [V_mode]; positivity)
          _ = (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
              dsimp only [V_mode]
              have h2K_ne : (2 ^ K : ℝ) ≠ 0 := by positivity
              field_simp [h2K_ne, hNcap_pos.ne']
    linarith
  have hWsub_card_le : ∀ t ∈ SubTups,
      ((W_sub t).card : ℝ) ≤
        C_tup * L₀ ^ d_L * (Real.log (4 * (X : ℝ))) ^ d_log * (X : ℝ) ^ E_tup := by
    intro t ht_sub
    obtain ⟨ht_act, hsub_scales⟩ := Finset.mem_filter.mp ht_sub
    obtain ⟨_, hact_lo, hact_hi⟩ := Finset.mem_filter.mp ht_act
    let U_t : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) := Finset.univ
    have hUt_card : U_t.card ≤ 2 * K := by
      dsimp only [U_t]; rw [Finset.card_univ, RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]
      omega
    have hmel_all : ∀ ω : ℝ,
        ∃ η_ω ∈ Set.Icc (-((X : ℝ) ^ δ)) ((X : ℝ) ^ δ),
          ‖tupMode t ω‖ ≤
            C_mel * (X : ℝ) *
              ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
                ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                  (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η_ω : ℝ) : ℂ) * Complex.I)‖ +
            C_tail * (4 * L₀) ^ U_t.card *
              (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
              (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp :=
      fun ω => hmellin_tr U_t (fun q => 2 ^ smoothedHBTupleExp t q) (smoothedHBTupleFactor t)
        (fun q _ => (htup_fac_props t q).1)
        (fun q _ => (htup_fac_props t q).2.1)
        (fun q _ => (htup_fac_props t q).2.2.1)
        (by linarith) (fun q _ => (htup_fac_props t q).2.2.2)
        hσ0.le hX1 (by linarith [hXδ3]) ω
    let η_fn : ℝ → ℝ := fun ω => (hmel_all ω).choose
    have hη_bd : ∀ ω ∈ W_sub t, |η_fn ω| ≤ (X : ℝ) ^ δ := fun ω _ =>
      abs_le.mpr (hmel_all ω).choose_spec.1
    set V_th : ℝ := min 1 (V_mode / (2 * C_mel))
    have hVth_pos : 0 < V_th := by dsimp only [V_th, V_mode]; positivity
    have hM_prod_lo :
        (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ ∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hr : (X : ℝ) ≤ ((4 ^ (2 * K) * tupLower t : ℕ) : ℝ) := Nat.cast_le.mpr hact_lo.le
      dsimp only [tupLower, U_t] at hr ⊢
      push_cast at hr; linarith
    have hM_prod_sl :
        (X : ℝ) ^ (1 - δ) ≤ ∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (X : ℝ) ^ (1 - δ) * ((4 ^ (2 * K) : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hXδ_4K (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, show 1 - δ + δ = 1 by ring, Real.rpow_one]
      exact h1.trans hM_prod_lo
    have hM_prod_hi :
        (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) := by
      have hr : (tupLower t : ℝ) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hact_hi.le
      dsimp only [tupLower, U_t] at hr ⊢
      push_cast at hr; exact hr
    have htail_half :
        C_tail * (4 * L₀) ^ U_t.card *
          (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
          (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
        (V_mode / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      have h4L_u : (4 * L₀) ^ U_t.card ≤ (4 * L₀) ^ (2 * K) :=
        pow_le_pow_right₀ (by linarith) hUt_card
      have hprod_M_rpow :
          (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) ≤
            ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
        have hpeq :
            (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
              (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ^ (-2 * σ) := by
          symm
          induction U_t using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha,
                Real.mul_rpow (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
        rw [hpeq]
        have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
        have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
        calc (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ^ (-2 * σ)
            ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hX_pos h4_pos) hM_prod_lo (by linarith)
          _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
              rw [Real.div_rpow hX_pos.le h4_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
          _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith))
                (Real.rpow_nonneg hX_pos.le _)
          _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
      have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ ((X : ℝ) ^ δ) ^ A_sp := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ δ), ← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
      have h1 :
          C_tail * (4 * L₀) ^ U_t.card *
            (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
            (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
          C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
            ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)) := by
        calc _ ≤ C_tail * (4 * L₀) ^ (2 * K) *
                (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) / (X : ℝ) ^ (2 : ℝ) := by
              refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hX_pos _) hTP_pow
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h4L_u hCtail_pos.le)
                  hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
                hX_pos.le
          _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (1 : ℝ) * ((X : ℝ) ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_one, div_eq_mul_inv]; ring
          _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_neg hX_pos.le,
                ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; ring
      refine h1.trans ?_
      rw [show V_mode / 2 = K₀ / (8 * (2 ^ K : ℝ) * N_cap) by dsimp only [V_mode]; ring]
      have hNcap_le :
          N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [N_cap]; rw [mul_pow, add_mul, one_mul]
        have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          one_le_pow₀ (by linarith [hlog4X_ge2])
        linarith
      have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
      have hlog_4K2 :
          (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
            (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
        rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
        exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
      have hcoef_le :
          (2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) /
            (X : ℝ) ^ (2 - α) ≤ K₀ / 8 := by
        refine (le_trans ?_ hXover)
        rw [h4L_eq]
        have hc : C_tail ≤ 2 * C_mel * C_sp + C_tail + 1 := by dsimp only [C_sp]; linarith
        calc (2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) / (X : ℝ) ^ (2 - α)
            ≤ (2 ^ K : ℝ) *
                (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                (2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                (X : ℝ) ^ (2 - α) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hNcap_le (by positivity))
                    hc hCtail_pos.le (by positivity))
                  (by positivity))
                (by positivity)
          _ = C_abs_over *
                (((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                  (X : ℝ) ^ (2 - α)) := by dsimp only [C_abs_over]; ring
          _ ≤ C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hlog_4K2 (Real.rpow_nonneg hX_pos.le _))
                (by dsimp only [C_abs_over, C_sp]; positivity)
      have hdiv_coef :
          C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α) ≤
            K₀ / (8 * (2 ^ K : ℝ) * N_cap) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : (C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α)) *
            (8 * (2 ^ K : ℝ) * N_cap) =
            8 * ((2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) /
              (X : ℝ) ^ (2 - α)) := by ring
        linarith [hcoef_le, h1']
      calc C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α))
          = (C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α)) *
              (X : ℝ) ^ (1 - 2 * σ - α) := by ring
        _ ≤ (K₀ / (8 * (2 ^ K : ℝ) * N_cap)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hdiv_coef (Real.rpow_nonneg hX_pos.le _)
    have hV_ratio :
        (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) := by
      have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
      have hNcap_le :
          N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [N_cap]; rw [mul_pow, add_mul, one_mul]
        have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          one_le_pow₀ (by linarith [hlog4X_ge2])
        linarith
      have hVth_ge : (1 / (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2))) ≤
          V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) := by
        have hden_pos : 0 < ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) := by positivity
        rw [div_le_div_iff₀ (by dsimp only [C_vratio]; positivity) hden_pos, one_mul]
        have hlog_4K2 :
            (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
              (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
          rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
          exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
        dsimp only [V_th]
        by_cases hmin1 : (1 : ℝ) ≤ V_mode / (2 * C_mel)
        · rw [min_eq_left hmin1, mul_one, h4L_eq]
          have hlog_2K_le : (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤ (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) :=
            pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
          have h1_le_cv : ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) ≤ C_vratio := by
            dsimp only [C_vratio]
            have : 0 ≤ (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) := by positivity
            linarith
          calc ((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))
              = (((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by ring
            _ ≤ C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) :=
                mul_le_mul h1_le_cv hlog_2K_le (by positivity) (by dsimp only [C_vratio]; positivity)
        · rw [min_eq_right (le_of_not_ge hmin1)]
          dsimp only [V_mode]
          rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), h4L_eq]
          calc (((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) *
                  (4 * (2 ^ K : ℝ) * N_cap * (2 * C_mel))
              ≤ (((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) *
                  (4 * (2 ^ K : ℝ) * (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) *
                    (Real.log (4 * (X : ℝ))) ^ (2 * K)) * (2 * C_mel)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hNcap_le (by positivity))
                    (by positivity))
                  (by positivity)
            _ = K₀ * (((8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                  ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)) *
                  ((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) := by
                field_simp [hK₀.ne'] <;> ring
            _ ≤ K₀ * (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2)) := by
                have hc : (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                    ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) ≤ C_vratio := by
                  dsimp only [C_vratio]
                  have : 0 ≤ ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) := by positivity
                  linarith
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hc hlog_4K2 (by positivity) (by dsimp only [C_vratio]; positivity))
                  hK₀.le
      refine le_trans ?_ hVth_ge
      rw [Real.rpow_neg hX_pos.le, one_div]
      refine inv_anti₀ (by dsimp only [C_vratio]; positivity) ?_
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos (δ * α / 4))).mp
        (by simpa only [mul_div_assoc] using hXvrat)
      linarith
    have hWsub_large : ∀ x ∈ W_sub t,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖ := by
      intro x hx
      have hx_ge : V_mode * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖tupMode t x‖ :=
        (Finset.mem_filter.mp hx).2
      have hm_spec := (hmel_all x).choose_spec.2
      change ‖tupMode t x‖ ≤ C_mel * ((X : ℝ) * _) + _ at hm_spec
      have hcore_ge :
          (V_mode / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
            C_mel * ((X : ℝ) *
              ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
                ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                  (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) := by
        linarith [hx_ge, hm_spec, htail_half]
      have hv_le : V_th ≤ V_mode / (2 * C_mel) := min_le_right _ _
      calc V_th * (X : ℝ) ^ (1 - 2 * σ - α)
          ≤ (V_mode / (2 * C_mel)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hv_le (Real.rpow_nonneg hX_pos.le _)
        _ ≤ _ := by
            rw [div_mul_eq_div_div, div_le_iff₀ hCmel_pos]
            linarith [hcore_ge]
    exact hcard_tup U_t (smoothedHBTupleExp t) (smoothedHBTupleFactor t)
      hUt_card
      (fun q _ => (htup_fac_props t q).2.1)
      (fun q _ => (htup_fac_props t q).2.2.1)
      hX16 (by linarith [hXδ3])
      (fun q _ => hsub_scales q)
      hM_prod_lo hM_prod_sl hM_prod_hi
      hL₀1 (fun q _ => (htup_fac_props t q).2.2.2)
      (W_sub t) η_fn hVth_pos hV_ratio
      (fun x hx => hband x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      (fun x hx y hy =>
        hsep x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
      hη_bd hWsub_large
  have hShigh_card :
      (S_high.card : ℝ) ≤
        C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) * (X : ℝ) ^ E_tup := by
    have hbi_r : (S_high.card : ℝ) ≤ ∑ t ∈ SubTups, ((W_sub t).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hShigh_cov).trans Finset.card_biUnion_le)
    have hSub_le_Ntup : (SubTups.card : ℝ) ≤ (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) := by
      have h1 : (SubTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ SubTups)
      exact h1.trans hNtup_le
    calc (S_high.card : ℝ)
        ≤ ∑ t ∈ SubTups, ((W_sub t).card : ℝ) := hbi_r
      _ ≤ ∑ _t ∈ SubTups,
            (C_tup * L₀ ^ d_L * (Real.log (4 * (X : ℝ))) ^ d_log * (X : ℝ) ^ E_tup) :=
          Finset.sum_le_sum hWsub_card_le
      _ = (SubTups.card : ℝ) *
            (C_tup * L₀ ^ d_L * (Real.log (4 * (X : ℝ))) ^ d_log * (X : ℝ) ^ E_tup) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K)) *
            (C_tup * L₀ ^ d_L * (Real.log (4 * (X : ℝ))) ^ d_log * (X : ℝ) ^ E_tup) :=
          mul_le_mul_of_nonneg_right hSub_le_Ntup (by positivity)
      _ = C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) * (X : ℝ) ^ E_tup := by
          dsimp only [C_maj_hi, L₀]
          rw [mul_pow, mul_pow, pow_add (Real.log (4 * (X : ℝ))) (2 * K + d_L) d_log,
            pow_add (Real.log (4 * (X : ℝ))) (2 * K) d_L]
          ring
  have hdiv_hi :
      (C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) * (X : ℝ) ^ E_tup) /
          (X : ℝ) ^ E_out =
        C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) /
          (X : ℝ) ^ (E_out - E_tup)) := by
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos,
      show E_tup + -E_out = -(E_out - E_tup) by ring,
      Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, mul_div_assoc]
  calc ((S X).card : ℝ) / (X : ℝ) ^ E_out
      ≤ ((S_low.card : ℝ) + (S_high.card : ℝ)) / (X : ℝ) ^ E_out :=
        div_le_div_of_nonneg_right hcard_split (Real.rpow_pos_of_pos hX_pos _).le
    _ = (S_low.card : ℝ) / (X : ℝ) ^ E_out + (S_high.card : ℝ) / (X : ℝ) ^ E_out := add_div _ _ _
    _ ≤ (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ E_out +
          (C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (2 * K + d_L + d_log) * (X : ℝ) ^ E_tup) /
            (X : ℝ) ^ E_out :=
        add_le_add
          (div_le_div_of_nonneg_right hSlow_card (Real.rpow_pos_of_pos hX_pos _).le)
          (div_le_div_of_nonneg_right hShigh_card (Real.rpow_pos_of_pos hX_pos _).le)
    _ = _ := by rw [hdiv_hi]

/-- **Theorem 2a (Pure `L²` `ζ`-Free Multiplicative `(4α / (1 + 2α)) θ` Smoothed Dyadic Sparse
Resonance):**
proved unconditionally without `riemannZeta`, `zeroReSup`, zero-density estimates, or the Prime
Number Theorem, across all `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `0 < θ ≤ 1`, and `K₀ > 0`, any
`1`-separated large-value set `S(X) ⊆ [-X^θ, X^θ]` satisfies
`(S(X).card : ℝ) / X^{l2MultExponent α · θ + ε} → 0` for every `ε > 0`, and in particular
`(S(X).card : ℝ) / X^α → 0` whenever `0 < θ < 1 / 4 + α / 2`. -/
theorem tendsto_zero_smoothedDyadic_largeValues_multiplicative_L2
    {σ α θ K₀ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK₀ : 0 < K₀)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (l2MultExponent α * θ + ε)) atTop (𝓝 0)) ∧
    (θ < 1 / 4 + α / 2 →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0)) := by
  have hmain : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (l2MultExponent α * θ + ε)) atTop (𝓝 0) := by
    intro ε hε
    set δ : ℝ := min (min (θ / 16) ((1 - 2 * α) / 16)) (ε / 128)
    have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
    have hδ_hi : δ ≤ min (θ / 16) ((1 - 2 * α) / 16) := min_le_left _ _
    have hδ_θ16 : δ ≤ θ / 16 := hδ_hi.trans (min_le_left _ _)
    have hδ_1m2α : δ ≤ (1 - 2 * α) / 16 := hδ_hi.trans (min_le_right _ _)
    have hδ_ε : δ ≤ ε / 128 := min_le_right _ _
    set K : ℕ := ⌈2 / θ⌉₊ + 2
    have hK1 : 1 ≤ K := by dsimp only [K]; omega
    obtain ⟨C_tup, hCtup_pos, hcard_tup⟩ :=
      card_powerRaised_tuple_levelSet_L2_le hσ0 hσ12 hα0 hα12 hθ0 hθ1 hδ0 hδ_hi (K := K) hK1
    set α' : ℝ := (α + δ) / (1 - 2 * δ)
    have hα_le_α' : α ≤ α' := by
      dsimp only [α']
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hα0, hδ0]
    have hα'_sub : α' - α ≤ 4 * δ := by
      have h1 : α' - α = (1 + 2 * α) * δ / (1 - 2 * δ) := by
        dsimp only [α']
        field_simp [show (1 - 2 * δ) ≠ 0 by linarith] <;> ring
      rw [h1, div_le_iff₀ (by linarith)]
      nlinarith only [hα0, hα12, hδ0, hδ_1m2α]
    have hl2_lip := (l2MultExponent_mono_lipschitz hα0.le hα_le_α').2
    have hl2_pos : 0 < l2MultExponent α := by
      unfold l2MultExponent; exact div_pos (by linarith) (by linarith)
    have hδ_lt_out : δ < l2MultExponent α * θ + ε := by
      have : 0 < l2MultExponent α * θ := mul_pos hl2_pos hθ0
      linarith
    have hEtup_lt_out : l2MultExponent α' * θ + 4 * δ < l2MultExponent α * θ + ε := by
      have h1 : l2MultExponent α' * θ ≤ (l2MultExponent α + 16 * δ) * θ :=
        mul_le_mul_of_nonneg_right (by linarith [hl2_lip, hα'_sub]) hθ0.le
      have h2 : 16 * δ * θ ≤ 16 * δ := by nlinarith only [hδ0, hθ1]
      linarith
    exact smoothedDyadic_largeValues_reduces_to_subbandwidth_tuples
      hσ0 hσ12 hα0 hα12 hθ0 hθ1 hK₀ hδ0 hδ_θ16 hδ_lt_out hEtup_lt_out hCtup_pos hcard_tup
      S hS_band hS_sep hS_large
  refine ⟨hmain, fun hθ_lt => ?_⟩
  have hl2_pos : 0 < l2MultExponent α := by
    unfold l2MultExponent; exact div_pos (by linarith) (by linarith)
  have hlt_α : l2MultExponent α * θ < α := by
    have hrat := (guthMaynard_subWavepacket_threshold_ge_three_eighths hα0 hα12).2.2.1
    rw [← hrat, lt_div_iff₀ hl2_pos, mul_comm] at hθ_lt
    exact hθ_lt
  set ε : ℝ := (α - l2MultExponent α * θ) / 2
  have hlim := hmain (show 0 < ε by dsimp only [ε]; linarith)
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with X hX1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Real.rpow_pos_of_pos hX_pos _)
    (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [ε]; linarith))

/-- **Theorem 2b (Unconditional Multiplicative Guth–Maynard `gmMultExponent α · θ` Smoothed Dyadic
Sparse Resonance):**
across all `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `0 < θ ≤ 1`, and `K₀ > 0`, any `1`-separated
large-value set `S(X) ⊆ [-X^θ, X^θ]` satisfies
`(S(X).card : ℝ) / X^{gmMultExponent α · θ + ε} → 0` for every `ε > 0` (and in particular
`(S(X).card : ℝ) / X^{(5 / 2) α θ + ε} → 0` on `0 < α ≤ 1 / 5`). -/
theorem tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard
    {σ α θ K₀ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK₀ : 0 < K₀)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (gmMultExponent α * θ + ε)) atTop (𝓝 0)) ∧
    (α ≤ 1 / 5 → ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ ((5 / 2 : ℝ) * α * θ + ε)) atTop (𝓝 0)) := by
  have hmain : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (gmMultExponent α * θ + ε)) atTop (𝓝 0) := by
    intro ε hε
    set δ : ℝ := min (min (θ / 16) ((1 - 2 * α) / 16)) (ε / 128)
    have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
    have hδ_hi : δ ≤ min (θ / 16) ((1 - 2 * α) / 16) := min_le_left _ _
    have hδ_θ16 : δ ≤ θ / 16 := hδ_hi.trans (min_le_left _ _)
    have hδ_1m2α : δ ≤ (1 - 2 * α) / 16 := hδ_hi.trans (min_le_right _ _)
    have hδ_ε : δ ≤ ε / 128 := min_le_right _ _
    set K : ℕ := ⌈2 / θ⌉₊ + 2
    have hK1 : 1 ≤ K := by dsimp only [K]; omega
    obtain ⟨C_tup, hCtup_pos, hcard_tup⟩ :=
      card_powerRaised_tuple_levelSet_GM_le hσ0 hσ12 hα0 hα12 hθ0 hθ1 hδ0 hδ_hi (K := K) hK1
    set α' : ℝ := (α + δ) / (1 - 2 * δ)
    have hα_le_α' : α ≤ α' := by
      dsimp only [α']
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hα0, hδ0]
    have hα'_sub : α' - α ≤ 4 * δ := by
      have h1 : α' - α = (1 + 2 * α) * δ / (1 - 2 * δ) := by
        dsimp only [α']
        field_simp [show (1 - 2 * δ) ≠ 0 by linarith] <;> ring
      rw [h1, div_le_iff₀ (by linarith)]
      nlinarith only [hα0, hα12, hδ0, hδ_1m2α]
    have hgm_lip := (gmMultExponent_mono_lipschitz hα0.le hα_le_α').2
    have hgm_pos : 0 < gmMultExponent α :=
      (dyadicPowerRaising_guthMaynard_crossover_dominance hα0 hα12).1
    have hδ_lt_out : δ < gmMultExponent α * θ + ε := by
      have : 0 < gmMultExponent α * θ := mul_pos hgm_pos hθ0
      linarith
    have hEtup_lt_out : gmMultExponent α' * θ + 7 * δ < gmMultExponent α * θ + ε := by
      have h1 : gmMultExponent α' * θ ≤ (gmMultExponent α + 16 * δ) * θ :=
        mul_le_mul_of_nonneg_right (by linarith [hgm_lip, hα'_sub]) hθ0.le
      have h2 : 16 * δ * θ ≤ 16 * δ := by nlinarith only [hδ0, hθ1]
      linarith
    exact smoothedDyadic_largeValues_reduces_to_subbandwidth_tuples
      hσ0 hσ12 hα0 hα12 hθ0 hθ1 hK₀ hδ0 hδ_θ16 hδ_lt_out hEtup_lt_out hCtup_pos hcard_tup
      S hS_band hS_sep hS_large
  refine ⟨hmain, fun h15 {ε} hε => ?_⟩
  have hgm_eq : gmMultExponent α * θ = (5 / 2 : ℝ) * α * θ := by
    unfold gmMultExponent; rw [if_pos h15]
  simpa only [hgm_eq] using hmain hε

/-- **Theorem 2c (Uniform `0 < θ < 3 / 8` Sub-Wavepacket Breaking of the `X^α` Bilinear Wavepacket
Barrier):**
across all `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `0 < θ ≤ 1`, and `K₀ > 0`, any `1`-separated
large-value set `S(X) ⊆ [-X^θ, X^θ]` satisfies `(S(X).card : ℝ) / X^α → 0` whenever
`θ < α / gmMultExponent α` — and in particular **uniformly for every `0 < θ < 3 / 8` across all
`0 < α < 1 / 2` simultaneously** (and for every `0 < θ < 2 / 5` on `0 < α ≤ 1 / 5`). -/
theorem tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_below_three_eighths
    {σ α θ K₀ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK₀ : 0 < K₀)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    (θ < α / gmMultExponent α →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0)) ∧
    (θ < 3 / 8 →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0)) ∧
    (α ≤ 1 / 5 → θ < 2 / 5 →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0)) := by
  obtain ⟨h38, h25, _, hsub⟩ := guthMaynard_subWavepacket_threshold_ge_three_eighths hα0 hα12
  obtain ⟨hgm_lim, _⟩ :=
    tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard
      hσ0 hσ12 hα0 hα12 hθ0 hθ1 hK₀ S hS_band hS_sep hS_large
  have hgen : θ < α / gmMultExponent α →
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0) := by
    intro hθ_lt
    have hprod_lt : gmMultExponent α * θ < α := hsub hθ0 hθ_lt
    set ε : ℝ := (α - gmMultExponent α * θ) / 2
    have hlim := hgm_lim (show 0 < ε by dsimp only [ε]; linarith)
    refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos hX_pos _)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [ε]; linarith))
  exact ⟨hgen, fun hlt38 => hgen (lt_of_lt_of_le hlt38 h38),
    fun h15 hlt25 => hgen (by rw [h25 h15]; exact hlt25)⟩

/-! ### Part 3: Scale-Invariant Zero-Capacity Cancellation and Low-Frequency Mellin Collar Constancy -/

/-- **Theorem 3a (High-Frequency Scale-Invariance Obstruction for Single-Scale Multiplicative
Sparse Resonance):**
for every `E > 0`, ordinate height `T ≥ 1`, and bandwidth exponent `θ > 0`, keeping `T` inside the
high-frequency bandwidth horizon `T ≤ X^θ` (`X > 0`) forces `T^E ≤ X^{E · θ}`, with exact
`θ`-independent cancellation `(T^{1 / θ})^{E · θ} = T^E` (`> 1` whenever `T > 1`) along the
boundary scale `X = T^{1 / θ}`. -/
theorem scaleInvariant_multiplicative_sparseResonance_floor
    {E T θ : ℝ} (hE : 0 < E) (hT1 : 1 ≤ T) (hθ0 : 0 < θ) :
    (T ^ (1 / θ)) ^ (E * θ) = T ^ E ∧
    (1 < T → 1 < T ^ E) ∧
    (∀ {X : ℝ}, 0 < X → T ≤ X ^ θ → T ^ E ≤ X ^ (E * θ)) := by
  have hT0 : 0 ≤ T := by linarith
  refine ⟨?_, fun hT_gt1 => Real.one_lt_rpow hT_gt1 hE, fun {X} hX hTX => ?_⟩
  · rw [← Real.rpow_mul hT0]
    congr 1; field_simp [hθ0.ne']
  · calc T ^ E ≤ (X ^ θ) ^ E := Real.rpow_le_rpow hT0 hTX hE.le
      _ = X ^ (E * θ) := by rw [← Real.rpow_mul hX.le, mul_comm]

/-- Normalized `(M, X)`-independent single-factor smooth dyadic partition Mellin transform
`∫_1^4 smoothPartKernel(y) y^{-(1 + 2σ) + iω} dy`. -/
def smoothPartNormalizedMellin (σ ω : ℝ) : ℂ :=
  ∫ y in (1 : ℝ)..(4 : ℝ),
    ((smoothPartKernel y : ℝ) : ℂ) *
      (y : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)

/-- **Theorem 3b (Low-Frequency Collar Mellin Scale Factorization, `(M, X)`-Constancy, and Uniform
Positivity):**
1. For every `σ ω : ℝ` and every block scale `M > 0`,
   `∫_M^{4 M} smoothPartKernel(u / M) u^{-(1 + 2σ) + iω} du = M^{-2σ + iω} · smoothPartNormalizedMellin σ ω`.
2. `(smoothPartNormalizedMellin σ 0).re > 0` for every `σ : ℝ`.
3. There exist `c_col > 0` and `δ_col > 0` (independent of `M` and `X`) such that for every
   `|ω| ≤ δ_col` and every `M > 0`, `c_col ≤ ‖smoothPartNormalizedMellin σ ω‖` and
   `c_col * M ^ (-2 * σ) ≤ ‖∫_M^{4 M} smoothPartKernel(u / M) u^{-(1 + 2σ) + iω} du‖`. -/
theorem smoothPartKernel_mellin_collar_constancy_and_pos (σ : ℝ) :
    (∀ (ω : ℝ) {M : ℝ}, 0 < M →
      (∫ u in M..(4 * M),
        ((smoothPartKernel (u / M) : ℝ) : ℂ) *
          (u : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
      (M : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) *
        smoothPartNormalizedMellin σ ω) ∧
    0 < (smoothPartNormalizedMellin σ 0).re ∧
    ∃ c_col δ_col : ℝ, 0 < c_col ∧ 0 < δ_col ∧
      ∀ {ω : ℝ}, |ω| ≤ δ_col →
        c_col ≤ ‖smoothPartNormalizedMellin σ ω‖ ∧
        ∀ {M : ℝ}, 0 < M →
          c_col * M ^ (-2 * σ) ≤
            ‖∫ u in M..(4 * M),
              ((smoothPartKernel (u / M) : ℝ) : ℂ) *
                (u : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ := by
  obtain ⟨hcd_K, _, _, hbounds_K, _, _⟩ := dyadicPartitionWindow_telescoping_and_scaling
  -- (1) Exact scale factorization `u = M y` on `[M, 4 M]`:
  have hscale : ∀ (ω : ℝ) {M : ℝ}, 0 < M →
      (∫ u in M..(4 * M),
        ((smoothPartKernel (u / M) : ℝ) : ℂ) *
          (u : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
      (M : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) *
        smoothPartNormalizedMellin σ ω := by
    intro ω M hM
    set s_z : ℂ := -((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I
    let f_y : ℝ → ℂ := fun y => ((smoothPartKernel y : ℝ) : ℂ) * (y : ℂ) ^ s_z
    have hcongr :
        (∫ u in M..(4 * M), ((smoothPartKernel (u / M) : ℝ) : ℂ) * (u : ℂ) ^ s_z) =
          (M : ℂ) ^ s_z * ∫ u in M..(4 * M), f_y (M⁻¹ * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hM hu.1
      have hq_pos : 0 < M⁻¹ * u := mul_pos (inv_pos.mpr hM) hu_pos
      have hu_eq : u = M * (M⁻¹ * u) := (mul_inv_cancel_left₀ hM.ne' u).symm
      have hcpow : (u : ℂ) ^ s_z = (M : ℂ) ^ s_z * ((M⁻¹ * u : ℝ) : ℂ) ^ s_z := by
        conv_lhs => rw [hu_eq]
        exact ofReal_mul_cpow_hb hM hq_pos s_z
      dsimp only [f_y]
      rw [hcpow, div_eq_inv_mul]; ring
    rw [hcongr, intervalIntegral.integral_comp_mul_left f_y (inv_ne_zero hM.ne'),
      inv_inv, Complex.real_smul, inv_mul_cancel₀ hM.ne',
      show M⁻¹ * (4 * M) = (4 : ℝ) by field_simp [hM.ne'], ← mul_assoc]
    congr 1
    have hMc_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    have hM_comb : (M : ℂ) ^ s_z * (M : ℂ) = (M : ℂ) ^ (s_z + 1) := by
      rw [Complex.cpow_add _ _ hMc_ne, Complex.cpow_one]
    rw [hM_comb]
    congr 1; dsimp only [s_z]; push_cast; ring
  -- (2) Strict zero-frequency positivity `(smoothPartNormalizedMellin σ 0).re > 0`:
  let g₀ : ℝ → ℝ := fun y => smoothPartKernel y * y ^ (-(1 + 2 * σ))
  have hg₀_cont : ContinuousOn g₀ (Set.Icc (1 : ℝ) 4) := by
    refine hcd_K.continuous.continuousOn.mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (by linarith [hy.1])
  have hg₀_int : ∀ a b : ℝ, a ∈ Set.Icc (1 : ℝ) 4 → b ∈ Set.Icc (1 : ℝ) 4 →
      IntervalIntegrable g₀ volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Icc (1 : ℝ) 4 :=
      Set.uIcc_subset_Icc ha hb
    exact (hg₀_cont.mono hsub).intervalIntegrable (μ := volume)
  have hg₀_nn : ∀ y ∈ Set.Icc (1 : ℝ) 4, 0 ≤ g₀ y := fun y hy =>
    mul_nonneg (hbounds_K y).1 (Real.rpow_nonneg (by linarith [hy.1]) _)
  have hK2 : smoothPartKernel 2 = 1 := by
    unfold smoothPartKernel
    rw [GaloisForLFunctions.HTGeometry.smoothWeight_eq_one zero_lt_two le_rfl,
      GaloisForLFunctions.HTGeometry.smoothWeight_eq_zero zero_lt_one (by norm_num), sub_zero]
  have hg₀_2_pos : 0 < g₀ 2 := by
    dsimp only [g₀]; rw [hK2, one_mul]; exact Real.rpow_pos_of_pos zero_lt_two _
  have hg₀_contAt2 : ContinuousAt g₀ 2 :=
    hg₀_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.continuousAt_iff.mp hg₀_contAt2 (g₀ 2 / 2) (half_pos hg₀_2_pos)
  set d₀ : ℝ := min (1 / 2) (r₀ / 2)
  have hd₀_pos : 0 < d₀ := lt_min (by norm_num) (half_pos hr₀_pos)
  have hd₀_half : d₀ ≤ 1 / 2 := min_le_left _ _
  have hd₀_r : d₀ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
  have hre_zero_eq : (smoothPartNormalizedMellin σ 0).re = ∫ y in (1 : ℝ)..(4 : ℝ), g₀ y := by
    have heq_int :
        smoothPartNormalizedMellin σ 0 = ((∫ y in (1 : ℝ)..(4 : ℝ), g₀ y : ℝ) : ℂ) := by
      unfold smoothPartNormalizedMellin
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      dsimp only [g₀]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hy_pos.le]
      push_cast; rfl
    rw [heq_int, Complex.ofReal_re]
  have hre_pos : 0 < (smoothPartNormalizedMellin σ 0).re := by
    rw [hre_zero_eq]
    have hm1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
    have hm2 : 2 - d₀ ∈ Set.Icc (1 : ℝ) 4 := ⟨by linarith, by linarith⟩
    have hm3 : 2 + d₀ ∈ Set.Icc (1 : ℝ) 4 := ⟨by linarith, by linarith⟩
    have hm4 : (4 : ℝ) ∈ Set.Icc (1 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hg₀_int 1 (2 - d₀) hm1 hm2) (hg₀_int (2 - d₀) 4 hm2 hm4)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hg₀_int (2 - d₀) (2 + d₀) hm2 hm3) (hg₀_int (2 + d₀) 4 hm3 hm4)
    rw [← hsp1, ← hsp2]
    have hleft_nn : 0 ≤ ∫ y in (1 : ℝ)..(2 - d₀), g₀ y :=
      intervalIntegral.integral_nonneg (by linarith) fun y hy =>
        hg₀_nn y ⟨hy.1, by linarith [hy.2]⟩
    have hright_nn : 0 ≤ ∫ y in (2 + d₀)..(4 : ℝ), g₀ y :=
      intervalIntegral.integral_nonneg (by linarith) fun y hy =>
        hg₀_nn y ⟨by linarith [hy.1], hy.2⟩
    have hmid_lo : d₀ * g₀ 2 ≤ ∫ y in (2 - d₀)..(2 + d₀), g₀ y := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (intervalIntegrable_const (μ := volume) (c := g₀ 2 / 2))
        (hg₀_int (2 - d₀) (2 + d₀) hm2 hm3)
        fun y hy => by
          have hdist : dist y 2 < r₀ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hb := hr₀_ball hdist
          rw [Real.dist_eq] at hb
          linarith [(abs_lt.mp hb).1]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have : 0 < d₀ * g₀ 2 := mul_pos hd₀_pos hg₀_2_pos
    linarith
  -- (3) Explicit Lipschitz collar bound `‖M_part(σ, ω) - M_part(σ, 0)‖ ≤ 6 B_σ |ω|`:
  set B_σ : ℝ := max 1 ((4 : ℝ) ^ (-(1 + 2 * σ)))
  have hBσ_pos : 0 < B_σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlip_ω : ∀ ω : ℝ,
      ‖smoothPartNormalizedMellin σ ω - smoothPartNormalizedMellin σ 0‖ ≤
        6 * B_σ * |ω| := by
    intro ω
    have hcont_w : ∀ w : ℝ, IntervalIntegrable
        (fun y : ℝ => ((smoothPartKernel y : ℝ) : ℂ) *
          (y : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (w : ℂ) * Complex.I)) volume 1 4 := by
      intro w
      refine (ContinuousOn.mul (Complex.continuous_ofReal.comp hcd_K.continuous).continuousOn ?_).intervalIntegrable_of_Icc
        (by norm_num)
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
        Or.inl (by simp; linarith [hy.1])
    unfold smoothPartNormalizedMellin
    rw [← intervalIntegral.integral_sub (hcont_w ω) (hcont_w 0)]
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (1 : ℝ)) (b := 4)
      (f := fun y : ℝ =>
        ((smoothPartKernel y : ℝ) : ℂ) *
            (y : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) -
          ((smoothPartKernel y : ℝ) : ℂ) *
            (y : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))
      (C := 2 * B_σ * |ω|) fun y hy => by
        rw [Set.uIoc_of_le (by norm_num)] at hy
        have hy1 : 1 ≤ y := hy.1.le
        have hy4 : y ≤ 4 := hy.2
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
        have hyc_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hbounds_K y).1]
        -- Differentiate `u ↦ (y : ℂ) ^ (-(1 + 2σ) + i u)` on `[0, ω]`:
        let φ : ℝ → ℂ := fun u => (y : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        let φ' : ℝ → ℂ := fun u =>
          φ u * ((Real.log y : ℝ) : ℂ) * Complex.I
        have hd_φ : ∀ u ∈ Set.uIcc 0 ω, HasDerivAt φ (φ' u) u := by
          intro u _
          have hlin : HasDerivAt
              (fun v : ℝ => -((1 + 2 * σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)
              (0 + 1 * Complex.I) u :=
            (hasDerivAt_const u _).add ((hasDerivAt_id u).ofReal_comp.mul_const Complex.I)
          have hc := hlin.const_cpow (Or.inl hyc_ne)
          rw [← Complex.ofReal_log hy_pos.le] at hc
          exact hc.congr_deriv (by dsimp only [φ', φ]; ring)
        have hint_φ' : IntervalIntegrable φ' volume 0 ω := by
          have hcont_φ' : Continuous φ' := by
            dsimp only [φ', φ]
            exact ((Continuous.const_cpow (by fun_prop) (Or.inl hyc_ne)).mul
              continuous_const).mul continuous_const
          exact hcont_φ'.intervalIntegrable (μ := volume) 0 ω
        have hsub_eq : φ ω - φ 0 = ∫ u in (0 : ℝ)..ω, φ' u :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_φ hint_φ').symm
        change smoothPartKernel y * ‖φ ω - φ 0‖ ≤ 2 * B_σ * |ω|
        rw [hsub_eq]
        have hy_rpow_le : y ^ (-(1 + 2 * σ)) ≤ B_σ := by
          rcases le_or_gt (-(1 + 2 * σ)) 0 with hnp | hp
          · calc y ^ (-(1 + 2 * σ)) ≤ (1 : ℝ) ^ (-(1 + 2 * σ)) :=
                  Real.rpow_le_rpow_of_nonpos zero_lt_one hy1 hnp
              _ = 1 := Real.one_rpow _
              _ ≤ B_σ := le_max_left _ _
          · calc y ^ (-(1 + 2 * σ)) ≤ (4 : ℝ) ^ (-(1 + 2 * σ)) :=
                  Real.rpow_le_rpow hy_pos.le hy4 hp.le
              _ ≤ B_σ := le_max_right _ _
        have hlogy_le2 : |Real.log y| ≤ 2 := by
          rw [abs_of_nonneg (Real.log_nonneg hy1)]
          have hl : Real.log y ≤ Real.log 4 := Real.log_le_log hy_pos hy4
          have hl4 : Real.log 4 ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            have := Real.log_two_lt_d9; push_cast; linarith
          linarith
        have hm_φ := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := ω) (f := φ') (C := 2 * B_σ) fun u _ => by
            dsimp only [φ', φ]
            rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
            have hre : (-((1 + 2 * σ : ℝ) : ℂ) + (u : ℂ) * Complex.I).re = -(1 + 2 * σ) := by simp
            rw [hre]
            calc y ^ (-(1 + 2 * σ)) * |Real.log y|
                ≤ B_σ * 2 := mul_le_mul hy_rpow_le hlogy_le2 (abs_nonneg _) hBσ_pos.le
              _ = 2 * B_σ := by ring
        rw [sub_zero] at hm_φ
        calc smoothPartKernel y * ‖∫ u in (0 : ℝ)..ω, φ' u‖
            ≤ 1 * (2 * B_σ * |ω|) :=
              mul_le_mul (hbounds_K y).2 hm_φ (norm_nonneg _) zero_le_one
          _ = 2 * B_σ * |ω| := one_mul _
    refine hm.trans_eq ?_
    rw [show (4 : ℝ) - 1 = 3 by norm_num, abs_of_nonneg (by norm_num)]; ring
  set c_col : ℝ := (smoothPartNormalizedMellin σ 0).re / 2
  set δ_col : ℝ := c_col / (6 * B_σ)
  have hc_pos : 0 < c_col := half_pos hre_pos
  have hδc_pos : 0 < δ_col := div_pos hc_pos (by positivity)
  refine ⟨hscale, hre_pos, c_col, δ_col, hc_pos, hδc_pos, fun {ω} hω_le => ?_⟩
  have hnorm0_ge : 2 * c_col ≤ ‖smoothPartNormalizedMellin σ 0‖ := by
    have h1 := Complex.re_le_norm (smoothPartNormalizedMellin σ 0)
    dsimp only [c_col]; linarith
  have hdiff_le : ‖smoothPartNormalizedMellin σ ω - smoothPartNormalizedMellin σ 0‖ ≤ c_col := by
    calc ‖smoothPartNormalizedMellin σ ω - smoothPartNormalizedMellin σ 0‖
        ≤ 6 * B_σ * |ω| := hlip_ω ω
      _ ≤ 6 * B_σ * δ_col := mul_le_mul_of_nonneg_left hω_le (by positivity)
      _ = c_col := by dsimp only [δ_col]; field_simp [hBσ_pos.ne']
  have hnorm_ω_ge : c_col ≤ ‖smoothPartNormalizedMellin σ ω‖ := by
    have htri := norm_add_le
      (smoothPartNormalizedMellin σ ω)
      (smoothPartNormalizedMellin σ 0 - smoothPartNormalizedMellin σ ω)
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  refine ⟨hnorm_ω_ge, fun {M} hM => ?_⟩
  rw [hscale ω hM, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hM]
  have hre_M : (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I).re = -2 * σ := by simp
  rw [hre_M, mul_comm]
  exact mul_le_mul_of_nonneg_right hnorm_ω_ge (Real.rpow_nonneg hM.le _)

#print axioms dyadicPowerRaising_guthMaynard_crossover_dominance
#print axioms guthMaynard_subWavepacket_threshold_ge_three_eighths
#print axioms tendsto_zero_smoothedDyadic_largeValues_multiplicative_L2
#print axioms tendsto_zero_smoothedDyadic_largeValues_multiplicative_guthMaynard
#print axioms tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_below_three_eighths
#print axioms scaleInvariant_multiplicative_sparseResonance_floor
#print axioms smoothPartKernel_mellin_collar_constancy_and_pos

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
