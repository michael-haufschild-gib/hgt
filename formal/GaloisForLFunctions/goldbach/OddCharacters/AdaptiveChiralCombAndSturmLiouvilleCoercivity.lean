import GaloisForLFunctions.goldbach.OddCharacters.ChiralPolarization
import GaloisForLFunctions.goldbach.LiLiu.RepresentationBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Adaptive Chiral Extraction, Macroscopic-Mass Grid-Avoiding Comb Saturation, and Fourth-Order `N⁴` Sturm–Liouville Mellin Coercivity

`ChiralPolarization` showed that for every nonzero left-chiral `ψ : CentralProfile`
(`IsLeftChiral ψ`) and its symmetric split weight `φ = splitTestWeight ψ`,
`φ.mass * 𝔖(N) - correlation φ N = 2 * Re ⟪v_N(ψ), T_{N, a, b} v_N(ψ.reflect)⟫_ℂ`, while
`InfiniteBilateralSpectrum` proved that for any *fixed* nonzero `ψ`, `‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖`
grows as `Θ(N^{2a})`.

This module analyzes `N`-adaptive left-chiral profiles `ψ_N` in `Route ODD`:

1. **Strict universal left-chiral split-mass ceiling (`splitTestWeight_mass_lt_one_third`):**
   Every nonzero left-chiral `ψ : CentralProfile` satisfies
   `0 < (splitTestWeight ψ hleft hnz).mass < 1 / 3`.

2. **Pointwise single-target adaptive chiral prime-pair extraction criterion
   (`centralPrimePairs_nonempty_of_adaptive_chiral_bound`):**
   At any individual integer `N = k + 2 ≥ 4` (with no `atTop` filter and allowing `ψ` to depend on
   `N`), if some left-chiral `ψ` and `stage2StripEdge < a < b < 1 / 2` satisfy
   `2 * Re ⟪v_N(ψ), T_{N, a, b} v_N(ψ.reflect)⟫_ℂ < φ.mass * 𝔖(N) - 4 (log N)² / √N`, then
   `(centralPrimePairs N).Nonempty`, producing genuine primes `p, q ∈ [N / 3, 2 N / 3]` with
   `p + q = N`.

3. **Macroscopic-mass grid-avoiding chiral comb saturation
   (`exists_adaptive_leftChiral_comb_approaching_one_third`):**
   Without a derivative / Sobolev constraint on `ψ_N`, even requiring `φ_N.mass ≥ 1 / 3 - ε` near
   the universal ceiling `1 / 3` cannot prevent `100%` main-term cancellation: for every
   `ε ∈ (0, 1 / 3)` and every `N = k + 2 ≥ 4` with `48 / ε ≤ N`, placing disjoint flat-top
   `ContDiffBump` plateaus across the inter-integer cells `(m / N, (m + 1) / N) ⊂ (1 / 3, 1 / 2)`
   yields a smooth left-chiral `ψ_{N, ε}` with `1 / 3 - ε ≤ φ_{N, ε}.mass < 1 / 3`,
   `correlation φ_{N, ε} N = 0`, and
   `2 * Re ⟪v_N(ψ_{N, ε}), T_{N, a, b} v_N(ψ_{N, ε}.reflect)⟫_ℂ = φ_{N, ε}.mass * 𝔖(N) ≥ (1 / 3 - ε) 𝔖(N)`.

4. **Second-order Euler–Mellin integration by parts & fourth-order `(8 / 729) N⁴` Sturm–Liouville
   coercivity (`chiralQuadBoundaryTest_eq_scaled_mellin_eulerSq`,
   `grid_vanishing_sturmLiouville_poincare_coercivity`):**
   Applying `(eulerDamp g)(u) = g(u) - u g'(u)` twice eliminates the `(1 + a + i t)²` factor from
   `chiralQuadBoundaryTest`:
   `chiralQuadBoundaryTest ψ N a t = N^(a + i t) * mellin (eulerDamp (eulerDamp (chiralCompanion ψ))) (a + i t)`.
   On the real line, its companion `realEulerSqCompanion ψ u = u² (u (u^(-1/2) ψ(u))')'` obeys the
   unconditional fourth-order Poincaré lower bound
   `(8 / 729) * N^4 * ∫_{1/3}^{1/2} ψ(u)^2 du ≤ ∫_{1/3}^{1/2} (realEulerSqCompanion ψ u)^2 du`
   for every `N ≥ 1` and every left-chiral `ψ` vanishing at all grid points `m / N`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators ContDiff

noncomputable section
set_option autoImplicit false

/-! ## Part I: Strict Universal Left-Chiral Split-Mass Ceiling `< 1 / 3` -/

/-- **Strict universal left-chiral split-mass ceiling:**
for every `ψ : CentralProfile` with `hleft : IsLeftChiral ψ` and `hnz : ∃ x, ψ x ≠ 0`,
`0 < (splitTestWeight ψ hleft hnz).mass < 1 / 3`. -/
theorem splitTestWeight_mass_lt_one_third (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) :
    0 < (splitTestWeight ψ hleft hnz).mass ∧
      (splitTestWeight ψ hleft hnz).mass < 1 / 3 := by
  let φ := splitTestWeight ψ hleft hnz
  refine ⟨φ.mass_pos, ?_⟩
  rw [splitTestWeight_mass ψ hleft hnz]
  have hz_third : ψ (1 / 3 : ℝ) = 0 :=
    Function.notMem_support.mp fun h => (hleft h).1.ne rfl
  have hcont : ContinuousAt ψ (1 / 3 : ℝ) := ψ.smooth.continuous.continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let δ : ℝ := min (δ₀ / 2) (1 / 12)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le12 : δ ≤ 1 / 12 := min_le_right _ _
  have hδ_lt_δ0 : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith only [hδ₀_pos])
  have hc2 : HasCompactSupport (fun u : ℝ => ψ u ^ 2) :=
    HasCompactSupport.intro isCompact_Icc fun u hx => by
      have h0 : ψ u = 0 := Function.notMem_support.mp fun hu => hx (ψ.supported hu)
      simp [h0]
  have hint_all : Integrable (fun u : ℝ => ψ u ^ 2) :=
    (ψ.smooth.continuous.pow 2).integrable_of_hasCompactSupport hc2
  have hset_eq : (∫ u : ℝ, ψ u ^ 2) = ∫ u in Ioc (1 / 3 : ℝ) (1 / 2), ψ u ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have h0 : ψ u = 0 := Function.notMem_support.mp fun h => hu ⟨(hleft h).1, (hleft h).2.le⟩
    simp [h0]
  rw [hset_eq, ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)]
  have hint1 : IntervalIntegrable (fun u : ℝ => ψ u ^ 2) volume (1 / 3 : ℝ) (1 / 3 + δ) :=
    (ψ.smooth.continuous.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => ψ u ^ 2) volume (1 / 3 + δ) (1 / 2 : ℝ) :=
    (ψ.smooth.continuous.pow 2).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hbd1 : (∫ u in (1 / 3 : ℝ)..(1 / 3 + δ), ψ u ^ 2) ≤
      ∫ _u in (1 / 3 : ℝ)..(1 / 3 + δ), (1 / 4 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith only [hδ_pos]) hint1
      intervalIntegrable_const fun u hu => ?_
    have hdist : dist u (1 / 3 : ℝ) < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith only [hu.1])]
      exact ( show u - 1 / 3 ≤ δ by linarith only [hu.2] ).trans_lt hδ_lt_δ0
    have hlt := hδ₀ hdist
    rw [hz_third, Real.dist_eq, sub_zero, abs_of_nonneg (ψ.values u).1] at hlt
    calc
      ψ u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (ψ.values u).1 hlt.le 2
      _ = 1 / 4 := by norm_num
  have hbd2 : (∫ u in (1 / 3 + δ)..(1 / 2 : ℝ), ψ u ^ 2) ≤
      ∫ _u in (1 / 3 + δ)..(1 / 2 : ℝ), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith only [hδ_le12]) hint2
      intervalIntegrable_const fun u _ => ?_
    have hv := ψ.values u
    calc
      ψ u ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hv.1 hv.2 2
      _ = 1 := one_pow 2
  have hev1 : (∫ _u in (1 / 3 : ℝ)..(1 / 3 + δ), (1 / 4 : ℝ)) = δ / 4 := by
    simp [intervalIntegral.integral_const]
    ring
  have hev2 : (∫ _u in (1 / 3 + δ)..(1 / 2 : ℝ), (1 : ℝ)) = 1 / 6 - δ := by
    simp [intervalIntegral.integral_const]
    ring
  linarith only [hbd1, hbd2, hev1, hev2, hδ_pos]

/-! ## Part II: Pointwise Single-Target Adaptive Chiral Prime-Pair Criterion -/

/-- **Pointwise single-target adaptive chiral prime-pair extraction criterion:**
for any individual integer `N = k + 2 ≥ 4`, if *some* left-chiral `ψ : CentralProfile` and
`stage2StripEdge < a < b < 1 / 2` satisfy
`2 * Re ⟪v_N(ψ), T_{N, a, b} v_N(ψ.reflect)⟫_ℂ < φ.mass * 𝔖(N) - 4 (log N)² / √N`,
then `centralPrimePairs N` is nonempty and `N` is a sum of two primes in `[N / 3, 2 N / 3]`. -/
theorem centralPrimePairs_nonempty_of_adaptive_chiral_bound
    {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    (hbd :
      2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
          unconditionalHardyOperator hN ha hab.le hb
            (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re <
        (splitTestWeight ψ hleft hnz).mass * singularSeries (k + 2) -
          4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) :
    (centralPrimePairs (k + 2)).Nonempty ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k + 2 ∧
        (p : ℝ) ∈ Icc (((k + 2 : ℕ) : ℝ) / 3) (2 * ((k + 2 : ℕ) : ℝ) / 3) ∧
        (q : ℝ) ∈ Icc (((k + 2 : ℕ) : ℝ) / 3) (2 * ((k + 2 : ℕ) : ℝ) / 3) := by
  let φ := splitTestWeight ψ hleft hnz
  have hpol := chiral_goldbach_polarization hN hleft hnz ha hab hb
  change φ.mass * singularSeries (k + 2) - correlation φ (k + 2) = _ at hpol
  have hcorr_gt :
      4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) <
        correlation φ (k + 2) := by
    linarith only [hpol, hbd]
  have hN1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
  have hN_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := zero_lt_one.trans_le hN1
  have hsqrt_pos : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hL_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) := Real.log_nonneg hN1
  have hmulN :
      4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) <
        correlation φ (k + 2) * ((k + 2 : ℕ) : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hcorr_gt hN_pos
    have hsimp :
        (4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) *
            ((k + 2 : ℕ) : ℝ) =
          4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
      calc
        (4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) *
            ((k + 2 : ℕ) : ℝ)
          = (4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) *
              (Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
            rw [Real.mul_self_sqrt hN_pos.le]
        _ = 4 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
            field_simp [hsqrt_pos.ne']
    rwa [hsimp] at hm
  have hpp_rem := correlation_mul_le_count_add_primePowers φ φ.values φ.supported
    (by omega : 1 ≤ k + 2)
  have hcheb := mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le hN1) hL_nn
  have hcard_pos_real :
      0 < (((centralPrimePairs (k + 2)).card : ℝ)) * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 := by
    nlinarith only [hmulN, hpp_rem, hcheb]
  have hcard_pos : 0 < (centralPrimePairs (k + 2)).card := by
    by_contra h0
    have hc0 : (centralPrimePairs (k + 2)).card = 0 := by omega
    rw [hc0, Nat.cast_zero, zero_mul] at hcard_pos_real
    exact lt_irrefl 0 hcard_pos_real
  have hne : (centralPrimePairs (k + 2)).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, ?_⟩
  obtain ⟨⟨p, q⟩, hpq⟩ := hne
  obtain ⟨hs, hpr, hqr, hw, hv⟩ := Finset.mem_filter.mp hpq
  have hwin : ∀ m : ℕ, inWindow (k + 2) m →
      (m : ℝ) ∈ Icc (((k + 2 : ℕ) : ℝ) / 3) (2 * ((k + 2 : ℕ) : ℝ) / 3) := by
    intro m hm
    have a1 := (le_div_iff₀ hN_pos).mp hm.1
    have a2 := (div_le_iff₀ hN_pos).mp hm.2
    exact ⟨by linarith only [a1], by linarith only [a2]⟩
  exact ⟨p, q, hpr, hqr, mem_antidiagonal.mp hs, hwin p hw, hwin q hv⟩

/-! ## Part III: Macroscopic-Mass Grid-Avoiding Adaptive Chiral Comb Saturation -/

private def combCellBump (N : ℕ) (hN : 1 ≤ N) {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (m : ℕ) : ContDiffBump ((2 * (m : ℝ) + 1) / (2 * (N : ℝ))) where
  rIn := (1 - 2 * η) / (2 * (N : ℝ))
  rOut := (1 - η) / (2 * (N : ℝ))
  rIn_pos := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_pos (by linarith only [hη8]) (by positivity)
  rIn_lt_rOut := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact div_lt_div_of_pos_right (by linarith only [hη0]) (by positivity)

private lemma combCellBump_support_sub_cell {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (m : ℕ) :
    Function.support (combCellBump N hN hη0 hη8 m) ⊆
      Ioo ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
  rw [(combCellBump N hN hη0 hη8 m).support_eq]
  intro u hu
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  change dist u ((2 * (m : ℝ) + 1) / (2 * (N : ℝ))) < (1 - η) / (2 * (N : ℝ)) at hu
  rw [Real.dist_eq, abs_lt] at hu
  have hlo : (m : ℝ) / (N : ℝ) <
      (2 * (m : ℝ) + 1) / (2 * (N : ℝ)) - (1 - η) / (2 * (N : ℝ)) := by
    have heq :
        (2 * (m : ℝ) + 1) / (2 * (N : ℝ)) - (1 - η) / (2 * (N : ℝ)) - (m : ℝ) / (N : ℝ) =
          η / (2 * (N : ℝ)) := by
      field_simp [hNr.ne']
      ring
    have hpos : 0 < η / (2 * (N : ℝ)) := by positivity
    linarith only [heq, hpos]
  have hhi :
      (2 * (m : ℝ) + 1) / (2 * (N : ℝ)) + (1 - η) / (2 * (N : ℝ)) <
        (((m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    push_cast
    have heq :
        ((m : ℝ) + 1) / (N : ℝ) -
            ((2 * (m : ℝ) + 1) / (2 * (N : ℝ)) + (1 - η) / (2 * (N : ℝ))) =
          η / (2 * (N : ℝ)) := by
      field_simp [hNr.ne']
      ring
    have hpos : 0 < η / (2 * (N : ℝ)) := by positivity
    linarith only [heq, hpos]
  exact ⟨by linarith only [hu.1, hlo], by linarith only [hu.2, hhi]⟩

/-- **Macroscopic-mass adaptive chiral comb saturation:**
for every `ε ∈ (0, 1 / 3)` and every `N = k + 2 ≥ 4` with `48 / ε ≤ N`, there exists a smooth
left-chiral profile `ψ : CentralProfile` (`IsLeftChiral ψ`, `∃ x, ψ x ≠ 0`) whose split weight
`φ = splitTestWeight ψ` satisfies `1 / 3 - ε ≤ φ.mass < 1 / 3`, `correlation φ N = 0`, and
`2 * Re ⟪v_N(ψ), T_{N, a, b} v_N(ψ.reflect)⟫_ℂ = φ.mass * 𝔖(N) ≥ (1 / 3 - ε) * 𝔖(N)`. -/
theorem exists_adaptive_leftChiral_comb_approaching_one_third
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    {k : ℕ} (hN4 : 4 ≤ k + 2) (hN_big : 48 / ε ≤ ((k + 2 : ℕ) : ℝ)) :
    ∃ (ψ : CentralProfile) (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0),
      let φ := splitTestWeight ψ hleft hnz
      (1 / 3 - ε ≤ φ.mass ∧ φ.mass < 1 / 3) ∧
      correlation φ (k + 2) = 0 ∧
      ∀ {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2),
        2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
            unconditionalHardyOperator hN4 ha hab.le hb
              (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re =
          φ.mass * singularSeries (k + 2) ∧
        (1 / 3 - ε) * singularSeries (k + 2) ≤
          2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
              unconditionalHardyOperator hN4 ha hab.le hb
                (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re := by
  let N : ℕ := k + 2
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h144_lt : (144 : ℝ) < (N : ℝ) := by
    have hm := (div_le_iff₀ hε0).mp hN_big
    change 48 ≤ (N : ℝ) * ε at hm
    have hmul := mul_lt_mul_of_pos_left hε1 hNr_pos
    linarith only [hm, hmul]
  have hN145 : 145 ≤ N := by
    have : 144 < N := by exact_mod_cast h144_lt
    omega
  let m₀ : ℕ := N / 3 + 1
  let m₁ : ℕ := (N - 1) / 2
  have hm_lt : m₀ < m₁ := by dsimp only [m₀, m₁]; omega
  let η : ℝ := min (1 / 8) (ε / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hη_eps : 2 * η ≤ ε := by
    have h1 : η ≤ ε / 2 := min_le_right _ _
    linarith only [h1]
  let S : Finset ℕ := Ico m₀ m₁
  let B (m : ℕ) := combCellBump N hN1 hη0 hη8 m
  let f (x : ℝ) : ℝ := ∑ m ∈ S, B m x
  have hcell_sub : ∀ m ∈ S,
      Ioo ((m : ℝ) / (N : ℝ)) (((m + 1 : ℕ) : ℝ) / (N : ℝ)) ⊆ Ioo (1 / 3 : ℝ) (1 / 2) := by
    intro m hm
    rcases mem_Ico.mp hm with ⟨hlo_m, hhi_m⟩
    intro u hu
    have h1 : (1 / 3 : ℝ) < (m : ℝ) / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hNr_pos]
      have hnat : N < 3 * m := by dsimp only [m₀] at hlo_m; omega
      have hreal : (N : ℝ) < ((3 * m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith only [hreal]
    have h2 : (((m + 1 : ℕ) : ℝ) / (N : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hNr_pos (by norm_num)]
      have hnat : 2 * (m + 1) < N := by dsimp only [m₁] at hhi_m; omega
      have hreal : ((2 * (m + 1) : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hnat
      push_cast at hreal ⊢
      linarith only [hreal]
    exact ⟨h1.trans hu.1, hu.2.trans h2⟩
  have hdisj : ∀ {m₁' m₂' : ℕ} {x : ℝ}, m₁' ≠ m₂' → B m₁' x ≠ 0 → B m₂' x = 0 := by
    intro m₁' m₂' x hne h1
    by_contra h2
    have hx1 := combCellBump_support_sub_cell hN1 hη0 hη8 m₁' h1
    have hx2 := combCellBump_support_sub_cell hN1 hη0 hη8 m₂' h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((m₁' + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (m₂' : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hNr_pos.le
      linarith only [hx1.2, hx2.1, hle]
    · have hle : ((m₂' + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (m₁' : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hNr_pos.le
      linarith only [hx2.2, hx1.1, hle]
  have hf_smooth : ContDiff ℝ ∞ f := by
    dsimp only [f]
    exact ContDiff.sum fun m _ => (B m).contDiff
  have hf_vals : ∀ x : ℝ, f x ∈ Icc (0 : ℝ) 1 := by
    intro x
    refine ⟨Finset.sum_nonneg fun m _ => (B m).nonneg, ?_⟩
    by_cases hex : ∃ m ∈ S, B m x ≠ 0
    · obtain ⟨m, hmS, hmx⟩ := hex
      have hsingle : f x = B m x :=
        Finset.sum_eq_single m (fun m' _ hne => hdisj hne.symm hmx)
          (fun hnot => absurd hmS hnot)
      rw [hsingle]
      exact (B m).le_one
    · push Not at hex
      have h0 : f x = 0 := Finset.sum_eq_zero hex
      rw [h0]; norm_num
  have hf_left : Function.support f ⊆ Ioo (1 / 3 : ℝ) (1 / 2) := by
    intro x hx
    have hex : ∃ m ∈ S, B m x ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hx (Finset.sum_eq_zero hnot)
    obtain ⟨m, hmS, hmx⟩ := hex
    exact hcell_sub m hmS (combCellBump_support_sub_cell hN1 hη0 hη8 m hmx)
  let ψ : CentralProfile :=
    ⟨f, hf_smooth, hf_vals, fun x hx => ⟨(hf_left hx).1.le, (hf_left hx).2.le.trans (by norm_num)⟩⟩
  have hleft : IsLeftChiral ψ := hf_left
  have hm0_mem : m₀ ∈ S := mem_Ico.mpr ⟨le_rfl, hm_lt⟩
  have hnz : ∃ x : ℝ, ψ x ≠ 0 := by
    let c₀ : ℝ := (2 * (m₀ : ℝ) + 1) / (2 * (N : ℝ))
    refine ⟨c₀, ?_⟩
    have hc_pos : 0 < B m₀ c₀ := (B m₀).pos_of_mem_ball (Metric.mem_ball_self (B m₀).rOut_pos)
    have hsingle : ψ c₀ = B m₀ c₀ :=
      Finset.sum_eq_single m₀ (fun m' _ hne => hdisj hne.symm hc_pos.ne')
        (fun hnot => absurd hm0_mem hnot)
    rw [hsingle]
    exact hc_pos.ne'
  let φ := splitTestWeight ψ hleft hnz
  -- Grid vanishing `ψ (q / N) = 0` for all `q : ℕ`, giving `correlation φ N = 0`.
  have hgrid_zero : ∀ q : ℕ, ψ ((q : ℝ) / (N : ℝ)) = 0 := by
    intro q
    change ∑ m ∈ S, B m ((q : ℝ) / (N : ℝ)) = 0
    refine Finset.sum_eq_zero fun m _ => ?_
    by_contra hne
    rcases combCellBump_support_sub_cell hN1 hη0 hη8 m hne with ⟨hm1, hm2⟩
    rw [div_lt_div_iff_of_pos_right hNr_pos] at hm1 hm2
    have h1 : m < q := Nat.cast_lt.mp hm1
    have h2 : q < m + 1 := Nat.cast_lt.mp hm2
    omega
  have hcorr0 : correlation φ N = 0 := by
    unfold correlation
    have hsum : ∑ p ∈ antidiagonal N,
        (if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_le : p.1 ≤ N := by have := mem_antidiagonal.mp hp; omega
      split_ifs
      · unfold coefficient
        have h1 : ψ ((p.1 : ℝ) / (N : ℝ)) = 0 := hgrid_zero p.1
        have h2 : ψ (1 - (p.1 : ℝ) / (N : ℝ)) = 0 := by
          have hsub : 1 - (p.1 : ℝ) / (N : ℝ) = (((N - p.1 : ℕ) : ℝ) / (N : ℝ)) := by
            rw [Nat.cast_sub hp_le, sub_div, div_self hNr_pos.ne']
          rw [hsub]
          exact hgrid_zero (N - p.1)
        simp [φ, splitTestWeight_apply, h1, h2]
      · rfl
    rw [hsum, zero_div]
  -- Mass lower bound `1 / 3 - ε ≤ φ.mass`.
  have hmass_ge : 1 / 3 - ε ≤ φ.mass := by
    dsimp only [φ]
    rw [splitTestWeight_mass ψ hleft hnz]
    have hpt_sq : ∀ x : ℝ, ψ x ^ 2 = ∑ m ∈ S, (B m x) ^ 2 := by
      intro x
      by_cases hex : ∃ m ∈ S, B m x ≠ 0
      · obtain ⟨m, hmS, hmx⟩ := hex
        have hs1 : ψ x = B m x :=
          Finset.sum_eq_single m (fun m' _ hne => hdisj hne.symm hmx)
            (fun hnot => absurd hmS hnot)
        have hs2 : ∑ m' ∈ S, (B m' x) ^ 2 = (B m x) ^ 2 :=
          Finset.sum_eq_single m
            (fun m' _ hne => by rw [hdisj hne.symm hmx, zero_pow two_ne_zero])
            (fun hnot => absurd hmS hnot)
        rw [hs1, hs2]
      · push Not at hex
        have hs1 : ψ x = 0 := Finset.sum_eq_zero hex
        have hs2 : ∑ m' ∈ S, (B m' x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun m' hm' => by rw [hex m' hm', zero_pow two_ne_zero]
        rw [hs1, hs2, zero_pow two_ne_zero]
    have hB_int : ∀ m ∈ S, Integrable (fun x : ℝ => (B m x) ^ 2) := by
      intro m _
      have hc : HasCompactSupport (fun x : ℝ => (B m x) ^ 2) :=
        HasCompactSupport.intro (isCompact_Icc (a := (m : ℝ) / N) (b := ((m + 1 : ℕ) : ℝ) / N))
          fun x hx => by
            have h0 : B m x = 0 := Function.notMem_support.mp fun h =>
              hx ⟨(combCellBump_support_sub_cell hN1 hη0 hη8 m h).1.le,
                (combCellBump_support_sub_cell hN1 hη0 hη8 m h).2.le⟩
            simp [h0]
      exact ((B m).continuous.pow 2).integrable_of_hasCompactSupport hc
    simp_rw [hpt_sq]
    rw [MeasureTheory.integral_finsetSum S hB_int]
    have hcell_int : ∀ m ∈ S, (1 - 2 * η) / (N : ℝ) ≤ ∫ x : ℝ, (B m x) ^ 2 := by
      intro m hmS
      let c_m : ℝ := (2 * (m : ℝ) + 1) / (2 * (N : ℝ))
      let r_in : ℝ := (1 - 2 * η) / (2 * (N : ℝ))
      have hrin_pos : 0 < r_in := (B m).rIn_pos
      let J : Set ℝ := Icc (c_m - r_in) (c_m + r_in)
      have hset_le : (∫ x in J, (B m x) ^ 2) ≤ ∫ x : ℝ, (B m x) ^ 2 :=
        setIntegral_le_integral (hB_int m hmS) (Eventually.of_forall fun _ => sq_nonneg _)
      have hone_le : (∫ _x in J, (1 : ℝ)) ≤ ∫ x in J, (B m x) ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (by simp [J]))
          (hB_int m hmS).integrableOn measurableSet_Icc fun x hx => ?_
        have hball : x ∈ Metric.closedBall c_m ((B m).rIn) := by
          change dist x c_m ≤ r_in
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        rw [(B m).one_of_mem_closedBall hball, one_pow]
      have hJ_vol : (∫ _x in J, (1 : ℝ)) = (1 - 2 * η) / (N : ℝ) := by
        have hle_J : c_m - r_in ≤ c_m + r_in := by linarith only [hrin_pos]
        rw [MeasureTheory.setIntegral_const]
        simp only [Measure.real, J, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle_J),
          smul_eq_mul, mul_one]
        dsimp only [r_in]
        field_simp [hNr_pos.ne']
        ring
      linarith only [hset_le, hone_le, hJ_vol]
    have hsum_ge :
        (S.card : ℝ) * ((1 - 2 * η) / (N : ℝ)) ≤ ∑ m ∈ S, ∫ x : ℝ, (B m x) ^ 2 := by
      calc
        (S.card : ℝ) * ((1 - 2 * η) / (N : ℝ))
          = ∑ _m ∈ S, ((1 - 2 * η) / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ S, ∫ x : ℝ, (B m x) ^ 2 := Finset.sum_le_sum hcell_int
    have hcard_nat : N ≤ 6 * S.card + 18 := by
      dsimp only [S, m₀, m₁]
      rw [Nat.card_Ico]
      omega
    have hcard_real : (1 / 6 : ℝ) - 3 / (N : ℝ) ≤ (S.card : ℝ) / (N : ℝ) := by
      have hr : (N : ℝ) ≤ 6 * (S.card : ℝ) + 18 := by exact_mod_cast hcard_nat
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr_pos]
      linarith only [hr]
    have h12η_pos : 0 < 1 - 2 * η := by linarith only [hη8]
    have h6N_le : 6 / (N : ℝ) ≤ ε / 8 := by
      rw [div_le_div_iff₀ hNr_pos (by norm_num)]
      have hm := (div_le_iff₀ hε0).mp hN_big
      change 48 ≤ (N : ℝ) * ε at hm
      linarith only [hm]
    have hprod_ge :
        1 / 3 - ε ≤ 2 * ((S.card : ℝ) * ((1 - 2 * η) / (N : ℝ))) := by
      have hrew : 2 * ((S.card : ℝ) * ((1 - 2 * η) / (N : ℝ))) =
          2 * (((S.card : ℝ) / (N : ℝ)) * (1 - 2 * η)) := by ring
      rw [hrew]
      have hm := mul_le_mul_of_nonneg_right hcard_real h12η_pos.le
      have hexp : 2 * (((1 / 6 : ℝ) - 3 / (N : ℝ)) * (1 - 2 * η)) =
          1 / 3 - (2 / 3 : ℝ) * η - 2 * (3 / (N : ℝ)) + 4 * ((3 / (N : ℝ)) * η) := by ring
      have h3N_le : 2 * (3 / (N : ℝ)) ≤ ε / 8 := by
        have h63 : 6 / (N : ℝ) = 2 * (3 / (N : ℝ)) := by ring
        linarith only [h6N_le, h63]
      have h3Nη_nn : 0 ≤ (3 / (N : ℝ)) * η := by positivity
      linarith only [hm, hexp, h3N_le, h3Nη_nn, hη_eps, hη0]
    linarith only [hsum_ge, hprod_ge]
  refine ⟨ψ, hleft, hnz, ⟨hmass_ge, (splitTestWeight_mass_lt_one_third ψ hleft hnz).2⟩,
    hcorr0, ?_⟩
  intro a b ha hab hb
  have hpol := chiral_goldbach_polarization hN4 hleft hnz ha hab hb
  change φ.mass * singularSeries N - correlation φ N = _ at hpol
  rw [hcorr0, sub_zero] at hpol
  refine ⟨hpol.symm, ?_⟩
  rw [← hpol]
  exact mul_le_mul_of_nonneg_right hmass_ge (singularSeries_pos N).le

/-! ## Part IV: Second-Order Euler–Mellin Identity & Fourth-Order `(8 / 729) N⁴` Coercivity -/

section MellinAndSturmLiouville

/-- First-order Euler damping operator `(eulerDamp g)(u) = g(u) - u · g'(u)`. -/
def eulerDamp (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  g u - (u : ℂ) * deriv g u

private lemma eulerDamp_smooth_and_support {g : ℝ → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : Function.support g ⊆ Icc (1 / 3 : ℝ) (2 / 3)) :
    ContDiff ℝ ∞ (eulerDamp g) ∧ Function.support (eulerDamp g) ⊆ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hd_sm : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hsm).2
  refine ⟨hsm.sub (Complex.ofRealCLM.contDiff.mul hd_sm), ?_⟩
  intro u hu
  by_contra hnot
  have hopen : IsOpen ((Icc (1 / 3 : ℝ) (2 / 3))ᶜ) := isClosed_Icc.isOpen_compl
  have hev : g =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hnot] with v hv
    exact Function.notMem_support.mp fun hsv => hv (hsupp hsv)
  have hg0 : g u = 0 := hev.self_of_nhds
  have hd0 : deriv g u = 0 := by
    rw [hev.deriv_eq, deriv_const]
  apply hu
  simp [eulerDamp, hg0, hd0]

private lemma mellin_eq_intervalIntegral_quarter {g : ℝ → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : Function.support g ⊆ Icc (1 / 3 : ℝ) (2 / 3)) (s : ℂ) :
    mellin g s = ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), (u : ℂ) ^ (s - 1) * g u := by
  simp only [mellin, smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
  have hsub : Ioc (1 / 4 : ℝ) (3 / 4) ⊆ Ioi (0 : ℝ) :=
    fun _ hu => lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hu.1
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * g u) (Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hu.1).ne'
    exact ((Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu0)).mul
      hsm.continuous.continuousAt).continuousWithinAt
  have hint_Ioc : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * g u) (Ioc (1 / 4 : ℝ) (3 / 4)) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * g u) (Ioi (0 : ℝ)) := by
    refine (hint_Ioc.integrable_indicator measurableSet_Ioc).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    by_cases hm : u ∈ Ioc (1 / 4 : ℝ) (3 / 4)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hnot_Icc : u ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hc =>
        hm ⟨lt_of_lt_of_le (by norm_num) hc.1, hc.2.trans (by norm_num)⟩
      have hg0 : g u = 0 := Function.notMem_support.mp fun hs => hnot_Icc (hsupp hs)
      rw [hg0, mul_zero]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Ioi.nullMeasurableSet hsub ?_
  filter_upwards with u hu
  have hnot_Icc : u ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hc =>
    hu.2 ⟨lt_of_lt_of_le (by norm_num) hc.1, hc.2.trans (by norm_num)⟩
  have hg0 : g u = 0 := Function.notMem_support.mp fun hs => hnot_Icc (hsupp hs)
  rw [hg0, mul_zero]

private lemma one_add_mul_mellin_eq_mellin_eulerDamp {g : ℝ → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : Function.support g ⊆ Icc (1 / 3 : ℝ) (2 / 3)) (s : ℂ) :
    (1 + s) * mellin g s = mellin (eulerDamp g) s := by
  obtain ⟨hsm_d, hsupp_d⟩ := eulerDamp_smooth_and_support hsm hsupp
  rw [mellin_eq_intervalIntegral_quarter hsm hsupp s,
    mellin_eq_intervalIntegral_quarter hsm_d hsupp_d s,
    ← intervalIntegral.integral_const_mul]
  have hcont1 : ContinuousOn
      (fun u : ℝ => (1 + s) * ((u : ℂ) ^ (s - 1) * g u)) (Set.uIcc (1 / 4 : ℝ) (3 / 4)) := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hu.1).ne'
    exact (continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu0)).mul
        hsm.continuous.continuousAt)).continuousWithinAt
  have hcont2 : ContinuousOn
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * eulerDamp g u) (Set.uIcc (1 / 4 : ℝ) (3 / 4)) := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hu.1).ne'
    exact ((Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr hu0)).mul
      hsm_d.continuous.continuousAt).continuousWithinAt
  apply eq_of_sub_eq_zero
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable) (hcont2.intervalIntegrable)]
  let F (u : ℝ) : ℂ := (u : ℂ) ^ s * g u
  have hderiv : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) (3 / 4),
      HasDerivAt F
        ((1 + s) * ((u : ℂ) ^ (s - 1) * g u) - (u : ℂ) ^ (s - 1) * eulerDamp g u) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hu.1
    have hd_pow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Complex.cpow_zero, zero_mul]
        exact hasDerivAt_const u (1 : ℂ)
      · exact hasDerivAt_ofReal_cpow_const hu_pos.ne' hs0
    have hd_g : HasDerivAt g (deriv g u) u :=
      ((contDiff_infty_iff_deriv.mp hsm).1 u).hasDerivAt
    have hprod := hd_pow.mul hd_g
    have huc_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hpow_split : (u : ℂ) ^ s = (u : ℂ) * (u : ℂ) ^ (s - 1) := by
      rw [Complex.cpow_sub _ _ huc_ne, Complex.cpow_one, mul_div_cancel₀ _ huc_ne]
    refine hprod.congr_deriv ?_
    unfold eulerDamp
    rw [hpow_split]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont1.sub hcont2).intervalIntegrable]
  have hg_lo : g (1 / 4 : ℝ) = 0 :=
    Function.notMem_support.mp fun hs => by
      have h := hsupp hs; exact not_le_of_gt (by norm_num : (1 / 4 : ℝ) < 1 / 3) h.1
  have hg_hi : g (3 / 4 : ℝ) = 0 :=
    Function.notMem_support.mp fun hs => by
      have h := hsupp hs; exact not_le_of_gt (by norm_num : (2 / 3 : ℝ) < 3 / 4) h.2
  dsimp only [F]
  rw [hg_lo, hg_hi, mul_zero, mul_zero, sub_self]

/-- **Exact second-order Euler–Mellin integration-by-parts identity for `chiralQuadBoundaryTest`:**
applying `eulerDamp` twice eliminates `(1 + mellinLine a t)²` identically across all `ψ`, `N`, `a`, `t`. -/
theorem chiralQuadBoundaryTest_eq_scaled_mellin_eulerSq
    (ψ : CentralProfile) (N : ℕ) (a t : ℝ) :
    chiralQuadBoundaryTest ψ N a t =
      (N : ℂ) ^ (mellinLine a t) *
        mellin (eulerDamp (eulerDamp (chiralCompanion ψ))) (mellinLine a t) := by
  let g := chiralCompanion ψ
  have hg_sm : ContDiff ℝ ∞ g := chiralCompanion_smooth ψ
  have hg_supp : Function.support g ⊆ Icc (1 / 3 : ℝ) (2 / 3) := chiralCompanion_support ψ
  obtain ⟨hg1_sm, hg1_supp⟩ := eulerDamp_smooth_and_support hg_sm hg_supp
  have h1 := one_add_mul_mellin_eq_mellin_eulerDamp hg_sm hg_supp (mellinLine a t)
  have h2 := one_add_mul_mellin_eq_mellin_eulerDamp hg1_sm hg1_supp (mellinLine a t)
  unfold chiralQuadBoundaryTest chiralMellinMultiplier
  change (N : ℂ) ^ (mellinLine a t) * mellin g (mellinLine a t) * (1 + mellinLine a t) ^ 2 =
    (N : ℂ) ^ (mellinLine a t) * mellin (eulerDamp (eulerDamp g)) (mellinLine a t)
  calc
    (N : ℂ) ^ (mellinLine a t) * mellin g (mellinLine a t) * (1 + mellinLine a t) ^ 2
      = (N : ℂ) ^ (mellinLine a t) *
          ((1 + mellinLine a t) * ((1 + mellinLine a t) * mellin g (mellinLine a t))) := by ring
    _ = (N : ℂ) ^ (mellinLine a t) * mellin (eulerDamp (eulerDamp g)) (mellinLine a t) := by
        rw [h1, h2]

/-- Real Sturm–Liouville companion `(realEulerSqCompanion ψ)(u) = u² (u (u^(-1/2) ψ(u))')'`
matching `((1 - u ∂_u)² (√u ψ(u)))` on `u > 0`. -/
def realEulerSqCompanion (ψ : CentralProfile) (u : ℝ) : ℝ :=
  u ^ 2 * deriv (fun v : ℝ => v * deriv (fun w : ℝ => w ^ (-(1 / 2 : ℝ)) * ψ w) v) u

/-- Pointwise agreement of `(1 - u ∂_u)² (√u ψ(u))` with the Sturm–Liouville divergence form
`realEulerSqCompanion ψ u = u² (u (u^(-1/2) ψ(u))')'` for every `u > 0`. -/
theorem real_eulerDamp_sq_eq_realEulerSqCompanion (ψ : CentralProfile) {u : ℝ} (hu : 0 < u) :
    let gR : ℝ → ℝ := fun w => Real.sqrt w * ψ w
    let e1 : ℝ → ℝ := fun w => gR w - w * deriv gR w
    e1 u - u * deriv e1 u = realEulerSqCompanion ψ u := by
  intro gR e1
  let h : ℝ → ℝ := fun w => w ^ (-(1 / 2 : ℝ)) * ψ w
  have hh_sm_at : ∀ {w : ℝ}, 0 < w → ContDiffAt ℝ ∞ h w := by
    intro w hw
    exact ((ContDiffAt.rpow_const_of_ne contDiffAt_id hw.ne').mul ψ.smooth.contDiffAt)
  have hgR_eq_uh : gR =ᶠ[𝓝 u] fun w => w * h w := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    change Real.sqrt w * ψ w = w * (w ^ (-(1 / 2 : ℝ)) * ψ w)
    rw [Real.sqrt_eq_rpow, ← mul_assoc]
    congr 1
    have hw_pos : 0 < w := hw
    calc
      w ^ (1 / 2 : ℝ) = w ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := by norm_num
      _ = w ^ (1 : ℝ) * w ^ (-(1 / 2 : ℝ)) := Real.rpow_add hw_pos 1 (-(1 / 2 : ℝ))
      _ = w * w ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
  -- Locally around `u > 0`, `e1 w = -w^2 * deriv h w`, hence `e1 w - w * deriv e1 w = w^2 * deriv (v * deriv h v) w`.
  have he1_loc : e1 =ᶠ[𝓝 u] fun w => -(w ^ 2 * deriv h w) := by
    filter_upwards [Ioi_mem_nhds hu] with w hw
    have hw_pos : 0 < w := hw
    have hg_loc : gR =ᶠ[𝓝 w] fun z => z * h z := by
      filter_upwards [Ioi_mem_nhds hw_pos] with z hz
      change Real.sqrt z * ψ z = z * (z ^ (-(1 / 2 : ℝ)) * ψ z)
      rw [Real.sqrt_eq_rpow, ← mul_assoc]
      congr 1
      calc
        z ^ (1 / 2 : ℝ) = z ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := by norm_num
        _ = z ^ (1 : ℝ) * z ^ (-(1 / 2 : ℝ)) := Real.rpow_add hz 1 (-(1 / 2 : ℝ))
        _ = z * z ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
    have hdh : DifferentiableAt ℝ h w := (hh_sm_at hw_pos).differentiableAt (by simp)
    have hderiv_gR : deriv gR w = h w + w * deriv h w := by
      rw [hg_loc.deriv_eq]
      have hd : HasDerivAt (fun z : ℝ => z * h z) (1 * h w + w * deriv h w) w :=
        (hasDerivAt_id w).mul hdh.hasDerivAt
      simpa only [one_mul] using hd.deriv
    dsimp only [e1]
    rw [hderiv_gR, hg_loc.self_of_nhds]
    ring
  have hd_h_sm : ContDiffAt ℝ ∞ (deriv h) u := by
    have hon : ContDiffOn ℝ ∞ h (Ioi 0) := fun w hw => (hh_sm_at hw).contDiffWithinAt
    have hdon : ContDiffOn ℝ ∞ (deriv h) (Ioi 0) :=
      hon.deriv_of_isOpen isOpen_Ioi (by simp)
    exact hdon.contDiffAt (isOpen_Ioi.mem_nhds hu)
  have hdh_diff : DifferentiableAt ℝ (deriv h) u := hd_h_sm.differentiableAt (by simp)
  have hderiv_e1 : deriv e1 u = -(2 * u * deriv h u + u ^ 2 * deriv (deriv h) u) := by
    rw [he1_loc.deriv_eq]
    have hd : HasDerivAt (fun w : ℝ => -(w ^ 2 * deriv h w))
        (-(2 * u * deriv h u + u ^ 2 * deriv (deriv h) u)) u :=
      (((hasDerivAt_pow 2 u).mul hdh_diff.hasDerivAt).neg).congr_deriv (by norm_num)
    exact hd.deriv
  have hderiv_SL : deriv (fun v : ℝ => v * deriv h v) u =
      deriv h u + u * deriv (deriv h) u := by
    have hd : HasDerivAt (fun v : ℝ => v * deriv h v)
        (1 * deriv h u + u * deriv (deriv h) u) u :=
      (hasDerivAt_id u).mul hdh_diff.hasDerivAt
    simpa only [one_mul] using hd.deriv
  rw [he1_loc.self_of_nhds, hderiv_e1, realEulerSqCompanion, hderiv_SL]
  ring

private lemma intervalIntegral_sq_le_mul_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ u in a..b, f u * g u) ^ 2 ≤
      (∫ u in a..b, f u ^ 2) * (∫ u in a..b, g u ^ 2) := by
  let A : ℝ := ∫ u in a..b, f u ^ 2
  let B : ℝ := ∫ u in a..b, g u ^ 2
  let C : ℝ := ∫ u in a..b, f u * g u
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg (f u)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg (g u)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ u in a..b, (f u - t * g u) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
    have hpt : ∀ u : ℝ, (f u - t * g u) ^ 2 =
        (f u ^ 2 - 2 * t * (f u * g u)) + t ^ 2 * g u ^ 2 := fun _ => by ring
    simp_rw [hpt] at hnn
    have hiA : IntervalIntegrable (fun u => f u ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hiB : IntervalIntegrable (fun u => g u ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    have hiC : IntervalIntegrable (fun u => f u * g u) volume a b :=
      (hf.mul hg).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add (hiA.sub (hiC.const_mul (2 * t))) (hiB.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hiA (hiC.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hC0 : C = 0 := by
      by_contra hC_ne
      have hq := hquad ((A + 1) / (2 * C))
      rw [← hB0, mul_zero, add_zero] at hq
      have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
        field_simp [hC_ne]
      linarith only [hq, hsimp]
    change C ^ 2 ≤ A * B
    rw [hC0, ← hB0]
    norm_num
  · have hq := mul_nonneg (hquad (C / B)) hB_pos.le
    have halg : (A - 2 * (C / B) * C + (C / B) ^ 2 * B) * B = A * B - C ^ 2 := by
      field_simp [hB_pos.ne']
      ring
    linarith only [hq, halg]

/-- **Fourth-order `(8 / 729) N⁴` Sturm–Liouville Poincaré coercivity on grid-vanishing left-chiral
profiles:** for every `N ≥ 1` and every `ψ : CentralProfile` (`IsLeftChiral ψ`) vanishing at every
grid point `m / N` (`∀ m : ℕ, ψ (m / N) = 0`),
`(8 / 729) * N^4 * ∫_{1/3}^{1/2} ψ(u)^2 du ≤ ∫_{1/3}^{1/2} (realEulerSqCompanion ψ u)^2 du`. -/
theorem grid_vanishing_sturmLiouville_poincare_coercivity
    {N : ℕ} (hN : 1 ≤ N) (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hgrid : ∀ m : ℕ, ψ ((m : ℝ) / (N : ℝ)) = 0) :
    (8 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2) ≤
      ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ → ℝ := fun w => w ^ (-(1 / 2 : ℝ)) * ψ w
  let SL : ℝ → ℝ := fun v => deriv (fun w : ℝ => w * deriv h w) v
  -- Smoothness of `h`, `deriv h`, and `SL` across `Ioi 0` (containing `[1 / 3, 1 / 2]`).
  have hh_on : ContDiffOn ℝ ∞ h (Ioi (0 : ℝ)) := fun w hw =>
    ((ContDiffAt.rpow_const_of_ne contDiffAt_id (Set.mem_Ioi.mp hw).ne').mul
      ψ.smooth.contDiffAt).contDiffWithinAt
  have hdh_on : ContDiffOn ℝ ∞ (deriv h) (Ioi (0 : ℝ)) :=
    hh_on.deriv_of_isOpen isOpen_Ioi (by simp)
  have hwdh_on : ContDiffOn ℝ ∞ (fun w : ℝ => w * deriv h w) (Ioi (0 : ℝ)) :=
    contDiffOn_id.mul hdh_on
  have hSL_on : ContDiffOn ℝ ∞ SL (Ioi (0 : ℝ)) :=
    hwdh_on.deriv_of_isOpen isOpen_Ioi (by simp)
  have hIcc_sub : Icc (1 / 3 : ℝ) (1 / 2) ⊆ Ioi (0 : ℝ) :=
    fun u hu => lt_of_lt_of_le (by norm_num) hu.1
  have hh_cont : ContinuousOn h (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hh_on.continuousOn.mono hIcc_sub
  have hdh_cont : ContinuousOn (deriv h) (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hdh_on.continuousOn.mono hIcc_sub
  have hSL_cont : ContinuousOn SL (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hSL_on.continuousOn.mono hIcc_sub
  have hE2_cont : ContinuousOn (realEulerSqCompanion ψ) (Icc (1 / 3 : ℝ) (1 / 2)) :=
    (continuousOn_pow 2).mul hSL_cont
  -- Clamped grid partition `p k = max (1 / 3) (min (1 / 2) (k / N))` of `[1 / 3, 1 / 2]`.
  let p (k : ℕ) : ℝ := max (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
  have hp0 : p 0 = 1 / 3 := by
    dsimp only [p]; norm_num
  have hpN : p N = 1 / 2 := by
    dsimp only [p]
    rw [div_self hNr_pos.ne']
    norm_num
  have hp_mem : ∀ k : ℕ, p k ∈ Icc (1 / 3 : ℝ) (1 / 2) := fun k => by
    dsimp only [p]
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp_mono : ∀ k : ℕ, p k ≤ p (k + 1) := fun k => by
    dsimp only [p]
    have hstep : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNr_pos.le
    exact max_le_max le_rfl (min_le_min le_rfl hstep)
  have hp_width : ∀ k : ℕ, p (k + 1) - p k ≤ 1 / (N : ℝ) := fun k => by
    dsimp only [p]
    have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp [hNr_pos.ne']; ring
    have hmin_diff :
        min (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ) := by
      rcases le_total (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) with h1 | h1
      · have h2 : (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
          linarith only [h1, hstep, h1N_pos]
        rw [min_eq_left h2, min_eq_left h1, sub_self]
        exact h1N_pos.le
      · rw [min_eq_right h1]
        have h2 := min_le_right (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ))
        linarith only [h2, hstep]
    rcases le_total (1 / 3 : ℝ) (min (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) with ha | ha
    · rw [max_eq_right ha]
      have hb := le_max_right (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
      linarith only [hb, hmin_diff]
    · rw [max_eq_left ha]
      have hb := le_max_left (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
      linarith only [hb, h1N_pos]
  have hh_zero : ∀ k : ℕ, h (p k) = 0 := fun k => by
    have hψ0 : ψ (p k) = 0 := by
      dsimp only [p]
      rcases le_total (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ))) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) with h2 | h2
        · rw [min_eq_left h2]
          exact Function.notMem_support.mp fun hs => (hleft hs).2.ne rfl
        · rw [min_eq_right h2]
          exact hgrid k
      · rw [max_eq_left h1]
        exact Function.notMem_support.mp fun hs => (hleft hs).1.ne rfl
    dsimp only [h]
    rw [hψ0, mul_zero]
  -- Fourth-order Poincaré inequality on each clamped cell `[p k, p (k + 1)]`.
  have hcell_coercive : ∀ k ∈ range N,
      (8 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in (p k)..(p (k + 1)), ψ u ^ 2) ≤
        ∫ u in (p k)..(p (k + 1)), (realEulerSqCompanion ψ u) ^ 2 := by
    intro k _
    let x₀ : ℝ := p k
    let x₁ : ℝ := p (k + 1)
    have hx_le : x₀ ≤ x₁ := hp_mono k
    have hx_sub : Icc x₀ x₁ ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
      fun u hu => ⟨(hp_mem k).1.trans hu.1, hu.2.trans (hp_mem (k + 1)).2⟩
    have hx_width : x₁ - x₀ ≤ 1 / (N : ℝ) := hp_width k
    -- Step 1: 1D Poincaré `∫ h² ≤ ((x₁ - x₀)² / 2) ∫ (h')² ≤ (1 / (2 N²)) ∫ (h')²`.
    have hpoinc1 :
        ∫ u in x₀..x₁, h u ^ 2 ≤
          (1 / (2 * (N : ℝ) ^ 2)) * ∫ u in x₀..x₁, (deriv h u) ^ 2 := by
      have hIdh : IntervalIntegrable (fun t => (deriv h t) ^ 2) volume x₀ x₁ :=
        ((hdh_cont.mono hx_sub).pow 2).intervalIntegrable_of_Icc hx_le
      let D1 : ℝ := ∫ t in x₀..x₁, (deriv h t) ^ 2
      have hD1_nn : 0 ≤ D1 := intervalIntegral.integral_nonneg hx_le fun t _ => sq_nonneg _
      have hpt_h : ∀ u ∈ Icc x₀ x₁, h u ^ 2 ≤ (u - x₀) * D1 := by
        intro u hu
        have hu_sub : Icc x₀ u ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
          fun v hv => hx_sub ⟨hv.1, hv.2.trans hu.2⟩
        have hftc : h u = ∫ t in x₀..u, deriv h t := by
          have hderiv_t : ∀ t ∈ uIcc x₀ u, HasDerivAt h (deriv h t) t := by
            intro t ht
            rw [Set.uIcc_of_le hu.1] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (hu_sub ht).1
            exact ((hh_on.contDiffAt (isOpen_Ioi.mem_nhds ht_pos)).differentiableAt
              (by simp)).hasDerivAt
          have hint_t : IntervalIntegrable (deriv h) volume x₀ u :=
            (hdh_cont.mono hu_sub).intervalIntegrable_of_Icc hu.1
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_t, hh_zero k, sub_zero]
        have hcs_u := intervalIntegral_sq_le_mul_sq hu.1
          (continuousOn_const (c := (1 : ℝ))) (hdh_cont.mono hu_sub)
        have h1_u : (∫ t in x₀..u, (1 : ℝ) * deriv h t) = h u := by
          simp [hftc]
        have h2_u : (∫ _t in x₀..u, (1 : ℝ) ^ 2) = u - x₀ := by
          simp [intervalIntegral.integral_const]
        rw [h1_u, h2_u] at hcs_u
        have hmono_u : (∫ t in x₀..u, (deriv h t) ^ 2) ≤ D1 := by
          dsimp only [D1]
          have hIu : IntervalIntegrable (fun t => (deriv h t) ^ 2) volume x₀ u :=
            ((hdh_cont.mono hu_sub).pow 2).intervalIntegrable_of_Icc hu.1
          have hIu1 : IntervalIntegrable (fun t => (deriv h t) ^ 2) volume u x₁ :=
            ((hdh_cont.mono (fun v hv => hx_sub ⟨hu.1.trans hv.1, hv.2⟩)).pow 2).intervalIntegrable_of_Icc hu.2
          rw [← intervalIntegral.integral_add_adjacent_intervals hIu hIu1]
          have hrem_nn : 0 ≤ ∫ t in u..x₁, (deriv h t) ^ 2 :=
            intervalIntegral.integral_nonneg hu.2 fun t _ => sq_nonneg _
          linarith only [hrem_nn]
        exact hcs_u.trans (mul_le_mul_of_nonneg_left hmono_u (sub_nonneg.mpr hu.1))
      have hint_h2 : IntervalIntegrable (fun u => h u ^ 2) volume x₀ x₁ :=
        ((hh_cont.mono hx_sub).pow 2).intervalIntegrable_of_Icc hx_le
      have hint_lin : IntervalIntegrable (fun u => (u - x₀) * D1) volume x₀ x₁ :=
        ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hx_le
      have hle1 := intervalIntegral.integral_mono_on hx_le hint_h2 hint_lin hpt_h
      have hlin_eval : (∫ u in x₀..x₁, (u - x₀) * D1) = ((x₁ - x₀) ^ 2 / 2) * D1 := by
        let G (u : ℝ) : ℝ := ((u - x₀) ^ 2 / 2) * D1
        have hdG : ∀ u ∈ uIcc x₀ x₁, HasDerivAt G ((u - x₀) * D1) u := by
          intro u _
          have h1 : HasDerivAt (fun v => v - x₀) 1 u := (hasDerivAt_id u).sub_const x₀
          exact (((h1.pow 2).div_const 2).mul_const D1).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hint_lin]
        dsimp only [G]
        ring
      rw [hlin_eval] at hle1
      have hw_sq : (x₁ - x₀) ^ 2 / 2 ≤ 1 / (2 * (N : ℝ) ^ 2) := by
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hx_le) hx_width 2
        exact (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
      exact hle1.trans (mul_le_mul_of_nonneg_right hw_sq hD1_nn)
    -- Step 2: Integration by parts `(1 / 3) ∫ (h')² ≤ ∫ u (h')² = -∫ h · SL`.
    have hibp :
        (1 / 3 : ℝ) * (∫ u in x₀..x₁, (deriv h u) ^ 2) ≤
          -(∫ u in x₀..x₁, h u * SL u) := by
      have hu_ge :
          (1 / 3 : ℝ) * (∫ u in x₀..x₁, (deriv h u) ^ 2) ≤
            ∫ u in x₀..x₁, u * (deriv h u) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hx_le
          (((hdh_cont.mono hx_sub).pow 2).const_mul _ |>.intervalIntegrable_of_Icc hx_le)
          ((continuousOn_id.mul ((hdh_cont.mono hx_sub).pow 2)).intervalIntegrable_of_Icc hx_le)
          fun u hu => mul_le_mul_of_nonneg_right (hx_sub hu).1 (sq_nonneg _)
      refine hu_ge.trans (le_of_eq ?_)
      let H (u : ℝ) : ℝ := h u * (u * deriv h u)
      have hcont_ud : ContinuousOn (fun u => u * (deriv h u) ^ 2) (Icc x₀ x₁) :=
        continuousOn_id.mul ((hdh_cont.mono hx_sub).pow 2)
      have hcont_hSL : ContinuousOn (fun u => h u * SL u) (Icc x₀ x₁) :=
        (hh_cont.mono hx_sub).mul (hSL_cont.mono hx_sub)
      have hdH : ∀ u ∈ uIcc x₀ x₁,
          HasDerivAt H (u * (deriv h u) ^ 2 + h u * SL u) u := by
        intro u hu
        rw [Set.uIcc_of_le hx_le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (hx_sub hu).1
        have hd1 : HasDerivAt h (deriv h u) u :=
          ((hh_on.contDiffAt (isOpen_Ioi.mem_nhds hu_pos)).differentiableAt (by simp)).hasDerivAt
        have hd2 : HasDerivAt (fun w => w * deriv h w) (SL u) u :=
          ((hwdh_on.contDiffAt (isOpen_Ioi.mem_nhds hu_pos)).differentiableAt (by simp)).hasDerivAt
        exact (hd1.mul hd2).congr_deriv (by ring)
      have hint_sum : IntervalIntegrable (fun u => u * (deriv h u) ^ 2 + h u * SL u) volume x₀ x₁ :=
        (hcont_ud.add hcont_hSL).intervalIntegrable_of_Icc hx_le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH hint_sum
      rw [intervalIntegral.integral_add
        (hcont_ud.intervalIntegrable_of_Icc hx_le)
        (hcont_hSL.intervalIntegrable_of_Icc hx_le)] at hftc
      have hH0 : H x₁ - H x₀ = 0 := by
        dsimp only [H, x₀, x₁]
        rw [hh_zero k, hh_zero (k + 1), zero_mul, zero_mul, sub_self]
      linarith only [hftc, hH0]
    -- Step 3: Cauchy–Schwarz `(-∫ h · SL)² ≤ (∫ h²) (∫ SL²) ≤ 81 (∫ h²) (∫ (realEulerSqCompanion ψ)²)`.
    have hcs_SL :
        (-(∫ u in x₀..x₁, h u * SL u)) ^ 2 ≤
          81 * (∫ u in x₀..x₁, h u ^ 2) *
            (∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) := by
      rw [neg_sq]
      have h1 := intervalIntegral_sq_le_mul_sq hx_le (hh_cont.mono hx_sub) (hSL_cont.mono hx_sub)
      have hSL_le :
          ∫ u in x₀..x₁, (SL u) ^ 2 ≤
            81 * ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hx_le
          (((hSL_cont.mono hx_sub).pow 2).intervalIntegrable_of_Icc hx_le)
          ((((hE2_cont.mono hx_sub).pow 2).const_mul 81).intervalIntegrable_of_Icc hx_le)
          fun u hu => ?_
        have hu_third : (1 / 3 : ℝ) ≤ u := (hx_sub hu).1
        have hu4 : (1 / 81 : ℝ) ≤ u ^ 4 := by
          calc
            (1 / 81 : ℝ) = (1 / 3 : ℝ) ^ 4 := by norm_num
            _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_third 4
        have hrew : 81 * (realEulerSqCompanion ψ u) ^ 2 = (81 * u ^ 4) * (SL u) ^ 2 := by
          unfold realEulerSqCompanion; dsimp only [SL]; ring
        rw [hrew]
        have h81u4 : 1 ≤ 81 * u ^ 4 := by linarith only [hu4]
        nlinarith only [h81u4, sq_nonneg (SL u)]
      have hh2_nn : 0 ≤ ∫ u in x₀..x₁, h u ^ 2 :=
        intervalIntegral.integral_nonneg hx_le fun u _ => sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left hSL_le hh2_nn
      linarith [h1, hm,
        show (∫ u in x₀..x₁, h u ^ 2) *
            (81 * ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) =
          81 * (∫ u in x₀..x₁, h u ^ 2) *
            (∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) by ring]
    -- Step 4: Combine Steps 1–3 and `h(u)² = u⁻¹ ψ(u)² ≥ 2 ψ(u)²` on `[1 / 3, 1 / 2]`.
    let Ih : ℝ := ∫ u in x₀..x₁, h u ^ 2
    let IE : ℝ := ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2
    have hIh_nn : 0 ≤ Ih := intervalIntegral.integral_nonneg hx_le fun u _ => sq_nonneg _
    have hchain : ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ih ≤ -(∫ u in x₀..x₁, h u * SL u) := by
      have hm := mul_le_mul_of_nonneg_left hpoinc1 (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) ^ 2)
      have hsimp : ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * ((1 / (2 * (N : ℝ) ^ 2)) *
          ∫ u in x₀..x₁, (deriv h u) ^ 2) =
        (1 / 3 : ℝ) * ∫ u in x₀..x₁, (deriv h u) ^ 2 := by
        field_simp [hNr_pos.ne']
      rw [hsimp] at hm
      exact hm.trans hibp
    have hsq_chain : (((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ih) ^ 2 ≤ 81 * Ih * IE := by
      have hnn_lhs : 0 ≤ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ih := by positivity
      exact (pow_le_pow_left₀ hnn_lhs hchain 2).trans hcs_SL
    have hIh_coercive : ((4 / 729 : ℝ) * (N : ℝ) ^ 4) * Ih ≤ IE := by
      rcases eq_or_lt_of_le hIh_nn with h0 | hpos
      · rw [← h0, mul_zero]
        exact intervalIntegral.integral_nonneg hx_le fun u _ => sq_nonneg _
      · have hrew : (((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ih) ^ 2 =
            (81 * Ih) * (((4 / 729 : ℝ) * (N : ℝ) ^ 4) * Ih) := by ring
        rw [hrew] at hsq_chain
        exact le_of_mul_le_mul_left hsq_chain (by positivity : 0 < 81 * Ih)
    have hψ_le_Ih : 2 * (∫ u in x₀..x₁, ψ u ^ 2) ≤ Ih := by
      dsimp only [Ih]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx_le
        (((ψ.smooth.continuous.pow 2).const_mul 2).intervalIntegrable _ _)
        (((hh_cont.mono hx_sub).pow 2).intervalIntegrable_of_Icc hx_le)
        fun u hu => ?_
      rcases hx_sub hu with ⟨hu_lo, hu_hi⟩
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_lo
      have hh_sq : h u ^ 2 = u⁻¹ * ψ u ^ 2 := by
        dsimp only [h]
        rw [mul_pow, ← Real.rpow_natCast (u ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul hu_pos.le]
        have hexp : (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]
      rw [hh_sq]
      have hinv_ge2 : (2 : ℝ) ≤ u⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hu_pos]
        linarith only [hu_hi]
      exact mul_le_mul_of_nonneg_right hinv_ge2 (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hψ_le_Ih (by positivity : (0 : ℝ) ≤ (4 / 729 : ℝ) * (N : ℝ) ^ 4)
    linarith [hm, hIh_coercive,
      show ((4 / 729 : ℝ) * (N : ℝ) ^ 4) * (2 * ∫ u in x₀..x₁, ψ u ^ 2) =
        (8 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in x₀..x₁, ψ u ^ 2) by ring]
  -- Sum the cell inequalities across `k ∈ range N` via `sum_integral_adjacent_intervals`.
  have hsum_lhs :
      ∑ k ∈ range N, (∫ u in (p k)..(p (k + 1)), ψ u ^ 2) =
        ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2 := by
    have hψ2_int : ∀ k : ℕ,
        IntervalIntegrable (fun u => ψ u ^ 2) volume (p k) (p (k + 1)) :=
      fun k => (ψ.smooth.continuous.pow 2).intervalIntegrable (p k) (p (k + 1))
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := p) (n := N) fun k _ => hψ2_int k
    rwa [hp0, hpN] at hadj
  have hsum_rhs :
      ∑ k ∈ range N, (∫ u in (p k)..(p (k + 1)), (realEulerSqCompanion ψ u) ^ 2) =
        ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2 := by
    have hE2_int : ∀ k : ℕ,
        IntervalIntegrable (fun u => (realEulerSqCompanion ψ u) ^ 2) volume (p k) (p (k + 1)) := by
      intro k
      have hsub_k : Icc (p k) (p (k + 1)) ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
        fun u hu => ⟨(hp_mem k).1.trans hu.1, hu.2.trans (hp_mem (k + 1)).2⟩
      have hc_sq : ContinuousOn (fun u => (realEulerSqCompanion ψ u) ^ 2) (Icc (p k) (p (k + 1))) :=
        (hE2_cont.mono hsub_k).pow 2
      exact hc_sq.intervalIntegrable_of_Icc (hp_mono k)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := p) (n := N) fun k _ => hE2_int k
    rwa [hp0, hpN] at hadj
  rw [← hsum_lhs, Finset.mul_sum, ← hsum_rhs]
  exact Finset.sum_le_sum hcell_coercive

end MellinAndSturmLiouville

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.splitTestWeight_mass_lt_one_third
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.centralPrimePairs_nonempty_of_adaptive_chiral_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_adaptive_leftChiral_comb_approaching_one_third
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralQuadBoundaryTest_eq_scaled_mellin_eulerSq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.real_eulerDamp_sq_eq_realEulerSqCompanion
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.grid_vanishing_sturmLiouville_poincare_coercivity
