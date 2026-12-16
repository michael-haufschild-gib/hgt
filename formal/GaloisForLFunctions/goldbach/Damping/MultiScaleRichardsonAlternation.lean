import GaloisForLFunctions.goldbach.Damping.UniformExtractionBounds

/-!
# Three-Scale Richardson Majorant Alternation, Observable Two-Sided Sandwich for `G(N)`, and Universal `O(1 / log N)` Multi-Scale Sign-Collapse Barrier

`RiemannHypothesisBridge` and `UniformExtractionBounds` established that the two-scale Richardson
minorant `L_N(ε) = (16 O_N(ε) - O_N(2ε)) / (12 ε²)` satisfies `L_N(ε) ≤ G(N)` globally and
`0 ≤ G(N) - L_N(ε) ≤ 17 N (log N)⁶ ε⁴` for `0 < ε ≤ 1 / log N`, while
`TwoScaleThresholdAndAlmostAllPositivity` proved `L_N(ε) ≤ 0` for `|ε| ≥ 6 / log N`.

This module proves that sixth-order three-scale Richardson extrapolation flips sign from a minorant
to a **global majorant** `U_N^{(3)}(ε) ≥ G(N)` (producing explicit false positives on prime-pair-free
targets), yields an unrestricted observable two-sided error sandwich for `G(N)`, and shows that no
dyadic `m`-scale functional can escape the `O(1 / log N)` sign-collapse barrier:

1. **Vandermonde uniqueness & two-scale affine decomposition
   (`threeScale_sixthOrder_weights_unique`,
   `threeScaleExtractionMajorant_eq_affine_minorant`):**
   `(64 / 45, -1 / 9, 1 / 720)` is the unique weight triple cancelling both the `ε²` and `ε⁴`
   remainder powers of `O_N(2^r ε) / ε²`, giving
   `U_N^{(3)}(ε) = (1024 O_N(ε) - 80 O_N(2ε) + O_N(4ε)) / (720 ε²) = (16 L_N(ε) - L_N(2ε)) / 15`.

2. **Global two-sided sandwich & unrestricted observable a posteriori error bound
   (`primePairWeight_le_threeScaleExtractionMajorant`,
   `primePairWeight_lt_threeScaleExtractionMajorant_of_pos`,
   `primePairWeight_sub_minorant_le_fifteenth_step`):**
   For **every** `N : ℕ` and **every** `ε ≠ 0`,
   `L_N(ε) ≤ G(N) ≤ U_N^{(3)}(ε)` (strict `G(N) < U_N^{(3)}(ε)` whenever `0 < G(N)`), yielding
   `0 ≤ G(N) - L_N(ε) ≤ (L_N(ε) - L_N(2ε)) / 15 = oddDampedRefinementGain N ε / (720 ε²)`
   across all `ε ≠ 0` without any `|ε| ≤ 1 / log N` smallness hypothesis.

3. **Explicit false-positive witness at `N = 107 = 2 + 3 · 5 · 7`
   (`primePairWeight_107_eq_zero_and_threeScale_pos`):**
   `G(107) = 0` (no two primes sum to `107`), yet `0 < U_{107}^{(3)}(ε)` for every `ε ≠ 0`.

4. **Universal `O_c(1 / log N)` sign-collapse barrier for arbitrary `m`-scale dyadic filters
   (`exists_log_threshold_dyadicMultiScale_nonpos`):**
   Every `m`-scale dyadic functional `∑_{r < m} c_r O_N(2^r ε)` (`m ≥ 2`, `c_{m - 1} < 0`) that is
   nonpositive on composite negative-Möbius pairs satisfies `∑_{r < m} c_r O_N(2^r ε) ≤ 0` for all
   `N ≥ 4` and all `|ε| ≥ C_c / log N` (strictly `< 0` whenever `N` is a sum of two primes).
-/

namespace GaloisForLFunctions.Goldbach.Damping

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## Part I: Vandermonde Uniqueness & Definition of `threeScaleExtractionMajorant` -/

/-- Unnormalized three-scale sixth-order combination
`1024 O_N(ε) - 80 O_N(2ε) + O_N(4ε)`. -/
def threeScaleDyadicNumerator (N : ℕ) (ε : ℝ) : ℝ :=
  1024 * oddDampedReflectionOverlap N ε -
    80 * oddDampedReflectionOverlap N (2 * ε) +
    oddDampedReflectionOverlap N (4 * ε)

/-- Normalized three-scale sixth-order Richardson extraction functional
`U_N^{(3)}(ε) = (1024 O_N(ε) - 80 O_N(2ε) + O_N(4ε)) / (720 ε²)` (`0` at `ε = 0`). -/
def threeScaleExtractionMajorant (N : ℕ) (ε : ℝ) : ℝ :=
  threeScaleDyadicNumerator N ε / (720 * ε ^ 2)

/-- **Unique sixth-order three-scale dyadic Vandermonde weights:**
`(64 / 45, -1 / 9, 1 / 720) = (1024 / 720, -80 / 720, 1 / 720)` is the unique real triple `(c₀, c₁, c₂)`
satisfying `c₀ + 4 c₁ + 16 c₂ = 1`, `c₀ + 16 c₁ + 256 c₂ = 0`, and `c₀ + 64 c₁ + 4096 c₂ = 0`. -/
theorem threeScale_sixthOrder_weights_unique (c₀ c₁ c₂ : ℝ) :
    (c₀ + 4 * c₁ + 16 * c₂ = 1 ∧
      c₀ + 16 * c₁ + 256 * c₂ = 0 ∧
      c₀ + 64 * c₁ + 4096 * c₂ = 0) ↔
    (c₀ = 1024 / 720 ∧ c₁ = -(80 / 720) ∧ c₂ = 1 / 720) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h3],
      by linarith only [h1, h2, h3]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **Exact affine relation between `threeScaleExtractionMajorant` and `oddDampedExtractionMinorant`:**
for every `N : ℕ` and `ε ≠ 0`,
`U_N^{(3)}(ε) = (16 L_N(ε) - L_N(2ε)) / 15 = L_N(ε) + oddDampedRefinementGain N ε / (720 ε²)`. -/
theorem threeScaleExtractionMajorant_eq_affine_minorant (N : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    threeScaleExtractionMajorant N ε =
      (16 * oddDampedExtractionMinorant N ε - oddDampedExtractionMinorant N (2 * ε)) / 15 ∧
    threeScaleExtractionMajorant N ε =
      oddDampedExtractionMinorant N ε + oddDampedRefinementGain N ε / (720 * ε ^ 2) := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  constructor
  · unfold threeScaleExtractionMajorant threeScaleDyadicNumerator
      oddDampedExtractionMinorant oddDampedDyadicDefect
    rw [show 2 * (2 * ε) = 4 * ε by ring]
    field_simp [hε2]
    ring
  · unfold threeScaleExtractionMajorant threeScaleDyadicNumerator
      oddDampedExtractionMinorant oddDampedDyadicDefect oddDampedRefinementGain
    field_simp [hε2]
    ring

/-! ## Part II: Global Majorant `G(N) ≤ U_N^{(3)}(ε)` Without Power Series -/

/-- One-variable sixth-order hyperbolic profile
`H₃(v) = 2 cosh(4 v) - 160 cosh(2 v) + 2048 cosh(v) - 1890 - 720 v²`. -/
private def threeScalePrimeProfile (v : ℝ) : ℝ :=
  2 * Real.cosh (4 * v) - 160 * Real.cosh (2 * v) + 2048 * Real.cosh v - 1890 - 720 * v ^ 2

private lemma threeScalePrimeProfile_neg (v : ℝ) :
    threeScalePrimeProfile (-v) = threeScalePrimeProfile v := by
  unfold threeScalePrimeProfile
  rw [mul_neg, mul_neg, Real.cosh_neg, Real.cosh_neg, Real.cosh_neg, neg_sq]

private lemma threeScalePrimeProfile_abs (v : ℝ) :
    threeScalePrimeProfile |v| = threeScalePrimeProfile v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact threeScalePrimeProfile_neg v

private def threeScaleD1 (v : ℝ) : ℝ :=
  8 * Real.sinh (4 * v) - 320 * Real.sinh (2 * v) + 2048 * Real.sinh v - 1440 * v

private def threeScaleD2 (v : ℝ) : ℝ :=
  32 * Real.cosh (4 * v) - 640 * Real.cosh (2 * v) + 2048 * Real.cosh v - 1440

private def threeScaleD3 (v : ℝ) : ℝ :=
  128 * Real.sinh (4 * v) - 1280 * Real.sinh (2 * v) + 2048 * Real.sinh v

private def threeScaleD4 (v : ℝ) : ℝ :=
  512 * Real.cosh (4 * v) - 2560 * Real.cosh (2 * v) + 2048 * Real.cosh v

/-- **Strict monotonicity of `threeScalePrimeProfile` on `[0, ∞)`:**
its fifth derivative factors identically as
`2048 sinh(v) (cosh(v) - 1) (8 cosh(v)² + 8 cosh(v) - 1) > 0` for all `v > 0`. -/
private lemma strictMonoOn_threeScalePrimeProfile :
    StrictMonoOn threeScalePrimeProfile (Set.Ici 0) := by
  have hd4 : ∀ t : ℝ, HasDerivAt threeScaleD4
      (2048 * Real.sinh t * (Real.cosh t - 1) * (8 * Real.cosh t ^ 2 + 8 * Real.cosh t - 1)) t := by
    intro t
    unfold threeScaleD4
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((((Real.hasDerivAt_cosh (4 * t)).comp t h4).const_mul 512).fun_sub
      (((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 2560)).fun_add
      ((Real.hasDerivAt_cosh t).const_mul 2048)
    refine h.congr_deriv ?_
    rw [show 4 * t = 2 * (2 * t) by ring, Real.sinh_two_mul, Real.cosh_two_mul,
      Real.sinh_two_mul, Real.sinh_sq]
    ring
  have hsm4 : StrictMonoOn threeScaleD4 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold threeScaleD4; fun_prop) ?_
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hd4 t).deriv]
    have hs_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
    have hc_gt1 : 1 < Real.cosh t := by
      have hne : Real.sinh t ≠ 0 := hs_pos.ne'
      have hsq : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq t]
      have hpos_sq : 0 < Real.cosh t ^ 2 - 1 := by rw [hsq]; positivity
      have hc_nn : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
      nlinarith only [hpos_sq, hc_nn]
    have hquad : 0 < 8 * Real.cosh t ^ 2 + 8 * Real.cosh t - 1 := by nlinarith only [hc_gt1]
    have hsub_pos : 0 < Real.cosh t - 1 := sub_pos.mpr hc_gt1
    positivity
  have hd3 : ∀ t : ℝ, HasDerivAt threeScaleD3 (threeScaleD4 t) t := by
    intro t
    unfold threeScaleD3 threeScaleD4
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((((Real.hasDerivAt_sinh (4 * t)).comp t h4).const_mul 128).fun_sub
      (((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 1280)).fun_add
      ((Real.hasDerivAt_sinh t).const_mul 2048)
    exact h.congr_deriv (by ring)
  have hsm3 : StrictMonoOn threeScaleD3 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold threeScaleD3; fun_prop) ?_
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hd3 t).deriv]
    have h0 := hsm4 Set.self_mem_Ici ht_pos.le ht_pos
    have hz : threeScaleD4 0 = 0 := by unfold threeScaleD4; norm_num [Real.cosh_zero]
    rwa [hz] at h0
  have hd2 : ∀ t : ℝ, HasDerivAt threeScaleD2 (threeScaleD3 t) t := by
    intro t
    unfold threeScaleD2 threeScaleD3
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := (((((Real.hasDerivAt_cosh (4 * t)).comp t h4).const_mul 32).fun_sub
      (((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 640)).fun_add
      ((Real.hasDerivAt_cosh t).const_mul 2048)).sub_const 1440
    exact h.congr_deriv (by ring)
  have hsm2 : StrictMonoOn threeScaleD2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold threeScaleD2; fun_prop) ?_
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hd2 t).deriv]
    have h0 := hsm3 Set.self_mem_Ici ht_pos.le ht_pos
    have hz : threeScaleD3 0 = 0 := by unfold threeScaleD3; norm_num [Real.sinh_zero]
    rwa [hz] at h0
  have hd1 : ∀ t : ℝ, HasDerivAt threeScaleD1 (threeScaleD2 t) t := by
    intro t
    unfold threeScaleD1 threeScaleD2
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := (((((Real.hasDerivAt_sinh (4 * t)).comp t h4).const_mul 8).fun_sub
      (((Real.hasDerivAt_sinh (2 * t)).comp t h2).const_mul 320)).fun_add
      ((Real.hasDerivAt_sinh t).const_mul 2048)).fun_sub ((hasDerivAt_id t).const_mul 1440)
    exact h.congr_deriv (by ring)
  have hsm1 : StrictMonoOn threeScaleD1 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold threeScaleD1; fun_prop) ?_
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    rw [(hd1 t).deriv]
    have h0 := hsm2 Set.self_mem_Ici ht_pos.le ht_pos
    have hz : threeScaleD2 0 = 0 := by unfold threeScaleD2; norm_num [Real.cosh_zero]
    rwa [hz] at h0
  have hd0 : ∀ t : ℝ, HasDerivAt threeScalePrimeProfile (threeScaleD1 t) t := by
    intro t
    unfold threeScalePrimeProfile threeScaleD1
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 4
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have h := ((((((Real.hasDerivAt_cosh (4 * t)).comp t h4).const_mul 2).fun_sub
      (((Real.hasDerivAt_cosh (2 * t)).comp t h2).const_mul 160)).fun_add
      ((Real.hasDerivAt_cosh t).const_mul 2048)).sub_const 1890).fun_sub
      ((hasDerivAt_pow 2 t).const_mul 720)
    exact h.congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold threeScalePrimeProfile; fun_prop) ?_
  intro t ht
  have ht_pos : 0 < t := by simpa [interior_Ici] using ht
  rw [(hd0 t).deriv]
  have h0 := hsm1 Set.self_mem_Ici ht_pos.le ht_pos
  have hz : threeScaleD1 0 = 0 := by unfold threeScaleD1; norm_num [Real.sinh_zero]
  rwa [hz] at h0

/-- Inductive polynomial product lower bound `∏_{i ∈ s} (2 c_i² - 1) ≥ 2 (∏_{i ∈ s} c_i)² - 1`
for `c_i ≥ 1` via `(2 x² - 1)(2 y² - 1) - (2 (x y)² - 1) = 2 (x² - 1)(y² - 1) ≥ 0`. -/
private lemma prod_two_mul_sq_sub_one_ge {α : Type*} (s : Finset α) (c : α → ℝ)
    (hc : ∀ i ∈ s, 1 ≤ c i) :
    1 ≤ (∏ i ∈ s, c i) ∧ 2 * (∏ i ∈ s, c i) ^ 2 - 1 ≤ ∏ i ∈ s, (2 * c i ^ 2 - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    norm_num
  | @insert a s ha ih =>
    have hca : 1 ≤ c a := hc a (mem_insert_self a s)
    have hcs : ∀ i ∈ s, 1 ≤ c i := fun i hi => hc i (mem_insert_of_mem hi)
    obtain ⟨hC, hih⟩ := ih hcs
    rw [prod_insert ha, prod_insert ha]
    refine ⟨by nlinarith only [hca, hC], ?_⟩
    have h2ca : 0 ≤ 2 * c a ^ 2 - 1 := by nlinarith only [hca]
    have hmul := mul_le_mul_of_nonneg_left hih h2ca
    have hid :
        (2 * c a ^ 2 - 1) * (2 * (∏ i ∈ s, c i) ^ 2 - 1) -
          (2 * (c a * ∏ i ∈ s, c i) ^ 2 - 1) =
        2 * (c a ^ 2 - 1) * ((∏ i ∈ s, c i) ^ 2 - 1) := by
      ring
    have hnn : 0 ≤ 2 * (c a ^ 2 - 1) * ((∏ i ∈ s, c i) ^ 2 - 1) :=
      mul_nonneg (mul_nonneg zero_le_two (by nlinarith only [hca])) (by nlinarith only [hC])
    linarith only [hmul, hid, hnn]

/-- Lower bound on `dampingDoublingMultiplier (2 * ε) k` in terms of `dampingDoublingMultiplier ε k`
and `k.primeFactors.card`. -/
private lemma dampingDoublingMultiplier_two_mul_ge (ε : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ k.primeFactors.card) *
        (2 * (dampingDoublingMultiplier ε k / ((2 : ℝ) ^ k.primeFactors.card)) ^ 2 - 1) ≤
      dampingDoublingMultiplier (2 * ε) k := by
  unfold dampingDoublingMultiplier
  have h2pow : ((2 : ℝ) ^ k.primeFactors.card) ≠ 0 := by positivity
  have hprod_div :
      (∏ p ∈ k.primeFactors, (2 * Real.cosh (ε * Real.log p / 2))) /
          ((2 : ℝ) ^ k.primeFactors.card) =
        ∏ p ∈ k.primeFactors, Real.cosh (ε * Real.log p / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_div_cancel_left₀ _ h2pow]
  rw [hprod_div]
  have hdouble :
      ∏ p ∈ k.primeFactors, (2 * Real.cosh ((2 * ε) * Real.log p / 2)) =
        ((2 : ℝ) ^ k.primeFactors.card) *
          ∏ p ∈ k.primeFactors, (2 * Real.cosh (ε * Real.log p / 2) ^ 2 - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show (2 * ε) * Real.log p / 2 = 2 * (ε * Real.log p / 2) by ring,
      Real.cosh_two_mul, Real.sinh_sq]
    ring
  rw [hdouble]
  exact mul_le_mul_of_nonneg_left
    ((prod_two_mul_sq_sub_one_ge k.primeFactors
      (fun p => Real.cosh (ε * Real.log p / 2))
      (fun p _ => Real.one_le_cosh _)).2)
    (by positivity)

/-- Pointwise pair inequality `720 ε² primeLogWeight(a) primeLogWeight(b) ≤
1024 o_ε(a) o_ε(b) - 80 o_{2ε}(a) o_{2ε}(b) + o_{4ε}(a) o_{4ε}(b)` for `ε > 0`, with strict
inequality whenever `a, b` are both prime or `(a, b)` is a 4-prime negative-Möbius pair. -/
private lemma threeScalePair_majorant_of_pos {ε : ℝ} (hε : 0 < ε) (a b : ℕ) :
    720 * ε ^ 2 * (primeLogWeight a * primeLogWeight b) ≤
      1024 * (oddDampedSource ε a * oddDampedSource ε b) -
        80 * (oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) +
        (oddDampedSource (4 * ε) a * oddDampedSource (4 * ε) b) ∧
    ((a.Prime ∧ b.Prime) →
      720 * ε ^ 2 * (primeLogWeight a * primeLogWeight b) <
        1024 * (oddDampedSource ε a * oddDampedSource ε b) -
          80 * (oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) +
          (oddDampedSource (4 * ε) a * oddDampedSource (4 * ε) b)) := by
  by_cases hprime : a.Prime ∧ b.Prime
  · rcases hprime with ⟨ha, hb⟩
    have hsrc : ∀ (k : ℕ), k.Prime → ∀ t : ℝ,
        oddDampedSource t k = 2 * Real.sinh (t * Real.log (k : ℝ) / 2) := by
      intro k hk t
      rw [oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hk),
        symmetricDampedSource_eq_prod_sinh, if_pos ⟨hk.squarefree, hk.ne_one⟩,
        hk.primeFactors, prod_singleton]
    have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast ha.one_lt)
    have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb.one_lt)
    let u_plus : ℝ := (Real.log (a : ℝ) + Real.log (b : ℝ)) / 2
    let u_minus : ℝ := (Real.log (a : ℝ) - Real.log (b : ℝ)) / 2
    have hlt_u : |u_minus * ε| < u_plus * ε := by
      rw [abs_mul, abs_of_pos hε]
      refine mul_lt_mul_of_pos_right ?_ hε
      rw [abs_lt]
      dsimp only [u_minus, u_plus]
      exact ⟨by linarith only [hla], by linarith only [hlb]⟩
    have hstrict_H : threeScalePrimeProfile |u_minus * ε| < threeScalePrimeProfile (u_plus * ε) :=
      strictMonoOn_threeScalePrimeProfile (Set.mem_Ici.mpr (abs_nonneg _))
        (Set.mem_Ici.mpr ((abs_nonneg _).trans hlt_u.le)) hlt_u
    rw [threeScalePrimeProfile_abs] at hstrict_H
    have hpair_prod : ∀ μr : ℝ,
        oddDampedSource (μr * ε) a * oddDampedSource (μr * ε) b =
          2 * Real.cosh (μr * (u_plus * ε)) - 2 * Real.cosh (μr * (u_minus * ε)) := by
      intro μr
      rw [hsrc a ha (μr * ε), hsrc b hb (μr * ε)]
      have hprod_sinh :
          (2 * Real.sinh ((μr * ε) * Real.log (a : ℝ) / 2)) *
              (2 * Real.sinh ((μr * ε) * Real.log (b : ℝ) / 2)) =
            2 * (2 * Real.sinh ((μr * ε) * Real.log (a : ℝ) / 2) *
              Real.sinh ((μr * ε) * Real.log (b : ℝ) / 2)) := by ring
      rw [hprod_sinh, show 2 * Real.sinh ((μr * ε) * Real.log (a : ℝ) / 2) *
          Real.sinh ((μr * ε) * Real.log (b : ℝ) / 2) =
        Real.cosh (((μr * ε) * Real.log (a : ℝ) / 2) + ((μr * ε) * Real.log (b : ℝ) / 2)) -
          Real.cosh (((μr * ε) * Real.log (a : ℝ) / 2) - ((μr * ε) * Real.log (b : ℝ) / 2)) by
        rw [Real.cosh_add, Real.cosh_sub]; ring]
      have harg_plus :
          ((μr * ε) * Real.log (a : ℝ) / 2) + ((μr * ε) * Real.log (b : ℝ) / 2) =
            μr * (u_plus * ε) := by
        dsimp only [u_plus]; ring
      have harg_minus :
          ((μr * ε) * Real.log (a : ℝ) / 2) - ((μr * ε) * Real.log (b : ℝ) / 2) =
            μr * (u_minus * ε) := by
        dsimp only [u_minus]; ring
      rw [harg_plus, harg_minus]
      ring
    have hdiff_eq :
        (1024 * (oddDampedSource ε a * oddDampedSource ε b) -
          80 * (oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) +
          (oddDampedSource (4 * ε) a * oddDampedSource (4 * ε) b)) -
          720 * ε ^ 2 * (primeLogWeight a * primeLogWeight b) =
        threeScalePrimeProfile (u_plus * ε) - threeScalePrimeProfile (u_minus * ε) := by
      have h1 := hpair_prod 1
      rw [one_mul] at h1
      have h2 := hpair_prod 2
      have h4 := hpair_prod 4
      rw [h1, h2, h4, primeLogWeight, if_pos ha, primeLogWeight, if_pos hb]
      unfold threeScalePrimeProfile
      simp only [one_mul]
      dsimp only [u_plus, u_minus]
      ring
    have hstrict :
        720 * ε ^ 2 * (primeLogWeight a * primeLogWeight b) <
          1024 * (oddDampedSource ε a * oddDampedSource ε b) -
            80 * (oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) +
            (oddDampedSource (4 * ε) a * oddDampedSource (4 * ε) b) := by
      linarith only [hdiff_eq, hstrict_H]
    exact ⟨hstrict.le, fun _ => hstrict⟩
  · refine ⟨?_, fun hp => absurd hp hprime⟩
    have hplw0 : primeLogWeight a * primeLogWeight b = 0 := by
      by_cases ha : a.Prime
      · have hnb : ¬ b.Prime := fun hb => hprime ⟨ha, hb⟩
        simp [primeLogWeight, hnb]
      · simp [primeLogWeight, ha]
    rw [hplw0, mul_zero]
    by_cases hm : moebius a = -1 ∧ moebius b = -1
    · rcases hm with ⟨hma, hmb⟩
      let P : ℝ := oddDampedSource ε a * oddDampedSource ε b
      let D : ℝ := dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b
      let E : ℝ := dampingDoublingMultiplier (2 * ε) a * dampingDoublingMultiplier (2 * ε) b
      have hP_nn : 0 ≤ P :=
        mul_nonneg (oddDampedSource_nonneg ⟨ε, hε.le⟩ a) (oddDampedSource_nonneg ⟨ε, hε.le⟩ b)
      have h2 : oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b = D * P := by
        rw [oddDampedSource_two_mul, oddDampedSource_two_mul]
        dsimp only [D, P]; ring
      have h4 : oddDampedSource (4 * ε) a * oddDampedSource (4 * ε) b = E * D * P := by
        rw [show 4 * ε = 2 * (2 * ε) by ring,
          oddDampedSource_two_mul (2 * ε) a, oddDampedSource_two_mul (2 * ε) b]
        calc
          (dampingDoublingMultiplier (2 * ε) a * oddDampedSource (2 * ε) a) *
              (dampingDoublingMultiplier (2 * ε) b * oddDampedSource (2 * ε) b)
            = E * (oddDampedSource (2 * ε) a * oddDampedSource (2 * ε) b) := by
              dsimp only [E]; ring
          _ = E * D * P := by rw [h2]; ring
      rw [h2, h4]
      have hfac : 1024 * P - 80 * (D * P) + E * D * P = P * (D * E - 80 * D + 1024) := by ring
      rw [hfac]
      refine mul_nonneg hP_nn ?_
      -- Split on `ω(a) + ω(b) = 4` vs `ω(a) + ω(b) ≥ 6`.
      have hcard_cases :
          a.primeFactors.card + b.primeFactors.card = 4 ∨
            6 ≤ a.primeFactors.card + b.primeFactors.card := by
        have hcount : ∀ k : ℕ, moebius k = -1 →
            Odd k.primeFactors.card ∧ 1 ≤ k.primeFactors.card ∧
              (¬ k.Prime → 3 ≤ k.primeFactors.card) := by
          intro k hmk
          have hsq : Squarefree k := by
            by_contra hn
            have hz := moebius_eq_zero_of_not_squarefree hn
            rw [hmk] at hz; norm_num at hz
          have hs : (-1 : ℤ) ^ k.primeFactors.card = -1 := by
            rw [← RHTower.Sieve.moebius_eq_neg_one_pow_card_primeFactors hsq, hmk]
          have hodd : Odd k.primeFactors.card := by
            rcases Nat.even_or_odd k.primeFactors.card with hev | hod
            · rw [hev.neg_one_pow] at hs; norm_num at hs
            · exact hod
          have hc1 : 1 ≤ k.primeFactors.card := by rcases hodd with ⟨m, hm'⟩; omega
          have hcomp : ¬ k.Prime → 3 ≤ k.primeFactors.card := by
            intro hnp
            have hne1 : k.primeFactors.card ≠ 1 := fun hc =>
              hnp (Nat.squarefree_and_prime_pow_iff_prime.mp
                ⟨hsq, isPrimePow_iff_card_primeFactors_eq_one.mpr hc⟩)
            rcases hodd with ⟨m, hm'⟩; omega
          exact ⟨hodd, hc1, hcomp⟩
        rcases hcount a hma with ⟨⟨ma, hma_eq⟩, ha1, hac⟩
        rcases hcount b hmb with ⟨⟨mb, hmb_eq⟩, hb1, hbc⟩
        have hge4 : 4 ≤ a.primeFactors.card + b.primeFactors.card := by
          by_cases hap : a.Prime
          · have := hbc (fun hbp => hprime ⟨hap, hbp⟩); omega
          · have := hac hap; omega
        omega
      rcases hcard_cases with h4card | h6card
      · -- `ω(a) + ω(b) = 4`: `E ≥ D^2 / 8 - 16`, so `D * E - 80 * D + 1024 ≥ (D - 16)^2 * (D + 32) / 8 ≥ 0`.
        let ca : ℝ := dampingDoublingMultiplier ε a / ((2 : ℝ) ^ a.primeFactors.card)
        let cb : ℝ := dampingDoublingMultiplier ε b / ((2 : ℝ) ^ b.primeFactors.card)
        have hca1 : 1 ≤ ca := by
          dsimp only [ca]
          rw [one_le_div (by positivity)]
          exact primeFactorPower_le_dampingDoublingMultiplier ε a
        have hcb1 : 1 ≤ cb := by
          dsimp only [cb]
          rw [one_le_div (by positivity)]
          exact primeFactorPower_le_dampingDoublingMultiplier ε b
        have hEa : ((2 : ℝ) ^ a.primeFactors.card) * (2 * ca ^ 2 - 1) ≤
            dampingDoublingMultiplier (2 * ε) a :=
          dampingDoublingMultiplier_two_mul_ge ε a
        have hEb : ((2 : ℝ) ^ b.primeFactors.card) * (2 * cb ^ 2 - 1) ≤
            dampingDoublingMultiplier (2 * ε) b :=
          dampingDoublingMultiplier_two_mul_ge ε b
        have h2cb_nn : 0 ≤ ((2 : ℝ) ^ b.primeFactors.card) * (2 * cb ^ 2 - 1) :=
          mul_nonneg (by positivity) (by nlinarith only [hcb1])
        have hE_ge :
            ((2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card)) *
              ((2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1)) ≤ E := by
          dsimp only [E]
          have hm := mul_le_mul hEa hEb h2cb_nn
            (le_trans (by positivity) (primeFactorPower_le_dampingDoublingMultiplier (2 * ε) a))
          refine le_trans (le_of_eq ?_) hm
          rw [pow_add]
          ring
        have hconc : 2 * (ca * cb) ^ 2 - 1 ≤ (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) := by
          have hid : (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) - (2 * (ca * cb) ^ 2 - 1) =
              2 * (ca ^ 2 - 1) * (cb ^ 2 - 1) := by ring
          have hnn : 0 ≤ 2 * (ca ^ 2 - 1) * (cb ^ 2 - 1) :=
            mul_nonneg (mul_nonneg zero_le_two (by nlinarith only [hca1])) (by nlinarith only [hcb1])
          linarith only [hid, hnn]
        have hD_eq : D = 16 * (ca * cb) := by
          dsimp only [D, ca, cb]
          have h2a : ((2 : ℝ) ^ a.primeFactors.card) ≠ 0 := by positivity
          have h2b : ((2 : ℝ) ^ b.primeFactors.card) ≠ 0 := by positivity
          have h16 : ((2 : ℝ) ^ a.primeFactors.card) * ((2 : ℝ) ^ b.primeFactors.card) = 16 := by
            rw [← pow_add, h4card]; norm_num
          calc
            dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b
              = (((2 : ℝ) ^ a.primeFactors.card) * ((2 : ℝ) ^ b.primeFactors.card)) *
                  ((dampingDoublingMultiplier ε a / ((2 : ℝ) ^ a.primeFactors.card)) *
                    (dampingDoublingMultiplier ε b / ((2 : ℝ) ^ b.primeFactors.card))) := by
                field_simp [h2a, h2b]
            _ = 16 * (ca * cb) := by rw [h16]
        have hE_quad : D ^ 2 / 8 - 16 ≤ E := by
          rw [h4card, show (2 : ℝ) ^ 4 = (16 : ℝ) by norm_num] at hE_ge
          have h1 : 16 * (2 * (ca * cb) ^ 2 - 1) ≤ E :=
            (mul_le_mul_of_nonneg_left hconc (by norm_num)).trans hE_ge
          have h2 : D ^ 2 / 8 - 16 = 16 * (2 * (ca * cb) ^ 2 - 1) := by rw [hD_eq]; ring
          linarith only [h1, h2]
        have hD_nn : 0 ≤ D := by rw [hD_eq]; nlinarith only [hca1, hcb1]
        have hmulD : D * (D ^ 2 / 8 - 16) ≤ D * E := mul_le_mul_of_nonneg_left hE_quad hD_nn
        have halg : D * (D ^ 2 / 8 - 16) - 80 * D + 1024 = (D - 16) ^ 2 * (D + 32) / 8 := by ring
        have hcubic : 0 ≤ (D - 16) ^ 2 * (D + 32) / 8 := by positivity
        linarith only [hmulD, halg, hcubic]
      · -- `ω(a) + ω(b) ≥ 6`: `D ≥ 64` and `E ≥ D`, so `D * E - 80 * D + 1024 ≥ (D - 16) * (D - 64) ≥ 0`.
        have hDa := primeFactorPower_le_dampingDoublingMultiplier ε a
        have hDb := primeFactorPower_le_dampingDoublingMultiplier ε b
        have hD_ge64 : 64 ≤ D := by
          dsimp only [D]
          calc
            (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            _ ≤ (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) :=
                pow_le_pow_right₀ (by norm_num) h6card
            _ = ((2 : ℝ) ^ a.primeFactors.card) * ((2 : ℝ) ^ b.primeFactors.card) := pow_add _ _ _
            _ ≤ dampingDoublingMultiplier ε a * dampingDoublingMultiplier ε b :=
                mul_le_mul hDa hDb (by positivity) (le_trans (by positivity) hDa)
        have hDE : D ≤ E := mul_le_mul
          (dampingDoublingMultiplier_le_two_mul ε a)
          (dampingDoublingMultiplier_le_two_mul ε b)
          (le_trans (by positivity) hDb)
          (le_trans (by positivity) (primeFactorPower_le_dampingDoublingMultiplier (2 * ε) a))
        have hmulD : D * D ≤ D * E :=
          mul_le_mul_of_nonneg_left hDE (by linarith only [hD_ge64] : 0 ≤ D)
        have halg : D * D - 80 * D + 1024 = (D - 16) * (D - 64) := by ring
        have hquad : 0 ≤ (D - 16) * (D - 64) :=
          mul_nonneg (by linarith only [hD_ge64]) (by linarith only [hD_ge64])
        linarith only [hmulD, halg, hquad]
    · -- Either `μ(a) ≠ -1` or `μ(b) ≠ -1`, so `oddDampedSource t a * oddDampedSource t b = 0` for all `t`.
      have hzero : ∀ t : ℝ, oddDampedSource t a * oddDampedSource t b = 0 := by
        intro t
        by_cases hma : moebius a = -1
        · have hnb : moebius b ≠ -1 := fun hmb => hm ⟨hma, hmb⟩
          rw [oddDampedSource_eq_negativeMoebius t b, if_neg hnb, mul_zero]
        · rw [oddDampedSource_eq_negativeMoebius t a, if_neg hma, zero_mul]
      rw [hzero ε, hzero (2 * ε), hzero (4 * ε)]
      norm_num

/-- **Global three-scale majorant & two-sided sandwich (`L_N(ε) ≤ G(N) ≤ U_N^{(3)}(ε)`):**
for every `N : ℕ` and every `ε ≠ 0`, `primePairWeight N` is bracketed below by
`oddDampedExtractionMinorant N ε` and above by `threeScaleExtractionMajorant N ε`. -/
theorem primePairWeight_le_threeScaleExtractionMajorant (N : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    oddDampedExtractionMinorant N ε ≤ primePairWeight N ∧
      primePairWeight N ≤ threeScaleExtractionMajorant N ε := by
  refine ⟨oddDampedExtractionMinorant_le N ε, ?_⟩
  have habs_eq : threeScaleExtractionMajorant N |ε| = threeScaleExtractionMajorant N ε := by
    unfold threeScaleExtractionMajorant threeScaleDyadicNumerator
    rcases abs_choice ε with h | h <;> rw [h]
    simp only [mul_neg, oddDampedReflectionOverlap_neg, neg_sq]
  rw [← habs_eq]
  have hpos : 0 < |ε| := abs_pos.mpr hε
  unfold threeScaleExtractionMajorant
  rw [le_div_iff₀ (by positivity : 0 < 720 * |ε| ^ 2)]
  unfold threeScaleDyadicNumerator oddDampedReflectionOverlap primePairWeight additivePairWeight
  have hlhs :
      (∑ p ∈ antidiagonal N, primeLogWeight p.1 * primeLogWeight p.2) * (720 * |ε| ^ 2) =
        ∑ p ∈ antidiagonal N, 720 * |ε| ^ 2 * (primeLogWeight p.1 * primeLogWeight p.2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hrhs :
      1024 * (∑ p ∈ antidiagonal N, oddDampedSource |ε| p.1 * oddDampedSource |ε| p.2) -
        80 * (∑ p ∈ antidiagonal N, oddDampedSource (2 * |ε|) p.1 * oddDampedSource (2 * |ε|) p.2) +
        (∑ p ∈ antidiagonal N, oddDampedSource (4 * |ε|) p.1 * oddDampedSource (4 * |ε|) p.2) =
      ∑ p ∈ antidiagonal N,
        (1024 * (oddDampedSource |ε| p.1 * oddDampedSource |ε| p.2) -
          80 * (oddDampedSource (2 * |ε|) p.1 * oddDampedSource (2 * |ε|) p.2) +
          (oddDampedSource (4 * |ε|) p.1 * oddDampedSource (4 * |ε|) p.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun p _ => (threeScalePair_majorant_of_pos hpos p.1 p.2).1

/-- **Strict three-scale overestimate on every Goldbach target (`G(N) < U_N^{(3)}(ε)`):**
whenever `0 < primePairWeight N` and `ε ≠ 0`, `primePairWeight N < threeScaleExtractionMajorant N ε`. -/
theorem primePairWeight_lt_threeScaleExtractionMajorant_of_pos {N : ℕ}
    (hG : 0 < primePairWeight N) {ε : ℝ} (hε : ε ≠ 0) :
    primePairWeight N < threeScaleExtractionMajorant N ε := by
  have habs_eq : threeScaleExtractionMajorant N |ε| = threeScaleExtractionMajorant N ε := by
    unfold threeScaleExtractionMajorant threeScaleDyadicNumerator
    rcases abs_choice ε with h | h <;> rw [h]
    simp only [mul_neg, oddDampedReflectionOverlap_neg, neg_sq]
  rw [← habs_eq]
  have hpos : 0 < |ε| := abs_pos.mpr hε
  obtain ⟨p, q, hp, hq, hpq⟩ := (primePairWeight_pos_iff N).mp hG
  have hpq_mem : (p, q) ∈ antidiagonal N := mem_antidiagonal.mpr hpq
  unfold threeScaleExtractionMajorant
  rw [lt_div_iff₀ (by positivity : 0 < 720 * |ε| ^ 2)]
  unfold threeScaleDyadicNumerator oddDampedReflectionOverlap primePairWeight additivePairWeight
  have hlhs :
      (∑ x ∈ antidiagonal N, primeLogWeight x.1 * primeLogWeight x.2) * (720 * |ε| ^ 2) =
        ∑ x ∈ antidiagonal N, 720 * |ε| ^ 2 * (primeLogWeight x.1 * primeLogWeight x.2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hrhs :
      1024 * (∑ x ∈ antidiagonal N, oddDampedSource |ε| x.1 * oddDampedSource |ε| x.2) -
        80 * (∑ x ∈ antidiagonal N, oddDampedSource (2 * |ε|) x.1 * oddDampedSource (2 * |ε|) x.2) +
        (∑ x ∈ antidiagonal N, oddDampedSource (4 * |ε|) x.1 * oddDampedSource (4 * |ε|) x.2) =
      ∑ x ∈ antidiagonal N,
        (1024 * (oddDampedSource |ε| x.1 * oddDampedSource |ε| x.2) -
          80 * (oddDampedSource (2 * |ε|) x.1 * oddDampedSource (2 * |ε|) x.2) +
          (oddDampedSource (4 * |ε|) x.1 * oddDampedSource (4 * |ε|) x.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hlhs, hrhs]
  exact Finset.sum_lt_sum
    (fun x _ => (threeScalePair_majorant_of_pos hpos x.1 x.2).1)
    ⟨(p, q), hpq_mem, (threeScalePair_majorant_of_pos hpos p q).2 ⟨hp, hq⟩⟩

/-- **Unrestricted observable a posteriori error bound for two-scale extraction:**
for every `N : ℕ` and every `ε ≠ 0` (with no `|ε| ≤ 1 / log N` hypothesis),
`0 ≤ G(N) - L_N(ε) ≤ (L_N(ε) - L_N(2ε)) / 15 = oddDampedRefinementGain N ε / (720 ε²)`. -/
theorem primePairWeight_sub_minorant_le_fifteenth_step (N : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    0 ≤ primePairWeight N - oddDampedExtractionMinorant N ε ∧
    primePairWeight N - oddDampedExtractionMinorant N ε ≤
      (oddDampedExtractionMinorant N ε - oddDampedExtractionMinorant N (2 * ε)) / 15 ∧
    (oddDampedExtractionMinorant N ε - oddDampedExtractionMinorant N (2 * ε)) / 15 =
      oddDampedRefinementGain N ε / (720 * ε ^ 2) := by
  obtain ⟨hlo, hhi⟩ := primePairWeight_le_threeScaleExtractionMajorant N hε
  obtain ⟨haff1, haff2⟩ := threeScaleExtractionMajorant_eq_affine_minorant N hε
  refine ⟨sub_nonneg.mpr hlo, ?_, ?_⟩
  · rw [haff1] at hhi
    linarith only [hhi]
  · rw [oddDampedExtractionMinorant_sub_two_mul]
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    field_simp [hε2]
    ring

/-! ## Part III: Explicit False-Positive Witness at `N = 107 = 2 + 3 · 5 · 7` -/

private lemma prime_seven_no_decide : Nat.Prime 7 := by
  have hp : (7 : ℕ).minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd 7
  have h2k : 2 * k ≤ 7 := by
    calc
      2 * k ≤ (7 : ℕ).minFac * k := Nat.mul_le_mul_right k hp.two_le
      _ = 7 := hk.symm
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have heq : (7 : ℕ).minFac = 7 := by
    rcases hk_cases with rfl | rfl | rfl | rfl <;> omega
  rwa [heq] at hp

/-- **Unconditional false-positive witness at `N = 107`:**
`107` has zero prime-pair representations (`primePairWeight 107 = 0`), yet the 4-prime
negative-Möbius pair `(2, 105) = (2, 3 · 5 · 7)` forces `0 < threeScaleExtractionMajorant 107 ε`
for every `ε ≠ 0`. -/
theorem primePairWeight_107_eq_zero_and_threeScale_pos {ε : ℝ} (hε : ε ≠ 0) :
    primePairWeight 107 = 0 ∧ 0 < threeScaleExtractionMajorant 107 ε := by
  have hno_pair : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 107 := by
    rintro ⟨p, q, hp, hq, hpq⟩
    by_cases h2p : 2 ∣ p
    · rcases (Nat.dvd_prime hp).mp h2p with h1 | rfl
      · omega
      · have hq105 : q = 105 := by omega
        rw [hq105] at hq
        have h3 : 3 ∣ 105 := ⟨35, by norm_num⟩
        rcases (Nat.dvd_prime hq).mp h3 with h | h <;> omega
    · have h2q : 2 ∣ q := by
        have hp_mod : p % 2 = 1 := by by_contra hne; exact h2p ⟨p / 2, by omega⟩
        exact ⟨(107 - p) / 2, by omega⟩
      rcases (Nat.dvd_prime hq).mp h2q with h1 | rfl
      · omega
      · have hp105 : p = 105 := by omega
        rw [hp105] at hp
        have h3 : 3 ∣ 105 := ⟨35, by norm_num⟩
        rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega
  have hG0 : primePairWeight 107 = 0 := by
    by_contra hne
    have hgt : 0 < primePairWeight 107 :=
      lt_of_le_of_ne (primePairWeight_nonneg 107) (Ne.symm hne)
    exact hno_pair ((primePairWeight_pos_iff 107).mp hgt)
  refine ⟨hG0, ?_⟩
  have habs_eq : threeScaleExtractionMajorant 107 |ε| = threeScaleExtractionMajorant 107 ε := by
    unfold threeScaleExtractionMajorant threeScaleDyadicNumerator
    rcases abs_choice ε with h | h <;> rw [h]
    simp only [mul_neg, oddDampedReflectionOverlap_neg, neg_sq]
  rw [← habs_eq]
  have hpos : 0 < |ε| := abs_pos.mpr hε
  unfold threeScaleExtractionMajorant
  refine div_pos ?_ (by positivity)
  unfold threeScaleDyadicNumerator oddDampedReflectionOverlap additivePairWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hmem : (2, 105) ∈ antidiagonal 107 := mem_antidiagonal.mpr (by norm_num)
  have hnn_all : ∀ x ∈ antidiagonal 107,
      0 ≤ 1024 * (oddDampedSource |ε| x.1 * oddDampedSource |ε| x.2) -
        80 * (oddDampedSource (2 * |ε|) x.1 * oddDampedSource (2 * |ε|) x.2) +
        (oddDampedSource (4 * |ε|) x.1 * oddDampedSource (4 * |ε|) x.2) := by
    intro x _
    have h0 := (threeScalePair_majorant_of_pos hpos x.1 x.2).1
    have hplw_nn : 0 ≤ 720 * |ε| ^ 2 * (primeLogWeight x.1 * primeLogWeight x.2) :=
      mul_nonneg (by positivity) (mul_nonneg (primeLogWeight_nonneg _) (primeLogWeight_nonneg _))
    linarith only [h0, hplw_nn]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun x : ℕ × ℕ =>
      1024 * (oddDampedSource |ε| x.1 * oddDampedSource |ε| x.2) -
        80 * (oddDampedSource (2 * |ε|) x.1 * oddDampedSource (2 * |ε|) x.2) +
        (oddDampedSource (4 * |ε|) x.1 * oddDampedSource (4 * |ε|) x.2))
    hnn_all hmem)
  -- Strictly positive contribution at `(2, 105)` (`105 = 3 * 5 * 7`, `μ 2 = -1`, `μ 105 = -1`).
  dsimp only
  have hcop3_35 : Nat.Coprime 3 35 := by
    refine Nat.coprime_of_dvd' fun p _ hp3 hp35 => ?_
    have hp36 : p ∣ 36 := by simpa using dvd_mul_of_dvd_right hp3 12
    simpa using Nat.dvd_sub hp36 hp35
  have hcop5_7 : Nat.Coprime 5 7 := by
    refine Nat.coprime_of_dvd' fun p _ hp5 hp7 => ?_
    have hp15 : p ∣ 15 := by simpa using dvd_mul_of_dvd_right hp5 3
    have hp14 : p ∣ 14 := by simpa using dvd_mul_of_dvd_right hp7 2
    simpa using Nat.dvd_sub hp15 hp14
  have hm2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
  have hm35 : moebius 35 = 1 := by
    rw [show (35 : ℕ) = 5 * 7 by norm_num,
      isMultiplicative_moebius.map_mul_of_coprime hcop5_7,
      moebius_apply_prime Nat.prime_five,
      moebius_apply_prime prime_seven_no_decide]
    norm_num
  have hm105 : moebius 105 = -1 := by
    rw [show (105 : ℕ) = 3 * 35 by norm_num,
      isMultiplicative_moebius.map_mul_of_coprime hcop3_35,
      moebius_apply_prime Nat.prime_three, hm35]
    norm_num
  have hpf2 : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
  have hpf105 : (105 : ℕ).primeFactors = {3, 5, 7} := by
    rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num,
      hcop3_35.primeFactors_mul, hcop5_7.primeFactors_mul,
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors,
      prime_seven_no_decide.primeFactors]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
  have hcard2 : (2 : ℕ).primeFactors.card = 1 := by rw [hpf2]; exact card_singleton 2
  have hcard105 : (105 : ℕ).primeFactors.card = 3 := by
    rw [hpf105, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]
  have hsrc_pos : ∀ {k : ℕ}, moebius k = -1 → 0 < oddDampedSource |ε| k := by
    intro k hmk
    have hsq : Squarefree k := by
      by_contra hn
      have hz := moebius_eq_zero_of_not_squarefree hn
      rw [hmk] at hz; norm_num at hz
    have hne1 : k ≠ 1 := by rintro rfl; norm_num at hmk
    rw [oddDampedSource_eq_negativeMoebius, if_pos hmk,
      symmetricDampedSource_eq_prod_sinh, if_pos ⟨hsq, hne1⟩]
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have harg : 0 < |ε| * Real.log (p : ℝ) / 2 := by positivity
    exact mul_pos zero_lt_two (Real.sinh_pos_iff.mpr harg)
  let P : ℝ := oddDampedSource |ε| 2 * oddDampedSource |ε| 105
  let D : ℝ := dampingDoublingMultiplier |ε| 2 * dampingDoublingMultiplier |ε| 105
  let E : ℝ := dampingDoublingMultiplier (2 * |ε|) 2 * dampingDoublingMultiplier (2 * |ε|) 105
  have hP_pos : 0 < P := mul_pos (hsrc_pos hm2) (hsrc_pos hm105)
  have h2_mul : oddDampedSource (2 * |ε|) 2 * oddDampedSource (2 * |ε|) 105 = D * P := by
    rw [oddDampedSource_two_mul, oddDampedSource_two_mul]
    dsimp only [D, P]; ring
  have h4_mul : oddDampedSource (4 * |ε|) 2 * oddDampedSource (4 * |ε|) 105 = E * D * P := by
    rw [show 4 * |ε| = 2 * (2 * |ε|) by ring,
      oddDampedSource_two_mul (2 * |ε|) 2, oddDampedSource_two_mul (2 * |ε|) 105]
    calc
      (dampingDoublingMultiplier (2 * |ε|) 2 * oddDampedSource (2 * |ε|) 2) *
          (dampingDoublingMultiplier (2 * |ε|) 105 * oddDampedSource (2 * |ε|) 105)
        = E * (oddDampedSource (2 * |ε|) 2 * oddDampedSource (2 * |ε|) 105) := by
          dsimp only [E]; ring
      _ = E * D * P := by rw [h2_mul]; ring
  rw [h2_mul, h4_mul, show 1024 * P - 80 * (D * P) + E * D * P = P * (D * E - 80 * D + 1024) by ring]
  refine mul_pos hP_pos ?_
  have hD2_gt : 2 < dampingDoublingMultiplier |ε| 2 := by
    unfold dampingDoublingMultiplier
    rw [hpf2, prod_singleton]
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hx : 0 < |ε| * Real.log (2 : ℝ) / 2 := by positivity
    have hsh : 0 < Real.sinh (|ε| * Real.log (2 : ℝ) / 2) := Real.sinh_pos_iff.mpr hx
    have hch_pos : 0 < Real.cosh (|ε| * Real.log (2 : ℝ) / 2) := Real.cosh_pos _
    have hsq := Real.cosh_sq' (|ε| * Real.log (2 : ℝ) / 2)
    nlinarith only [hsh, hch_pos, hsq]
  have hD105_ge : 8 ≤ dampingDoublingMultiplier |ε| 105 := by
    have h1 := primeFactorPower_le_dampingDoublingMultiplier |ε| 105
    rw [hcard105] at h1
    norm_num at h1
    exact h1
  have hD_gt16 : 16 < D := by
    dsimp only [D]
    nlinarith only [hD2_gt, hD105_ge]
  let ca : ℝ := dampingDoublingMultiplier |ε| 2 / ((2 : ℝ) ^ (2 : ℕ).primeFactors.card)
  let cb : ℝ := dampingDoublingMultiplier |ε| 105 / ((2 : ℝ) ^ (105 : ℕ).primeFactors.card)
  have hca1 : 1 ≤ ca := by
    dsimp only [ca]; rw [one_le_div (by positivity)]
    exact primeFactorPower_le_dampingDoublingMultiplier |ε| 2
  have hcb1 : 1 ≤ cb := by
    dsimp only [cb]; rw [one_le_div (by positivity)]
    exact primeFactorPower_le_dampingDoublingMultiplier |ε| 105
  have hEa : ((2 : ℝ) ^ (2 : ℕ).primeFactors.card) * (2 * ca ^ 2 - 1) ≤
      dampingDoublingMultiplier (2 * |ε|) 2 :=
    dampingDoublingMultiplier_two_mul_ge |ε| 2
  have hEb : ((2 : ℝ) ^ (105 : ℕ).primeFactors.card) * (2 * cb ^ 2 - 1) ≤
      dampingDoublingMultiplier (2 * |ε|) 105 :=
    dampingDoublingMultiplier_two_mul_ge |ε| 105
  have h2cb_nn : 0 ≤ ((2 : ℝ) ^ (105 : ℕ).primeFactors.card) * (2 * cb ^ 2 - 1) :=
    mul_nonneg (by positivity) (by nlinarith only [hcb1])
  have hE_ge : (16 : ℝ) * ((2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1)) ≤ E := by
    dsimp only [E]
    have hm := mul_le_mul hEa hEb h2cb_nn
      (le_trans (by positivity) (primeFactorPower_le_dampingDoublingMultiplier (2 * |ε|) 2))
    refine le_trans (le_of_eq ?_) hm
    rw [hcard2, hcard105]
    ring
  have hconc : 2 * (ca * cb) ^ 2 - 1 ≤ (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) := by
    have hid : (2 * ca ^ 2 - 1) * (2 * cb ^ 2 - 1) - (2 * (ca * cb) ^ 2 - 1) =
        2 * (ca ^ 2 - 1) * (cb ^ 2 - 1) := by ring
    have hnn : 0 ≤ 2 * (ca ^ 2 - 1) * (cb ^ 2 - 1) :=
      mul_nonneg (mul_nonneg zero_le_two (by nlinarith only [hca1])) (by nlinarith only [hcb1])
    linarith only [hid, hnn]
  have hD_eq : D = 16 * (ca * cb) := by
    dsimp only [D, ca, cb]
    rw [hcard2, hcard105]
    ring
  have hE_quad : D ^ 2 / 8 - 16 ≤ E := by
    have h1 : 16 * (2 * (ca * cb) ^ 2 - 1) ≤ E :=
      (mul_le_mul_of_nonneg_left hconc (by norm_num)).trans hE_ge
    have h2 : D ^ 2 / 8 - 16 = 16 * (2 * (ca * cb) ^ 2 - 1) := by rw [hD_eq]; ring
    linarith only [h1, h2]
  have hmulD : D * (D ^ 2 / 8 - 16) ≤ D * E :=
    mul_le_mul_of_nonneg_left hE_quad (by linarith only [hD_gt16] : 0 ≤ D)
  have halg : D * (D ^ 2 / 8 - 16) - 80 * D + 1024 = (D - 16) ^ 2 * (D + 32) / 8 := by ring
  have hcubic : 0 < (D - 16) ^ 2 * (D + 32) / 8 := by
    have hsub : 0 < D - 16 := by linarith only [hD_gt16]
    have hadd : 0 < D + 32 := by linarith only [hD_gt16]
    positivity
  linarith only [hmulD, halg, hcubic]

/-! ## Part IV: Universal `O_c(1 / log N)` Sign-Collapse Barrier for `m`-Scale Dyadic Filters -/

/-- **Universal `O_c(1 / log N)` sign-collapse barrier for arbitrary `m`-scale dyadic filters:**
for every `m ≥ 2` and every weight sequence `c : ℕ → ℝ` whose top coefficient satisfies
`c (m - 1) < 0` and whose composite negative-Möbius pair contributions are nonpositive, there exists
an explicit `C_c > 0` (depending only on `m` and `c`) such that for every `N ≥ 4` and every `ε : ℝ`
with `C_c / log N ≤ |ε|`,
`∑_{r < m} c_r O_N(2^r ε) ≤ 0`
(with strict negativity `< 0` whenever `0 < primePairWeight N`). -/
theorem exists_log_threshold_dyadicMultiScale_nonpos {m : ℕ} (hm : 2 ≤ m) (c : ℕ → ℝ)
    (htop : c (m - 1) < 0)
    (hcomp : ∀ a b : ℕ, ¬ (a.Prime ∧ b.Prime) → moebius a = -1 → moebius b = -1 →
      ∀ t : ℝ, 0 < t →
        (∑ r ∈ Finset.range m,
          c r * (oddDampedSource ((2 : ℝ) ^ r * t) a *
            oddDampedSource ((2 : ℝ) ^ r * t) b)) ≤ 0) :
    ∃ C_c : ℝ, 0 < C_c ∧ ∀ {N : ℕ}, 4 ≤ N → ∀ {ε : ℝ},
      C_c / Real.log (N : ℝ) ≤ |ε| →
        (∑ r ∈ Finset.range m,
          c r * oddDampedReflectionOverlap N ((2 : ℝ) ^ r * ε)) ≤ 0 ∧
        (0 < primePairWeight N →
          (∑ r ∈ Finset.range m,
            c r * oddDampedReflectionOverlap N ((2 : ℝ) ^ r * ε)) < 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  rw [hsub1] at htop
  have habs_top : 0 < |c (k + 1)| := abs_pos.mpr htop.ne
  let S_abs : ℝ := ∑ r ∈ Finset.range (k + 1), |c r|
  have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiv_nn : 0 ≤ (1 + S_abs) / |c (k + 1)| :=
    div_nonneg (by linarith only [hS_nn]) habs_top.le
  let C_c : ℝ := 2 * Real.log (1 + (1 + S_abs) / |c (k + 1)|) + 1
  have hCc_pos : 0 < C_c := by
    dsimp only [C_c]
    have hlog_nn : 0 ≤ Real.log (1 + (1 + S_abs) / |c (k + 1)|) :=
      Real.log_nonneg (by linarith only [hdiv_nn])
    linarith only [hlog_nn]
  refine ⟨C_c, hCc_pos, ?_⟩
  intro N hN ε hε_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let t : ℝ := |ε|
  have ht_pos : 0 < t := (div_pos hCc_pos hlogN_pos).trans_le hε_ge
  have hsymm :
      (∑ r ∈ Finset.range (k + 2),
        c r * oddDampedReflectionOverlap N ((2 : ℝ) ^ r * ε)) =
      ∑ r ∈ Finset.range (k + 2),
        c r * oddDampedReflectionOverlap N ((2 : ℝ) ^ r * t) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [t]
    rcases abs_choice ε with h | h <;> rw [h]
    rw [mul_neg, oddDampedReflectionOverlap_neg]
  rw [hsymm]
  have hswap :
      (∑ r ∈ Finset.range (k + 2),
        c r * oddDampedReflectionOverlap N ((2 : ℝ) ^ r * t)) =
      ∑ x ∈ antidiagonal N,
        ∑ r ∈ Finset.range (k + 2),
          c r * (oddDampedSource ((2 : ℝ) ^ r * t) x.1 *
            oddDampedSource ((2 : ℝ) ^ r * t) x.2) := by
    unfold oddDampedReflectionOverlap additivePairWeight
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  -- Every prime pair `(a, b) ∈ antidiagonal N` has strictly negative `m`-scale sum.
  have hprime_neg : ∀ {a b : ℕ}, a + b = N → a.Prime → b.Prime →
      (∑ r ∈ Finset.range (k + 2),
        c r * (oddDampedSource ((2 : ℝ) ^ r * t) a *
          oddDampedSource ((2 : ℝ) ^ r * t) b)) < 0 := by
    intro a b hab ha hb
    let f (r : ℕ) : ℝ :=
      oddDampedSource ((2 : ℝ) ^ r * t) a * oddDampedSource ((2 : ℝ) ^ r * t) b
    let M (r : ℕ) : ℝ :=
      dampingDoublingMultiplier ((2 : ℝ) ^ r * t) a *
        dampingDoublingMultiplier ((2 : ℝ) ^ r * t) b
    have hf_step : ∀ r : ℕ, f (r + 1) = M r * f r := by
      intro r
      dsimp only [f, M]
      rw [pow_succ', mul_assoc, oddDampedSource_two_mul, oddDampedSource_two_mul]
      ring
    have hf0_pos : 0 < f 0 := by
      dsimp only [f]
      rw [pow_zero, one_mul]
      have hsrc : ∀ {q : ℕ}, q.Prime → 0 < oddDampedSource t q := by
        intro q hq
        rw [oddDampedSource_eq_negativeMoebius, if_pos (moebius_apply_prime hq),
          symmetricDampedSource_eq_prod_sinh, if_pos ⟨hq.squarefree, hq.ne_one⟩,
          hq.primeFactors, prod_singleton]
        have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
        exact mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (by positivity))
      exact mul_pos (hsrc ha) (hsrc hb)
    have hM_ge1 : ∀ r : ℕ, 1 ≤ M r := by
      intro r
      dsimp only [M]
      have h1 := primeFactorPower_le_dampingDoublingMultiplier ((2 : ℝ) ^ r * t) a
      have h2 := primeFactorPower_le_dampingDoublingMultiplier ((2 : ℝ) ^ r * t) b
      rw [ha.primeFactors, card_singleton] at h1
      rw [hb.primeFactors, card_singleton] at h2
      nlinarith only [h1, h2]
    have hf_pos : ∀ r : ℕ, 0 < f r := by
      intro r
      induction r with
      | zero => exact hf0_pos
      | succ j ih =>
        rw [hf_step j]
        exact mul_pos (zero_lt_one.trans_le (hM_ge1 j)) ih
    have hf_mono_all : ∀ j : ℕ, ∀ r ≤ j, f r ≤ f j := by
      intro j
      induction j with
      | zero =>
        intro r hr
        have hr0 : r = 0 := by omega
        subst hr0; exact le_rfl
      | succ j ih =>
        intro r hr
        rcases Nat.of_le_succ hr with hle | rfl
        · refine (ih r hle).trans ?_
          rw [hf_step j]
          exact le_mul_of_one_le_left (hf_pos j).le (hM_ge1 j)
        · exact le_rfl
    have hf_mono : ∀ r ≤ k, f r ≤ f k := hf_mono_all k
    have hMk_big : 1 + (1 + S_abs) / |c (k + 1)| < M k := by
      dsimp only [M, dampingDoublingMultiplier]
      rw [ha.primeFactors, prod_singleton, hb.primeFactors, prod_singleton]
      let ua : ℝ := ((2 : ℝ) ^ k * t) * Real.log (a : ℝ) / 2
      let ub : ℝ := ((2 : ℝ) ^ k * t) * Real.log (b : ℝ) / 2
      have h2cosh : ∀ u : ℝ, Real.exp u ≤ 2 * Real.cosh u := by
        intro u
        rw [Real.cosh_eq]
        have hn : 0 < Real.exp (-u) := Real.exp_pos (-u)
        linarith only [hn]
      have hexp_prod : Real.exp (ua + ub) ≤ (2 * Real.cosh ua) * (2 * Real.cosh ub) := by
        rw [Real.exp_add]
        exact mul_le_mul (h2cosh ua) (h2cosh ub) (Real.exp_pos ub).le
          ((Real.exp_pos ua).le.trans (h2cosh ua))
      have hab_ge_N : N ≤ a * b := by
        have h2a := ha.two_le
        have h2b := hb.two_le
        nlinarith only [hab, h2a, h2b]
      have hlog_ab : Real.log (N : ℝ) ≤ Real.log (a : ℝ) + Real.log (b : ℝ) := by
        rw [← Real.log_mul (by exact_mod_cast ha.ne_zero) (by exact_mod_cast hb.ne_zero)]
        exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hab_ge_N)
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hu_ge : t * Real.log (N : ℝ) / 2 ≤ ua + ub := by
        dsimp only [ua, ub]
        have h1 : t * Real.log (N : ℝ) ≤ ((2 : ℝ) ^ k * t) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht_pos.le h2k_ge1) hlogN_pos.le
        have h2 : ((2 : ℝ) ^ k * t) * Real.log (N : ℝ) ≤
            ((2 : ℝ) ^ k * t) * (Real.log (a : ℝ) + Real.log (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ab (by positivity)
        linarith only [h1, h2]
      have hCc_lt : Real.log (1 + (1 + S_abs) / |c (k + 1)|) < t * Real.log (N : ℝ) / 2 := by
        have hmul := (div_le_iff₀ hlogN_pos).mp hε_ge
        dsimp only [C_c, t] at hmul ⊢
        linarith only [hmul]
      have hexp_lt :
          1 + (1 + S_abs) / |c (k + 1)| < Real.exp (t * Real.log (N : ℝ) / 2) := by
        have hpos_arg : 0 < 1 + (1 + S_abs) / |c (k + 1)| := by
          linarith only [hdiv_nn]
        rw [← Real.exp_log hpos_arg]
        exact Real.exp_lt_exp.mpr hCc_lt
      exact hexp_lt.trans_le ((Real.exp_le_exp.mpr hu_ge).trans hexp_prod)
    change (∑ r ∈ Finset.range (k + 2), c r * f r) < 0
    rw [Finset.sum_range_succ, hf_step k]
    have hhead_le : (∑ r ∈ Finset.range (k + 1), c r * f r) ≤ S_abs * f k := by
      dsimp only [S_abs]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_le : r ≤ k := by rw [Finset.mem_range] at hr; omega
      calc
        c r * f r ≤ |c r| * f r :=
          mul_le_mul_of_nonneg_right (le_abs_self (c r)) (hf_pos r).le
        _ ≤ |c r| * f k :=
          mul_le_mul_of_nonneg_left (hf_mono r hr_le) (abs_nonneg (c r))
    have hctop_eq : c (k + 1) = -|c (k + 1)| := by
      rw [abs_of_neg htop, neg_neg]
    have hMk_mul : S_abs < |c (k + 1)| * M k := by
      have hm := mul_lt_mul_of_pos_left hMk_big habs_top
      have hdiv : |c (k + 1)| * (1 + (1 + S_abs) / |c (k + 1)|) =
          |c (k + 1)| + 1 + S_abs := by
        field_simp [habs_top.ne']
        ring
      linarith only [hm, hdiv, habs_top]
    have hfk_pos : 0 < f k := hf_pos k
    rw [hctop_eq]
    nlinarith only [hhead_le, hMk_mul, hfk_pos]
  -- Every pair `(a, b) ∈ antidiagonal N` is `≤ 0`.
  have hpair_nonpos : ∀ x ∈ antidiagonal N,
      (∑ r ∈ Finset.range (k + 2),
        c r * (oddDampedSource ((2 : ℝ) ^ r * t) x.1 *
          oddDampedSource ((2 : ℝ) ^ r * t) x.2)) ≤ 0 := by
    intro x hx
    have hab : x.1 + x.2 = N := mem_antidiagonal.mp hx
    by_cases hp : x.1.Prime ∧ x.2.Prime
    · exact (hprime_neg hab hp.1 hp.2).le
    · by_cases hm_neg : moebius x.1 = -1 ∧ moebius x.2 = -1
      · exact hcomp x.1 x.2 hp hm_neg.1 hm_neg.2 t ht_pos
      · have hz : ∀ r : ℕ,
            oddDampedSource ((2 : ℝ) ^ r * t) x.1 *
              oddDampedSource ((2 : ℝ) ^ r * t) x.2 = 0 := by
          intro r
          by_cases hm1 : moebius x.1 = -1
          · have hm2 : moebius x.2 ≠ -1 := fun h => hm_neg ⟨hm1, h⟩
            rw [oddDampedSource_eq_negativeMoebius _ x.2, if_neg hm2, mul_zero]
          · rw [oddDampedSource_eq_negativeMoebius _ x.1, if_neg hm1, zero_mul]
        simp_rw [hz, mul_zero, Finset.sum_const_zero]
        exact le_rfl
  refine ⟨Finset.sum_nonpos hpair_nonpos, fun hG => ?_⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := (primePairWeight_pos_iff N).mp hG
  refine (Finset.sum_lt_sum hpair_nonpos
    ⟨(p, q), mem_antidiagonal.mpr hpq, hprime_neg hpq hp hq⟩).trans_eq ?_
  exact Finset.sum_const_zero

end

end GaloisForLFunctions.Goldbach.Damping

#print axioms GaloisForLFunctions.Goldbach.Damping.threeScale_sixthOrder_weights_unique
#print axioms GaloisForLFunctions.Goldbach.Damping.threeScaleExtractionMajorant_eq_affine_minorant
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_le_threeScaleExtractionMajorant
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_lt_threeScaleExtractionMajorant_of_pos
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_sub_minorant_le_fifteenth_step
#print axioms GaloisForLFunctions.Goldbach.Damping.primePairWeight_107_eq_zero_and_threeScale_pos
#print axioms GaloisForLFunctions.Goldbach.Damping.exists_log_threshold_dyadicMultiScale_nonpos
