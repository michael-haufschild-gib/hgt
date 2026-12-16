import GaloisForLFunctions.goldbach.Damping.UniformExtractionBounds
import GaloisForLFunctions.goldbach.OddCharacters.AlmostAllChiralCancellation

/-!
# Sharp `6 / log N` Two-Scale Damping Sign-Collapse Threshold and Almost-All Logarithmic-Scale Positivity

For the odd-sector damped overlap `O_N(ε) = oddDampedReflectionOverlap N ε`, two-scale dyadic
defect `oddDampedDyadicDefect N ε = 16 O_N(ε) - O_N(2ε)`, and normalized extraction minorant
`L_N(ε) = oddDampedExtractionMinorant N ε = (16 O_N(ε) - O_N(2ε)) / (12 ε²)`:

1. **Global sign collapse and strict Goldbach inversion above `6 / log N`**
   (`oddDampedDyadicDefect_nonpos_of_six_div_log_le`,
   `oddDampedExtractionMinorant_nonpos_of_six_div_log_le`,
   `oddDampedDyadicDefect_neg_of_primePair_of_six_div_log_le`,
   `oddDampedExtractionMinorant_neg_of_primePair_of_six_div_log_le`):
   for every `N ≥ 4` and every `ε ∈ ℝ` with `6 / log N ≤ |ε|`, every prime pair `p + q = N` has
   `p q ≥ 2 N - 4 ≥ N`, forcing `cosh(t log p / 2) cosh(t log q / 2) ≥ (cosh 3 + 1) / 2 > 4`
   (`t = |ε|`), while every composite negative-Möbius pair already has amplification `≥ 16`.
   Hence `oddDampedDyadicDefect N ε ≤ 0` and `L_N(ε) ≤ 0` globally for `|ε| ≥ 6 / log N`, with
   strict negativity `L_N(ε) < 0` whenever `N` is a sum of two primes.

2. **Necessary vanishing logarithmic window**
   (`abs_lt_six_div_log_of_oddDampedDyadicDefect_pos`,
   `abs_lt_six_div_log_of_oddDampedExtractionMinorant_pos`):
   for every `N ≥ 4`, any certificate `0 < oddDampedDyadicDefect N ε` or `0 < L_N(ε)` forces
   `0 < |ε| < 6 / log N`.

3. **Central prime-pair bridge and unconditional almost-all logarithmic-scale positivity**
   (`quarter_log_sq_mul_centralPrimePairs_le_primePairWeight`,
   `exists_almost_all_oddDampedExtractionMinorant_ge_testWeight`,
   `exists_almost_all_oddDampedExtractionMinorant_ge_singularSeries`,
   `exists_almost_all_oddDampedDyadicDefect_pos_logScale`):
   for every `M ≥ 9`, `(1 / 4) (log M)² * (centralPrimePairs M).card ≤ G(M)`. Combining
   `primePairWeight_sub_oddDampedExtractionMinorant_logScale_le` with
   `exists_centralPrimePairs_count_exceptional_set` yields universal explicit constants
   `c₀ ∈ (0, 1]`, `κ₀ > 0`, and `C > 0` such that all even `4 ≤ M ≤ X` outside at most
   `C * X^(9999 / 10000)` exceptions satisfy `κ₀ * singularSeries M * M ≤ L_M(c₀ (log M)^(-3/2))`
   and `0 < oddDampedDyadicDefect M (c₀ (log M)^(-3/2))`.
-/

namespace GaloisForLFunctions.Goldbach.Damping

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Hyperbolic Threshold `cosh 3 > 7` and Pairwise Sign Collapse Above `6 / log N` -/

private lemma seven_lt_cosh_three : (7 : ℝ) < Real.cosh 3 := by
  have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 4 : ℝ)
    linarith only [h]
  have hpow : (5 / 4 : ℝ) ^ (12 : ℕ) ≤ Real.exp 3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) h14 12
    have hexp : Real.exp (1 / 4 : ℝ) ^ (12 : ℕ) = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rwa [hexp] at hp
  have h14_lt : (14 : ℝ) < (5 / 4 : ℝ) ^ (12 : ℕ) := by norm_num
  have hexp_pos : 0 < Real.exp (-3 : ℝ) := Real.exp_pos _
  rw [Real.cosh_eq]
  linarith only [hpow, h14_lt, hexp_pos]

private lemma cosh_le_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  have hm : MonotoneOn Real.cosh (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
      (fun t _ => (Real.hasDerivAt_cosh t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(Real.hasDerivAt_cosh t).deriv]
    exact Real.sinh_nonneg_iff.mpr (interior_subset ht)
  exact hm hu (hu.trans huv) huv

private lemma two_mul_cosh_mul_cosh (x y : ℝ) :
    2 * Real.cosh x * Real.cosh y = Real.cosh (x + y) + Real.cosh (x - y) := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

private lemma oddDampedDyadicDefect_neg_arg (N : ℕ) (ε : ℝ) :
    oddDampedDyadicDefect N (-ε) = oddDampedDyadicDefect N ε := by
  simp only [oddDampedDyadicDefect, mul_neg, oddDampedReflectionOverlap_neg]

private lemma oddDampedDyadicDefect_abs (N : ℕ) (ε : ℝ) :
    oddDampedDyadicDefect N |ε| = oddDampedDyadicDefect N ε := by
  rcases abs_choice ε with h | h <;> rw [h]
  exact oddDampedDyadicDefect_neg_arg N ε

private lemma oddDampedExtractionMinorant_abs (N : ℕ) (ε : ℝ) :
    oddDampedExtractionMinorant N |ε| = oddDampedExtractionMinorant N ε := by
  simp only [oddDampedExtractionMinorant, oddDampedDyadicDefect_abs, sq_abs]

private lemma composite_negativeMoebius_amplification_ge_sixteen {a b : ℕ}
    (hnot : ¬ (a.Prime ∧ b.Prime)) (ha : moebius a = -1) (hb : moebius b = -1) (t : ℝ) :
    (16 : ℝ) ≤ dampingDoublingMultiplier t a * dampingDoublingMultiplier t b := by
  have hcount (k : ℕ) (hm : moebius k = -1) :
      1 ≤ k.primeFactors.card ∧ (¬ k.Prime → 3 ≤ k.primeFactors.card) := by
    have hsq : Squarefree k := by
      by_contra hn
      have hz := moebius_eq_zero_of_not_squarefree hn
      rw [hm] at hz
      norm_num at hz
    have hs : (-1 : ℤ) ^ k.primeFactors.card = -1 := by
      rw [← RHTower.Sieve.moebius_eq_neg_one_pow_card_primeFactors hsq, hm]
    have hz : k.primeFactors.card ≠ 0 := by
      intro hc
      norm_num [hc] at hs
    have ht : k.primeFactors.card ≠ 2 := by
      intro hc
      norm_num [hc] at hs
    have ho : k.primeFactors.card = 1 → k.Prime := fun hc =>
      Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsq, isPrimePow_iff_card_primeFactors_eq_one.mpr hc⟩
    exact ⟨by omega, fun hn => by have := mt ho hn; omega⟩
  have hca := hcount a ha
  have hcb := hcount b hb
  have hdeg : 4 ≤ a.primeFactors.card + b.primeFactors.card := by
    by_cases hp : a.Prime
    · have := hcb.2 (fun hq => hnot ⟨hp, hq⟩)
      omega
    · have := hca.2 hp
      omega
  have hDa := primeFactorPower_le_dampingDoublingMultiplier t a
  have hDb := primeFactorPower_le_dampingDoublingMultiplier t b
  calc
    (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ (a.primeFactors.card + b.primeFactors.card) :=
        pow_le_pow_right₀ (by norm_num) hdeg
    _ = (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := pow_add _ _ _
    _ ≤ dampingDoublingMultiplier t a * dampingDoublingMultiplier t b :=
        mul_le_mul hDa hDb (by positivity)
          ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a.primeFactors.card).trans hDa)

private lemma primePair_dyadicDefect_neg_of_six_div_log_le {N a b : ℕ} (hN : 4 ≤ N)
    (hab_sum : a + b = N) (ha : a.Prime) (hb : b.Prime)
    {t : ℝ} (ht : 6 / Real.log (N : ℝ) ≤ t) :
    16 * (oddDampedSource t a * oddDampedSource t b) -
      oddDampedSource (2 * t) a * oddDampedSource (2 * t) b < 0 := by
  have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith only [hNr4]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith only [hNr4])
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by norm_num) hlogN_pos) ht
  have ht_log : 6 ≤ t * Real.log (N : ℝ) := (div_le_iff₀ hlogN_pos).mp ht
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha.two_le
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb.two_le
  have ha_pos : (0 : ℝ) < a := by linarith only [ha2]
  have hb_pos : (0 : ℝ) < b := by linarith only [hb2]
  have hsum_r : (a : ℝ) + (b : ℝ) = (N : ℝ) := by exact_mod_cast hab_sum
  have hprod_r : (N : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have hdiff : 0 ≤ ((a : ℝ) - 2) * ((b : ℝ) - 2) :=
      mul_nonneg (by linarith only [ha2]) (by linarith only [hb2])
    nlinarith only [hdiff, hsum_r, hNr4]
  have hlog_sum : Real.log (N : ℝ) ≤ Real.log (a : ℝ) + Real.log (b : ℝ) := by
    rw [← Real.log_mul ha_pos.ne' hb_pos.ne']
    exact Real.log_le_log hN_pos hprod_r
  have harg_ge : (3 : ℝ) ≤ t * Real.log (a : ℝ) / 2 + t * Real.log (b : ℝ) / 2 := by
    have hmul : t * Real.log (N : ℝ) ≤ t * (Real.log (a : ℝ) + Real.log (b : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_sum ht_pos.le
    linarith only [ht_log, hmul]
  have hcosh_sum : 7 < Real.cosh (t * Real.log (a : ℝ) / 2 + t * Real.log (b : ℝ) / 2) :=
    lt_of_lt_of_le seven_lt_cosh_three (cosh_le_cosh_of_nonneg (by norm_num) harg_ge)
  have hcosh_diff : 1 ≤ Real.cosh (t * Real.log (a : ℝ) / 2 - t * Real.log (b : ℝ) / 2) :=
    Real.one_le_cosh _
  have hD_prime : ∀ {p : ℕ}, p.Prime →
      dampingDoublingMultiplier t p = 2 * Real.cosh (t * Real.log (p : ℝ) / 2) := by
    intro p hp
    rw [dampingDoublingMultiplier, hp.primeFactors, prod_singleton]
  have hD_gt : 16 < dampingDoublingMultiplier t a * dampingDoublingMultiplier t b := by
    rw [hD_prime ha, hD_prime hb]
    have h2c := two_mul_cosh_mul_cosh (t * Real.log (a : ℝ) / 2) (t * Real.log (b : ℝ) / 2)
    linarith only [h2c, hcosh_sum, hcosh_diff]
  have hla_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith only [ha2])
  have hlb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith only [hb2])
  have hoa_pos : 0 < oddDampedSource t a := by
    have hle := primeLogWeight_mul_damping_le a ⟨t, ht_pos.le⟩
    rw [primeLogWeight, if_pos ha] at hle
    exact lt_of_lt_of_le (mul_pos ht_pos hla_pos) hle
  have hob_pos : 0 < oddDampedSource t b := by
    have hle := primeLogWeight_mul_damping_le b ⟨t, ht_pos.le⟩
    rw [primeLogWeight, if_pos hb] at hle
    exact lt_of_lt_of_le (mul_pos ht_pos hlb_pos) hle
  have hrew :
      16 * (oddDampedSource t a * oddDampedSource t b) -
          oddDampedSource (2 * t) a * oddDampedSource (2 * t) b =
        (16 - dampingDoublingMultiplier t a * dampingDoublingMultiplier t b) *
          (oddDampedSource t a * oddDampedSource t b) := by
    rw [oddDampedSource_two_mul, oddDampedSource_two_mul]
    ring
  rw [hrew]
  exact mul_neg_of_neg_of_pos (by linarith only [hD_gt]) (mul_pos hoa_pos hob_pos)

private lemma pair_dyadicDefect_nonpos_of_six_div_log_le {N a b : ℕ} (hN : 4 ≤ N)
    (hab_sum : a + b = N) {t : ℝ} (ht : 6 / Real.log (N : ℝ) ≤ t) :
    16 * (oddDampedSource t a * oddDampedSource t b) -
      oddDampedSource (2 * t) a * oddDampedSource (2 * t) b ≤ 0 := by
  have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith only [hNr4])
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos (by norm_num) hlogN_pos) ht
  by_cases hab : a.Prime ∧ b.Prime
  · exact (primePair_dyadicDefect_neg_of_six_div_log_le hN hab_sum hab.1 hab.2 ht).le
  · by_cases hmoeb : moebius a = -1 ∧ moebius b = -1
    · have hD := composite_negativeMoebius_amplification_ge_sixteen hab hmoeb.1 hmoeb.2 t
      have hsrc_nn : 0 ≤ oddDampedSource t a * oddDampedSource t b :=
        mul_nonneg (oddDampedSource_nonneg ⟨t, ht_pos.le⟩ a)
          (oddDampedSource_nonneg ⟨t, ht_pos.le⟩ b)
      have hrew :
          16 * (oddDampedSource t a * oddDampedSource t b) -
              oddDampedSource (2 * t) a * oddDampedSource (2 * t) b =
            (16 - dampingDoublingMultiplier t a * dampingDoublingMultiplier t b) *
              (oddDampedSource t a * oddDampedSource t b) := by
        rw [oddDampedSource_two_mul, oddDampedSource_two_mul]
        ring
      rw [hrew]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hD]) hsrc_nn
    · have hsrc0 : ∀ s : ℝ, oddDampedSource s a * oddDampedSource s b = 0 := by
        intro s
        by_cases hma : moebius a = -1
        · have hmb : moebius b ≠ -1 := fun h => hmoeb ⟨hma, h⟩
          rw [oddDampedSource_eq_negativeMoebius s b, if_neg hmb, mul_zero]
        · rw [oddDampedSource_eq_negativeMoebius s a, if_neg hma, zero_mul]
      rw [hsrc0 t, hsrc0 (2 * t)]
      norm_num

/-- **Global macroscopic sign collapse of `oddDampedDyadicDefect`:** for every `N ≥ 4` and every
`ε ∈ ℝ` with `6 / log N ≤ |ε|`, `16 O_N(ε) - O_N(2ε) ≤ 0`. -/
theorem oddDampedDyadicDefect_nonpos_of_six_div_log_le {N : ℕ} (hN : 4 ≤ N)
    {ε : ℝ} (hε : 6 / Real.log (N : ℝ) ≤ |ε|) :
    oddDampedDyadicDefect N ε ≤ 0 := by
  rw [← oddDampedDyadicDefect_abs]
  simp only [oddDampedDyadicDefect, oddDampedReflectionOverlap, additivePairWeight,
    mul_sum, ← sum_sub_distrib]
  exact sum_nonpos fun p hp =>
    pair_dyadicDefect_nonpos_of_six_div_log_le hN (mem_antidiagonal.mp hp) hε

/-- **Global macroscopic sign collapse of `oddDampedExtractionMinorant`:** for every `N ≥ 4` and
every `ε ∈ ℝ` with `6 / log N ≤ |ε|`, `L_N(ε) ≤ 0`. -/
theorem oddDampedExtractionMinorant_nonpos_of_six_div_log_le {N : ℕ} (hN : 4 ≤ N)
    {ε : ℝ} (hε : 6 / Real.log (N : ℝ) ≤ |ε|) :
    oddDampedExtractionMinorant N ε ≤ 0 := by
  unfold oddDampedExtractionMinorant
  exact div_nonpos_of_nonpos_of_nonneg
    (oddDampedDyadicDefect_nonpos_of_six_div_log_le hN hε) (by positivity)

/-- **Strict sign inversion on Goldbach targets above `6 / log N`:** whenever `N ≥ 4` admits a
prime representation `p + q = N`, `16 O_N(ε) - O_N(2ε) < 0` strictly for all `|ε| ≥ 6 / log N`. -/
theorem oddDampedDyadicDefect_neg_of_primePair_of_six_div_log_le {N : ℕ} (hN : 4 ≤ N)
    (hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    {ε : ℝ} (hε : 6 / Real.log (N : ℝ) ≤ |ε|) :
    oddDampedDyadicDefect N ε < 0 := by
  rcases hpq with ⟨p, q, hp, hq, hsum⟩
  rw [← oddDampedDyadicDefect_abs]
  simp only [oddDampedDyadicDefect, oddDampedReflectionOverlap, additivePairWeight,
    mul_sum, ← sum_sub_distrib]
  have hmem : (p, q) ∈ antidiagonal N := mem_antidiagonal.mpr hsum
  rw [← add_sum_erase _ _ hmem]
  have hhead := primePair_dyadicDefect_neg_of_six_div_log_le hN hsum hp hq hε
  have hrest :
      ∑ x ∈ (antidiagonal N).erase (p, q),
        (16 * (oddDampedSource |ε| x.1 * oddDampedSource |ε| x.2) -
          oddDampedSource (2 * |ε|) x.1 * oddDampedSource (2 * |ε|) x.2) ≤ 0 :=
    sum_nonpos fun x hx =>
      pair_dyadicDefect_nonpos_of_six_div_log_le hN (mem_antidiagonal.mp (mem_of_mem_erase hx)) hε
  linarith only [hhead, hrest]

/-- **Strict sign inversion of `oddDampedExtractionMinorant` on Goldbach targets above
`6 / log N`.** -/
theorem oddDampedExtractionMinorant_neg_of_primePair_of_six_div_log_le {N : ℕ} (hN : 4 ≤ N)
    (hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    {ε : ℝ} (hε : 6 / Real.log (N : ℝ) ≤ |ε|) :
    oddDampedExtractionMinorant N ε < 0 := by
  have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith only [hNr4])
  have hε_ne : ε ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hε
    linarith only [hε, div_pos (by norm_num : (0 : ℝ) < 6) hlogN_pos]
  unfold oddDampedExtractionMinorant
  exact div_neg_of_neg_of_pos
    (oddDampedDyadicDefect_neg_of_primePair_of_six_div_log_le hN hpq hε)
    (mul_pos (by norm_num) (sq_pos_of_ne_zero hε_ne))

/-- **Necessary vanishing logarithmic window for positive two-scale defect:** for every `N ≥ 4`,
`0 < oddDampedDyadicDefect N ε` forces `0 < |ε| < 6 / log N`. -/
theorem abs_lt_six_div_log_of_oddDampedDyadicDefect_pos {N : ℕ} (hN : 4 ≤ N) {ε : ℝ}
    (hpos : 0 < oddDampedDyadicDefect N ε) :
    0 < |ε| ∧ |ε| < 6 / Real.log (N : ℝ) := by
  refine ⟨abs_pos.mpr ?_, ?_⟩
  · rintro rfl
    simp [oddDampedDyadicDefect, oddDampedReflectionOverlap, additivePairWeight,
      oddDampedSource_zero] at hpos
  · by_contra hge
    exact not_le_of_gt hpos
      (oddDampedDyadicDefect_nonpos_of_six_div_log_le hN (le_of_not_gt hge))

/-- **Necessary vanishing logarithmic window for positive two-scale minorant:** for every `N ≥ 4`,
`0 < oddDampedExtractionMinorant N ε` forces `0 < |ε| < 6 / log N`. -/
theorem abs_lt_six_div_log_of_oddDampedExtractionMinorant_pos {N : ℕ} (hN : 4 ≤ N) {ε : ℝ}
    (hpos : 0 < oddDampedExtractionMinorant N ε) :
    0 < |ε| ∧ |ε| < 6 / Real.log (N : ℝ) := by
  refine ⟨abs_pos.mpr ?_, ?_⟩
  · rintro rfl
    simp [oddDampedExtractionMinorant] at hpos
  · by_contra hge
    exact not_le_of_gt hpos
      (oddDampedExtractionMinorant_nonpos_of_six_div_log_le hN (le_of_not_gt hge))

/-! ## §2. Central Prime-Pair Lower Bound and Unconditional Almost-All Logarithmic-Scale Positivity -/

/-- Every ordered prime pair in `[M / 3, 2 M / 3]²` (`M ≥ 9`) satisfies `p² ≥ M` and `q² ≥ M`, so
`(log p)(log q) ≥ (1 / 4) (log M)²` and summing bounds `primePairWeight M` below by
`(1 / 4) (log M)² * (centralPrimePairs M).card`. -/
theorem quarter_log_sq_mul_centralPrimePairs_le_primePairWeight {M : ℕ} (hM : 9 ≤ M) :
    (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 * ((LiLiu.centralPrimePairs M).card : ℝ) ≤
      primePairWeight M := by
  have hMr9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hMr_pos : (0 : ℝ) < M := by linarith only [hMr9]
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith only [hMr9])
  have hhalf_log : ∀ {k : ℕ}, LiLiu.inWindow M k →
      (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log (k : ℝ) := by
    intro k hk
    have hk_div : (1 / 3 : ℝ) ≤ (k : ℝ) / (M : ℝ) := hk.1
    have hk_ge : (M : ℝ) / 3 ≤ (k : ℝ) := by
      have h := (le_div_iff₀ hMr_pos).mp hk_div
      linarith only [h]
    have hk_pos : (0 : ℝ) < k := by linarith only [hk_ge, hMr_pos]
    have hM_le_sq : (M : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith only [hMr9, hk_ge]
    have hlog_sq := Real.log_le_log hMr_pos hM_le_sq
    rw [sq, Real.log_mul hk_pos.ne' hk_pos.ne'] at hlog_sq
    linarith only [hlog_sq]
  have hpair_ge : ∀ p ∈ LiLiu.centralPrimePairs M,
      (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 ≤ primeLogWeight p.1 * primeLogWeight p.2 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨_, hp1, hp2, hw1, hw2⟩
    rw [primeLogWeight, if_pos hp1, primeLogWeight, if_pos hp2]
    have hl1 := hhalf_log hw1
    have hl2 := hhalf_log hw2
    have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (M : ℝ) := mul_nonneg (by norm_num) hlogM_nn
    calc
      (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2
        = ((1 / 2 : ℝ) * Real.log (M : ℝ)) * ((1 / 2 : ℝ) * Real.log (M : ℝ)) := by ring
      _ ≤ Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) :=
          mul_le_mul hl1 hl2 hhalf_nn (hhalf_nn.trans hl1)
  unfold primePairWeight additivePairWeight
  rw [← sum_filter_add_sum_filter_not (antidiagonal M)
    (fun p : ℕ × ℕ => p.1.Prime ∧ p.2.Prime ∧ LiLiu.inWindow M p.1 ∧ LiLiu.inWindow M p.2)]
  have hrest_nn :
      0 ≤ ∑ p ∈ (antidiagonal M).filter
          (fun p : ℕ × ℕ => ¬ (p.1.Prime ∧ p.2.Prime ∧ LiLiu.inWindow M p.1 ∧ LiLiu.inWindow M p.2)),
          primeLogWeight p.1 * primeLogWeight p.2 :=
    sum_nonneg fun p _ => mul_nonneg (primeLogWeight_nonneg p.1) (primeLogWeight_nonneg p.2)
  have hcent :
      (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 * ((LiLiu.centralPrimePairs M).card : ℝ) ≤
        ∑ p ∈ LiLiu.centralPrimePairs M, primeLogWeight p.1 * primeLogWeight p.2 := by
    calc
      (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 * ((LiLiu.centralPrimePairs M).card : ℝ)
        = ∑ _p ∈ LiLiu.centralPrimePairs M, ((1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ LiLiu.centralPrimePairs M, primeLogWeight p.1 * primeLogWeight p.2 :=
          sum_le_sum hpair_ge
  change (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 * ((LiLiu.centralPrimePairs M).card : ℝ) ≤
    (∑ p ∈ LiLiu.centralPrimePairs M, primeLogWeight p.1 * primeLogWeight p.2) + _
  linarith only [hcent, hrest_nn]

/-- **Unconditional almost-all positive two-scale minorant bound parameterized by `TestWeight`:**
for every `φ : LiLiu.TestWeight`, at `c_φ = min 1 (φ.mass * C₂ / 272) ∈ (0, 1]`, all even
`4 ≤ M ≤ X` outside at most `C * X^(9999 / 10000)` exceptions satisfy
`(φ.mass / 32) * singularSeries M * M ≤ L_M(c_φ * (log M)^(-3/2))`. -/
theorem exists_almost_all_oddDampedExtractionMinorant_ge_testWeight (φ : LiLiu.TestWeight) :
    let c := min (1 : ℝ) (φ.mass * BezoutValuationIncidence.twinPrimeConstant / 272)
    0 < c ∧ c ≤ 1 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Icc 4 X).filter (fun M : ℕ =>
            Even M ∧ ¬ (φ.mass / 32 * LiLiu.singularSeries M * (M : ℝ) ≤
              oddDampedExtractionMinorant M
                (c * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)))))).card : ℝ) ≤
          C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  set c : ℝ := min (1 : ℝ) (φ.mass * BezoutValuationIncidence.twinPrimeConstant / 272)
  have hc_pos : 0 < c :=
    lt_min zero_lt_one
      (div_pos (mul_pos φ.mass_pos BezoutValuationIncidence.twinPrimeConstant_pos) (by norm_num))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_bound : c ≤ φ.mass * BezoutValuationIncidence.twinPrimeConstant / 272 :=
    min_le_right _ _
  have hc4_le_c : c ^ 4 ≤ c := by
    have hfac : 0 ≤ c * (1 - c) * (1 + c + c ^ 2) :=
      mul_nonneg (mul_nonneg hc_pos.le (by linarith only [hc_le1])) (by positivity)
    have hid : c - c ^ 4 = c * (1 - c) * (1 + c + c ^ 2) := by ring
    linarith only [hfac, hid]
  obtain ⟨C', hC'_pos, hcnt⟩ := OddCharacters.exists_centralPrimePairs_count_exceptional_set φ
  refine ⟨hc_pos, hc_le1, C' + 5, by linarith only [hC'_pos], fun X hX1 => ?_⟩
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  let E_L := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ ¬ (φ.mass / 32 * LiLiu.singularSeries M * (M : ℝ) ≤
      oddDampedExtractionMinorant M (c * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)))))
  let E_cnt := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ ¬ (φ.mass / 4 * LiLiu.singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2 ≤
      ((LiLiu.centralPrimePairs M).card : ℝ)))
  have hsub : E_L ⊆ E_cnt ∪ Icc 4 8 := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMIcc, hMeven, hnot_L⟩
    have h4M : 4 ≤ M := (mem_Icc.mp hMIcc).1
    by_cases hM8 : M ≤ 8
    · exact mem_union_right _ (mem_Icc.mpr ⟨h4M, hM8⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hMIcc, hMeven, ?_⟩
      intro hcnt_M
      have h9M : 9 ≤ M := by omega
      have hlogM_pos : 0 < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      have hG_ge_card := quarter_log_sq_mul_centralPrimePairs_le_primePairWeight h9M
      have hG_ge :
          φ.mass / 16 * LiLiu.singularSeries M * (M : ℝ) ≤ primePairWeight M := by
        have hmul := mul_le_mul_of_nonneg_left hcnt_M
          (by positivity : 0 ≤ (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2)
        have hcancel :
            (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 *
                (φ.mass / 4 * LiLiu.singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2) =
              φ.mass / 16 * LiLiu.singularSeries M * (M : ℝ) := by
          calc
            (1 / 4 : ℝ) * Real.log (M : ℝ) ^ 2 *
                (φ.mass / 4 * LiLiu.singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2)
              = (Real.log (M : ℝ) ^ 2 / Real.log (M : ℝ) ^ 2) *
                  (φ.mass / 16 * LiLiu.singularSeries M * (M : ℝ)) := by ring
            _ = φ.mass / 16 * LiLiu.singularSeries M * (M : ℝ) := by
                rw [div_self (pow_ne_zero 2 hlogM_pos.ne'), one_mul]
        rw [hcancel] at hmul
        exact hmul.trans hG_ge_card
      have hextr := (primePairWeight_sub_oddDampedExtractionMinorant_logScale_le
        (by omega : 3 ≤ M) hc_pos hc_le1).2
      have hss_ge := LiLiu.two_mul_twinPrimeConstant_le M
      have h17c4 :
          17 * c ^ 4 * (M : ℝ) ≤ φ.mass / 32 * LiLiu.singularSeries M * (M : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)
        have hc4_bound : 17 * c ^ 4 ≤ φ.mass / 32 * (2 * BezoutValuationIncidence.twinPrimeConstant) := by
          linarith only [hc4_le_c, hc_le_bound]
        exact hc4_bound.trans
          (mul_le_mul_of_nonneg_left hss_ge (div_nonneg φ.mass_pos.le (by norm_num)))
      apply hnot_L
      linarith only [hG_ge, hextr, h17c4]
  have hcard_Icc : (Icc 4 8).card ≤ 5 := by
    rw [Nat.card_Icc]
  have hcard_nat : E_L.card ≤ E_cnt.card + 5 :=
    ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hcard_Icc _)
  have hcard_real : (E_L.card : ℝ) ≤ (E_cnt.card : ℝ) + 5 := by exact_mod_cast hcard_nat
  have h1_rpow : (1 : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) := Real.one_le_rpow hXr1 (by norm_num)
  calc
    (E_L.card : ℝ)
      ≤ C' * (X : ℝ) ^ (9999 / 10000 : ℝ) + 5 * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
        hcard_real.trans (add_le_add (hcnt X hX1) (by linarith only [h1_rpow]))
    _ = (C' + 5) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by ring

/-- **Unconditional almost-all Hardy–Littlewood lower bound for `oddDampedExtractionMinorant`:**
there exist universal constants `c₀ ∈ (0, 1]`, `κ₀ > 0`, and `C > 0` such that for all `X ≥ 1`,
all even `4 ≤ M ≤ X` outside at most `C * X^(9999 / 10000)` exceptions satisfy
`κ₀ * singularSeries M * M ≤ L_M(c₀ * (log M)^(-3/2))`. -/
theorem exists_almost_all_oddDampedExtractionMinorant_ge_singularSeries :
    ∃ c₀ κ₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ ¬ (κ₀ * LiLiu.singularSeries M * (M : ℝ) ≤
            oddDampedExtractionMinorant M
              (c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)))))).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  rcases exists_almost_all_oddDampedExtractionMinorant_ge_testWeight LiLiu.centralBump with
    ⟨hc0, hc1, C, hC, hbound⟩
  exact ⟨_, LiLiu.centralBump.mass / 32, C, hc0, hc1,
    div_pos LiLiu.centralBump.mass_pos (by norm_num), hC, hbound⟩

/-- **Unconditional almost-all positive two-scale odd-sector defect at explicit logarithmic scale:**
there exist universal constants `c₀ ∈ (0, 1]` and `C > 0` such that for all `X ≥ 1`, all even
`4 ≤ M ≤ X` outside at most `C * X^(9999 / 10000)` exceptions satisfy
`0 < oddDampedDyadicDefect M (c₀ * (log M)^(-3/2))` (with `c₀ * (log M)^(-3/2) < 6 / log M`). -/
theorem exists_almost_all_oddDampedDyadicDefect_pos_logScale :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ ¬ (0 < oddDampedDyadicDefect M
            (c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ))) ∧
            c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)) < 6 / Real.log (M : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨c₀, κ₀, C, hc0, hc1, hκ0, hC, hbound⟩ :=
    exists_almost_all_oddDampedExtractionMinorant_ge_singularSeries
  refine ⟨c₀, C, hc0, hc1, hC, fun X hX1 => ?_⟩
  let E_def := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ ¬ (0 < oddDampedDyadicDefect M (c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ))) ∧
      c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)) < 6 / Real.log (M : ℝ)))
  let E_min := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ ¬ (κ₀ * LiLiu.singularSeries M * (M : ℝ) ≤
      oddDampedExtractionMinorant M (c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ)))))
  have hsub : E_def ⊆ E_min := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMIcc, hMeven, hnot_def⟩
    refine mem_filter.mpr ⟨hMIcc, hMeven, ?_⟩
    intro hL_ge
    have h4M : 4 ≤ M := (mem_Icc.mp hMIcc).1
    have hMr_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hlogM_pos : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    set εM : ℝ := c₀ * Real.log (M : ℝ) ^ (-(3 / 2 : ℝ))
    have hεM_pos : 0 < εM := mul_pos hc0 (Real.rpow_pos_of_pos hlogM_pos _)
    have hL_pos : 0 < oddDampedExtractionMinorant M εM := by
      have hss_pos := LiLiu.singularSeries_pos M
      exact lt_of_lt_of_le (mul_pos (mul_pos hκ0 hss_pos) hMr_pos) hL_ge
    have hdef_pos : 0 < oddDampedDyadicDefect M εM := by
      unfold oddDampedExtractionMinorant at hL_pos
      have hm := mul_pos hL_pos (by positivity : 0 < 12 * εM ^ 2)
      rwa [div_mul_cancel₀ _ (by positivity : (12 * εM ^ 2 : ℝ) ≠ 0)] at hm
    have hwin := (abs_lt_six_div_log_of_oddDampedDyadicDefect_pos h4M hdef_pos).2
    rw [abs_of_pos hεM_pos] at hwin
    exact hnot_def ⟨hdef_pos, hwin⟩
  exact (show (E_def.card : ℝ) ≤ (E_min.card : ℝ) by exact_mod_cast card_le_card hsub).trans
    (hbound X hX1)

end

end GaloisForLFunctions.Goldbach.Damping

#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedDyadicDefect_nonpos_of_six_div_log_le
#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedExtractionMinorant_nonpos_of_six_div_log_le
#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedDyadicDefect_neg_of_primePair_of_six_div_log_le
#print axioms GaloisForLFunctions.Goldbach.Damping.oddDampedExtractionMinorant_neg_of_primePair_of_six_div_log_le
#print axioms GaloisForLFunctions.Goldbach.Damping.abs_lt_six_div_log_of_oddDampedDyadicDefect_pos
#print axioms GaloisForLFunctions.Goldbach.Damping.abs_lt_six_div_log_of_oddDampedExtractionMinorant_pos
#print axioms GaloisForLFunctions.Goldbach.Damping.quarter_log_sq_mul_centralPrimePairs_le_primePairWeight
#print axioms GaloisForLFunctions.Goldbach.Damping.exists_almost_all_oddDampedExtractionMinorant_ge_testWeight
#print axioms GaloisForLFunctions.Goldbach.Damping.exists_almost_all_oddDampedExtractionMinorant_ge_singularSeries
#print axioms GaloisForLFunctions.Goldbach.Damping.exists_almost_all_oddDampedDyadicDefect_pos_logScale
