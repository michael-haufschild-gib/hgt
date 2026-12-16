import GaloisForLFunctions.goldbach.CircleMethod.FourPrimeAdditiveEnergyAndEighthMomentBarriers

/-!
# Exact Off-Zero-Slice Eighth-Moment Energy-Variance Duality, Chebyshev Zero-Exception Criterion, and Two-Bin Band Concentration Floor

`FourPrimeAdditiveEnergyAndEighthMomentBarriers` proved that in the phase-retained dual eighth
moment `∑_{K < R'} ‖ℳ(2 K)‖⁴ = (1 / (R')³) ∑_{s < R'} ‖(f * f)(s)‖²`, the `s = 0` conjugation
slice satisfies `(1 / (R')³) ‖(f * f)(0)‖² ≤ (B⁴ / R') (∑ (log p)²)²`. Because this `s = 0` bound
decays as `O(1 / R')` when the circle-method grid `R = 2 R'` is refined (`R' → ∞`), a natural
conjecture is that refining `R' ≫ N` could dilute the full eighth moment below `Δ⁴`.

This module refutes grid-refinement dilution and identifies the exact statistical meaning of the
`R' - 1` off-zero convolution slices `1 ≤ s < R'`:

1. **Exact `s = 0` mean-square identity & off-zero-slice variance duality
   (`zero_slice_eighth_moment_eq_mean_sq`,
   `offZero_eighth_moment_eq_minorArc_energy_variance`):**
   For any negation-symmetric minor-arc set `Q` (`∀ r < R', Q ((R' - r) % R') ↔ Q r`), the `s = 0`
   conjugation slice equals the uniform-spread baseline `(1 / R') (∑_{K < R'} ‖ℳ_Q(2 K)‖²)²`, and
   the off-zero convolution sum `(1 / (R')³) ∑_{1 ≤ s < R'} ‖(f * f)(s)‖²` equals the **exact
   frequency variance** `∑_{K < R'} (‖ℳ_Q(2 K)‖² - E_mean)²` of minor-arc squared error across even
   targets `2 K`.

2. **Chebyshev variance exceptional-set bound & zero-exception single-target criterion
   (`card_minorArc_exceptions_mul_sq_le_offZero_eighth_moment`,
   `norm_minorArcFourier_lt_of_offZero_eighth_moment_lt`):**
   Whenever `E_mean < Δ²`, the number of even targets `K < R'` with `‖ℳ_Q(2 K)‖ ≥ Δ` is bounded by
   `((1 / (R')³) ∑_{1 ≤ s < R'} ‖(f * f)(s)‖²) / (Δ² - E_mean)²`; strict inequality `< (Δ² - E_mean)²`
   forces `‖ℳ_Q(2 K)‖ < Δ` at **every** target `K < R'`.

3. **Out-of-band major-arc anti-matching & two-bin concentration floor
   (`dyadicGoldbachWeight_eq_zero_of_four_mul_lt`,
   `minorArcFourier_even_eq_neg_majorArc_of_gt`,
   `total_eighth_moment_ge_inBand_sq_div`,
   `two_bin_offZero_eighth_moment_ge`):**
   Every out-of-band frequency `2 N < K < R'` has `G_N(2 K) = 0` and `ℳ_{¬ P}(2 K) = -𝒜_P(2 K)`.
   Partitioning `range R'` into `[0, 2 N + 1)` and `[2 N + 1, R')` proves the `R'`-independent total
   eighth-moment floor `E_in² / (2 N + 1) ≤ ∑_{K < R'} ‖ℳ_Q(2 K)‖⁴` and the quantitative two-bin
   migration bound
   `((R' - (2 N + 1)) E_in - (2 N + 1) E_out)² / ((2 N + 1) (R' - (2 N + 1)) R')
     ≤ (1 / (R')³) ∑_{1 ≤ s < R'} ‖(f * f)(s)‖²`,
   showing that refining `R' → ∞` merely transfers the `s = 0` slice mass into the off-zero slices.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Half-Grid Even-Target Minor-Arc Transform and Parseval Mean Energy -/

/-- Half-grid even-target minor-arc Fourier transform on `ℤ / R' ℤ` (`R = 2 R'`), matching the
folded full-grid transform of `minorArcFourier_even_eq_halfGrid`. -/
def halfGridMinorArcFourier (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (K : ℕ) : ℂ :=
  (1 / (R' : ℂ)) *
    ∑ r ∈ (range R').filter Q,
      dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ)))

/-- Half-grid minor-arc squared-sum vector `f(r) = 1_{Q r} S_{2 R', N}(r)²`. -/
def halfGridMinorArcSqVec (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] (r : ℕ) : ℂ :=
  if Q r then dyadicPrimeGridSum (2 * R') N r ^ 2 else 0

/-- Mean minor-arc energy `(1 / R') ∑_{K < R'} ‖halfGridMinorArcFourier R' N Q K‖²` across even
targets `2 K` (`K < R'`). -/
def halfGridMinorArcMeanEnergy (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : ℝ :=
  (1 / (R' : ℝ)) * ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2

private lemma halfGridMinorArcFourier_eq_sum_vec (R' N : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (K : ℕ) :
    halfGridMinorArcFourier R' N Q K =
      (1 / (R' : ℂ)) *
        ∑ r ∈ range R',
          halfGridMinorArcSqVec R' N Q r * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) := by
  unfold halfGridMinorArcFourier halfGridMinorArcSqVec
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

/-- **Half-grid minor-arc Parseval identity:**
`∑_{K < R'} ‖halfGridMinorArcFourier R' N Q K‖² = (1 / R') ∑_{r < R', Q r} ‖S_{2 R', N}(r)‖⁴`. -/
theorem sum_norm_sq_halfGridMinorArcFourier {R' : ℕ} (hR' : 0 < R') (N : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2 =
      (1 / (R' : ℝ)) *
        ∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 := by
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  let f := halfGridMinorArcSqVec R' N Q
  let c : ℕ → ℂ := fun r => (starRingEnd ℂ) (f r) / (R' : ℂ)
  have hterm : ∀ K : ℕ,
      ‖halfGridMinorArcFourier R' N Q K‖ ^ 2 =
        Complex.normSq (∑ r ∈ range R', c r * ex ((r : ℝ) * (K : ℝ) / (R' : ℝ))) := by
    intro K
    rw [halfGridMinorArcFourier_eq_sum_vec, ← RingHomIsometric.norm_map (starRingEnd ℂ),
      Complex.normSq_eq_norm_sq]
    congr 2
    rw [map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, conj_ex]
    dsimp only [c, f]
    have hex_eq : ex (- -((K : ℝ) * (r : ℝ) / (R' : ℝ))) = ex ((r : ℝ) * (K : ℝ) / (R' : ℝ)) := by
      congr 1; ring
    rw [hex_eq]
    ring
  rw [Finset.sum_congr rfl fun K _ => hterm K, sum_normSq_eq hR' le_rfl c]
  have hc_norm : ∀ r ∈ range R',
      Complex.normSq (c r) =
        (if Q r then ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 else 0) / ((R' : ℝ) ^ 2) := by
    intro r _
    dsimp only [c, f, halfGridMinorArcSqVec]
    rw [Complex.normSq_eq_norm_sq, norm_div, RingHomIsometric.norm_map, Complex.norm_natCast,
      div_pow]
    congr 1
    split_ifs
    · rw [norm_pow, ← pow_mul]
    · simp
  rw [Finset.sum_congr rfl hc_norm, ← Finset.sum_div, ← Finset.sum_filter]
  field_simp [hR'r.ne']

/-! ## §2. Exact `s = 0` Mean-Square Identity & Off-Zero-Slice Energy-Variance Duality -/

private lemma partner_sq_eq_conj_aux {R' N r : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N) (hr : r < R') :
    dyadicPrimeGridSum (2 * R') N ((R' - r) % R') ^ 2 =
      (starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r ^ 2) := by
  have hR'r : (R' : ℝ) ≠ 0 := by exact_mod_cast hR'.ne'
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [Nat.sub_zero, Nat.mod_self]
    have hreal0 :
        dyadicPrimeGridSum (2 * R') N 0 =
          (((∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p) : ℝ) : ℂ) := by
      unfold dyadicPrimeGridSum
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [ex_zero]
    rw [hreal0, map_pow, Complex.conj_ofReal]
  · have hmod : (R' - r) % R' = R' - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hhalf_neg : ex (1 / 2 : ℝ) = -1 := by
      have hsum := sum_ex_mul_div (R := 2) (by norm_num) (d := 1) (by norm_num)
      rw [if_neg one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      have h0 : ex (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 1 := by
        have : (((1 : ℤ) : ℝ) * (0 : ℕ) / (2 : ℕ)) = 0 := by norm_num
        rw [this, ex_zero]
      have h1 : ex (((1 : ℤ) : ℝ) * (1 : ℕ) / (2 : ℕ)) = ex (1 / 2 : ℝ) := by
        congr 1; norm_num
      rw [h0, h1] at hsum
      linear_combination hsum
    have hpartner :
        dyadicPrimeGridSum (2 * R') N (R' - r) =
          -(starRingEnd ℂ) (dyadicPrimeGridSum (2 * R') N r) := by
      unfold dyadicPrimeGridSum
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [map_mul, Complex.conj_ofReal, conj_ex]
      obtain ⟨hpIoc, hprime⟩ := mem_filter.mp hp
      have hp_gt2 : 2 < p := lt_of_le_of_lt hN (mem_Ioc.mp hpIoc).1
      have hodd : ¬ (2 ∣ p) := by
        intro h2; rcases (Nat.dvd_prime hprime).mp h2 with h1 | hEq <;> omega
      have hm_eq : p = 2 * (p / 2) + 1 := by
        have hmod2 : p % 2 = 1 := by by_contra hne; exact hodd ⟨p / 2, by omega⟩
        omega
      have hex_p :
          ex ((p : ℝ) * ((R' - r : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ)) =
            -ex (-((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ))) := by
        have harg :
            (p : ℝ) * ((R' - r : ℕ) : ℝ) / ((2 * R' : ℕ) : ℝ) =
              (-((p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ)) + (1 / 2 : ℝ)) +
                (((p / 2 : ℕ) : ℤ) : ℝ) := by
          rw [Nat.cast_sub hr.le]
          have h1 : (p : ℝ) * ((R' : ℝ) - (r : ℝ)) / ((2 * R' : ℕ) : ℝ) =
              (p : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) -
                (p : ℝ) * (r : ℝ) / ((2 * R' : ℕ) : ℝ) := by ring
          rw [h1]
          have hhalf : (p : ℝ) * (R' : ℝ) / ((2 * R' : ℕ) : ℝ) = (p : ℝ) / 2 := by
            push_cast; field_simp [hR'r]
          rw [hhalf]
          have hp_cast : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by
            conv_lhs => rw [hm_eq]
            push_cast; ring
          have hz_cast : (((p / 2 : ℕ) : ℤ) : ℝ) = ((p / 2 : ℕ) : ℝ) := by norm_cast
          have h2R_cast : ((2 * R' : ℕ) : ℝ) = 2 * (R' : ℝ) := by push_cast; ring
          rw [hp_cast, hz_cast, h2R_cast]
          field_simp [hR'r]
          ring
        rw [harg, ex_add_int, ex_add, hhalf_neg, mul_neg_one]
      rw [hex_p]
      ring
    rw [hpartner, neg_sq, map_pow]

/-- **Exact `s = 0` conjugation-slice mean-square identity:**
for every `R' > 0`, `N ≥ 2`, and negation-symmetric minor-arc predicate `Q`, the `s = 0` cyclic
convolution slice `(1 / (R')³) ‖(f * f)(0)‖²` equals `(1 / R') (∑_{K < R'} ‖ℳ_Q(2 K)‖²)²`. -/
theorem zero_slice_eighth_moment_eq_mean_sq {R' N : ℕ} (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r) :
    let f := halfGridMinorArcSqVec R' N Q
    (1 / ((R' : ℝ) ^ 3)) *
        ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = 0),
          f ab.1 * f ab.2‖ ^ 2 =
      (1 / (R' : ℝ)) * (∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 := by
  intro f
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  have hzero_slice :
      ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = 0) =
        (range R').map ⟨fun r => (r, (R' - r) % R'), fun a b h => (Prod.mk.inj h).1⟩ := by
    ext ab
    simp only [mem_filter, mem_product, mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨ha, hb⟩, hmod0⟩
      refine ⟨ab.1, ha, Prod.ext rfl ?_⟩
      rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
      · rw [h0, zero_add, Nat.mod_eq_of_lt hb] at hmod0
        rw [h0, hmod0, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : R' - ab.1 < R')]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod0
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨hr, Nat.mod_lt _ hR'⟩, ?_⟩
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp
      · rw [Nat.mod_eq_of_lt (by omega : R' - r < R'), Nat.add_sub_of_le hr.le, Nat.mod_self]
  rw [hzero_slice, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm_eq : ∀ r ∈ range R',
      f r * f ((R' - r) % R') =
        if Q r then (((‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 : ℝ)) : ℂ) else 0 := by
    intro r hr
    have hr_lt : r < R' := mem_range.mp hr
    dsimp only [f, halfGridMinorArcSqVec]
    by_cases hQr : Q r
    · have hQp : Q ((R' - r) % R') := (hQsym r hr_lt).mpr hQr
      rw [if_pos hQr, if_pos hQp, if_pos hQr, partner_sq_eq_conj_aux hR' hN hr_lt,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]
    · rw [if_neg hQr, if_neg hQr, zero_mul]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter]
  have hcast_sum :
      (∑ r ∈ (range R').filter Q, (((‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4 : ℝ)) : ℂ)) =
        (((∑ r ∈ (range R').filter Q, ‖dyadicPrimeGridSum (2 * R') N r‖ ^ 4) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
    sum_norm_sq_halfGridMinorArcFourier hR' N Q]
  field_simp [hR'r.ne']

/-- **Exact off-zero-slice eighth-moment variance duality:**
for every `R' > 0`, `N ≥ 2`, and negation-symmetric minor-arc predicate `Q`, the sum of the `R' - 1`
off-zero cyclic convolution slices `1 ≤ s < R'` equals the exact frequency variance of the minor-arc
squared error across even targets `2 K` (`K < R'`). -/
theorem offZero_eighth_moment_eq_minorArc_energy_variance {R' N : ℕ} (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r) :
    let f := halfGridMinorArcSqVec R' N Q
    (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ Finset.Ico 1 R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            f ab.1 * f ab.2‖ ^ 2 =
      ∑ K ∈ range R',
        (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 := by
  intro f
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'
  have hdual :
      ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 =
        (1 / ((R' : ℝ) ^ 3)) *
          ∑ s ∈ range R',
            ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
              f ab.1 * f ab.2‖ ^ 2 := by
    simp_rw [halfGridMinorArcFourier_eq_sum_vec]
    exact sum_norm_pow_four_halfGrid_fourier_eq hR' f
  have hsplit_s :
      range R' = insert 0 (Finset.Ico 1 R') := by
    ext s
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have h0_notMem : 0 ∉ Finset.Ico 1 R' := by simp
  rw [hsplit_s, Finset.sum_insert h0_notMem, mul_add] at hdual
  have hzero := zero_slice_eighth_moment_eq_mean_sq hR' hN Q hQsym
  -- Expand the empirical variance `∑_{K < R'} (x_K - x̄)² = ∑ x_K² - (1 / R') (∑ x_K)²`.
  let μ : ℝ := halfGridMinorArcMeanEnergy R' N Q
  have hvar :
      ∑ K ∈ range R', (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - μ) ^ 2 =
        (∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4) -
          (1 / (R' : ℝ)) * (∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 := by
    have hpt : ∀ K : ℕ,
        (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - μ) ^ 2 =
          (‖halfGridMinorArcFourier R' N Q K‖ ^ 4 -
            2 * μ * ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      card_range, nsmul_eq_mul]
    dsimp only [μ, halfGridMinorArcMeanEnergy]
    field_simp [hR'r.ne']
    ring
  rw [hvar]
  dsimp only [f] at hdual hzero ⊢
  linarith only [hdual, hzero]

/-! ## §3. Chebyshev Variance Exceptional-Set Bound & Single-Target Zero-Exception Criterion -/

/-- **Chebyshev variance exceptional-set bound from off-zero eighth-moment slices:**
whenever `halfGridMinorArcMeanEnergy R' N Q < Δ²` (`Δ ≥ 0`), the number of even targets `K < R'`
exceeding minor-arc threshold `Δ` is bounded via the off-zero convolution slices `1 ≤ s < R'`. -/
theorem card_minorArc_exceptions_mul_sq_le_offZero_eighth_moment {R' N : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hmean : halfGridMinorArcMeanEnergy R' N Q < Δ ^ 2) :
    let f := halfGridMinorArcSqVec R' N Q
    (((range R').filter (fun K => Δ ≤ ‖halfGridMinorArcFourier R' N Q K‖)).card : ℝ) *
        (Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 ≤
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ Finset.Ico 1 R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            f ab.1 * f ab.2‖ ^ 2 := by
  intro f
  rw [offZero_eighth_moment_eq_minorArc_energy_variance hR' hN Q hQsym]
  set E := (range R').filter (fun K => Δ ≤ ‖halfGridMinorArcFourier R' N Q K‖)
  calc
    (E.card : ℝ) * (Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2
        = ∑ _K ∈ E, (Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ K ∈ E, (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hge : Δ ≤ ‖halfGridMinorArcFourier R' N Q K‖ := (mem_filter.mp hK).2
          have hsq : Δ ^ 2 ≤ ‖halfGridMinorArcFourier R' N Q K‖ ^ 2 :=
            pow_le_pow_left₀ hΔ hge 2
          have hpos : 0 ≤ Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q := by linarith only [hmean]
          exact pow_le_pow_left₀ hpos (by linarith only [hsq]) 2
    _ ≤ ∑ K ∈ range R',
          (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- **Pointwise single-target minor-arc dominance criterion:**
if `halfGridMinorArcMeanEnergy R' N Q < Δ²` and the off-zero eighth-moment variance sum is strictly
below `(Δ² - E_mean)²`, then `‖halfGridMinorArcFourier R' N Q K‖ < Δ` for **every** `K < R'`. -/
theorem norm_minorArcFourier_lt_of_offZero_eighth_moment_lt {R' N : ℕ}
    (hR' : 0 < R') (hN : 2 ≤ N)
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hmean : halfGridMinorArcMeanEnergy R' N Q < Δ ^ 2)
    (hlt :
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ Finset.Ico 1 R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            halfGridMinorArcSqVec R' N Q ab.1 * halfGridMinorArcSqVec R' N Q ab.2‖ ^ 2 <
      (Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2) :
    ∀ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ < Δ := by
  intro K hK
  by_contra hnot
  have hge : Δ ≤ ‖halfGridMinorArcFourier R' N Q K‖ := le_of_not_gt hnot
  have hmem : K ∈ (range R').filter (fun J => Δ ≤ ‖halfGridMinorArcFourier R' N Q J‖) :=
    mem_filter.mpr ⟨hK, hge⟩
  have hcard : 1 ≤ ((range R').filter (fun J => Δ ≤ ‖halfGridMinorArcFourier R' N Q J‖)).card :=
    Finset.card_pos.mpr ⟨K, hmem⟩
  have hcard_r :
      (1 : ℝ) ≤ (((range R').filter (fun J => Δ ≤ ‖halfGridMinorArcFourier R' N Q J‖)).card : ℝ) :=
    by exact_mod_cast hcard
  have hgap_pos : 0 < (Δ ^ 2 - halfGridMinorArcMeanEnergy R' N Q) ^ 2 :=
    sq_pos_of_pos (by linarith only [hmean])
  have hcheb := card_minorArc_exceptions_mul_sq_le_offZero_eighth_moment hR' hN Q hQsym hΔ hmean
  have h1 := le_mul_of_one_le_left hgap_pos.le hcard_r
  linarith only [h1, hcheb, hlt]

/-! ## §4. Out-of-Band Major-Arc Anti-Matching & Two-Bin Off-Zero-Slice Concentration Floor -/

/-- No two primes in `(N, 2 N]` sum to `M > 4 N`. -/
theorem dyadicGoldbachWeight_eq_zero_of_four_mul_lt {N M : ℕ} (hgt : 4 * N < M) :
    dyadicGoldbachWeight N M = 0 := by
  unfold dyadicGoldbachWeight
  refine Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => ?_
  obtain ⟨hp₂P, hsum⟩ := mem_filter.mp hp₂
  have h1 : p₁ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
  have h2 : p₂ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₂P).1).2
  omega

/-- **Out-of-band major-arc anti-matching (`2 N < K < R'`):**
at every frequency `K ∈ [2 N + 1, R')`, `dyadicGoldbachWeight N (2 K) = 0`, so the minor-arc
transform `halfGridMinorArcFourier R' N (fun r => ¬ P r) K` equals minus the major-arc transform
`halfGridMinorArcFourier R' N P K`. -/
theorem minorArcFourier_even_eq_neg_majorArc_of_gt {R' N K : ℕ}
    (hN : 2 ≤ N) (hKR' : K < R') (hgt : 2 * N < K)
    (P : ℕ → Prop) [DecidablePred P] :
    halfGridMinorArcFourier R' N (fun r => ¬ P r) K =
      -halfGridMinorArcFourier R' N P K := by
  have hR'0 : 0 < R' := by omega
  have hR'c : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'0.ne'
  have hsum_all :
      halfGridMinorArcFourier R' N P K + halfGridMinorArcFourier R' N (fun r => ¬ P r) K =
        (dyadicGoldbachWeight N (2 * K) : ℂ) := by
    unfold halfGridMinorArcFourier
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    -- Expand `S_{2 R', N}(r)²` via `dyadicPrimeGridSum_sq_eq_even_goldbach_dft` and use orthogonality.
    have h2N : 2 * N < R' := lt_trans hgt hKR'
    have hexp : ∀ r ∈ range R',
        dyadicPrimeGridSum (2 * R') N r ^ 2 * ex (-((K : ℝ) * (r : ℝ) / (R' : ℝ))) =
          ∑ J ∈ range R',
            (dyadicGoldbachWeight N (2 * J) : ℂ) *
              ex ((((J : ℤ) - (K : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ)) := by
      intro r _
      rw [dyadicPrimeGridSum_sq_eq_even_goldbach_dft hN h2N r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_assoc, ← ex_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have horth : ∀ J ∈ range R',
        (∑ r ∈ range R',
            (dyadicGoldbachWeight N (2 * J) : ℂ) *
              ex ((((J : ℤ) - (K : ℤ) : ℤ) : ℝ) * (r : ℝ) / (R' : ℝ))) =
          if J = K then (R' : ℂ) * (dyadicGoldbachWeight N (2 * J) : ℂ) else 0 := by
      intro J hJ
      have hJ_lt : J < R' := mem_range.mp hJ
      rw [← Finset.mul_sum]
      have hsum_ex := sum_ex_mul_div (R := R') hR'0 (d := (J : ℤ) - (K : ℤ))
        (by rw [Int.natAbs_lt]; constructor <;> omega)
      have hiff : ((J : ℤ) - (K : ℤ) = 0) ↔ J = K := by omega
      by_cases hJK : J = K
      · rw [if_pos ((hiff).mpr hJK)] at hsum_ex
        rw [hsum_ex, if_pos hJK, mul_comm]
      · rw [if_neg (fun h => hJK (hiff.mp h))] at hsum_ex
        rw [hsum_ex, if_neg hJK, mul_zero]
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (range R') K,
      if_pos (mem_range.mpr hKR'), one_div, inv_mul_cancel_left₀ hR'c]
  have hG0 : dyadicGoldbachWeight N (2 * K) = 0 :=
    dyadicGoldbachWeight_eq_zero_of_four_mul_lt (by omega)
  rw [hG0, Complex.ofReal_zero] at hsum_all
  linear_combination hsum_all

private lemma sq_sum_le_card_mul_sum_sq_aux {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ a ∈ S, g a) ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, g a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2) =
        2 * ((S.card : ℝ) * (∑ a ∈ S, g a ^ 2) - (∑ a ∈ S, g a) ^ 2) := by
    have hpt : ∀ a b : α, (g a - g b) ^ 2 = (g a ^ 2 + g b ^ 2) - 2 * (g a * g b) :=
      fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a ∈ S, ∑ _b ∈ S, g a ^ 2) = (S.card : ℝ) * ∑ a ∈ S, g a ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [← Finset.mul_sum]
    have h2 : (∑ _a ∈ S, ∑ b ∈ S, g b ^ 2) = (S.card : ℝ) * ∑ b ∈ S, g b ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ a ∈ S, ∑ b ∈ S, 2 * (g a * g b)) = 2 * (∑ a ∈ S, g a) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.mul_sum, sq, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum S g (g a)).symm
    rw [h1, h2, h3]; ring
  linarith only [hnn, hexp]

/-- **`R'`-independent in-band total eighth-moment floor:**
for every `2 N + 1 ≤ R'`, `∑_{K < R'} ‖halfGridMinorArcFourier R' N Q K‖⁴` is bounded below by
`(∑_{K < 2 N + 1} ‖halfGridMinorArcFourier R' N Q K‖²)² / (2 N + 1)`, independently of `R'`. -/
theorem total_eighth_moment_ge_inBand_sq_div {R' N : ℕ} (hR' : 2 * N + 1 ≤ R')
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 /
        ((2 * N + 1 : ℕ) : ℝ) ≤
      ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 := by
  have hA_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  have hcs := sq_sum_le_card_mul_sum_sq_aux (range (2 * N + 1))
    (fun K => ‖halfGridMinorArcFourier R' N Q K‖ ^ 2)
  rw [card_range] at hcs
  have hpow4 :
      ∑ K ∈ range (2 * N + 1), (‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 =
        ∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hpow4] at hcs
  have hdiv :
      (∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 /
          ((2 * N + 1 : ℕ) : ℝ) ≤
        ∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 := by
    rw [div_le_iff₀ hA_pos, mul_comm]
    exact hcs
  exact hdiv.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR') fun _ _ _ => by positivity)

/-- **Quantitative two-bin off-zero-slice migration bound (`2 N + 1 < R'`):**
splitting `range R'` into `[0, 2 N + 1)` (energy `E_in`) and `[2 N + 1, R')` (energy `E_out`)
forces `((R' - (2 N + 1)) E_in - (2 N + 1) E_out)² / ((2 N + 1) (R' - (2 N + 1)) R')` into the
off-zero cyclic convolution slices `1 ≤ s < R'`. -/
theorem two_bin_offZero_eighth_moment_ge {R' N : ℕ} (hN : 2 ≤ N) (hR' : 2 * N + 1 < R')
    (Q : ℕ → Prop) [DecidablePred Q] (hQsym : ∀ r < R', Q ((R' - r) % R') ↔ Q r) :
    let E_in := ∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 2
    let E_out := ∑ K ∈ Finset.Ico (2 * N + 1) R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2
    let f := halfGridMinorArcSqVec R' N Q
    ((((R' - (2 * N + 1) : ℕ) : ℝ) * E_in - ((2 * N + 1 : ℕ) : ℝ) * E_out) ^ 2) /
        (((2 * N + 1 : ℕ) : ℝ) * ((R' - (2 * N + 1) : ℕ) : ℝ) * (R' : ℝ)) ≤
      (1 / ((R' : ℝ) ^ 3)) *
        ∑ s ∈ Finset.Ico 1 R',
          ‖∑ ab ∈ ((range R') ×ˢ (range R')).filter (fun ab : ℕ × ℕ => (ab.1 + ab.2) % R' = s),
            f ab.1 * f ab.2‖ ^ 2 := by
  intro E_in E_out f
  have hR'0 : 0 < R' := by omega
  have hR'r : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'0
  let A : ℝ := ((2 * N + 1 : ℕ) : ℝ)
  let B : ℝ := ((R' - (2 * N + 1) : ℕ) : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by
    dsimp only [B]
    exact Nat.cast_pos.mpr (by omega)
  have hAB_eq : A + B = (R' : ℝ) := by
    dsimp only [A, B]
    rw [Nat.cast_sub (le_of_lt hR')]
    ring
  rw [offZero_eighth_moment_eq_minorArc_energy_variance hR'0 hN Q hQsym]
  -- Rewrite variance as `∑_{K < R'} x_K² - (E_in + E_out)² / R'`.
  have hpart : range R' = range (2 * N + 1) ∪ Finset.Ico (2 * N + 1) R' := by
    ext K; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range (2 * N + 1)) (Finset.Ico (2 * N + 1) R') := by
    rw [disjoint_left]
    intro K h1 h2
    have hlt := mem_range.mp h1
    have hge := (mem_Ico.mp h2).1
    omega
  have hE_tot :
      ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 2 = E_in + E_out := by
    rw [hpart, Finset.sum_union hdisj]
  let μ : ℝ := halfGridMinorArcMeanEnergy R' N Q
  have hμ_eq : μ = (E_in + E_out) / (R' : ℝ) := by
    dsimp only [μ, halfGridMinorArcMeanEnergy]
    rw [hE_tot]; ring
  have hvar_split :
      ∑ K ∈ range R', (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - μ) ^ 2 =
        (∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4) +
          (∑ K ∈ Finset.Ico (2 * N + 1) R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4) -
          (E_in + E_out) ^ 2 / (R' : ℝ) := by
    have hpt : ∀ K : ℕ,
        (‖halfGridMinorArcFourier R' N Q K‖ ^ 2 - μ) ^ 2 =
          (‖halfGridMinorArcFourier R' N Q K‖ ^ 4 -
            2 * μ * ‖halfGridMinorArcFourier R' N Q K‖ ^ 2) + μ ^ 2 :=
      fun _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      card_range, nsmul_eq_mul, hE_tot, hμ_eq]
    have hpow4_split :
        ∑ K ∈ range R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 =
          (∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4) +
            (∑ K ∈ Finset.Ico (2 * N + 1) R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4) := by
      rw [hpart, Finset.sum_union hdisj]
    rw [hpow4_split]
    field_simp [hR'r.ne']
    ring
  rw [hvar_split]
  have hcs_in : E_in ^ 2 / A ≤ ∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 := by
    have h1 := sq_sum_le_card_mul_sum_sq_aux (range (2 * N + 1))
      (fun K => ‖halfGridMinorArcFourier R' N Q K‖ ^ 2)
    rw [card_range] at h1
    have hp :
        ∑ K ∈ range (2 * N + 1), (‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 =
          ∑ K ∈ range (2 * N + 1), ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hp] at h1
    rw [div_le_iff₀ hA_pos, mul_comm]
    exact h1
  have hcs_out :
      E_out ^ 2 / B ≤
        ∑ K ∈ Finset.Ico (2 * N + 1) R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 := by
    have h1 := sq_sum_le_card_mul_sum_sq_aux (Finset.Ico (2 * N + 1) R')
      (fun K => ‖halfGridMinorArcFourier R' N Q K‖ ^ 2)
    rw [Nat.card_Ico] at h1
    have hp :
        ∑ K ∈ Finset.Ico (2 * N + 1) R', (‖halfGridMinorArcFourier R' N Q K‖ ^ 2) ^ 2 =
          ∑ K ∈ Finset.Ico (2 * N + 1) R', ‖halfGridMinorArcFourier R' N Q K‖ ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hp] at h1
    rw [div_le_iff₀ hB_pos, mul_comm]
    exact h1
  have htwo_bin_id :
      (B * E_in - A * E_out) ^ 2 / (A * B * (R' : ℝ)) =
        E_in ^ 2 / A + E_out ^ 2 / B - (E_in + E_out) ^ 2 / (R' : ℝ) := by
    rw [← hAB_eq]
    have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
    field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
    ring
  change (B * E_in - A * E_out) ^ 2 / (A * B * (R' : ℝ)) ≤ _
  rw [htwo_bin_id]
  linarith only [hcs_in, hcs_out]

#print axioms sum_norm_sq_halfGridMinorArcFourier
#print axioms zero_slice_eighth_moment_eq_mean_sq
#print axioms offZero_eighth_moment_eq_minorArc_energy_variance
#print axioms card_minorArc_exceptions_mul_sq_le_offZero_eighth_moment
#print axioms norm_minorArcFourier_lt_of_offZero_eighth_moment_lt
#print axioms dyadicGoldbachWeight_eq_zero_of_four_mul_lt
#print axioms minorArcFourier_even_eq_neg_majorArc_of_gt
#print axioms total_eighth_moment_ge_inBand_sq_div
#print axioms two_bin_offZero_eighth_moment_ge

end
end GaloisForLFunctions.Goldbach.CircleMethod
